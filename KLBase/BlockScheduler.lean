module

public import Klr.PartialBettingCapital
public import Klr.EffectiveNormalization
public import KLBase.BlockRespecting

/-!
# A block-respecting scheduler for finite-oracle bets

Fix a block length `c ≥ 1`. The *target* half of a binary sequence consists
of the bits of its even (or odd) `c`-blocks, the *oracle* half of the bits of
the other blocks. The scheduler below reads whole `c`-blocks: when both
halves are at a block boundary it reads the next target block if the bets for
all of its bits are ready, and otherwise it reads the next oracle block, with
zero wager. Inside a target block it bets on each bit.

Unlike `Klr.SplittingScheduler`, this produces a *total* block-respecting
strategy directly: requested wagers are clipped to `[-1, 1]`, so the capital
is fair and nonnegative on every finite history, not only along the actual
run. No partial-strategy totalization (which would break the block structure)
is needed.
-/

@[expose] public section

namespace KLBase.BlockScheduler

open Klr Klr.RationalComputability

/-! ### Coordinates of the two halves -/

/-- Position of bit `n` of the target half. For `side = false` the target
half is formed by the even `c`-blocks, for `side = true` by the odd ones. -/
def targetPos (c : ℕ) (side : Bool) (n : ℕ) : ℕ :=
  2 * c * (n / c) + (if side then c else 0) + n % c

/-- Position of bit `n` of the oracle half (the other `c`-blocks). -/
def oraclePos (c : ℕ) (side : Bool) (n : ℕ) : ℕ :=
  2 * c * (n / c) + (if side then 0 else c) + n % c

def target (c : ℕ) (side : Bool) (X : Cantor) : Cantor := fun n => X (targetPos c side n)

def oracle (c : ℕ) (side : Bool) (X : Cantor) : Cantor := fun n => X (oraclePos c side n)

theorem oraclePos_eq_targetPos (c : ℕ) (side : Bool) (n : ℕ) :
    oraclePos c side n = targetPos c (!side) n := by
  cases side <;> simp [oraclePos, targetPos]

theorem oracle_eq_target (c : ℕ) (side : Bool) (X : Cantor) :
    oracle c side X = target c (!side) X := by
  funext n
  simp [oracle, target, oraclePos_eq_targetPos]

section Positions

variable {c : ℕ} (hc : 0 < c)
include hc

/-- The block index and offset of a target position. -/
theorem targetPos_div_mod (side : Bool) (n : ℕ) :
    targetPos c side n / c = 2 * (n / c) + (if side then 1 else 0) ∧
      targetPos c side n % c = n % c := by
  have hn := Nat.mod_lt n hc
  have h1 : targetPos c side n = c * (2 * (n / c) + (if side then 1 else 0)) + n % c := by
    cases side <;> simp [targetPos] <;> ring
  rw [h1, Nat.mul_add_div hc, Nat.mul_add_mod, Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  simp

theorem oraclePos_div_mod (side : Bool) (n : ℕ) :
    oraclePos c side n / c = 2 * (n / c) + (if side then 0 else 1) ∧
      oraclePos c side n % c = n % c := by
  rw [oraclePos_eq_targetPos]
  have := targetPos_div_mod hc (!side) n
  cases side <;> simpa using this

theorem targetPos_injective (side : Bool) : Function.Injective (targetPos c side) := by
  intro m n h
  have hm := targetPos_div_mod hc side m
  have hn := targetPos_div_mod hc side n
  rw [h] at hm
  have h1 : m / c = n / c := by omega
  have h2 : m % c = n % c := by omega
  rw [← Nat.div_add_mod m c, ← Nat.div_add_mod n c, h1, h2]

theorem oraclePos_injective (side : Bool) : Function.Injective (oraclePos c side) := by
  intro m n h
  rw [oraclePos_eq_targetPos, oraclePos_eq_targetPos] at h
  exact targetPos_injective hc _ h

theorem targetPos_ne_oraclePos (side : Bool) (m n : ℕ) : targetPos c side m ≠ oraclePos c side n := by
  intro h
  have hm := (targetPos_div_mod hc side m).1
  have hn := (oraclePos_div_mod hc side n).1
  rw [h] at hm
  cases side <;> simp at hm hn <;> omega

theorem targetPos_add (side : Bool) {n j : ℕ} (hn : n % c = 0) (hj : j < c) :
    targetPos c side (n + j) = targetPos c side n + j := by
  have h1 : (n + j) / c = n / c := by
    rw [Nat.add_div hc, hn, Nat.zero_add, Nat.mod_eq_of_lt hj, if_neg (by omega),
      Nat.div_eq_of_lt hj]
    simp
  have h2 : (n + j) % c = j := by rw [Nat.add_mod, hn, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt hj]
  simp only [targetPos, h1, h2, hn]
  omega

theorem oraclePos_add (side : Bool) {n j : ℕ} (hn : n % c = 0) (hj : j < c) :
    oraclePos c side (n + j) = oraclePos c side n + j := by
  rw [oraclePos_eq_targetPos, oraclePos_eq_targetPos, targetPos_add hc _ hn hj]

theorem targetPos_mod_of_mod (side : Bool) {n : ℕ} (hn : n % c = 0) :
    targetPos c side n % c = 0 := by
  rw [(targetPos_div_mod hc side n).2, hn]

theorem oraclePos_mod_of_mod (side : Bool) {n : ℕ} (hn : n % c = 0) :
    oraclePos c side n % c = 0 := by
  rw [(oraclePos_div_mod hc side n).2, hn]

end Positions

/-! ### The scheduler -/

/-- Oracle answers read so far, target answers read so far, current capital. -/
abbrev State := List Bool × (List Bool × ℚ)

def initial : State := ([], [], 1)

/-- Read a target bit inside a target block, or start a target block when
both halves are at block boundaries and the bets for the whole block are ready. -/
def goTarget (c : ℕ) (ready : List Bool → ℕ → Bool) (s : State) : Bool :=
  !decide (s.2.1.length % c = 0) ||
    (decide (s.1.length % c = 0) && ready s.1 (s.2.1.length + c - 1))

def query (c : ℕ) (side : Bool) (ready : List Bool → ℕ → Bool) (s : State) : ℕ :=
  bif goTarget c ready s then targetPos c side s.2.1.length else oraclePos c side s.1.length

/-- Legalize a requested fraction of the capital. -/
def clip (w : ℚ) : ℚ := max (-1) (min 1 w)

theorem clip_bounds (w : ℚ) : -1 ≤ clip w ∧ clip w ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_eq {w : ℚ} (h : |w| ≤ 1) : clip w = w := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  simp [clip, min_eq_right hu, max_eq_right hl]

def wager (c : ℕ) (ready : List Bool → ℕ → Bool) (bet : List Bool → List Bool → ℚ)
    (s : State) : ℚ :=
  bif goTarget c ready s then clip (bet s.1 s.2.1 / s.2.2) else 0

theorem wager_bounds (c : ℕ) (ready : List Bool → ℕ → Bool) (bet : List Bool → List Bool → ℚ)
    (s : State) : -1 ≤ wager c ready bet s ∧ wager c ready bet s ≤ 1 := by
  unfold wager
  cases goTarget c ready s
  · norm_num
  · exact clip_bounds _

def advance (c : ℕ) (ready : List Bool → ℕ → Bool) (bet : List Bool → List Bool → ℚ)
    (s : State) (d : Bool) : State :=
  bif goTarget c ready s then (s.1, s.2.1 ++ [d], s.2.2 * PartialBetting.factor (wager c ready bet s) d)
    else (s.1 ++ [d], s.2.1, s.2.2 * PartialBetting.factor (wager c ready bet s) d)

/-- The state after a finite history of answers. -/
def state (c : ℕ) (ready : List Bool → ℕ → Bool) (bet : List Bool → List Bool → ℚ)
    (v : List Bool) : State :=
  v.foldl (advance c ready bet) initial

variable {c : ℕ} {side : Bool} {ready : List Bool → ℕ → Bool} {bet : List Bool → List Bool → ℚ}

@[simp] theorem state_nil : state c ready bet [] = initial := rfl

theorem state_snoc (v : List Bool) (d : Bool) :
    state c ready bet (v ++ [d]) = advance c ready bet (state c ready bet v) d := by
  simp [state, List.foldl_append]

theorem advance_capital (s : State) (d : Bool) :
    (advance c ready bet s d).2.2 = s.2.2 * PartialBetting.factor (wager c ready bet s) d := by
  unfold advance
  cases goTarget c ready s <;> rfl

theorem advance_of_goTarget {s : State} (h : goTarget c ready s = true) (d : Bool) :
    (advance c ready bet s d).1 = s.1 ∧ (advance c ready bet s d).2.1 = s.2.1 ++ [d] := by
  simp [advance, h]

theorem advance_of_not_goTarget {s : State} (h : goTarget c ready s = false) (d : Bool) :
    (advance c ready bet s d).1 = s.1 ++ [d] ∧ (advance c ready bet s d).2.1 = s.2.1 := by
  simp [advance, h]

theorem lengths_advance (s : State) (d : Bool) :
    (advance c ready bet s d).1.length + (advance c ready bet s d).2.1.length =
      s.1.length + s.2.1.length + 1 := by
  cases h : goTarget c ready s
  · rw [(advance_of_not_goTarget h d).1, (advance_of_not_goTarget h d).2]; simp; omega
  · rw [(advance_of_goTarget h d).1, (advance_of_goTarget h d).2]; simp; omega

theorem lengths_state (v : List Bool) :
    (state c ready bet v).1.length + (state c ready bet v).2.1.length = v.length := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v d ih => rw [state_snoc, lengths_advance, ih]; simp

theorem oracle_length_advance (s : State) (d : Bool) :
    s.1.length ≤ (advance c ready bet s d).1.length := by
  cases h : goTarget c ready s
  · rw [(advance_of_not_goTarget h d).1]; simp
  · rw [(advance_of_goTarget h d).1]

theorem target_length_advance (s : State) (d : Bool) :
    s.2.1.length ≤ (advance c ready bet s d).2.1.length := by
  cases h : goTarget c ready s
  · rw [(advance_of_not_goTarget h d).2]
  · rw [(advance_of_goTarget h d).2]; simp

theorem lengths_mono (v w : List Bool) :
    (state c ready bet v).1.length ≤ (state c ready bet (v ++ w)).1.length ∧
      (state c ready bet v).2.1.length ≤ (state c ready bet (v ++ w)).2.1.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w d ih =>
    rw [← List.append_assoc, state_snoc]
    exact ⟨ih.1.trans (oracle_length_advance _ _), ih.2.trans (target_length_advance _ _)⟩

theorem goTarget_eq_true_iff (s : State) :
    goTarget c ready s = true ↔
      s.2.1.length % c ≠ 0 ∨ (s.1.length % c = 0 ∧ ready s.1 (s.2.1.length + c - 1) = true) := by
  simp [goTarget]

theorem target_mod_of_goTarget_false {s : State} (h : goTarget c ready s = false) :
    s.2.1.length % c = 0 := by
  by_contra hne
  have : goTarget c ready s = true := (goTarget_eq_true_iff s).mpr (Or.inl hne)
  rw [h] at this
  exact Bool.false_ne_true this

theorem ready_of_goTarget_boundary {s : State} (h : goTarget c ready s = true)
    (hT : s.2.1.length % c = 0) : s.1.length % c = 0 ∧ ready s.1 (s.2.1.length + c - 1) = true := by
  rcases (goTarget_eq_true_iff s).mp h with h' | h'
  · exact absurd hT h'
  · exact h'

/-- At most one half is in the middle of a block. -/
theorem block_invariant (v : List Bool) :
    (state c ready bet v).1.length % c = 0 ∨ (state c ready bet v).2.1.length % c = 0 := by
  induction v using List.reverseRecOn with
  | nil => simp [initial]
  | append_singleton v d ih =>
    rw [state_snoc]
    set s := state c ready bet v
    cases h : goTarget c ready s
    · rw [(advance_of_not_goTarget h d).2]
      exact Or.inr (target_mod_of_goTarget_false h)
    · rw [(advance_of_goTarget h d).1]
      left
      by_cases hT : s.2.1.length % c = 0
      · exact (ready_of_goTarget_boundary h hT).1
      · rcases ih with ih | ih
        · exact ih
        · exact absurd ih hT

theorem div_succ_of_mod_ne {n : ℕ} (hc : 0 < c) (h : (n + 1) % c ≠ 0) :
    (n + 1) / c = n / c := by
  have e := Nat.div_add_mod n c
  have hr := Nat.mod_lt n hc
  have hne : n % c + 1 ≠ c := by
    intro h'
    apply h
    have : n + 1 = c * (n / c + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this]
    exact Nat.mul_mod_right _ _
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega

theorem mul_div_of_mod_eq_zero {n : ℕ} (h : n % c = 0) : c * (n / c) = n := by
  have := Nat.div_add_mod n c
  omega

/-- The readiness established at the start of the current target block persists
throughout the block. -/
theorem ready_invariant (hc : 0 < c) (v : List Bool) :
    (state c ready bet v).2.1.length % c ≠ 0 →
      ready (state c ready bet v).1
        (c * ((state c ready bet v).2.1.length / c) + c - 1) = true := by
  induction v using List.reverseRecOn with
  | nil => simp [initial]
  | append_singleton v d ih =>
    rw [state_snoc]
    set s := state c ready bet v
    cases h : goTarget c ready s
    · rw [(advance_of_not_goTarget h d).2]
      intro hT
      exact absurd (target_mod_of_goTarget_false h) hT
    · rw [(advance_of_goTarget h d).1, (advance_of_goTarget h d).2]
      intro hT
      rw [List.length_append, List.length_singleton] at hT ⊢
      rw [div_succ_of_mod_ne hc hT]
      by_cases hT0 : s.2.1.length % c = 0
      · rw [mul_div_of_mod_eq_zero hT0]
        exact (ready_of_goTarget_boundary h hT0).2
      · exact ih hT0

/-! ### The induced binary strategy -/

theorem computable_goTarget (hr : Computable₂ ready) : Computable (goTarget c ready) := by
  have ho : Computable (fun s : State => s.1.length) :=
    Computable.list_length.comp Computable.fst
  have ht : Computable (fun s : State => s.2.1.length) :=
    Computable.list_length.comp (Computable.fst.comp Computable.snd)
  have h1 : Computable (fun s : State => !decide (s.2.1.length % c = 0)) :=
    Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mod.to_comp.comp ht (Computable.const c)) (Computable.const 0))
  have h2 : Computable (fun s : State => decide (s.1.length % c = 0)) :=
    Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp ho (Computable.const c))
      (Computable.const 0)
  have h3 : Computable (fun s : State => ready s.1 (s.2.1.length + c - 1)) :=
    hr.comp Computable.fst (Primrec.nat_sub.to_comp.comp
      (Primrec.nat_add.to_comp.comp ht (Computable.const c)) (Computable.const 1))
  exact Primrec.or.to_comp.comp h1 (Primrec.and.to_comp.comp h2 h3)

theorem computable_query (side : Bool) (hr : Computable₂ ready) :
    Computable (query c side ready) := by
  have ho : Computable (fun s : State => s.1.length) :=
    Computable.list_length.comp Computable.fst
  have ht : Computable (fun s : State => s.2.1.length) :=
    Computable.list_length.comp (Computable.fst.comp Computable.snd)
  have htp : Computable (fun n : ℕ => targetPos c side n) := by
    unfold targetPos
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (2 * c))
      (Primrec.nat_div.comp Primrec.id (Primrec.const c))) (Primrec.const _))
      (Primrec.nat_mod.comp Primrec.id (Primrec.const c))).to_comp
  have hop : Computable (fun n : ℕ => oraclePos c side n) := by
    unfold oraclePos
    exact (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (2 * c))
      (Primrec.nat_div.comp Primrec.id (Primrec.const c))) (Primrec.const _))
      (Primrec.nat_mod.comp Primrec.id (Primrec.const c))).to_comp
  exact Computable.cond (computable_goTarget hr) (htp.comp ht) (hop.comp ho)

theorem computable_wager (hr : Computable₂ ready) (hb : Computable₂ bet) :
    Computable (wager c ready bet) := by
  have hclip : Computable clip :=
    (primrec_rat_max.comp (Primrec.const (-1)) (primrec_rat_min.comp (Primrec.const 1)
      Primrec.id)).to_comp
  have hq : Computable (fun s : State => bet s.1 s.2.1 / s.2.2) :=
    primrec_rat_div.to_comp.comp (hb.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  exact Computable.cond (computable_goTarget hr) (hclip.comp hq) (Computable.const 0)

theorem computable_advance (hr : Computable₂ ready) (hb : Computable₂ bet) :
    Computable₂ (advance c ready bet) := by
  have hs : Computable (fun p : State × Bool => p.1) := Computable.fst
  have ho : Computable (fun p : State × Bool => p.1.1) := Computable.fst.comp Computable.fst
  have ht : Computable (fun p : State × Bool => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hq : Computable (fun p : State × Bool => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hcap : Computable (fun p : State × Bool =>
      p.1.2.2 * PartialBetting.factor (wager c ready bet p.1) p.2) :=
    primrec_rat_mul.to_comp.comp hq (PartialBetting.primrec_factor.to_comp.comp
      ((computable_wager hr hb).comp hs) Computable.snd)
  have h := (Computable.cond ((computable_goTarget (c := c) hr).comp hs)
    (ho.pair ((Computable.list_concat.comp ht Computable.snd).pair hcap))
    ((Computable.list_concat.comp ho Computable.snd).pair (ht.pair hcap)))
  refine h.of_eq fun p => ?_
  unfold advance
  cases goTarget c ready p.1 <;> rfl

theorem computable_state (hr : Computable₂ ready) (hb : Computable₂ bet) :
    Computable (state c ready bet) :=
  Klr.computable_list_foldl (advance c ready bet) (computable_advance hr hb) initial

theorem query_ne_after (hc : 0 < c) (side : Bool) (u w : List Bool) (d : Bool) :
    query c side ready (state c ready bet u) ≠
      query c side ready (state c ready bet (u ++ d :: w)) := by
  set s := state c ready bet u
  have hmono := lengths_mono (c := c) (ready := ready) (bet := bet) (u ++ [d]) w
  rw [List.append_assoc, List.singleton_append, state_snoc] at hmono
  set s' := state c ready bet (u ++ d :: w)
  intro heq
  unfold query at heq
  cases h : goTarget c ready s <;> cases h' : goTarget c ready s' <;>
    simp only [h, h', Bool.cond_true, Bool.cond_false] at heq
  · have := oraclePos_injective hc side heq
    have h1 := hmono.1
    rw [(advance_of_not_goTarget h d).1] at h1
    simp at h1
    omega
  · exact targetPos_ne_oraclePos hc side _ _ heq.symm
  · exact targetPos_ne_oraclePos hc side _ _ heq
  · have := targetPos_injective hc side heq
    have h1 := hmono.2
    rw [(advance_of_goTarget h d).2] at h1
    simp at h1
    omega

/-- The scan of the scheduler: a total fresh computable scan rule. -/
def scan (hc : 0 < c) (side : Bool) (hr : Computable₂ ready) (hb : Computable₂ bet) :
    Klr.ScanRule where
  query v := query c side ready (state c ready bet v)
  computable_query := (computable_query side hr).comp (computable_state hr hb)
  fresh := by
    intro v n hn
    have hv : v = v.take n ++ v[n] :: v.drop (n + 1) := by
      rw [← List.drop_eq_getElem_cons hn, List.take_append_drop]
    conv_rhs => rw [hv]
    exact query_ne_after hc side _ _ _

theorem mod_zero_of_add {x y n : ℕ} (h : x + y = n) (hn : n % c = 0) (hx : x % c = 0) :
    y % c = 0 := by
  have hxy : c ∣ x + y := h ▸ Nat.dvd_of_mod_eq_zero hn
  exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right (Nat.dvd_of_mod_eq_zero hx)).mp hxy)

theorem add_mod_of_mod_zero {A B : ℕ} (hA : A % c = 0) (hB : B < c) : (A + B) % c = B := by
  rw [Nat.add_mod, hA, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hB]

theorem scan_blockRespecting (hc : 0 < c) (side : Bool) (hr : Computable₂ ready)
    (hb : Computable₂ bet) : BlockRespecting c (scan hc side hr hb) := by
  intro v hv
  have hsum := lengths_state (c := c) (ready := ready) (bet := bet) v
  have hboth : (state c ready bet v).1.length % c = 0 ∧ (state c ready bet v).2.1.length % c = 0 := by
    rcases block_invariant (c := c) (ready := ready) (bet := bet) v with h | h
    · exact ⟨h, mod_zero_of_add hsum hv h⟩
    · exact ⟨mod_zero_of_add ((Nat.add_comm _ _).trans hsum) hv h, h⟩
  change query c side ready (state c ready bet v) % c = 0 ∧ ∀ w : List Bool, w.length < c →
    query c side ready (state c ready bet (v ++ w)) =
      query c side ready (state c ready bet v) + w.length
  cases h : goTarget c ready (state c ready bet v)
  · -- an oracle block starts
    have key : ∀ w : List Bool, w.length < c →
        (state c ready bet (v ++ w)).1.length = (state c ready bet v).1.length + w.length ∧
        (state c ready bet (v ++ w)).2.1 = (state c ready bet v).2.1 ∧
        goTarget c ready (state c ready bet (v ++ w)) = false := by
      intro w hw
      induction w using List.reverseRecOn with
      | nil => exact ⟨by simp, by simp, by simpa using h⟩
      | append_singleton w d ih =>
        have hw' : w.length < c := by simp at hw; omega
        obtain ⟨h1, h2, h3⟩ := ih hw'
        have e1 := (advance_of_not_goTarget (bet := bet) h3 d).1
        have e2 := (advance_of_not_goTarget (bet := bet) h3 d).2
        rw [← List.append_assoc, state_snoc]
        refine ⟨by rw [e1, List.length_append, h1]; simp; omega, by rw [e2, h2], ?_⟩
        rw [Bool.eq_false_iff]
        intro hg
        rcases (goTarget_eq_true_iff _).mp hg with hg | hg
        · rw [e2, h2] at hg
          exact hg hboth.2
        · have h4 := hg.1
          rw [e1, List.length_append, h1, List.length_singleton, Nat.add_assoc,
            add_mod_of_mod_zero hboth.1 (by simp at hw; omega)] at h4
          omega
    refine ⟨?_, fun w hw => ?_⟩
    · simp only [query, h, Bool.cond_false]
      exact oraclePos_mod_of_mod hc side hboth.1
    · obtain ⟨h1, _, h3⟩ := key w hw
      simp only [query, h, h3, Bool.cond_false, h1]
      exact oraclePos_add hc side hboth.1 hw
  · -- a target block starts
    have key : ∀ w : List Bool, w.length < c →
        (state c ready bet (v ++ w)).1 = (state c ready bet v).1 ∧
        (state c ready bet (v ++ w)).2.1.length = (state c ready bet v).2.1.length + w.length ∧
        goTarget c ready (state c ready bet (v ++ w)) = true := by
      intro w hw
      induction w using List.reverseRecOn with
      | nil => exact ⟨by simp, by simp, by simpa using h⟩
      | append_singleton w d ih =>
        have hw' : w.length < c := by simp at hw; omega
        obtain ⟨h1, h2, h3⟩ := ih hw'
        have e1 := (advance_of_goTarget (bet := bet) h3 d).1
        have e2 := (advance_of_goTarget (bet := bet) h3 d).2
        rw [← List.append_assoc, state_snoc]
        refine ⟨by rw [e1, h1], by rw [e2, List.length_append, h2]; simp; omega, ?_⟩
        apply (goTarget_eq_true_iff _).mpr
        left
        rw [e2, List.length_append, h2, List.length_singleton, Nat.add_assoc,
          add_mod_of_mod_zero hboth.2 (by simp at hw; omega)]
        omega
    refine ⟨?_, fun w hw => ?_⟩
    · simp only [query, h, Bool.cond_true]
      exact targetPos_mod_of_mod hc side hboth.2
    · obtain ⟨_, h2, h3⟩ := key w hw
      simp only [query, h, h3, Bool.cond_true, h2]
      exact targetPos_add hc side hboth.2 hw

/-- The capital of the scheduler, fair and nonnegative on every history. -/
def capital (c : ℕ) (hr : Computable₂ ready) (hb : Computable₂ bet) : Klr.CapitalProcess where
  value v := ((state c ready bet v).2.2 : ℝ)
  initial := by simp [initial]
  nonneg := by
    intro v
    induction v using List.reverseRecOn with
    | nil => simp [initial]
    | append_singleton v d ih =>
      rw [state_snoc, advance_capital]
      push_cast
      exact mul_nonneg ih (by exact_mod_cast PartialBetting.factor_nonneg (wager_bounds _ _ _ _) d)
  fair := by
    intro v
    rw [state_snoc, state_snoc, advance_capital, advance_capital]
    have := PartialBetting.factor_false_add_true (wager c ready bet (state c ready bet v))
    have hc : ((PartialBetting.factor (wager c ready bet (state c ready bet v)) false : ℚ) : ℝ) +
        (PartialBetting.factor (wager c ready bet (state c ready bet v)) true : ℝ) = 2 := by
      exact_mod_cast this
    push_cast
    linear_combination ((state c ready bet v).2.2 : ℝ) * hc

/-- The block-respecting binary strategy run by the scheduler. -/
def strategy (hc : 0 < c) (side : Bool) (hr : Computable₂ ready) (hb : Computable₂ bet) :
    BettingStrategy where
  scan := scan hc side hr hb
  capital := capital c hr hb
  computable_capital := computableRealCapital_of_rat (d := fun v => (state c ready bet v).2.2)
    ((Computable.snd.comp Computable.snd).comp (computable_state (c := c) hr hb))

/-! ### The run on an actual input -/

/-- The scheduler's state after `t` steps on the input `X`. -/
def run (hc : 0 < c) (side : Bool) (hr : Computable₂ ready) (hb : Computable₂ bet)
    (X : Cantor) (t : ℕ) : State :=
  state c ready bet ((scan hc side hr hb).transcript X t)

theorem run_zero (hc : 0 < c) (side : Bool) (hr : Computable₂ ready) (hb : Computable₂ bet)
    (X : Cantor) : run hc side hr hb X 0 = initial := rfl

theorem run_succ (hc : 0 < c) (side : Bool) (hr : Computable₂ ready) (hb : Computable₂ bet)
    (X : Cantor) (t : ℕ) :
    run hc side hr hb X (t + 1) =
      advance c ready bet (run hc side hr hb X t) (X (query c side ready (run hc side hr hb X t))) := by
  unfold run
  rw [Klr.ScanRule.transcript_succ, state_snoc]
  rfl

theorem run_prefixes (hc : 0 < c) (side : Bool) (hr : Computable₂ ready)
    (hb : Computable₂ bet) (X : Cantor) (t : ℕ) :
    (run hc side hr hb X t).1 =
        ScanRule.inputPrefix (oracle c side X) (run hc side hr hb X t).1.length ∧
      (run hc side hr hb X t).2.1 =
        ScanRule.inputPrefix (target c side X) (run hc side hr hb X t).2.1.length := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [run_succ]
    set s := run hc side hr hb X t
    cases h : goTarget c ready s
    · rw [(advance_of_not_goTarget h _).1, (advance_of_not_goTarget h _).2]
      refine ⟨?_, ih.2⟩
      simp only [query, h, Bool.cond_false, List.length_append, List.length_singleton]
      rw [inputPrefix_add, ← ih.1]
      simp [oracle]
    · rw [(advance_of_goTarget h _).1, (advance_of_goTarget h _).2]
      refine ⟨ih.1, ?_⟩
      simp only [query, h, Bool.cond_true, List.length_append, List.length_singleton]
      rw [inputPrefix_add, ← ih.2]
      simp [target]

theorem capital_step (C Qv qv : ℚ) (hQ : 0 < Qv) (hC : C = Qv) (b : Bool) :
    C * PartialBetting.factor (qv / Qv) b = Qv + answerSign b * qv := by
  subst hC
  have hQ' : C ≠ 0 := ne_of_gt hQ
  cases b <;> simp only [PartialBetting.factor, answerSign, Bool.false_eq_true, ite_false,
    ite_true] <;> field_simp <;> ring

/-- Along the actual input, certified stakes reproduce a reserve capital exactly. -/
theorem run_capital_eq (hc : 0 < c) (side : Bool) (hr : Computable₂ ready)
    (hb : Computable₂ bet) (hmono : ∀ s m n, m ≤ n → ready s n = true → ready s m = true)
    (X : Cantor) (Q q : List Bool → ℚ)
    (hinit : Q [] = 1) (hpos : ∀ v, 0 < Q v) (hlegal : ∀ v, |q v| ≤ Q v)
    (hstep : ∀ v d, Q (v ++ [d]) = Q v + answerSign d * q v)
    (hbet : ∀ m n, ready (ScanRule.inputPrefix (oracle c side X) m) n = true →
      bet (ScanRule.inputPrefix (oracle c side X) m) (ScanRule.inputPrefix (target c side X) n) =
        q (ScanRule.inputPrefix (target c side X) n)) (t : ℕ) :
    (run hc side hr hb X t).2.2 = Q (run hc side hr hb X t).2.1 := by
  induction t with
  | zero => exact hinit.symm
  | succ t ih =>
    rw [run_succ, advance_capital]
    have hO := (run_prefixes hc side hr hb X t).1
    have hT := (run_prefixes hc side hr hb X t).2
    set s := run hc side hr hb X t with hs
    cases h : goTarget c ready s
    · rw [(advance_of_not_goTarget h _).2]
      simp only [wager, h, Bool.cond_false, PartialBetting.factor, mul_zero, add_zero, mul_one]
      exact ih
    · rw [(advance_of_goTarget h _).2]
      have hready : ready s.1 s.2.1.length = true := by
        by_cases hT0 : s.2.1.length % c = 0
        · exact hmono _ _ _ (by omega) (ready_of_goTarget_boundary h hT0).2
        · have hinv : ready s.1 (c * (s.2.1.length / c) + c - 1) = true :=
            ready_invariant (ready := ready) (bet := bet) hc
              ((scan hc side hr hb).transcript X t) hT0
          apply hmono _ _ _ _ hinv
          have := Nat.div_add_mod s.2.1.length c
          have := Nat.mod_lt s.2.1.length hc
          omega
      have hbet' : bet s.1 s.2.1 = q s.2.1 := by
        have hh := hbet s.1.length s.2.1.length (by rw [← hO]; exact hready)
        rw [← hO, ← hT] at hh
        exact hh
      have hqpos := hpos s.2.1
      have hlegal' : |q s.2.1 / Q s.2.1| ≤ 1 := by
        rw [abs_div, abs_of_pos hqpos]
        exact (div_le_one hqpos).mpr (hlegal s.2.1)
      have hw : wager c ready bet s = q s.2.1 / Q s.2.1 := by
        simp only [wager, h, Bool.cond_true, hbet']
        rw [ih]
        exact clip_eq hlegal'
      rw [hw, hstep]
      exact capital_step _ _ _ hqpos ih _

/-- Every finite prefix of the target half is eventually read. -/
theorem reaches_target_length (hc : 0 < c) (side : Bool) (hr : Computable₂ ready)
    (hb : Computable₂ bet) (X : Cantor)
    (hready : ∀ n, ∃ K, ∀ m, K ≤ m → ready (ScanRule.inputPrefix (oracle c side X) m) n = true)
    (n : ℕ) : ∃ t, (run hc side hr hb X t).2.1.length = n := by
  have next (t : ℕ) : ∃ u, (run hc side hr hb X u).2.1.length =
      (run hc side hr hb X t).2.1.length + 1 := by
    set T := (run hc side hr hb X t).2.1.length with hTdef
    by_cases hT0 : T % c = 0
    · obtain ⟨K, hK⟩ := hready (T + c - 1)
      have progress : ∀ d t', (run hc side hr hb X t').2.1.length = T →
          (∃ O', O' % c = 0 ∧ K ≤ O' ∧ O' = (run hc side hr hb X t').1.length + d) →
          ∃ u, (run hc side hr hb X u).2.1.length = T + 1 := by
        intro d
        induction d with
        | zero =>
          intro t' ht' ⟨O', hO'c, hKO', hO'⟩
          have hg : goTarget c ready (run hc side hr hb X t') = true := by
            apply (goTarget_eq_true_iff _).mpr
            right
            refine ⟨by rw [Nat.add_zero] at hO'; rw [← hO']; exact hO'c, ?_⟩
            rw [(run_prefixes hc side hr hb X t').1, ht']
            exact hK _ (by omega)
          refine ⟨t' + 1, ?_⟩
          rw [run_succ, (advance_of_goTarget hg _).2]
          simp [ht']
        | succ d ih =>
          intro t' ht' ⟨O', hO'c, hKO', hO'⟩
          cases hg : goTarget c ready (run hc side hr hb X t')
          · apply ih (t' + 1)
            · rw [run_succ, (advance_of_not_goTarget hg _).2, ht']
            · refine ⟨O', hO'c, hKO', ?_⟩
              rw [run_succ, (advance_of_not_goTarget hg _).1]
              simp only [List.length_append, List.length_singleton]
              omega
          · refine ⟨t' + 1, ?_⟩
            rw [run_succ, (advance_of_goTarget hg _).2]
            simp [ht']
      set O := (run hc side hr hb X t).1.length
      have hO'c : (c * ((max O K) / c + 1)) % c = 0 := Nat.mul_mod_right _ _
      have hO'ge : max O K ≤ c * ((max O K) / c + 1) := by
        have := Nat.div_add_mod (max O K) c
        have := Nat.mod_lt (max O K) hc
        rw [Nat.mul_add, Nat.mul_one]
        omega
      exact progress (c * ((max O K) / c + 1) - O) t rfl
        ⟨c * ((max O K) / c + 1), hO'c, le_of_max_le_right hO'ge,
          by have := le_of_max_le_left hO'ge; omega⟩
    · have hg : goTarget c ready (run hc side hr hb X t) = true :=
        (goTarget_eq_true_iff _).mpr (Or.inl hT0)
      refine ⟨t + 1, ?_⟩
      rw [run_succ, (advance_of_goTarget hg _).2, List.length_append, List.length_singleton]
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := next t
    exact ⟨u, by omega⟩

/-- **Block scheduler.** A computable finite-oracle scheduler for a positive
unbounded rational capital refutes block-respecting randomness. -/
theorem not_blockRespectingRandom_of_bets (hc : 0 < c) (side : Bool)
    (hr : Computable₂ ready) (hb : Computable₂ bet)
    (hmono : ∀ s m n, m ≤ n → ready s n = true → ready s m = true)
    (X : Cantor) (Q q : List Bool → ℚ)
    (hinit : Q [] = 1) (hpos : ∀ v, 0 < Q v) (hlegal : ∀ v, |q v| ≤ Q v)
    (hstep : ∀ v d, Q (v ++ [d]) = Q v + answerSign d * q v)
    (hready : ∀ n, ∃ K, ∀ m, K ≤ m → ready (ScanRule.inputPrefix (oracle c side X) m) n = true)
    (hbet : ∀ m n, ready (ScanRule.inputPrefix (oracle c side X) m) n = true →
      bet (ScanRule.inputPrefix (oracle c side X) m) (ScanRule.inputPrefix (target c side X) n) =
        q (ScanRule.inputPrefix (target c side X) n))
    (hunbounded : ∀ bound : ℝ, ∃ n,
      bound < (Q (ScanRule.inputPrefix (target c side X) n) : ℝ)) :
    ¬BlockRespectingRandom c X := by
  intro hX
  apply hX (strategy hc side hr hb) (scan_blockRespecting hc side hr hb)
  intro bound
  obtain ⟨n, hn⟩ := hunbounded bound
  obtain ⟨t, ht⟩ := reaches_target_length hc side hr hb X hready n
  refine ⟨t, ?_⟩
  change bound < ((run hc side hr hb X t).2.2 : ℝ)
  rw [run_capital_eq hc side hr hb hmono X Q q hinit hpos hlegal hstep hbet,
    (run_prefixes hc side hr hb X t).2, ht]
  exact hn

end KLBase.BlockScheduler
