module

public import KLGen.Splitting
public import KLGen.BlockRespecting
public import KLBase.BlockScheduler
public import Klr.SparseSearchRank

/-!
# A block-respecting scheduler for finite-oracle bets over `Fin r`

Fix a block length `c ≥ 1`. The *target* half of a base-`r` sequence consists
of the digits of its even (or odd) `c`-blocks, the *oracle* half of the
digits of the other blocks. The scheduler reads whole `c`-blocks: when both
halves are at a block boundary it reads the next target block if the bets for
all of its digits are ready, and otherwise it reads the next oracle block,
with zero wager. Inside a target block it bets on each digit.

The requested stakes are centred and accepted only if they keep the capital
nonnegative (otherwise nothing is wagered), so the capital is fair and
nonnegative on every finite history and the strategy is total. This is the
`r`-ary version of `KLBase.BlockScheduler`; the positions of the two halves
are those of `KLBase.BlockScheduler`.
-/

@[expose] public section

namespace KLGen.BlockScheduler

open KLBase Klr.RationalComputability
open KLBase.BlockScheduler (targetPos oraclePos targetPos_div_mod oraclePos_div_mod
  targetPos_injective oraclePos_injective targetPos_ne_oraclePos targetPos_add oraclePos_add
  targetPos_mod_of_mod oraclePos_mod_of_mod)

variable {r : ℕ} [NeZero r]

/-- The target half of a base-`r` sequence. -/
def target (c : ℕ) (side : Bool) (X : ℕ → Fin r) : ℕ → Fin r := fun n => X (targetPos c side n)

/-- The oracle half of a base-`r` sequence. -/
def oracle (c : ℕ) (side : Bool) (X : ℕ → Fin r) : ℕ → Fin r := fun n => X (oraclePos c side n)

theorem oracle_eq_target (c : ℕ) (side : Bool) (X : ℕ → Fin r) :
    oracle c side X = target c (!side) X := by
  funext n
  simp [oracle, target, KLBase.BlockScheduler.oraclePos_eq_targetPos]

/-! ### Legal stakes -/

/-- A finite sum over the alphabet, computed along `List.finRange`. -/
def listSum (f : Fin r → ℚ) : ℚ := ((List.finRange r).map f).sum

theorem listSum_eq (f : Fin r → ℚ) : listSum f = ∑ e, f e := by
  rw [listSum, ← List.ofFn_eq_map, List.sum_ofFn]

/-- The requested fractions, centred so that they sum to zero. -/
def centered (raw : Fin r → ℚ) (e : Fin r) : ℚ := raw e - listSum raw / r

/-- Whether the centred fractions keep the capital nonnegative. -/
def legal (raw : Fin r → ℚ) : Bool := (List.finRange r).all fun e => decide (-1 ≤ centered raw e)

theorem legal_iff (raw : Fin r → ℚ) : legal raw = true ↔ ∀ e, -1 ≤ centered raw e := by
  simp [legal, List.all_eq_true]

/-- The fractions actually wagered. -/
def legalize (raw : Fin r → ℚ) (e : Fin r) : ℚ := if legal raw then centered raw e else 0

theorem sum_centered (raw : Fin r → ℚ) : ∑ e, centered raw e = 0 := by
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne r
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, listSum_eq]
  field_simp
  ring

theorem sum_legalize (raw : Fin r → ℚ) : ∑ e, legalize raw e = 0 := by
  unfold legalize
  split_ifs
  · exact sum_centered raw
  · simp

theorem legalize_ge (raw : Fin r → ℚ) (e : Fin r) : -1 ≤ legalize raw e := by
  unfold legalize
  split_ifs with h
  · exact (legal_iff raw).mp h e
  · norm_num

theorem legalize_eq {raw : Fin r → ℚ} (hsum : ∑ e, raw e = 0) (hge : ∀ e, -1 ≤ raw e) :
    legalize raw = raw := by
  have hc : centered raw = raw := by
    funext e
    simp [centered, listSum_eq, hsum]
  have hl : legal raw = true := (legal_iff raw).mpr (by rw [hc]; exact hge)
  funext e
  simp [legalize, hl, hc]

/-! ### The scheduler -/

/-- Oracle answers read so far, target answers read so far, current capital. -/
abbrev State (r : ℕ) := List (Fin r) × (List (Fin r) × ℚ)

def initial : State r := ([], [], 1)

/-- Read a target digit inside a target block, or start a target block when
both halves are at block boundaries and the bets for the whole block are ready. -/
def goTarget (c : ℕ) (ready : List (Fin r) → ℕ → Bool) (s : State r) : Bool :=
  !decide (s.2.1.length % c = 0) ||
    (decide (s.1.length % c = 0) && ready s.1 (s.2.1.length + c - 1))

def query (c : ℕ) (side : Bool) (ready : List (Fin r) → ℕ → Bool) (s : State r) : ℕ :=
  bif goTarget c ready s then targetPos c side s.2.1.length else oraclePos c side s.1.length

def wager (c : ℕ) (ready : List (Fin r) → ℕ → Bool)
    (bet : List (Fin r) → List (Fin r) → Fin r → ℚ) (s : State r) (e : Fin r) : ℚ :=
  bif goTarget c ready s then legalize (fun e' => bet s.1 s.2.1 e' / s.2.2) e else 0

theorem wager_ge (c : ℕ) (ready : List (Fin r) → ℕ → Bool)
    (bet : List (Fin r) → List (Fin r) → Fin r → ℚ) (s : State r) (e : Fin r) :
    -1 ≤ wager c ready bet s e := by
  unfold wager
  cases goTarget c ready s
  · norm_num
  · exact legalize_ge _ _

theorem sum_wager (c : ℕ) (ready : List (Fin r) → ℕ → Bool)
    (bet : List (Fin r) → List (Fin r) → Fin r → ℚ) (s : State r) :
    ∑ e, wager c ready bet s e = 0 := by
  unfold wager
  cases goTarget c ready s
  · simp
  · exact sum_legalize _

def advance (c : ℕ) (ready : List (Fin r) → ℕ → Bool)
    (bet : List (Fin r) → List (Fin r) → Fin r → ℚ) (s : State r) (d : Fin r) : State r :=
  bif goTarget c ready s then (s.1, s.2.1 ++ [d], s.2.2 * (1 + wager c ready bet s d))
    else (s.1 ++ [d], s.2.1, s.2.2 * (1 + wager c ready bet s d))

/-- The state after a finite history of answers. -/
def state (c : ℕ) (ready : List (Fin r) → ℕ → Bool)
    (bet : List (Fin r) → List (Fin r) → Fin r → ℚ) (v : List (Fin r)) : State r :=
  v.foldl (advance c ready bet) initial

variable {c : ℕ} {side : Bool} {ready : List (Fin r) → ℕ → Bool}
  {bet : List (Fin r) → List (Fin r) → Fin r → ℚ}

@[simp] theorem state_nil : state c ready bet [] = initial := rfl

theorem state_snoc (v : List (Fin r)) (d : Fin r) :
    state c ready bet (v ++ [d]) = advance c ready bet (state c ready bet v) d := by
  simp [state, List.foldl_append]

theorem advance_capital (s : State r) (d : Fin r) :
    (advance c ready bet s d).2.2 = s.2.2 * (1 + wager c ready bet s d) := by
  unfold advance
  cases goTarget c ready s <;> rfl

theorem advance_of_goTarget {s : State r} (h : goTarget c ready s = true) (d : Fin r) :
    (advance c ready bet s d).1 = s.1 ∧ (advance c ready bet s d).2.1 = s.2.1 ++ [d] := by
  simp [advance, h]

theorem advance_of_not_goTarget {s : State r} (h : goTarget c ready s = false) (d : Fin r) :
    (advance c ready bet s d).1 = s.1 ++ [d] ∧ (advance c ready bet s d).2.1 = s.2.1 := by
  simp [advance, h]

theorem lengths_advance (s : State r) (d : Fin r) :
    (advance c ready bet s d).1.length + (advance c ready bet s d).2.1.length =
      s.1.length + s.2.1.length + 1 := by
  cases h : goTarget c ready s
  · rw [(advance_of_not_goTarget h d).1, (advance_of_not_goTarget h d).2]; simp; omega
  · rw [(advance_of_goTarget h d).1, (advance_of_goTarget h d).2]; simp; omega

theorem lengths_state (v : List (Fin r)) :
    (state c ready bet v).1.length + (state c ready bet v).2.1.length = v.length := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v d ih => rw [state_snoc, lengths_advance, ih]; simp

theorem oracle_length_advance (s : State r) (d : Fin r) :
    s.1.length ≤ (advance c ready bet s d).1.length := by
  cases h : goTarget c ready s
  · rw [(advance_of_not_goTarget h d).1]; simp
  · rw [(advance_of_goTarget h d).1]

theorem target_length_advance (s : State r) (d : Fin r) :
    s.2.1.length ≤ (advance c ready bet s d).2.1.length := by
  cases h : goTarget c ready s
  · rw [(advance_of_not_goTarget h d).2]
  · rw [(advance_of_goTarget h d).2]; simp

theorem lengths_mono (v w : List (Fin r)) :
    (state c ready bet v).1.length ≤ (state c ready bet (v ++ w)).1.length ∧
      (state c ready bet v).2.1.length ≤ (state c ready bet (v ++ w)).2.1.length := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w d ih =>
    rw [← List.append_assoc, state_snoc]
    exact ⟨ih.1.trans (oracle_length_advance _ _), ih.2.trans (target_length_advance _ _)⟩

theorem goTarget_eq_true_iff (s : State r) :
    goTarget c ready s = true ↔
      s.2.1.length % c ≠ 0 ∨ (s.1.length % c = 0 ∧ ready s.1 (s.2.1.length + c - 1) = true) := by
  simp [goTarget]

theorem target_mod_of_goTarget_false {s : State r} (h : goTarget c ready s = false) :
    s.2.1.length % c = 0 := by
  by_contra hne
  have : goTarget c ready s = true := (goTarget_eq_true_iff s).mpr (Or.inl hne)
  rw [h] at this
  exact Bool.false_ne_true this

theorem ready_of_goTarget_boundary {s : State r} (h : goTarget c ready s = true)
    (hT : s.2.1.length % c = 0) :
    s.1.length % c = 0 ∧ ready s.1 (s.2.1.length + c - 1) = true := by
  rcases (goTarget_eq_true_iff s).mp h with h' | h'
  · exact absurd hT h'
  · exact h'

/-- At most one half is in the middle of a block. -/
theorem block_invariant (v : List (Fin r)) :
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
theorem ready_invariant (hc : 0 < c) (v : List (Fin r)) :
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

/-! ### The induced base-`r` strategy -/

theorem computable_goTarget (hr : Computable₂ ready) : Computable (goTarget c ready) := by
  have ho : Computable (fun s : State r => s.1.length) :=
    Computable.list_length.comp Computable.fst
  have ht : Computable (fun s : State r => s.2.1.length) :=
    Computable.list_length.comp (Computable.fst.comp Computable.snd)
  have h1 : Computable (fun s : State r => !decide (s.2.1.length % c = 0)) :=
    Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp
      (Primrec.nat_mod.to_comp.comp ht (Computable.const c)) (Computable.const 0))
  have h2 : Computable (fun s : State r => decide (s.1.length % c = 0)) :=
    Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp ho (Computable.const c))
      (Computable.const 0)
  have h3 : Computable (fun s : State r => ready s.1 (s.2.1.length + c - 1)) :=
    hr.comp Computable.fst (Primrec.nat_sub.to_comp.comp
      (Primrec.nat_add.to_comp.comp ht (Computable.const c)) (Computable.const 1))
  exact Primrec.or.to_comp.comp h1 (Primrec.and.to_comp.comp h2 h3)

theorem computable_query (side : Bool) (hr : Computable₂ ready) :
    Computable (query c side ready) := by
  have ho : Computable (fun s : State r => s.1.length) :=
    Computable.list_length.comp Computable.fst
  have ht : Computable (fun s : State r => s.2.1.length) :=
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

theorem computable_legalize {α : Type*} [Primcodable α] {raw : α → Fin r → ℚ}
    (hraw : Computable (fun p : α × Fin r => raw p.1 p.2)) :
    Computable (fun p : α × Fin r => legalize (raw p.1) p.2) := by
  have hsum : Computable (fun a : α => listSum (raw a)) :=
    Klr.PoolAdvice.computable_list_sum (Computable.const (List.finRange r)) hraw.to₂
  have hcen : Computable (fun p : α × Fin r => centered (raw p.1) p.2) :=
    primrec_rat_sub.to_comp.comp hraw (primrec_rat_div.to_comp.comp (hsum.comp Computable.fst)
      (Computable.const (r : ℚ)))
  have hcen₂ : Computable₂ (fun (a : α) (e : Fin r) => decide (-1 ≤ centered (raw a) e)) :=
    (primrec_rat_le.decide.to_comp.comp (Computable.const (-1)) hcen).to₂
  have hlegal : Computable (fun a : α => legal (raw a)) :=
    Klr.SparseSearch.computable_list_all (Computable.const (List.finRange r)) hcen₂
  exact (Computable.cond (hlegal.comp Computable.fst) hcen (Computable.const 0)).of_eq
    (fun p => by unfold legalize; cases legal (raw p.1) <;> rfl)

theorem computable_wager (hr : Computable₂ ready)
    (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2)) :
    Computable (fun p : State r × Fin r => wager c ready bet p.1 p.2) := by
  have h1 : Computable (fun p : State r × Fin r => ((p.1.1, p.1.2.1), p.2)) :=
    ((Computable.fst.comp Computable.fst).pair
      (Computable.fst.comp (Computable.snd.comp Computable.fst))).pair Computable.snd
  have h2 : Computable (fun p : State r × Fin r => bet p.1.1 p.1.2.1 p.2) := by
    have h := hb.comp h1
    exact h
  have h3 : Computable (fun p : State r × Fin r => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hraw : Computable (fun p : State r × Fin r => bet p.1.1 p.1.2.1 p.2 / p.1.2.2) :=
    primrec_rat_div.to_comp.comp h2 h3
  have hl := computable_legalize (raw := fun (s : State r) (e : Fin r) => bet s.1 s.2.1 e / s.2.2)
    hraw
  have hg : Computable (fun p : State r × Fin r => goTarget c ready p.1) :=
    (computable_goTarget hr).comp Computable.fst
  have h := Computable.cond hg hl (Computable.const (0 : ℚ))
  exact h.of_eq fun p => by unfold wager; rfl

theorem computable_advance (hr : Computable₂ ready)
    (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2)) :
    Computable₂ (advance c ready bet) := by
  have hs : Computable (fun p : State r × Fin r => p.1) := Computable.fst
  have ho : Computable (fun p : State r × Fin r => p.1.1) := Computable.fst.comp Computable.fst
  have ht : Computable (fun p : State r × Fin r => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hq : Computable (fun p : State r × Fin r => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hcap : Computable (fun p : State r × Fin r =>
      p.1.2.2 * (1 + wager c ready bet p.1 p.2)) :=
    primrec_rat_mul.to_comp.comp hq (primrec_rat_add.to_comp.comp (Computable.const 1)
      (computable_wager hr hb))
  have h := (Computable.cond ((computable_goTarget (c := c) hr).comp hs)
    (ho.pair ((Computable.list_concat.comp ht Computable.snd).pair hcap))
    ((Computable.list_concat.comp ho Computable.snd).pair (ht.pair hcap)))
  refine h.of_eq fun p => ?_
  unfold advance
  cases goTarget c ready p.1 <;> rfl

theorem computable_state (hr : Computable₂ ready)
    (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2)) :
    Computable (state c ready bet) :=
  Klr.computable_list_foldl (advance c ready bet) (computable_advance hr hb) initial

theorem query_ne_after (hc : 0 < c) (side : Bool) (u w : List (Fin r)) (d : Fin r) :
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
def scan (hc : 0 < c) (side : Bool) (hr : Computable₂ ready)
    (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2)) :
    KLBase.ScanRule r where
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
    (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2)) :
    BlockRespecting c (scan hc side hr hb) := by
  intro v hv
  have hsum := lengths_state (c := c) (ready := ready) (bet := bet) v
  have hboth : (state c ready bet v).1.length % c = 0 ∧
      (state c ready bet v).2.1.length % c = 0 := by
    rcases block_invariant (c := c) (ready := ready) (bet := bet) v with h | h
    · exact ⟨h, mod_zero_of_add hsum hv h⟩
    · exact ⟨mod_zero_of_add ((Nat.add_comm _ _).trans hsum) hv h, h⟩
  change query c side ready (state c ready bet v) % c = 0 ∧ ∀ w : List (Fin r), w.length < c →
    query c side ready (state c ready bet (v ++ w)) =
      query c side ready (state c ready bet v) + w.length
  cases h : goTarget c ready (state c ready bet v)
  · -- an oracle block starts
    have key : ∀ w : List (Fin r), w.length < c →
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
    have key : ∀ w : List (Fin r), w.length < c →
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

theorem state_capital_nonneg (v : List (Fin r)) : 0 ≤ (state c ready bet v).2.2 := by
  induction v using List.reverseRecOn with
  | nil => simp [initial]
  | append_singleton v d ih =>
    rw [state_snoc, advance_capital]
    have := wager_ge c ready bet (state c ready bet v) d
    exact mul_nonneg ih (by linarith)

/-- The capital of the scheduler, fair and nonnegative on every history. -/
def capital (c : ℕ) (ready : List (Fin r) → ℕ → Bool)
    (bet : List (Fin r) → List (Fin r) → Fin r → ℚ) : KLBase.CapitalProcess r where
  value v := ((state c ready bet v).2.2 : ℝ)
  initial := by simp [initial]
  nonneg v := by exact_mod_cast state_capital_nonneg v
  fair := by
    intro v
    simp only [state_snoc, advance_capital]
    have hs := sum_wager c ready bet (state c ready bet v)
    have h : ∑ e : Fin r, (state c ready bet v).2.2 * (1 + wager c ready bet (state c ready bet v) e)
        = r * (state c ready bet v).2.2 := by
      simp only [mul_add, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, hs,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    exact_mod_cast h

/-- The block-respecting base-`r` strategy run by the scheduler. -/
def strategy (hc : 0 < c) (side : Bool) (hr : Computable₂ ready)
    (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2)) :
    KLBase.Strategy r where
  scan := scan hc side hr hb
  capital := capital c ready bet
  computable_capital := by
    refine ⟨fun v _ => (state c ready bet v).2.2, ?_, fun v n => by simp [capital]⟩
    exact primrec_rat_numDen.to_comp.comp
      ((Computable.snd.comp (Computable.snd.comp (computable_state hr hb))).comp Computable.fst)

/-! ### The run on an actual input -/

/-- The scheduler's state after `t` steps on the input `X`. -/
def run (hc : 0 < c) (side : Bool) (hr : Computable₂ ready)
    (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2))
    (X : ℕ → Fin r) (t : ℕ) : State r :=
  state c ready bet ((scan hc side hr hb).transcript X t)

variable (hc : 0 < c) (hr : Computable₂ ready)
  (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2))

theorem run_succ (side : Bool) (X : ℕ → Fin r) (t : ℕ) :
    run hc side hr hb X (t + 1) =
      advance c ready bet (run hc side hr hb X t)
        (X (query c side ready (run hc side hr hb X t))) := by
  unfold run
  rw [KLBase.ScanRule.transcript_succ, state_snoc]
  rfl

theorem run_prefixes (side : Bool) (X : ℕ → Fin r) (t : ℕ) :
    (run hc side hr hb X t).1 =
        inputPrefix (oracle c side X) (run hc side hr hb X t).1.length ∧
      (run hc side hr hb X t).2.1 =
        inputPrefix (target c side X) (run hc side hr hb X t).2.1.length := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [run_succ]
    set s := run hc side hr hb X t
    cases h : goTarget c ready s
    · rw [(advance_of_not_goTarget h _).1, (advance_of_not_goTarget h _).2]
      refine ⟨?_, ih.2⟩
      simp only [query, h, Bool.cond_false, List.length_append, List.length_singleton]
      rw [inputPrefix_succ, ← ih.1]
      simp [oracle]
    · rw [(advance_of_goTarget h _).1, (advance_of_goTarget h _).2]
      refine ⟨ih.1, ?_⟩
      simp only [query, h, Bool.cond_true, List.length_append, List.length_singleton]
      rw [inputPrefix_succ, ← ih.2]
      simp [target]

/-- Along the actual input, certified stakes reproduce a reserve capital exactly. -/
theorem run_capital_eq (side : Bool)
    (hmono : ∀ s m n, m ≤ n → ready s n = true → ready s m = true)
    (X : ℕ → Fin r) (Q : List (Fin r) → ℚ) (q : List (Fin r) → Fin r → ℚ)
    (hinit : Q [] = 1) (hpos : ∀ v, 0 < Q v) (hsum : ∀ v, ∑ e, q v e = 0)
    (hstep : ∀ v d, Q (v ++ [d]) = Q v + q v d)
    (hbet : ∀ m n, ready (inputPrefix (oracle c side X) m) n = true → ∀ e,
      bet (inputPrefix (oracle c side X) m) (inputPrefix (target c side X) n) e =
        q (inputPrefix (target c side X) n) e) (t : ℕ) :
    (run hc side hr hb X t).2.2 = Q (run hc side hr hb X t).2.1 := by
  induction t with
  | zero => exact hinit.symm
  | succ t ih =>
    rw [run_succ, advance_capital]
    have hO := (run_prefixes hc hr hb side X t).1
    have hT := (run_prefixes hc hr hb side X t).2
    set s := run hc side hr hb X t with hs
    cases h : goTarget c ready s
    · rw [(advance_of_not_goTarget h _).2]
      simp only [wager, h, Bool.cond_false, add_zero, mul_one]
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
      have hbet' : ∀ e, bet s.1 s.2.1 e = q s.2.1 e := by
        intro e
        have hh := hbet s.1.length s.2.1.length (by rw [← hO]; exact hready) e
        rw [← hO, ← hT] at hh
        exact hh
      have hQ := hpos s.2.1
      have hraw : (fun e' => bet s.1 s.2.1 e' / s.2.2) = fun e' => q s.2.1 e' / Q s.2.1 := by
        funext e'
        rw [hbet', ih]
      have hl : legalize (fun e' => q s.2.1 e' / Q s.2.1) = fun e' => q s.2.1 e' / Q s.2.1 := by
        apply legalize_eq
        · rw [← Finset.sum_div, hsum, zero_div]
        · intro e
          have hp := hpos (s.2.1 ++ [e])
          rw [hstep] at hp
          rw [le_div_iff₀ hQ]
          linarith
      have hw : wager c ready bet s (X (query c side ready s)) =
          q s.2.1 (X (query c side ready s)) / Q s.2.1 := by
        simp only [wager, h, Bool.cond_true]
        rw [hraw, hl]
      rw [hw, hstep, ih]
      field_simp

/-- Every finite prefix of the target half is eventually read. -/
theorem reaches_target_length (side : Bool) (X : ℕ → Fin r)
    (hready : ∀ n, ∃ K, ∀ m, K ≤ m → ready (inputPrefix (oracle c side X) m) n = true)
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
            rw [(run_prefixes hc hr hb side X t').1, ht']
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
unbounded rational reserve refutes block-respecting randomness. -/
theorem not_blockRespectingRandom_of_bets (hc : 0 < c) (hr : Computable₂ ready)
    (hb : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r => bet p.1.1 p.1.2 p.2))
    (side : Bool)
    (hmono : ∀ s m n, m ≤ n → ready s n = true → ready s m = true)
    (X : ℕ → Fin r) (Q : List (Fin r) → ℚ) (q : List (Fin r) → Fin r → ℚ)
    (hinit : Q [] = 1) (hpos : ∀ v, 0 < Q v) (hsum : ∀ v, ∑ e, q v e = 0)
    (hstep : ∀ v d, Q (v ++ [d]) = Q v + q v d)
    (hready : ∀ n, ∃ K, ∀ m, K ≤ m → ready (inputPrefix (oracle c side X) m) n = true)
    (hbet : ∀ m n, ready (inputPrefix (oracle c side X) m) n = true → ∀ e,
      bet (inputPrefix (oracle c side X) m) (inputPrefix (target c side X) n) e =
        q (inputPrefix (target c side X) n) e)
    (hunbounded : ∀ bound : ℝ, ∃ n, bound < (Q (inputPrefix (target c side X) n) : ℝ)) :
    ¬BlockRespectingRandom c X := by
  intro hX
  apply hX (strategy hc side hr hb) (scan_blockRespecting hc side hr hb)
  intro bound
  obtain ⟨n, hn⟩ := hunbounded bound
  obtain ⟨t, ht⟩ := reaches_target_length hc hr hb side X hready n
  refine ⟨t, ?_⟩
  change bound < ((run hc side hr hb X t).2.2 : ℝ)
  rw [run_capital_eq hc hr hb side hmono X Q q hinit hpos hsum hstep hbet,
    (run_prefixes hc hr hb side X t).2, ht]
  exact hn

end KLGen.BlockScheduler
