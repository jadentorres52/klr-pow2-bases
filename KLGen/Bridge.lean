module

public import KLBase.QAry
public import KLGen.Digits
public import KLGen.BlockRespecting
public import Klr.ComputableRational
public import Klr.PoolAdviceComputable

/-!
# Base-`r^a` KL randomness is block-respecting base-`r` KL randomness

A strategy over the alphabet `Fin (r^a)` is simulated by a base-`r` strategy
that reads the `a` base-`r` digits of each digit consecutively and splits the
`r^a`-way bet into `a` successive conditional `r`-way bets. Conversely a
block-respecting base-`r` strategy, observed only at complete digits, is a
strategy over `Fin (r^a)`; between digits its capital can grow at most by a
factor `r^(a-1)`, so success is preserved in both directions.
-/

@[expose] public section

namespace KLGen

open KLBase
open KLBase.General (baseView)

variable {r : ℕ} [NeZero r] {a : ℕ}

/-! ### Arithmetic of positions inside a digit -/

/-- The number of base-`r` digits needed to complete the current digit. -/
def rest (a n : ℕ) : ℕ := (a - n % a) % a

theorem rest_mul_add (ha : 0 < a) (m j : ℕ) (hj : j < a) :
    rest a (a * m + j) = if j = 0 then 0 else a - j := by
  unfold rest
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  split_ifs with h
  · subst h; simp
  · exact Nat.mod_eq_of_lt (by omega)

theorem rest_succ_mul_add (ha : 0 < a) (m j : ℕ) (hj : j < a) :
    rest a (a * m + j + 1) + 1 = a - j := by
  unfold rest
  rw [Nat.add_assoc, Nat.mul_add_mod]
  by_cases h : j + 1 < a
  · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]
    omega
  · have : j + 1 = a := by omega
    rw [this, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
    omega

/-! ### Scans over `Fin (r^a)` as block-respecting base-`r` scans -/

end KLGen

namespace KLBase.ScanRule

open KLGen
open KLBase.General (baseView)

variable {r : ℕ} [NeZero r] {a : ℕ}

/-- Read each digit query as `a` consecutive base-`r` queries. -/
def toBase (ha : 0 < a) (π : KLBase.ScanRule (r ^ a)) : KLBase.ScanRule r where
  query v := a * π.query (pack r a v) + v.length % a
  computable_query :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const a)
        (π.computable_query.comp (computable_pack a)))
      (Primrec.nat_mod.to_comp.comp Computable.list_length (Computable.const a))
  fresh := by
    intro v n hn he
    simp only [List.length_take, Nat.min_eq_left hn.le, pack_take ha] at he
    obtain ⟨hq, hm⟩ := mul_add_lt_inj (Nat.mod_lt _ ha) (Nat.mod_lt _ ha) he
    have hl : n / a < (pack r a v).length := by
      rw [length_pack]
      exact div_lt_div_of_lt_of_mod_eq hn hm
    exact π.fresh (pack r a v) (n / a) hl hq

theorem toBase_query_unpack_append (ha : 0 < a) (π : KLBase.ScanRule (r ^ a))
    (v : List (Fin (r ^ a))) {w : List (Fin r)} (hw : w.length < a) :
    (π.toBase ha).query (unpack r a v ++ w) = a * π.query v + w.length := by
  change a * π.query (pack r a (unpack r a v ++ w)) + (unpack r a v ++ w).length % a = _
  rw [pack_unpack_append_short ha v hw]
  simp [Nat.mod_eq_of_lt hw]

theorem toBase_blockRespecting (ha : 0 < a) (π : KLBase.ScanRule (r ^ a)) :
    BlockRespecting a (π.toBase ha) := by
  intro v hv
  obtain ⟨u, w, rfl, hw⟩ := exists_unpack_append ha v
  have hw0 : w.length = 0 := by
    simp only [List.length_append, length_unpack, Nat.mul_add_mod, Nat.mod_eq_of_lt hw] at hv
    exact hv
  have : w = [] := List.eq_nil_of_length_eq_zero hw0
  subst this
  simp only [List.append_nil]
  refine ⟨?_, fun x hx => ?_⟩
  · have := π.toBase_query_unpack_append ha u (w := []) ha
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at this
    rw [this, Nat.mul_mod_right]
  · rw [π.toBase_query_unpack_append ha u hx]
    have := π.toBase_query_unpack_append ha u (w := []) ha
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at this
    rw [this]

theorem toBase_transcript_digit (ha : 0 < a) (π : KLBase.ScanRule (r ^ a)) (X : ℕ → Fin r)
    (n : ℕ)
    (hn : (π.toBase ha).transcript X (a * n) = unpack r a (π.transcript (General.baseView r a X) n))
    (j : ℕ) (hj : j ≤ a) :
    (π.toBase ha).transcript X (a * n + j) =
      unpack r a (π.transcript (General.baseView r a X) n) ++
        (List.range j).map fun i => X (a * π.query (π.transcript (General.baseView r a X) n) + i) := by
  induction j with
  | zero => simpa using hn
  | succ j ih =>
    rw [← Nat.add_assoc, KLBase.ScanRule.transcript_succ, ih (by omega),
      π.toBase_query_unpack_append ha _ (by simp; omega)]
    simp [List.range_succ]

theorem toBase_transcript (ha : 0 < a) (π : KLBase.ScanRule (r ^ a)) (X : ℕ → Fin r) (n : ℕ) :
    (π.toBase ha).transcript X (a * n) = unpack r a (π.transcript (General.baseView r a X) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := π.toBase_transcript_digit ha X n ih a le_rfl
    rw [show a * (n + 1) = a * n + a by ring, h, KLBase.ScanRule.transcript_succ, unpack_snoc,
      digitDigits_baseView]
    rfl

end KLBase.ScanRule

namespace KLGen

open KLBase
open KLBase.General (baseView)

variable {r : ℕ} [NeZero r] {a : ℕ}

/-! ### Splitting a fair bet over `Fin (r^a)` into `r`-way bets -/

/-- The conditional capital given the digits of the current unfinished digit. -/
noncomputable def splitValue (r a : ℕ) [NeZero r] {α : Type*} [DivisionRing α]
    (d : List (Fin (r ^ a)) → α) (v : List (Fin r)) : α :=
  ((words r (rest a v.length)).map fun w => d (pack r a (v ++ w))).sum / (r : α) ^ rest a v.length

theorem splitValue_unpack (ha : 0 < a) {α : Type*} [DivisionRing α]
    (d : List (Fin (r ^ a)) → α) (u : List (Fin (r ^ a))) :
    splitValue r a d (unpack r a u) = d u := by
  have hr : rest a (a * u.length) = 0 := by
    rw [← Nat.add_zero (a * u.length), rest_mul_add ha _ _ ha]
    simp
  simp [splitValue, length_unpack, hr, words, pack_unpack ha]

theorem splitValue_nonneg (d : List (Fin (r ^ a)) → ℝ) (hd : ∀ v, 0 ≤ d v) (v : List (Fin r)) :
    0 ≤ splitValue r a d v := by
  unfold splitValue
  apply div_nonneg _ (by positivity)
  apply List.sum_nonneg
  intro x hx
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
  exact hd _

theorem splitValue_fair (ha : 0 < a) (d : CapitalProcess (r ^ a)) (v : List (Fin r)) :
    ∑ e : Fin r, splitValue r a d.value (v ++ [e]) = r * splitValue r a d.value v := by
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  obtain ⟨u, w, rfl, hw⟩ := exists_unpack_append ha v
  have hlen : (unpack r a u ++ w).length = a * u.length + w.length := by simp
  have hlen' (b : Fin r) : (unpack r a u ++ w ++ [b]).length = a * u.length + w.length + 1 := by
    rw [List.length_append, List.length_append, length_unpack, List.length_singleton]
  have hr' : rest a (a * u.length + w.length + 1) + 1 = a - w.length :=
    rest_succ_mul_add ha _ _ hw
  set ρ := rest a (a * u.length + w.length + 1) with hρ
  have hsum : ((words r (ρ + 1)).map fun x => d.value (pack r a (unpack r a u ++ w ++ x))).sum =
      (r : ℝ) ^ ρ * ∑ e : Fin r, splitValue r a d.value (unpack r a u ++ w ++ [e]) := by
    rw [sum_words_succ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    simp only [splitValue, hlen', ← hρ]
    have h2 : (r : ℝ) ^ ρ ≠ 0 := pow_ne_zero _ hr0
    field_simp
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  by_cases hw0 : w.length = 0
  · have : w = [] := List.eq_nil_of_length_eq_zero hw0
    subst this
    simp only [List.length_nil, Nat.sub_zero] at hr'
    simp only [List.append_nil] at hsum ⊢
    rw [splitValue_unpack ha]
    rw [hr'] at hsum
    have hfair : ((words r a).map fun x => d.value (pack r a (unpack r a u ++ x))).sum =
        (r : ℝ) ^ a * d.value u := by
      rw [sum_words_eq_sum_fin a (fun x => d.value (pack r a (unpack r a u ++ x)))]
      simp only [pack_unpack_append_digitDigits ha u]
      rw [d.fair u]
      push_cast
      ring
    rw [hfair] at hsum
    have h2 : (r : ℝ) ^ ρ ≠ 0 := pow_ne_zero _ hr0
    have h2a : (r : ℝ) ^ a = r ^ ρ * r := by
      rw [← pow_succ]
      congr 1
      omega
    rw [h2a] at hsum
    have := mul_left_cancel₀ h2 (hsum.symm.trans
      (show (r : ℝ) ^ ρ * r * d.value u = r ^ ρ * (r * d.value u) by ring))
    exact this
  · have hrv : rest a (unpack r a u ++ w).length = ρ + 1 := by
      rw [hlen, rest_mul_add ha _ _ hw, ite_eq_right_iff.mpr (fun h => absurd h hw0)]
      omega
    have hv : splitValue r a d.value (unpack r a u ++ w) =
        ((words r (ρ + 1)).map fun x => d.value (pack r a (unpack r a u ++ w ++ x))).sum /
          (r : ℝ) ^ (ρ + 1) := by
      simp only [splitValue, hrv]
    rw [hv, hsum, pow_succ]
    have h2 : (r : ℝ) ^ ρ ≠ 0 := pow_ne_zero _ hr0
    field_simp

end KLGen

namespace KLBase.CapitalProcess

open KLGen
open KLBase.General (baseView)

variable {r : ℕ} [NeZero r] {a : ℕ}

/-- The base-`r` capital process of a base-`r^a` capital process. -/
noncomputable def toBase (ha : 0 < a) (d : CapitalProcess (r ^ a)) : CapitalProcess r where
  value := splitValue r a d.value
  initial := by
    simpa [unpack] using (splitValue_unpack ha d.value []).trans d.initial
  nonneg := splitValue_nonneg d.value d.nonneg
  fair := splitValue_fair ha d

@[simp] theorem toBase_value_unpack (ha : 0 < a) (d : CapitalProcess (r ^ a))
    (u : List (Fin (r ^ a))) : (d.toBase ha).value (unpack r a u) = d.value u :=
  splitValue_unpack ha d.value u

end KLBase.CapitalProcess

namespace KLGen

open KLBase
open KLBase.General (baseView)

variable {r : ℕ} [NeZero r] {a : ℕ}

theorem splitValue_rat_cast (q : List (Fin (r ^ a)) → ℚ) (v : List (Fin r)) :
    ((splitValue r a q v : ℚ) : ℝ) = splitValue r a (fun u => (q u : ℝ)) v := by
  simp [splitValue, Rat.cast_list_sum, List.map_map, Function.comp_def]

theorem computable_splitValue {q : List (Fin (r ^ a)) → ℕ → ℚ}
    (hq : Computable (fun p : List (Fin (r ^ a)) × ℕ => q p.1 p.2)) :
    Computable (fun p : List (Fin r) × ℕ => splitValue r a (fun u => q u p.2) p.1) := by
  have hlen : Computable (fun p : List (Fin r) × ℕ => rest a p.1.length) := by
    unfold rest
    exact Primrec.nat_mod.to_comp.comp
      (Primrec.nat_sub.to_comp.comp (Computable.const a)
        (Primrec.nat_mod.to_comp.comp (Computable.list_length.comp Computable.fst)
          (Computable.const a))) (Computable.const a)
  have hterm : Computable₂ (fun (p : List (Fin r) × ℕ) (w : List (Fin r)) =>
      q (pack r a (p.1 ++ w)) p.2) :=
    (hq.comp (((computable_pack a).comp (Computable.list_append.comp
      (Computable.fst.comp Computable.fst) Computable.snd)).pair
        (Computable.snd.comp Computable.fst))).to₂
  have hs := Klr.PoolAdvice.computable_list_sum ((computable_words (r := r)).comp hlen) hterm
  have hd : Computable (fun p : List (Fin r) × ℕ => (r : ℚ) ^ rest a p.1.length) := by
    apply (Klr.RationalComputability.primrec_rat_natCast.to_comp.comp
      (Computable.list_length.comp ((computable_words (r := r)).comp hlen))).of_eq
    intro p
    simp only [length_words, Nat.cast_pow]
  exact (Klr.RationalComputability.primrec_rat_div.to_comp.comp hs hd).of_eq fun p => rfl

theorem abs_sum_map_sub_le {β : Type*} (l : List β) (f g : β → ℝ) (ε : ℝ)
    (h : ∀ x ∈ l, |f x - g x| ≤ ε) :
    |(l.map f).sum - (l.map g).sum| ≤ l.length * ε := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (by simp [hy]))
    calc |f x + (l.map f).sum - (g x + (l.map g).sum)|
        = |(f x - g x) + ((l.map f).sum - (l.map g).sum)| := by ring_nf
      _ ≤ |f x - g x| + |(l.map f).sum - (l.map g).sum| := abs_add_le _ _
      _ ≤ ε + l.length * ε := add_le_add hx hl
      _ = ((l.length + 1 : ℕ) : ℝ) * ε := by push_cast; ring

theorem ComputableRealCapital.toBase {d : List (Fin (r ^ a)) → ℝ}
    (hd : KLBase.ComputableRealCapital d) :
    KLBase.ComputableRealCapital (splitValue r a d) := by
  obtain ⟨q, hq, herr⟩ := hd
  refine ⟨fun v n => splitValue r a (fun u => q u n) v, ?_, ?_⟩
  · exact Klr.RationalComputability.primrec_rat_numDen.to_comp.comp
      (computable_splitValue (Klr.RationalComputability.computable_rat_of_numDen hq))
  · intro v n
    rw [splitValue_rat_cast]
    unfold splitValue
    have hr : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
    rw [← sub_div, abs_div, abs_of_pos (pow_pos hr _), div_le_iff₀ (pow_pos hr _)]
    have h := abs_sum_map_sub_le (words r (rest a v.length))
      (fun w => (q (pack r a (v ++ w)) n : ℝ)) (fun w => d (pack r a (v ++ w))) ((1 / 2 : ℝ) ^ n)
      (fun w _ => herr _ n)
    rw [length_words] at h
    push_cast at h
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
    have hpow : (1 : ℝ) ≤ (r : ℝ) ^ rest a v.length := one_le_pow₀ hr1
    linarith

end KLGen

namespace KLBase.Strategy

open KLGen
open KLBase.General (baseView)

variable {r : ℕ} [NeZero r] {a : ℕ}

/-- The block-respecting base-`r` simulation of a base-`r^a` strategy. -/
noncomputable def toBase (ha : 0 < a) (s : KLBase.Strategy (r ^ a)) : KLBase.Strategy r where
  scan := s.scan.toBase ha
  capital := s.capital.toBase ha
  computable_capital := ComputableRealCapital.toBase s.computable_capital

theorem toBase_blockRespecting (ha : 0 < a) (s : KLBase.Strategy (r ^ a)) :
    BlockRespecting a (s.toBase ha).scan :=
  s.scan.toBase_blockRespecting ha

theorem toBase_succeeds (ha : 0 < a) (s : KLBase.Strategy (r ^ a)) {X : ℕ → Fin r}
    (hs : s.Succeeds (General.baseView r a X)) : (s.toBase ha).Succeeds X := by
  intro bound
  obtain ⟨n, hn⟩ := hs bound
  refine ⟨a * n, ?_⟩
  change bound < (s.capital.toBase ha).value ((s.scan.toBase ha).transcript X (a * n))
  rw [ScanRule.toBase_transcript, CapitalProcess.toBase_value_unpack]
  exact hn

end KLBase.Strategy

namespace KLGen

open KLBase
open KLBase.General (baseView)

variable {r : ℕ} [NeZero r] {a : ℕ}

/-! ### Block-respecting base-`r` strategies as base-`r^a` strategies -/

/-- A block-respecting base-`r` scan observed at complete digits. -/
def ofBaseScan (ha : 0 < a) (π : KLBase.ScanRule r) (hπ : BlockRespecting a π) :
    KLBase.ScanRule (r ^ a) where
  query v := π.query (unpack r a v) / a
  computable_query := Primrec.nat_div.to_comp.comp
    (π.computable_query.comp (computable_unpack a)) (Computable.const a)
  fresh := by
    intro v n hn he
    have h₁ := (hπ (unpack r a (v.take n)) (by simp [Nat.mul_mod_right])).1
    have h₂ := (hπ (unpack r a v) (by simp [Nat.mul_mod_right])).1
    have hq : π.query (unpack r a (v.take n)) = π.query (unpack r a v) := by
      have e1 := Nat.div_add_mod (π.query (unpack r a (v.take n))) a
      have e2 := Nat.div_add_mod (π.query (unpack r a v)) a
      change π.query (unpack r a (v.take n)) / a = π.query (unpack r a v) / a at he
      rw [he, h₁] at e1
      rw [h₂] at e2
      omega
    have hl : a * n < (unpack r a v).length := by
      rw [length_unpack]
      exact Nat.mul_lt_mul_of_pos_left hn ha
    apply π.fresh (unpack r a v) (a * n) hl
    rwa [take_unpack]

theorem ofBaseScan_transcript (ha : 0 < a) (π : KLBase.ScanRule r) (hπ : BlockRespecting a π)
    (X : ℕ → Fin r) (n : ℕ) :
    π.transcript X (a * n) =
      unpack r a ((ofBaseScan ha π hπ).transcript (General.baseView r a X) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    set v := (ofBaseScan ha π hπ).transcript (General.baseView r a X) n with hv
    have hlen : (unpack r a v).length % a = 0 := by simp [Nat.mul_mod_right]
    obtain ⟨h0, hblock⟩ := hπ (unpack r a v) hlen
    have inner : ∀ j ≤ a, π.transcript X (a * n + j) =
        unpack r a v ++ (List.range j).map fun i => X (π.query (unpack r a v) + i) := by
      intro j hj
      induction j with
      | zero => simpa using ih
      | succ j ihj =>
        rw [← Nat.add_assoc, KLBase.ScanRule.transcript_succ, ihj (by omega),
          hblock _ (by simp; omega)]
        simp [List.range_succ]
    have hq : a * (π.query (unpack r a v) / a) = π.query (unpack r a v) := by
      have := Nat.div_add_mod (π.query (unpack r a v)) a
      omega
    rw [show a * (n + 1) = a * n + a by ring, inner a le_rfl, KLBase.ScanRule.transcript_succ,
      unpack_snoc, digitDigits_baseView]
    congr 1
    simp only [window]
    change _ = (List.range a).map fun j => X (a * (π.query (unpack r a v) / a) + j)
    rw [hq]

/-- Iterated fairness over words of `k` digits. -/
theorem sum_words_capital (d : CapitalProcess r) (u : List (Fin r)) (k : ℕ) :
    ((words r k).map fun w => d.value (u ++ w)).sum = (r : ℝ) ^ k * d.value u := by
  induction k generalizing u with
  | zero => simp [words]
  | succ k ih =>
    rw [sum_words_succ]
    have h (e : Fin r) := ih (u ++ [e])
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h
    simp only [h, ← Finset.mul_sum, d.fair u, pow_succ]
    ring

/-- A base-`r` capital process observed at complete digits. -/
noncomputable def ofBaseCapital (d : CapitalProcess r) : CapitalProcess (r ^ a) where
  value v := d.value (unpack r a v)
  initial := d.initial
  nonneg v := d.nonneg _
  fair v := by
    simp only [unpack_snoc]
    rw [← sum_words_eq_sum_fin a (fun w => d.value (unpack r a v ++ w)), sum_words_capital]
    push_cast
    ring

theorem computableRealCapital_ofBase {d : List (Fin r) → ℝ}
    (hd : KLBase.ComputableRealCapital d) :
    KLBase.ComputableRealCapital (fun v : List (Fin (r ^ a)) => d (unpack r a v)) := by
  obtain ⟨q, hq, herr⟩ := hd
  refine ⟨fun v n => q (unpack r a v) n, ?_, fun v n => herr (unpack r a v) n⟩
  have hp := ((computable_unpack a).comp
    (Computable.fst (α := List (Fin (r ^ a))) (β := ℕ))).pair
      (Computable.snd (α := List (Fin (r ^ a))) (β := ℕ))
  exact (hq.comp hp).of_eq fun _ => rfl

/-- The base-`r^a` strategy of a block-respecting base-`r` strategy. -/
noncomputable def ofBase (ha : 0 < a) (s : KLBase.Strategy r)
    (hs : BlockRespecting a s.scan) : KLBase.Strategy (r ^ a) where
  scan := ofBaseScan ha s.scan hs
  capital := ofBaseCapital s.capital
  computable_capital := computableRealCapital_ofBase s.computable_capital

theorem capital_transcript_add_le (s : KLBase.Strategy r) (X : ℕ → Fin r) (m j : ℕ) :
    s.capital.value (s.scan.transcript X (m + j)) ≤
      (r : ℝ) ^ j * s.capital.value (s.scan.transcript X m) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, KLBase.ScanRule.transcript_succ]
    calc s.capital.value (s.scan.transcript X (m + j) ++ _)
        ≤ r * s.capital.value (s.scan.transcript X (m + j)) := s.capital.successor_le _ _
      _ ≤ r * ((r : ℝ) ^ j * s.capital.value (s.scan.transcript X m)) := by gcongr
      _ = (r : ℝ) ^ (j + 1) * s.capital.value (s.scan.transcript X m) := by ring

/-- Unbounded capital is already unbounded at the ends of complete digits. -/
theorem succeeds_iff_blocks (ha : 0 < a) (s : KLBase.Strategy r) (X : ℕ → Fin r) :
    s.Succeeds X ↔ ∀ bound : ℝ, ∃ n,
      bound < s.capital.value (s.scan.transcript X (a * n)) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  constructor
  · intro hs bound
    obtain ⟨t, ht⟩ := hs ((r : ℝ) ^ a * max bound 0)
    refine ⟨t / a, ?_⟩
    have hmax := le_max_left bound (0 : ℝ)
    have hnonneg := le_max_right bound (0 : ℝ)
    have htdec : t = a * (t / a) + t % a := (Nat.div_add_mod t a).symm
    have hle := capital_transcript_add_le s X (a * (t / a)) (t % a)
    rw [← htdec] at hle
    have hpow : (r : ℝ) ^ (t % a) ≤ (r : ℝ) ^ a :=
      pow_le_pow_right₀ hr1 (Nat.mod_lt _ ha).le
    have hcap := s.capital.nonneg (s.scan.transcript X (a * (t / a)))
    by_contra hcon
    push Not at hcon
    have : s.capital.value (s.scan.transcript X t) ≤ (r : ℝ) ^ a * max bound 0 := by
      calc s.capital.value (s.scan.transcript X t)
          ≤ (r : ℝ) ^ (t % a) * s.capital.value (s.scan.transcript X (a * (t / a))) := hle
        _ ≤ (r : ℝ) ^ a * s.capital.value (s.scan.transcript X (a * (t / a))) := by gcongr
        _ ≤ (r : ℝ) ^ a * max bound 0 := by gcongr; exact hcon.trans hmax
    linarith
  · intro hs bound
    obtain ⟨n, hn⟩ := hs bound
    exact ⟨a * n, hn⟩

theorem ofBase_succeeds_iff (ha : 0 < a) (s : KLBase.Strategy r)
    (hs : BlockRespecting a s.scan) (X : ℕ → Fin r) :
    (ofBase ha s hs).Succeeds (General.baseView r a X) ↔ s.Succeeds X := by
  rw [succeeds_iff_blocks ha s X]
  change (∀ bound : ℝ, ∃ n, bound < s.capital.value
    (unpack r a ((ofBaseScan ha s.scan hs).transcript (General.baseView r a X) n))) ↔ _
  simp only [ofBaseScan_transcript ha s.scan hs X]

/-- **Bridge.** KL randomness of the base-`r^a` view is exactly resistance to
block-respecting base-`r` strategies. -/
theorem klRandom_baseView_iff (ha : 0 < a) (X : ℕ → Fin r) :
    KLBase.KLRandom (r ^ a) (General.baseView r a X) ↔ BlockRespectingRandom a X := by
  constructor
  · intro hX s hs hsucc
    exact hX (ofBase ha s hs) ((ofBase_succeeds_iff ha s hs X).mpr hsucc)
  · intro hX s hsucc
    exact hX (s.toBase ha) (s.toBase_blockRespecting ha) (s.toBase_succeeds ha hsucc)

/-- **Easy direction.** If `a ∣ c`, KL randomness in base `r^a` implies KL
randomness in base `r^c`. -/
theorem klRandom_baseView_of_dvd {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hac : a ∣ c)
    (X : ℕ → Fin r) (h : KLBase.KLRandom (r ^ a) (General.baseView r a X)) :
    KLBase.KLRandom (r ^ c) (baseView r c X) :=
  (klRandom_baseView_iff hc X).mpr (((klRandom_baseView_iff ha X).mp h).of_dvd hc hac)

end KLGen
