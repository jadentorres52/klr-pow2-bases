module

public import KLGen.QOpen
public import Klr.ComputableRational
public import Klr.EffectiveNormalization
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Finite clopen martingales, a rational reserve, and witness times over `Fin r`

The `r`-ary counterparts of `Klr.SplittingClopen`, `Klr.SplittingReserve` and
`Klr.SplittingWitness`, used in the splitting theorem over alphabets with
`r^c` letters:

* bounded simulation of a test level gives a finite-prefix event, whose
  conditional probability is an exactly computable rational `r`-ary martingale;
* a finite weighted sum of such martingales with rapidly decreasing costs gives
  a positive rational reserve with fair rational stakes;
* the witness times of a failing test are recovered by bounded search on an
  oracle prefix, so the stakes are computable functions of two finite words.
-/

@[expose] public section

namespace KLGen.Splitting

open KLBase MeasureTheory Klr.RationalComputability
open scoped ENNReal BigOperators

variable {r : ℕ} [NeZero r]

/-! ### Clopen martingales -/

/-- Exact conditional probability (times `r^|v|`) of the bounded event after a prefix. -/
def clopenCapital (c : Nat.Partrec.Code) (n t : ℕ) (v : List (Fin r)) : ℚ :=
  (r : ℚ) ^ v.length * average r (max t v.length) (fun s =>
    if accepts c n t s && decide (s.take v.length = v) then 1 else 0)

theorem clopenCapital_eq_measure (c : Nat.Partrec.Code) (n t : ℕ) (v : List (Fin r)) :
    (clopenCapital c n t v : ℝ) =
      (r : ℝ) ^ v.length * (uniformMeasure r).real (event c n t ∩ KLBase.cylinder v) := by
  rw [clopenCapital, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, average_eq_integral,
    ← integral_indicator_one ((measurableSet_event c n t).inter (measurableSet_cylinder v))]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with X
  have hp := inputPrefix_take X (Nat.le_max_right t v.length)
  have ha := accepts_prefix c n t (max t v.length) (Nat.le_max_left _ _) X
  have he : (accepts c n t (inputPrefix X (max t v.length)) &&
      decide ((inputPrefix X (max t v.length)).take v.length = v)) = true ↔
      X ∈ event c n t ∩ KLBase.cylinder v := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, hp, ha,
      inputPrefix_eq_iff_mem_cylinder X v.length v rfl]
    rfl
  by_cases hX : X ∈ event c n t ∩ KLBase.cylinder v
  · simp [he.mpr hX, Set.indicator_of_mem hX]
  · simp [mt he.mp hX, Set.indicator_of_notMem hX]

theorem clopenCapital_nonneg (c : Nat.Partrec.Code) (n t : ℕ) (v : List (Fin r)) :
    0 ≤ clopenCapital c n t v := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [clopenCapital_eq_measure]
  positivity

theorem cylinder_snoc (v : List (Fin r)) (e : Fin r) :
    KLBase.cylinder (v ++ [e]) = KLBase.cylinder v ∩ {X | X v.length = e} := by
  ext X
  simp only [KLBase.cylinder, Set.mem_setOf_eq, Set.mem_inter_iff, List.length_append,
    List.length_singleton]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [h i (by omega), List.getElem_append_left hi]
    · rw [h v.length (by omega), List.getElem_append_right (by omega)]
      simp
  · rintro ⟨h, he⟩ i hi
    by_cases hlt : i < v.length
    · rw [h i hlt, List.getElem_append_left hlt]
    · have : i = v.length := by omega
      subst this
      rw [he, List.getElem_append_right (by omega)]
      simp

theorem cylinder_children_iUnion (v : List (Fin r)) :
    ⋃ e : Fin r, KLBase.cylinder (v ++ [e]) = KLBase.cylinder v := by
  ext X
  simp only [Set.mem_iUnion, cylinder_snoc, Set.mem_inter_iff, Set.mem_setOf_eq]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem cylinder_children_disjoint (v : List (Fin r)) :
    Pairwise (fun e e' : Fin r => Disjoint (KLBase.cylinder (v ++ [e])) (KLBase.cylinder (v ++ [e']))) := by
  intro e e' hne
  rw [cylinder_snoc, cylinder_snoc]
  exact Set.disjoint_left.mpr (fun X h₀ h₁ => hne (h₀.2.symm.trans h₁.2))

theorem measureReal_children (μ : Measure (ℕ → Fin r)) [IsFiniteMeasure μ] (A : Set (ℕ → Fin r))
    (hA : MeasurableSet A) (v : List (Fin r)) :
    ∑ e : Fin r, μ.real (A ∩ KLBase.cylinder (v ++ [e])) = μ.real (A ∩ KLBase.cylinder v) := by
  rw [← cylinder_children_iUnion v, Set.inter_iUnion]
  rw [measureReal_iUnion_fintype]
  · intro e e' hne
    exact (cylinder_children_disjoint v hne).mono Set.inter_subset_right Set.inter_subset_right
  · intro e
    exact hA.inter (measurableSet_cylinder _)

theorem clopenCapital_fair (c : Nat.Partrec.Code) (n t : ℕ) (v : List (Fin r)) :
    ∑ e : Fin r, clopenCapital c n t (v ++ [e]) = r * clopenCapital c n t v := by
  apply (Rat.cast_injective (α := ℝ))
  push_cast
  simp only [clopenCapital_eq_measure, List.length_append, List.length_singleton, pow_succ]
  rw [← Finset.mul_sum, measureReal_children _ _ (measurableSet_event c n t) v]
  ring

theorem clopenCapital_initial_le (T : MLTest r) (n t : ℕ) :
    clopenCapital (r := r) T.code n t [] ≤ (1 / 2 : ℚ) ^ n := by
  apply (Rat.cast_le (K := ℝ)).mp
  rw [clopenCapital_eq_measure (r := r)]
  have hc : KLBase.cylinder ([] : List (Fin r)) = Set.univ := by
    ext X
    simp [KLBase.cylinder]
  simp only [List.length_nil, pow_zero, hc, Set.inter_univ, one_mul]
  push_cast
  have h := ENNReal.toReal_mono (by finiteness : (1 / 2 : ℝ≥0∞) ^ n ≠ ∞)
    ((measure_mono (event_subset T.code n t)).trans (T.measure_le n))
  simpa only [measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat] using h

theorem clopenCapital_eq_one (c : Nat.Partrec.Code) (n t : ℕ) (X : ℕ → Fin r)
    (hX : X ∈ event c n t) {d : ℕ} (hd : t ≤ d) :
    clopenCapital c n t (inputPrefix X d) = 1 := by
  have hsub : KLBase.cylinder (inputPrefix X d) ⊆ event c n t := by
    intro Y hY
    have hp := (inputPrefix_eq_iff_mem_cylinder Y d (inputPrefix X d) (by simp)).mpr hY
    change accepts c n t (inputPrefix Y t) = true
    rw [← accepts_prefix c n t d hd Y, hp, accepts_prefix c n t d hd X]
    exact hX
  apply (Rat.cast_injective (α := ℝ))
  rw [clopenCapital_eq_measure, Set.inter_eq_right.mpr hsub]
  simp only [measureReal_def, uniformMeasure_cylinder, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Rat.cast_one, length_inputPrefix]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  rw [← mul_pow, mul_inv_cancel₀ hr0, one_pow]

theorem computable_clopenCapital :
    Computable (fun p : (Nat.Partrec.Code × (ℕ × ℕ)) × List (Fin r) =>
      clopenCapital p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let α := (Nat.Partrec.Code × (ℕ × ℕ)) × List (Fin r)
  have hv : Computable (fun p : α × List (Fin r) => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hlen : Computable (fun p : α => p.2.length) :=
    Computable.list_length.comp Computable.snd
  have hacc : Computable (fun p : α × List (Fin r) =>
      accepts p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2) := by
    have hproj : Computable (fun p : α × List (Fin r) => (p.1.1, p.2)) :=
      (Computable.fst.comp Computable.fst).pair Computable.snd
    have hh := (computable_accepts (r := r)).comp hproj
    exact hh
  have hp : Computable (fun p : α × List (Fin r) => p.2.take p.1.2.length) :=
    Primrec.list_take.to_comp.comp (Computable.list_length.comp hv) Computable.snd
  have he : Computable (fun p : α × List (Fin r) => decide (p.2.take p.1.2.length = p.1.2)) :=
    Primrec.eq.decide.to_comp.comp hp hv
  have hb : Computable (fun p : α × List (Fin r) =>
      accepts p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2 && decide (p.2.take p.1.2.length = p.1.2)) :=
    Primrec.and.to_comp.comp hacc he
  have hi : Computable (fun p : α × List (Fin r) =>
      if accepts p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2 &&
        decide (p.2.take p.1.2.length = p.1.2) then (1 : ℚ) else 0) :=
    (Computable.cond hb (Computable.const (1 : ℚ)) (Computable.const 0)).of_eq
      (fun _ => by simp only [Bool.cond_eq_ite])
  have hdepth : Computable (fun p : α => max p.1.2.2 p.2.length) :=
    Primrec.nat_max.to_comp.comp
      (Computable.snd.comp (Computable.snd.comp Computable.fst)) hlen
  have hav : Computable (fun p : α => average r (max p.1.2.2 p.2.length)
      (fun s => if accepts p.1.1 p.1.2.1 p.1.2.2 s &&
        decide (s.take p.2.length = p.2) then (1 : ℚ) else 0)) :=
    computable_average (r := r) hdepth hi.to₂
  have hpow : Computable (fun p : α => (r : ℚ) ^ p.2.length) := by
    apply (primrec_rat_natCast.to_comp.comp
      (Computable.list_length.comp ((computable_words (r := r)).comp hlen))).of_eq
    intro p
    simp only [length_words, Nat.cast_pow]
  exact primrec_rat_mul.to_comp.comp hpow hav

/-! ### A rational reserve -/

/-- A sequence of nonnegative rational `r`-ary martingales with rapidly decreasing costs. -/
structure SmallMartingales (r : ℕ) where
  value : ℕ → List (Fin r) → ℚ
  nonneg : ∀ m v, 0 ≤ value m v
  fair : ∀ m v, ∑ e : Fin r, value m (v ++ [e]) = r * value m v
  initial_le : ∀ m, value m [] ≤ (1 / 2 : ℚ) ^ (2 * m + 2)

namespace SmallMartingales

variable (d : SmallMartingales r)

theorem successor_le (m : ℕ) (v : List (Fin r)) (e : Fin r) :
    d.value m (v ++ [e]) ≤ r * d.value m v := by
  rw [← d.fair m v]
  exact Finset.single_le_sum (fun e' _ => d.nonneg m (v ++ [e'])) (Finset.mem_univ e)

theorem value_le (m : ℕ) (v : List (Fin r)) :
    d.value m v ≤ (r : ℚ) ^ v.length * d.value m [] := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v e ih =>
    calc
      d.value m (v ++ [e]) ≤ r * d.value m v := d.successor_le m v e
      _ ≤ r * ((r : ℚ) ^ v.length * d.value m []) := by gcongr
      _ = _ := by simp [pow_succ]; ring

theorem weighted_le (m : ℕ) (v : List (Fin r)) :
    (2 : ℚ) ^ m * d.value m v ≤ (r : ℚ) ^ v.length * (1 / 2 : ℚ) ^ (m + 2) := by
  have hpow : (2 : ℚ) ^ m * (1 / 2 : ℚ) ^ (2 * m + 2) = (1 / 2 : ℚ) ^ (m + 2) := by
    rw [show 2 * m + 2 = m + (m + 2) by omega, pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  calc
    _ ≤ (2 : ℚ) ^ m * ((r : ℚ) ^ v.length * d.value m []) := by
      gcongr
      exact d.value_le m v
    _ ≤ (2 : ℚ) ^ m * ((r : ℚ) ^ v.length * (1 / 2 : ℚ) ^ (2 * m + 2)) := by
      gcongr
      exact d.initial_le m
    _ = _ := by rw [mul_left_comm, hpow]

def sumCapital (K : ℕ) (v : List (Fin r)) : ℚ :=
  ∑ m ∈ Finset.range K, (2 : ℚ) ^ m * d.value m v

theorem sumCapital_nonneg (K : ℕ) (v : List (Fin r)) : 0 ≤ d.sumCapital K v :=
  Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (d.nonneg m v)

theorem sumCapital_fair (K : ℕ) (v : List (Fin r)) :
    ∑ e : Fin r, d.sumCapital K (v ++ [e]) = r * d.sumCapital K v := by
  simp only [sumCapital]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, d.fair m v]
  ring

theorem tail_nonneg (M K : ℕ) (hMK : M ≤ K) (v : List (Fin r)) :
    0 ≤ d.sumCapital K v - d.sumCapital M v := by
  unfold sumCapital
  rw [← Finset.sum_Ico_eq_sub _ hMK]
  exact Finset.sum_nonneg fun m _ => mul_nonneg (by positivity) (d.nonneg m v)

theorem tail_le (M K : ℕ) (hMK : M ≤ K) (v : List (Fin r)) :
    d.sumCapital K v - d.sumCapital M v ≤ (r : ℚ) ^ v.length * (1 / 2 : ℚ) ^ (M + 1) := by
  have hg := geom_sum_Ico_le_of_lt_one (K := ℚ) (m := M) (n := K)
    (by norm_num : 0 ≤ (1 / 2 : ℚ)) (by norm_num : (1 / 2 : ℚ) < 1)
  norm_num at hg
  unfold sumCapital
  rw [← Finset.sum_Ico_eq_sub _ hMK]
  calc
    _ ≤ ∑ m ∈ Finset.Ico M K, (r : ℚ) ^ v.length * (1 / 2 : ℚ) ^ (m + 2) :=
      Finset.sum_le_sum fun m _ => d.weighted_le m v
    _ = (r : ℚ) ^ v.length * ((∑ m ∈ Finset.Ico M K, (1 / 2 : ℚ) ^ m) / 4) := by
      simp only [pow_add, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ ≤ (r : ℚ) ^ v.length * ((1 / 2 : ℚ) ^ M / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by rw [pow_succ]; ring

theorem sumCapital_initial_le (K : ℕ) : d.sumCapital K [] ≤ 1 / 2 := by
  have h := d.tail_le 0 K (Nat.zero_le _) []
  simp only [sumCapital, Finset.range_zero, Finset.sum_empty, sub_zero, List.length_nil,
    pow_zero, one_mul, zero_add, pow_one] at h
  simpa [sumCapital] using h

theorem term_le_sumCapital (K m : ℕ) (hm : m < K) (v : List (Fin r)) :
    (2 : ℚ) ^ m * d.value m v ≤ d.sumCapital K v :=
  Finset.single_le_sum (fun j _ => mul_nonneg (by positivity) (d.nonneg j v))
    (Finset.mem_range.mpr hm)

end SmallMartingales

/-- The finite precision used at target length `n`; it grows fast enough that
`r^(n+1) 2^-(cutoff n + 1) ≤ 2^-(n+6)`. -/
def cutoff (r n : ℕ) : ℕ := r * (n + 1) + n + 6

theorem cutoff_mono {m n : ℕ} (h : m ≤ n) : cutoff r m ≤ cutoff r n := by
  unfold cutoff
  have := Nat.mul_le_mul_left r (Nat.add_le_add_right h 1)
  omega

theorem primrec_cutoff : Primrec (cutoff r) := by
  unfold cutoff
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const r)
    (Primrec.succ.comp Primrec.id)) Primrec.id) (Primrec.const 6)

theorem pow_mul_half_pow_cutoff_le (n : ℕ) :
    (r : ℚ) ^ (n + 1) * (1 / 2 : ℚ) ^ (cutoff r n + 1) ≤ (1 / 2 : ℚ) ^ (n + 6) := by
  have hr : (r : ℚ) ≤ 2 ^ r := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h1 : (r : ℚ) ^ (n + 1) ≤ (2 : ℚ) ^ (r * (n + 1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hr _
  have h2 : (1 / 2 : ℚ) ^ (cutoff r n + 1) =
      (1 / 2 : ℚ) ^ (r * (n + 1)) * ((1 / 2 : ℚ) ^ (n + 6) * (1 / 2)) := by
    rw [show cutoff r n + 1 = r * (n + 1) + ((n + 6) + 1) by unfold cutoff; omega, pow_add,
      pow_succ]
  rw [h2]
  calc (r : ℚ) ^ (n + 1) * ((1 / 2 : ℚ) ^ (r * (n + 1)) * ((1 / 2 : ℚ) ^ (n + 6) * (1 / 2)))
      ≤ (2 : ℚ) ^ (r * (n + 1)) * ((1 / 2 : ℚ) ^ (r * (n + 1)) *
          ((1 / 2 : ℚ) ^ (n + 6) * (1 / 2))) := by gcongr
    _ = (1 / 2 : ℚ) ^ (n + 6) * (1 / 2) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ (1 / 2 : ℚ) ^ (n + 6) := by
      have : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (n + 6) := by positivity
      linarith

namespace SmallMartingales

variable (d : SmallMartingales r)

/-- The stake on digit `e` after the target prefix `v`. -/
def stake (v : List (Fin r)) (e : Fin r) : ℚ :=
  d.sumCapital (cutoff r v.length) (v ++ [e]) - d.sumCapital (cutoff r v.length) v

def referenceStake (K : ℕ) (v : List (Fin r)) (e : Fin r) : ℚ :=
  d.sumCapital K (v ++ [e]) - d.sumCapital K v

theorem stake_sum (v : List (Fin r)) : ∑ e : Fin r, d.stake v e = 0 := by
  simp only [stake, Finset.sum_sub_distrib, d.sumCapital_fair, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem stake_error (K : ℕ) (v : List (Fin r)) (hK : cutoff r v.length ≤ K) (e : Fin r) :
    |d.stake v e - d.referenceStake K v e| ≤ (1 / 2 : ℚ) ^ (v.length + 6) := by
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  have hb₁ : d.sumCapital K (v ++ [e]) - d.sumCapital (cutoff r v.length) (v ++ [e]) ≤
      (1 / 2 : ℚ) ^ (v.length + 6) := by
    have h := d.tail_le (cutoff r v.length) K hK (v ++ [e])
    simp only [List.length_append, List.length_singleton] at h
    exact h.trans (pow_mul_half_pow_cutoff_le v.length)
  have hb₀ : d.sumCapital K v - d.sumCapital (cutoff r v.length) v ≤
      (1 / 2 : ℚ) ^ (v.length + 6) := by
    have h := d.tail_le (cutoff r v.length) K hK v
    have hle : (r : ℚ) ^ v.length ≤ (r : ℚ) ^ (v.length + 1) :=
      pow_le_pow_right₀ hr1 (Nat.le_succ _)
    calc _ ≤ (r : ℚ) ^ v.length * (1 / 2 : ℚ) ^ (cutoff r v.length + 1) := h
      _ ≤ (r : ℚ) ^ (v.length + 1) * (1 / 2 : ℚ) ^ (cutoff r v.length + 1) := by gcongr
      _ ≤ _ := pow_mul_half_pow_cutoff_le v.length
  have h₀ := d.tail_nonneg (cutoff r v.length) K hK v
  have h₁ := d.tail_nonneg (cutoff r v.length) K hK (v ++ [e])
  have hp : 0 ≤ (1 / 2 : ℚ) ^ (v.length + 6) := by positivity
  rw [abs_le]
  unfold stake referenceStake
  constructor <;> linarith

def reserveStep (s : List (Fin r) × ℚ) (e : Fin r) : List (Fin r) × ℚ :=
  (s.1 ++ [e], s.2 + d.stake s.1 e)

def reserveAccount (v : List (Fin r)) : List (Fin r) × ℚ :=
  v.foldl d.reserveStep ([], 1)

def reserveValue (v : List (Fin r)) : ℚ := (d.reserveAccount v).2

@[simp] theorem reserveAccount_snoc (v : List (Fin r)) (e : Fin r) :
    d.reserveAccount (v ++ [e]) = d.reserveStep (d.reserveAccount v) e := by
  simp [reserveAccount, List.foldl_append]

theorem reserveAccount_prefix (v : List (Fin r)) : (d.reserveAccount v).1 = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v e ih => simp [reserveStep, ih]

@[simp] theorem reserveValue_nil : d.reserveValue [] = 1 := rfl

theorem reserveValue_snoc (v : List (Fin r)) (e : Fin r) :
    d.reserveValue (v ++ [e]) = d.reserveValue v + d.stake v e := by
  simp [reserveValue, reserveStep, reserveAccount_prefix]

theorem reserve_error_geometric (v : List (Fin r)) (K : ℕ) (hK : cutoff r v.length ≤ K) :
    |d.reserveValue v - (d.sumCapital K v + 1 - d.sumCapital K [])| ≤
      (1 / 32 : ℚ) * (1 - (1 / 2 : ℚ) ^ v.length) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v e ih =>
    have hK' : cutoff r v.length ≤ K := (cutoff_mono (by simp)).trans hK
    have heq :
        d.reserveValue (v ++ [e]) - (d.sumCapital K (v ++ [e]) + 1 - d.sumCapital K []) =
          (d.reserveValue v - (d.sumCapital K v + 1 - d.sumCapital K [])) +
            (d.stake v e - d.referenceStake K v e) := by
      rw [reserveValue_snoc]
      unfold referenceStake
      ring
    rw [heq]
    calc
      _ ≤ |d.reserveValue v - (d.sumCapital K v + 1 - d.sumCapital K [])| +
          |d.stake v e - d.referenceStake K v e| := abs_add_le _ _
      _ ≤ (1 / 32 : ℚ) * (1 - (1 / 2 : ℚ) ^ v.length) +
          (1 / 2 : ℚ) ^ (v.length + 6) := add_le_add (ih hK') (d.stake_error K v hK' e)
      _ = _ := by simp only [List.length_append, List.length_singleton, pow_add]; ring

theorem reserve_lower_sum (v : List (Fin r)) (K : ℕ) (hK : cutoff r v.length ≤ K) :
    d.sumCapital K v + 15 / 32 ≤ d.reserveValue v := by
  have h := (abs_le.mp (d.reserve_error_geometric v K hK)).1
  have hi := d.sumCapital_initial_le K
  have hp : 0 ≤ (1 / 2 : ℚ) ^ v.length := by positivity
  linarith

theorem reserve_positive (v : List (Fin r)) : 0 < d.reserveValue v := by
  have h := d.reserve_lower_sum v (cutoff r v.length) le_rfl
  have hn := d.sumCapital_nonneg (cutoff r v.length) v
  linarith

theorem term_le_reserveValue (v : List (Fin r)) (m : ℕ) (hm : m < cutoff r v.length) :
    (2 : ℚ) ^ m * d.value m v ≤ d.reserveValue v := by
  have h := d.reserve_lower_sum v (cutoff r v.length) le_rfl
  have ht := d.term_le_sumCapital (cutoff r v.length) m hm v
  linarith

end SmallMartingales

/-! ### Witness times and executable bets -/

/-- First successful bounded simulation within the available oracle prefix. -/
def firstTime (c : Nat.Partrec.Code) (n : ℕ) (s : List (Fin r)) : ℕ :=
  (List.range (s.length + 1)).findIdx (fun t => accepts c n t s)

theorem primrec_firstTime (c : Nat.Partrec.Code) : Primrec₂ (firstTime (r := r) c) := by
  have hproj : Primrec (fun p : (ℕ × List (Fin r)) × ℕ =>
      ((c, (p.1.1, p.2)), p.1.2)) :=
    ((Primrec.const c).pair ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).pair
      (Primrec.snd.comp Primrec.fst)
  have hp := primrec_accepts.comp hproj
  exact (Primrec.list_findIdx
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd)))
    hp.to₂).to₂

/-- The full finite batch needed before the next target bet has been found. -/
def ready (c : Nat.Partrec.Code) (s : List (Fin r)) (n : ℕ) : Bool :=
  (List.range (cutoff r n)).all fun m => accepts c (2 * m + 2) s.length s

theorem ready_iff (c : Nat.Partrec.Code) (s : List (Fin r)) (n : ℕ) :
    ready c s n = true ↔ ∀ m < cutoff r n, accepts c (2 * m + 2) s.length s = true := by
  simp [ready, List.all_eq_true]

theorem primrec_ready (c : Nat.Partrec.Code) : Primrec₂ (ready (r := r) c) := by
  have hn : Primrec (fun p : List (Fin r) × ℕ => cutoff r p.2) :=
    primrec_cutoff.comp Primrec.snd
  have hs : Primrec (fun p : (List (Fin r) × ℕ) × ℕ => p.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun p : (List (Fin r) × ℕ) × ℕ => 2 * p.2 + 2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.const 2)
  have ha := primrec_accepts.comp
    (((Primrec.const c).pair (hm.pair (Primrec.list_length.comp hs))).pair hs)
  exact (Primrec.list_all (Primrec.list_range.comp hn) ha.to₂).to₂

theorem ready_mono (code : Nat.Partrec.Code) :
    ∀ s m n, m ≤ n → ready (r := r) code s n = true → ready code s m = true := by
  intro s m n hmn h
  rw [ready_iff] at h ⊢
  intro k hk
  exact h k (lt_of_lt_of_le hk (cutoff_mono hmn))

noncomputable def witnessTime (T : MLTest r) (A : ℕ → Fin r) (hA : T.Fails A) (m : ℕ) : ℕ := by
  classical
  exact Nat.find ((mem_programOpen_iff T.code (2 * m + 2) A).mp (hA (2 * m + 2)))

theorem witnessTime_spec (T : MLTest r) (A : ℕ → Fin r) (hA : T.Fails A) (m : ℕ) :
    A ∈ event T.code (2 * m + 2) (witnessTime T A hA m) := by
  classical
  exact Nat.find_spec ((mem_programOpen_iff T.code (2 * m + 2) A).mp (hA (2 * m + 2)))

theorem witnessTime_min (T : MLTest r) (A : ℕ → Fin r) (hA : T.Fails A)
    (m k : ℕ) (hk : k < witnessTime T A hA m) : A ∉ event T.code (2 * m + 2) k := by
  classical
  exact Nat.find_min ((mem_programOpen_iff T.code (2 * m + 2) A).mp (hA (2 * m + 2))) hk

theorem witnessTime_le (T : MLTest r) (A : ℕ → Fin r) (hA : T.Fails A)
    (m k : ℕ) (hk : A ∈ event T.code (2 * m + 2) k) : witnessTime T A hA m ≤ k := by
  classical
  exact Nat.find_min' ((mem_programOpen_iff T.code (2 * m + 2) A).mp (hA (2 * m + 2))) hk

theorem firstTime_eq_witnessTime (T : MLTest r) (A : ℕ → Fin r) (hA : T.Fails A)
    (m k : ℕ) (hk : A ∈ event T.code (2 * m + 2) k) :
    firstTime T.code (2 * m + 2) (inputPrefix A k) = witnessTime T A hA m := by
  have hle := witnessTime_le T A hA m k hk
  unfold firstTime
  apply (List.findIdx_eq (by simpa using Nat.lt_succ_of_le hle)).mpr
  constructor
  · have hs := witnessTime_spec T A hA m
    simp only [event, Set.mem_setOf_eq] at hs
    simpa only [List.getElem_range, accepts_prefix T.code (2 * m + 2)
      (witnessTime T A hA m) k hle A] using hs
  · intro j hj
    apply Bool.eq_false_iff.mpr
    intro ha
    have hjk : j ≤ k := (Nat.le_of_lt hj).trans hle
    have he : A ∈ event T.code (2 * m + 2) j := by
      simp only [event, Set.mem_setOf_eq]
      simpa only [List.getElem_range, accepts_prefix T.code (2 * m + 2) j k hjk A] using ha
    exact witnessTime_min T A hA m j hj he

theorem eventually_ready (T : MLTest r) (A : ℕ → Fin r) (hA : T.Fails A) (n : ℕ) :
    ∃ K, ∀ k ≥ K, ready T.code (inputPrefix A k) n = true := by
  classical
  let K := (Finset.range (cutoff r n)).sup (witnessTime T A hA)
  refine ⟨K, fun k hk => (ready_iff _ _ _).mpr ?_⟩
  intro m hm
  have hmK : witnessTime T A hA m ≤ K :=
    Finset.le_sup (f := witnessTime T A hA) (Finset.mem_range.mpr hm)
  have he := event_mono T.code (2 * m + 2) (hmK.trans hk) (witnessTime_spec T A hA m)
  simpa only [event, Set.mem_setOf_eq, length_inputPrefix] using he

/-- The fixed finite-event martingales, using witness times from the oracle half. -/
def family (T : MLTest r) (f : ℕ → ℕ) : SmallMartingales r where
  value m v := clopenCapital T.code (2 * m + 2) (f m) v
  nonneg m v := clopenCapital_nonneg T.code (2 * m + 2) (f m) v
  fair m v := clopenCapital_fair T.code (2 * m + 2) (f m) v
  initial_le m := clopenCapital_initial_le T (2 * m + 2) (f m)

/-- A finite sum computed from an available oracle prefix. -/
def knownCapital (oracle target : Nat.Partrec.Code) (s : List (Fin r)) (K : ℕ)
    (v : List (Fin r)) : ℚ :=
  ((List.range K).map fun m => (2 : ℚ) ^ m *
    clopenCapital target (2 * m + 2) (firstTime oracle (2 * m + 2) s) v).sum

/-- The requested stake on digit `e`, computed from an oracle prefix `s` and a target prefix `v`. -/
def bet (oracle target : Nat.Partrec.Code) (s v : List (Fin r)) (e : Fin r) : ℚ :=
  knownCapital oracle target s (cutoff r v.length) (v ++ [e]) -
    knownCapital oracle target s (cutoff r v.length) v

theorem computable_knownCapital (oracle target : Nat.Partrec.Code) :
    Computable (fun p : List (Fin r) × (ℕ × List (Fin r)) =>
      knownCapital oracle target p.1 p.2.1 p.2.2) := by
  let α := List (Fin r) × (ℕ × List (Fin r))
  have hs : Computable (fun p : α × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hv : Computable (fun p : α × ℕ => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hl : Computable (fun p : α × ℕ => 2 * p.2 + 2) :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      Computable.snd) (Computable.const 2)
  have ht := (primrec_firstTime oracle).to_comp.comp hl hs
  have hc := (computable_clopenCapital (r := r)).comp
    (((Computable.const target).pair (hl.pair ht)).pair hv)
  have hw : Computable (fun p : α × ℕ => (2 : ℚ) ^ p.2) := by
    apply (primrec_rat_natCast.to_comp.comp
      (Computable.list_length.comp (Klr.SparseSearch.computable_words.comp Computable.snd))).of_eq
    intro p
    simp only [Klr.PoolAdvice.length_words, Nat.cast_pow, Nat.cast_ofNat]
  exact Klr.PoolAdvice.computable_list_sum
    (Primrec.list_range.to_comp.comp (Computable.fst.comp Computable.snd))
    (primrec_rat_mul.to_comp.comp hw hc).to₂

theorem computable_bet (oracle target : Nat.Partrec.Code) :
    Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r =>
      bet oracle target p.1.1 p.1.2 p.2) := by
  have hn : Computable (fun p : (List (Fin r) × List (Fin r)) × Fin r =>
      cutoff r p.1.2.length) :=
    primrec_cutoff.to_comp.comp (Computable.list_length.comp (Computable.snd.comp Computable.fst))
  have hk := computable_knownCapital (r := r) oracle target
  have hc1 := hk.comp ((Computable.fst.comp Computable.fst).pair
      (hn.pair (Primrec.list_concat.to_comp.comp (Computable.snd.comp Computable.fst)
        Computable.snd)))
  have hc0 := hk.comp ((Computable.fst.comp Computable.fst).pair
      (hn.pair (Computable.snd.comp Computable.fst)))
  have h := primrec_rat_sub.to_comp.comp hc1 hc0
  exact h

theorem knownCapital_eq (O T : MLTest r) (A : ℕ → Fin r) (hA : O.Fails A)
    (k K : ℕ) (hk : ∀ m < K, A ∈ event O.code (2 * m + 2) k) (v : List (Fin r)) :
    knownCapital O.code T.code (inputPrefix A k) K v =
      (family T (witnessTime O A hA)).sumCapital K v := by
  unfold knownCapital SmallMartingales.sumCapital
  rw [← List.sum_toFinset _ (List.nodup_range (n := K))]
  simp only [List.toFinset_range]
  apply Finset.sum_congr rfl
  intro m hm
  rw [firstTime_eq_witnessTime O A hA m k (hk m (Finset.mem_range.mp hm))]
  rfl

theorem bet_correct (O T : MLTest r) (A : ℕ → Fin r) (hA : O.Fails A)
    (k : ℕ) (v : List (Fin r))
    (hready : ready O.code (inputPrefix A k) v.length = true) (e : Fin r) :
    bet O.code T.code (inputPrefix A k) v e = (family T (witnessTime O A hA)).stake v e := by
  have hk : ∀ m < cutoff r v.length, A ∈ event O.code (2 * m + 2) k := by
    simpa only [event, Set.mem_setOf_eq, length_inputPrefix] using (ready_iff _ _ _).mp hready
  unfold bet SmallMartingales.stake
  rw [knownCapital_eq O T A hA k _ hk, knownCapital_eq O T A hA k _ hk]

theorem witness_comparison (f g : ℕ → ℕ) :
    (∀ N, ∃ m ≥ N, f m ≤ g m) ∨ (∀ N, ∃ m ≥ N, g m ≤ f m) := by
  classical
  by_cases h : ∀ N, ∃ m ≥ N, f m ≤ g m
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨N, hN⟩ := h
    intro M
    refine ⟨max M N, Nat.le_max_left _ _, ?_⟩
    exact (hN _ (Nat.le_max_right _ _)).le

theorem reserve_unbounded (O T : MLTest r) (A B : ℕ → Fin r)
    (hA : O.Fails A) (hB : T.Fails B)
    (hcomp : ∀ N, ∃ m ≥ N, witnessTime T B hB m ≤ witnessTime O A hA m) :
    ∀ bound : ℝ, ∃ n,
      bound < ((family T (witnessTime O A hA)).reserveValue (inputPrefix B n) : ℝ) := by
  intro bound
  obtain ⟨N, hN⟩ := exists_nat_gt bound
  obtain ⟨m, hmN, hm⟩ := hcomp N
  let n := max (witnessTime O A hA m) m
  have hn : witnessTime O A hA m ≤ n := Nat.le_max_left _ _
  have hmn : m < cutoff r (inputPrefix B n).length := by
    simp only [length_inputPrefix, cutoff]
    have := Nat.le_max_right (witnessTime O A hA m) m
    omega
  have he := event_mono T.code (2 * m + 2) hm (witnessTime_spec T B hB m)
  have hv : (family T (witnessTime O A hA)).value m (inputPrefix B n) = 1 :=
    clopenCapital_eq_one T.code (2 * m + 2) (witnessTime O A hA m) B he hn
  have hq := (family T (witnessTime O A hA)).term_le_reserveValue (inputPrefix B n) m hmn
  rw [hv, mul_one] at hq
  have hqr : (2 : ℝ) ^ m ≤
      ((family T (witnessTime O A hA)).reserveValue (inputPrefix B n) : ℝ) := by
    exact_mod_cast hq
  have hpow : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast m.lt_two_pow_self
  have hNm : (N : ℝ) ≤ m := by exact_mod_cast hmN
  exact ⟨n, hN.trans_le (hNm.trans (hpow.le.trans hqr))⟩

end KLGen.Splitting
