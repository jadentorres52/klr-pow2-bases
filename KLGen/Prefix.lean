module

public import KLBase.QMartinLof
public import KLGen.Digits
public import Klr.EffectiveOpen
public import Klr.PoolAdviceComputable
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Prefixes, cylinders and finite averages over `Fin r`

The `r`-ary counterparts of the prefix and KLBase.cylinder lemmas of `Klr`: the
prefix of a sequence, prefix events, the uniform measure of cylinders and
of prefix events, and exact rational averages of functions of a finite
prefix.
-/

@[expose] public section

namespace KLGen

open KLBase MeasureTheory
open scoped ENNReal

variable {r : ℕ}

/-- The first `n` digits of a sequence, as a list. -/
def inputPrefix (Y : ℕ → Fin r) (n : ℕ) : List (Fin r) := (List.range n).map Y

@[simp] theorem length_inputPrefix (Y : ℕ → Fin r) (n : ℕ) : (inputPrefix Y n).length = n := by
  simp [inputPrefix]

@[simp] theorem inputPrefix_zero (Y : ℕ → Fin r) : inputPrefix Y 0 = [] := rfl

theorem inputPrefix_succ (Y : ℕ → Fin r) (n : ℕ) :
    inputPrefix Y (n + 1) = inputPrefix Y n ++ [Y n] := by
  simp [inputPrefix, List.range_succ]

theorem getElem_inputPrefix (Y : ℕ → Fin r) {n i : ℕ} (hi : i < (inputPrefix Y n).length) :
    (inputPrefix Y n)[i] = Y i := by
  simp [inputPrefix]

theorem mem_cylinder_inputPrefix (Y : ℕ → Fin r) (n : ℕ) : Y ∈ KLBase.cylinder (inputPrefix Y n) := by
  intro i hi
  rw [getElem_inputPrefix]

theorem inputPrefix_eq_iff_mem_cylinder (Y : ℕ → Fin r) (n : ℕ) (s : List (Fin r))
    (hs : s.length = n) : inputPrefix Y n = s ↔ Y ∈ KLBase.cylinder s := by
  constructor
  · intro h
    rw [← h]
    exact mem_cylinder_inputPrefix Y n
  · intro h
    apply List.ext_getElem (by simp [hs])
    intro i hi₁ hi₂
    rw [getElem_inputPrefix, h i hi₂]

theorem inputPrefix_take (Y : ℕ → Fin r) {n d : ℕ} (hd : d ≤ n) :
    (inputPrefix Y n).take d = inputPrefix Y d := by
  simp [inputPrefix, ← List.map_take, List.take_range, Nat.min_eq_left hd]

theorem inputPrefix_add (Y : ℕ → Fin r) (t j : ℕ) :
    inputPrefix Y (t + j) = inputPrefix Y t ++ (List.range j).map fun i => Y (t + i) := by
  simp [inputPrefix, List.range_add, List.map_map, Function.comp_def]

/-- A union of cylinders. -/
def cylinderUnion (W : List (Fin r) → Prop) : Set (ℕ → Fin r) :=
  {Y | ∃ s, W s ∧ Y ∈ KLBase.cylinder s}

theorem cylinder_eq_pi (v : List (Fin r)) :
    KLBase.cylinder v = Set.pi (Finset.range v.length : Set ℕ)
      (fun i => {d | ∀ h : i < v.length, d = v[i]}) := by
  ext Y
  simp only [KLBase.cylinder, Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  exact ⟨fun h i hi h' => h i h', fun h i hi => h i hi hi⟩

theorem measurableSet_cylinder (v : List (Fin r)) : MeasurableSet (KLBase.cylinder v) := by
  rw [cylinder_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => MeasurableSet.of_discrete)

theorem measurableSet_cylinderUnion (W : List (Fin r) → Prop) :
    MeasurableSet (cylinderUnion W) := by
  have h : cylinderUnion W = ⋃ v, ⋃ (_ : W v), KLBase.cylinder v := by
    ext Y
    simp [cylinderUnion]
  rw [h]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => measurableSet_cylinder v

/-- Finite digit lists carry the discrete measurable structure. -/
instance listMeasurableSpace : MeasurableSpace (List (Fin r)) := ⊤

instance : DiscreteMeasurableSpace (List (Fin r)) := ⟨fun _ => trivial⟩

theorem measurable_inputPrefix (n : ℕ) : Measurable (fun Y : ℕ → Fin r => inputPrefix Y n) := by
  apply measurable_to_countable'
  intro s
  by_cases hs : s.length = n
  · have h : (fun Y : ℕ → Fin r => inputPrefix Y n) ⁻¹' {s} = KLBase.cylinder s := by
      ext Y
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact inputPrefix_eq_iff_mem_cylinder Y n s hs
    rw [h]
    exact measurableSet_cylinder s
  · have h : (fun Y : ℕ → Fin r => inputPrefix Y n) ⁻¹' {s} = ∅ := by
      ext Y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hs (by rw [← h]; simp)
    rw [h]
    exact MeasurableSet.empty

theorem measurableSet_prefix_event (P : List (Fin r) → Prop) (n : ℕ) :
    MeasurableSet {Y : ℕ → Fin r | P (inputPrefix Y n)} :=
  measurable_inputPrefix n (MeasurableSet.of_discrete (s := {s | P s}))

variable [NeZero r]

instance uniformMeasure_isProbabilityMeasure : IsProbabilityMeasure (uniformMeasure r) := by
  unfold uniformMeasure
  infer_instance

/-- The monotone scan reads the prefix. -/
def monotoneScan (r : ℕ) : KLBase.ScanRule r where
  query := List.length
  computable_query := Computable.list_length
  fresh := by
    intro v n hn
    simp only [List.length_take, Nat.min_eq_left hn.le]
    omega

theorem monotoneScan_transcript (Y : ℕ → Fin r) (n : ℕ) :
    (monotoneScan r).transcript Y n = inputPrefix Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [KLBase.ScanRule.transcript_succ, ih, inputPrefix_succ]
    simp [monotoneScan]

theorem uniformMeasure_cylinder (s : List (Fin r)) :
    uniformMeasure r (KLBase.cylinder s) = ((r : ℝ≥0∞)⁻¹) ^ s.length := by
  have h := KLBase.ScanRule.uniformMeasure_transcript (monotoneScan r) s
  have he : {Y : ℕ → Fin r | (monotoneScan r).transcript Y s.length = s} = KLBase.cylinder s := by
    ext Y
    simp only [Set.mem_setOf_eq, monotoneScan_transcript]
    exact inputPrefix_eq_iff_mem_cylinder Y _ s rfl
  rw [he] at h
  rw [h]

/-- The exact average of a rational function of a prefix of length `n`. -/
def average (r : ℕ) [NeZero r] (n : ℕ) (f : List (Fin r) → ℚ) : ℚ :=
  ((words r n).map f).sum / (r : ℚ) ^ n

theorem integral_prefix (n : ℕ) (f : List (Fin r) → ℝ) :
    ∫ Y, f (inputPrefix Y n) ∂uniformMeasure r = ((words r n).map f).sum / (r : ℝ) ^ n := by
  classical
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne r
  have hfun : (fun Y : ℕ → Fin r => f (inputPrefix Y n)) =
      fun Y => ∑ s ∈ (words r n).toFinset, (KLBase.cylinder s).indicator (fun _ => f s) Y := by
    funext Y
    rw [Finset.sum_eq_single (inputPrefix Y n)]
    · rw [Set.indicator_of_mem (mem_cylinder_inputPrefix Y n)]
    · intro s hs hne
      have hlen : s.length = n := (mem_words_iff n s).mp (List.mem_toFinset.mp hs)
      rw [Set.indicator_of_notMem]
      intro hY
      exact hne ((inputPrefix_eq_iff_mem_cylinder Y n s hlen).mpr hY).symm
    · intro hn
      exact False.elim (hn (List.mem_toFinset.mpr ((mem_words_iff n _).mpr (by simp))))
  rw [hfun, integral_finsetSum]
  · simp_rw [integral_indicator (measurableSet_cylinder _), setIntegral_const]
    conv_rhs => rw [← List.sum_toFinset _ (nodup_words n)]
    rw [Finset.sum_div]
    · apply Finset.sum_congr rfl
      intro s hs
      have hlen : s.length = n := (mem_words_iff n s).mp (List.mem_toFinset.mp hs)
      rw [measureReal_def, uniformMeasure_cylinder, hlen, smul_eq_mul]
      rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      field_simp
      rw [one_div, inv_pow, mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hr0), one_mul]
  · intro s _
    exact (integrable_const (f s)).indicator (measurableSet_cylinder s)

theorem average_eq_integral (n : ℕ) (f : List (Fin r) → ℚ) :
    (average r n f : ℝ) = ∫ Y, (f (inputPrefix Y n) : ℝ) ∂uniformMeasure r := by
  rw [integral_prefix n (fun s => (f s : ℝ)), average]
  push_cast [Rat.cast_list_sum, List.map_map, Function.comp_def]
  rfl

theorem computable_average {α : Type*} [Primcodable α] {n : α → ℕ}
    {f : α → List (Fin r) → ℚ} (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => average r (n a) (f a)) := by
  have hs := Klr.PoolAdvice.computable_list_sum ((computable_words (r := r)).comp hn) hf
  have hd : Computable (fun a => (r : ℚ) ^ n a) := by
    apply (Klr.RationalComputability.primrec_rat_natCast.to_comp.comp
      (Computable.list_length.comp ((computable_words (r := r)).comp hn))).of_eq
    intro a
    simp only [length_words, Nat.cast_pow]
  exact (Klr.RationalComputability.primrec_rat_div.to_comp.comp hs hd).of_eq fun _ => rfl

end KLGen
