module

public import KLGen.LM.RemainingRank

/-!
# Residue translations, digit swaps and conditional answer probabilities

Two kinds of coordinatewise bijections preserve the uniform measure on
`ℕ → Fin 𝔯`: adding a fixed `ZMod 𝔭`-valued sequence to the residues (keeping
quotients), and exchanging two digits with the same residue at one position.
If such maps preserve a conditioning event, the conditional answer at a queried
coordinate is uniform over all digits (when residues can be translated freely)
or uniform within a single residue class (when the residue is forced).
-/

@[expose] public section

namespace KLGen.AffineAnswer

open MeasureTheory ProbabilityTheory KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [NeZero 𝔭]

/-- Coordinatewise residue translation by a fixed `ZMod 𝔭`-valued sequence. -/
def translate (hpr : 𝔭 ∣ 𝔯) (z : ℕ → ZMod 𝔭) (X : ℕ → Fin 𝔯) : ℕ → Fin 𝔯 :=
  fun n => shiftEquiv hpr (z n) (X n)

theorem measurable_translate (hpr : 𝔭 ∣ 𝔯) (z : ℕ → ZMod 𝔭) :
    Measurable (translate hpr z) :=
  measurable_pi_equiv (fun n => shiftEquiv hpr (z n))

theorem uniformMeasure_map_translate (hpr : 𝔭 ∣ 𝔯) (z : ℕ → ZMod 𝔭) :
    (uniformMeasure 𝔯).map (translate hpr z) = uniformMeasure 𝔯 :=
  uniformMeasure_map_pi_equiv (fun n => shiftEquiv hpr (z n))

theorem res_translate (hpr : 𝔭 ∣ 𝔯) (z : ℕ → ZMod 𝔭) (X : ℕ → Fin 𝔯) (n : ℕ) :
    res 𝔭 (translate hpr z X n) = res 𝔭 (X n) + z n :=
  res_shift hpr (z n) (X n)

/-- A translation vanishing on an event's supporting coordinates preserves that event. -/
theorem translate_mem_of_dependsOn (hpr : 𝔭 ∣ 𝔯) (H : Set (ℕ → Fin 𝔯)) (S : Set ℕ)
    (hH : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ H) S) (z : ℕ → ZMod 𝔭)
    (hz : ∀ n ∈ S, z n = 0) (X : ℕ → Fin 𝔯) : translate hpr z X ∈ H ↔ X ∈ H := by
  apply iff_of_eq
  apply hH
  intro n hn
  change shift hpr (z n) (X n) = X n
  rw [hz n hn, shift_zero]

/-- Exchange two digits at one coordinate. -/
def swapAt (q : ℕ) (e e' : Fin 𝔯) (X : ℕ → Fin 𝔯) : ℕ → Fin 𝔯 :=
  fun n => (if n = q then Equiv.swap e e' else Equiv.refl (Fin 𝔯)) (X n)

theorem measurable_swapAt (q : ℕ) (e e' : Fin 𝔯) : Measurable (swapAt q e e') :=
  measurable_pi_equiv (fun n => if n = q then Equiv.swap e e' else Equiv.refl (Fin 𝔯))

theorem uniformMeasure_map_swapAt (q : ℕ) (e e' : Fin 𝔯) :
    (uniformMeasure 𝔯).map (swapAt q e e') = uniformMeasure 𝔯 :=
  uniformMeasure_map_pi_equiv (fun n => if n = q then Equiv.swap e e' else Equiv.refl (Fin 𝔯))

/-- One specified input digit. -/
def digitEvent (q : ℕ) (e : Fin 𝔯) : Set (ℕ → Fin 𝔯) := {X | X q = e}

theorem measurableSet_digitEvent (q : ℕ) (e : Fin 𝔯) : MeasurableSet (digitEvent q e) := by
  change MeasurableSet ((fun X : ℕ → Fin 𝔯 => X q) ⁻¹' ({e} : Set (Fin 𝔯)))
  exact (measurable_pi_apply q) (measurableSet_singleton e)

/-- An event invariant under a measure-preserving map has the same mass on corresponding
pieces. -/
theorem mass_eq_of_invariant (H : Set (ℕ → Fin 𝔯)) (hH : MeasurableSet H)
    (f : (ℕ → Fin 𝔯) → (ℕ → Fin 𝔯)) (hf : Measurable f)
    (hmap : (uniformMeasure 𝔯).map f = uniformMeasure 𝔯)
    (hinv : ∀ X, f X ∈ H ↔ X ∈ H) (A A' : Set (ℕ → Fin 𝔯)) (hA' : MeasurableSet A')
    (hpre : ∀ X, f X ∈ A' ↔ X ∈ A) :
    uniformMeasure 𝔯 (H ∩ A) = uniformMeasure 𝔯 (H ∩ A') := by
  have he : f ⁻¹' (H ∩ A') = H ∩ A := by
    ext X
    simp only [Set.mem_preimage, Set.mem_inter_iff, hinv, hpre]
  calc uniformMeasure 𝔯 (H ∩ A) = uniformMeasure 𝔯 (f ⁻¹' (H ∩ A')) := by rw [he]
    _ = ((uniformMeasure 𝔯).map f) (H ∩ A') := (Measure.map_apply hf (hH.inter hA')).symm
    _ = _ := by rw [hmap]

/-- A same-residue swap at `q` preserving a history equates the masses of the two digits. -/
theorem mass_digit_eq_of_swap (H : Set (ℕ → Fin 𝔯)) (hH : MeasurableSet H) (q : ℕ)
    (e e' : Fin 𝔯) (hinv : ∀ X, swapAt q e e' X ∈ H ↔ X ∈ H) :
    uniformMeasure 𝔯 (H ∩ digitEvent q e) = uniformMeasure 𝔯 (H ∩ digitEvent q e') := by
  apply mass_eq_of_invariant H hH (swapAt q e e') (measurable_swapAt q e e')
    (uniformMeasure_map_swapAt q e e') hinv _ _ (measurableSet_digitEvent q e')
  intro X
  simp only [digitEvent, Set.mem_setOf_eq, swapAt, ↓reduceIte]
  constructor
  · intro h
    have := congrArg (Equiv.swap e e') h
    simpa using this
  · intro h
    rw [h, Equiv.swap_apply_left]

/-- A residue translation preserving a history moves the mass of a digit to the shifted digit. -/
theorem mass_digit_eq_of_translate (hpr : 𝔭 ∣ 𝔯) (H : Set (ℕ → Fin 𝔯)) (hH : MeasurableSet H)
    (z : ℕ → ZMod 𝔭) (hinv : ∀ X, translate hpr z X ∈ H ↔ X ∈ H) (q : ℕ) (e : Fin 𝔯) :
    uniformMeasure 𝔯 (H ∩ digitEvent q e) =
      uniformMeasure 𝔯 (H ∩ digitEvent q (shiftEquiv hpr (z q) e)) := by
  apply mass_eq_of_invariant H hH (translate hpr z) (measurable_translate hpr z)
    (uniformMeasure_map_translate hpr z) hinv _ _ (measurableSet_digitEvent q _)
  intro X
  simp only [digitEvent, Set.mem_setOf_eq, translate]
  exact (shiftEquiv hpr (z q)).apply_eq_iff_eq

/-- The children of a history split its mass. -/
theorem sum_mass_digit (H : Set (ℕ → Fin 𝔯)) (hH : MeasurableSet H) (q : ℕ) :
    ∑ e : Fin 𝔯, uniformMeasure 𝔯 (H ∩ digitEvent q e) = uniformMeasure 𝔯 H := by
  have hU : H = ⋃ e : Fin 𝔯, H ∩ digitEvent q e := by
    ext X
    simp [digitEvent]
  conv_rhs => rw [hU]
  rw [measure_iUnion_fintype' (uniformMeasure 𝔯)]
  · intro e e' hne
    exact Set.disjoint_left.mpr fun X h₁ h₂ => hne (h₁.2.symm.trans h₂.2)
  · exact fun e => hH.inter (measurableSet_digitEvent q e)

/-- If every two digits have equal mass, each has a `1/𝔯` share. -/
theorem mass_digit_eq_inv_of_all_eq (H : Set (ℕ → Fin 𝔯)) (hH : MeasurableSet H) (q : ℕ)
    (heq : ∀ e e', uniformMeasure 𝔯 (H ∩ digitEvent q e) = uniformMeasure 𝔯 (H ∩ digitEvent q e'))
    (e : Fin 𝔯) :
    uniformMeasure 𝔯 (H ∩ digitEvent q e) = ((𝔯 : ℝ≥0∞)⁻¹) * uniformMeasure 𝔯 H := by
  have hsum := sum_mass_digit H hH q
  simp only [heq _ e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hr0 : (𝔯 : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne 𝔯
  rw [← hsum, ← mul_assoc, ENNReal.inv_mul_cancel hr0 (ENNReal.natCast_ne_top 𝔯), one_mul]

/-- Free residue translations and same-residue swaps make every digit equally likely. -/
theorem mass_digit_eq_inv (hpr : 𝔭 ∣ 𝔯) (H : Set (ℕ → Fin 𝔯)) (hH : MeasurableSet H) (q : ℕ)
    (htrans : ∀ a : ZMod 𝔭, ∃ z : ℕ → ZMod 𝔭, z q = a ∧ ∀ X, translate hpr z X ∈ H ↔ X ∈ H)
    (hswap : ∀ e e' : Fin 𝔯, res 𝔭 e = res 𝔭 e' → ∀ X, swapAt q e e' X ∈ H ↔ X ∈ H)
    (e : Fin 𝔯) :
    uniformMeasure 𝔯 (H ∩ digitEvent q e) = ((𝔯 : ℝ≥0∞)⁻¹) * uniformMeasure 𝔯 H := by
  apply mass_digit_eq_inv_of_all_eq H hH q _ e
  intro e₁ e₂
  obtain ⟨z, hzq, hz⟩ := htrans (res 𝔭 e₂ - res 𝔭 e₁)
  rw [mass_digit_eq_of_translate hpr H hH z hz q e₁]
  apply mass_digit_eq_of_swap H hH q _ _ (hswap _ _ _)
  change res 𝔭 (shift hpr (z q) e₁) = res 𝔭 e₂
  rw [res_shift, hzq]
  ring

/-- If a history forces the residue at `q`, the digits of that residue class share the mass
equally, and the other digits have mass zero. -/
theorem mass_digit_of_forced (hpr : 𝔭 ∣ 𝔯) (H : Set (ℕ → Fin 𝔯)) (hH : MeasurableSet H) (q : ℕ)
    (s : ZMod 𝔭) (hsub : ∀ X ∈ H, res 𝔭 (X q) = s)
    (hswap : ∀ e e' : Fin 𝔯, res 𝔭 e = res 𝔭 e' → ∀ X, swapAt q e e' X ∈ H ↔ X ∈ H)
    (e : Fin 𝔯) :
    uniformMeasure 𝔯 (H ∩ digitEvent q e) =
      if res 𝔭 e = s then ((𝔭 : ℝ≥0∞) / 𝔯) * uniformMeasure 𝔯 H else 0 := by
  have hzero : ∀ e' : Fin 𝔯, res 𝔭 e' ≠ s → uniformMeasure 𝔯 (H ∩ digitEvent q e') = 0 := by
    intro e' he'
    have : H ∩ digitEvent q e' = ∅ := by
      ext X
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hX hXq
      exact he' ((show X q = e' from hXq) ▸ hsub X hX)
    rw [this, measure_empty]
  split_ifs with hes
  · -- all digits in the class of `s` have the mass of `e`
    have hclass : ∀ e' : Fin 𝔯, uniformMeasure 𝔯 (H ∩ digitEvent q e') =
        if res 𝔭 e' = s then uniformMeasure 𝔯 (H ∩ digitEvent q e) else 0 := by
      intro e'
      split_ifs with he'
      · exact mass_digit_eq_of_swap H hH q e' e (hswap e' e (he'.trans hes.symm))
      · exact hzero e' he'
    have hsum := sum_mass_digit H hH q
    rw [Finset.sum_congr rfl (fun e' _ => hclass e')] at hsum
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : ((Finset.univ.filter fun e' : Fin 𝔯 => res 𝔭 e' = s).card : ℝ≥0∞) =
        (𝔯 : ℝ≥0∞) / 𝔭 := by
      have h1 : (Finset.univ.filter fun e' : Fin 𝔯 => res 𝔭 e' = s).card = 𝔯 / 𝔭 := by
        rw [← card_res_fiber hpr s, Fintype.card_subtype]
      rw [h1]
      have hp0' : 𝔭 ≠ 0 := NeZero.ne 𝔭
      rw [natCast_div_of_dvd' hp0' hpr]
    rw [hcard] at hsum
    have hp0 : (𝔭 : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne 𝔭
    have hr0 : (𝔯 : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne 𝔯
    have h1 : (𝔭 : ℝ≥0∞) / 𝔯 * ((𝔯 : ℝ≥0∞) / 𝔭) = 1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, ← mul_assoc ((𝔯 : ℝ≥0∞)⁻¹),
        ENNReal.inv_mul_cancel hr0 (ENNReal.natCast_ne_top _), one_mul,
        ENNReal.mul_inv_cancel hp0 (ENNReal.natCast_ne_top _)]
    rw [← hsum, ← mul_assoc, h1, one_mul]
  · exact hzero e hes

end KLGen.AffineAnswer
