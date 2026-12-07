module

public import KLGen.QOpen
public import KLGen.Digits

/-!
# Martin-Löf randomness does not depend on the base `r^a`

The base-`r^a` view is a measurable bijection from `ℕ → Fin r` onto
`ℕ → Fin (r^a)` which carries the uniform measure to the uniform measure.
Digit cylinders pull back to cylinders, and base-`r` tests become base-`r^a`
tests after bounded simulation, so the two notions of Martin-Löf randomness
agree.
-/

@[expose] public section

namespace KLGen

open KLBase MeasureTheory
open scoped ENNReal

variable {r : ℕ} [NeZero r] {a : ℕ}

/-! ### The inverse of the base view -/

/-- The base-`r` sequence whose base-`r^a` view is `Y`. -/
def unview (r a : ℕ) [NeZero r] (Y : ℕ → Fin (r ^ a)) : ℕ → Fin r :=
  fun i => (digitDigits r a (Y (i / a))).getD (i % a) 0

theorem window_unview (ha : 0 < a) (Y : ℕ → Fin (r ^ a)) (n : ℕ) :
    window a (unview r a Y) n = digitDigits r a (Y n) := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    simp only [window, List.getElem_map, List.getElem_range, unview]
    have hj' : j < a := by simpa using hj
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hj', Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj', List.getD_eq_getElem _ _ (by simpa using hj')]

theorem baseView_unview (ha : 0 < a) (Y : ℕ → Fin (r ^ a)) :
    General.baseView r a (unview r a Y) = Y := by
  funext n
  rw [baseView_eq_toDigit, window_unview ha, toDigit_digitDigits]

theorem unview_baseView (ha : 0 < a) (X : ℕ → Fin r) : unview r a (General.baseView r a X) = X := by
  funext i
  simp only [unview, digitDigits_baseView, window]
  have hi : i % a < a := Nat.mod_lt _ ha
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  rw [Nat.div_add_mod]

theorem baseView_injective (ha : 0 < a) : Function.Injective (General.baseView r a) := by
  intro X X' h
  rw [← unview_baseView ha X, h, unview_baseView ha]

/-! ### Cylinders -/

theorem getD_unpack (v : List (Fin (r ^ a))) {i j : ℕ} (hi : i < v.length) (hj : j < a) :
    (unpack r a v).getD (a * i + j) 0 = (digitDigits r a (v[i]'hi)).getD j 0 := by
  have h := take_drop_unpack_append v [] hi
  simp only [List.append_nil] at h
  rw [← h]
  simp [List.getD_eq_getElem?_getD, hj, List.getElem?_drop]

theorem baseView_mem_cylinder_iff (ha : 0 < a) (X : ℕ → Fin r) (v : List (Fin (r ^ a))) :
    General.baseView r a X ∈ KLBase.cylinder v ↔ X ∈ KLBase.cylinder (unpack r a v) := by
  constructor
  · intro h p hp
    rw [length_unpack] at hp
    have hi : p / a < v.length := by
      rw [Nat.div_lt_iff_lt_mul ha, Nat.mul_comm]; exact hp
    have hpj := Nat.div_add_mod p a
    have hj : p % a < a := Nat.mod_lt _ ha
    have hp' : a * (p / a) + p % a < (unpack r a v).length := by rw [hpj]; simpa using hp
    have key := getD_unpack v hi hj
    rw [List.getD_eq_getElem _ _ hp', ← h (p / a) hi, digitDigits_baseView] at key
    simp only [window] at key
    rw [List.getD_eq_getElem _ _ (by simpa using hj)] at key
    simp only [List.getElem_map, List.getElem_range] at key
    have : (unpack r a v)[p] = (unpack r a v)[a * (p / a) + p % a] := by
      congr 1
      exact hpj.symm
    rw [this, key, hpj]
  · intro h i hi
    rw [baseView_eq_toDigit]
    have hw : window a X i = digitDigits r a (v[i]) := by
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj' : j < a := by simpa using hj
        simp only [window, List.getElem_map, List.getElem_range]
        have hp : a * i + j < (unpack r a v).length := by
          rw [length_unpack]
          calc a * i + j < a * i + a := by omega
            _ = a * (i + 1) := by ring
            _ ≤ a * v.length := Nat.mul_le_mul_left a hi
        have key := getD_unpack v hi hj'
        rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ (by simpa using hj')] at key
        rw [h (a * i + j) hp, key]
    rw [hw, toDigit_digitDigits]

/-! ### The base view preserves measure -/

/-- The digits of a block, as a function on `Fin a`. -/
def blockOf (a : ℕ) (X : ℕ → Fin r) (n : ℕ) (j : Fin a) : Fin r := X (a * n + j)

/-- The base-`r^a` digit of a block given as a function on `Fin a`. -/
def digitOfBlock (r a : ℕ) [NeZero r] (w : Fin a → Fin r) : Fin (r ^ a) :=
  toDigit r a ((List.range a).map fun j => if h : j < a then w ⟨j, h⟩ else 0)

theorem baseView_eq_digitOfBlock (a : ℕ) (X : ℕ → Fin r) (n : ℕ) :
    General.baseView r a X n = digitOfBlock r a (blockOf a X n) := by
  rw [baseView_eq_toDigit, digitOfBlock]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [dif_pos (List.mem_range.mp hj)]
  rfl

theorem measurable_digitOfBlock (a : ℕ) : Measurable (digitOfBlock r a) :=
  measurable_of_countable _

theorem measurable_baseView (a : ℕ) : Measurable (General.baseView r a) := by
  apply measurable_pi_lambda
  intro n
  have h : (fun X => General.baseView r a X n) = digitOfBlock r a ∘ (fun X => blockOf a X n) := by
    funext X
    exact baseView_eq_digitOfBlock a X n
  rw [h]
  exact (measurable_digitOfBlock a).comp (by unfold blockOf; fun_prop)

theorem digitOfBlock_preimage_singleton (d : Fin (r ^ a)) :
    digitOfBlock r a ⁻¹' {d} = {fun j : Fin a => (digitDigits r a d).getD j 0} := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have hlen : ((List.range a).map fun j => if h : j < a then w ⟨j, h⟩ else 0).length = a := by
    simp
  constructor
  · intro h
    funext j
    rw [← h, digitOfBlock, digitDigits_toDigit hlen,
      List.getD_eq_getElem _ _ (by simpa using j.isLt)]
    simp
  · intro h
    rw [h, digitOfBlock]
    have : ((List.range a).map fun j => if hj : j < a then
        (digitDigits r a d).getD (⟨j, hj⟩ : Fin a) 0 else 0) = digitDigits r a d := by
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp only [List.getElem_map, List.getElem_range]
        rw [dif_pos (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    rw [this, toDigit_digitDigits]

theorem map_digitOfBlock :
    (Measure.infinitePi fun _ : Fin a => digitMeasure r).map (digitOfBlock r a) =
      digitMeasure (r ^ a) := by
  apply Measure.ext_of_singleton
  intro d
  rw [Measure.map_apply (measurable_digitOfBlock a) (MeasurableSet.of_discrete),
    digitOfBlock_preimage_singleton, Measure.infinitePi_singleton_of_fintype]
  simp only [digitMeasure_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Nat.cast_pow, ENNReal.inv_pow]

/-- **Measure preservation.** The base view carries the uniform measure on
`ℕ → Fin r` to the uniform measure on `ℕ → Fin (r^a)`. -/
theorem map_baseView : (uniformMeasure r).map (General.baseView r a) = uniformMeasure (r ^ a) := by
  let f : ℕ × Fin a → ℕ := fun p => a * p.1 + p.2
  have hf : Function.Injective f := by
    rintro ⟨n, j⟩ ⟨m, k⟩ h
    have := mul_add_lt_inj j.isLt k.isLt h
    simp only [Prod.mk.injEq, Fin.ext_iff]
    exact this
  have h1 : (uniformMeasure r).map (fun X (p : ℕ × Fin a) => X (f p)) =
      Measure.infinitePi fun _ : ℕ × Fin a => digitMeasure r := by
    unfold uniformMeasure
    exact Measure.map_infinitePi_infinitePi_of_inj hf
  have h2 := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin a) => digitMeasure r)
  have h3 := Measure.infinitePi_map_pi
    (μ := fun _ : ℕ => Measure.infinitePi fun _ : Fin a => digitMeasure r)
    (f := fun _ : ℕ => digitOfBlock r a) (fun _ => measurable_digitOfBlock a)
  have hcomp : General.baseView r a = (fun Z (n : ℕ) => digitOfBlock r a (Z n)) ∘
      (MeasurableEquiv.curry ℕ (Fin a) (Fin r)) ∘ (fun X (p : ℕ × Fin a) => X (f p)) := by
    funext X n
    rw [baseView_eq_digitOfBlock]
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), h1, h2, h3]
  simp only [map_digitOfBlock]
  rfl

/-! ### Martin-Löf randomness transfers -/

theorem baseView_preimage_union (ha : 0 < a) (W : List (Fin (r ^ a)) → Prop) :
    General.baseView r a ⁻¹' {Y | ∃ v, W v ∧ Y ∈ KLBase.cylinder v} =
      cylinderUnion (fun s => W (pack r a s)) := by
  ext X
  simp only [Set.mem_preimage, Set.mem_setOf_eq, cylinderUnion]
  constructor
  · rintro ⟨v, hv, hX⟩
    refine ⟨unpack r a v, by rwa [pack_unpack ha], (baseView_mem_cylinder_iff ha X v).mp hX⟩
  · rintro ⟨s, hs, hX⟩
    refine ⟨pack r a s, hs, (baseView_mem_cylinder_iff ha X _).mpr ?_⟩
    obtain ⟨u, w, rfl, hw⟩ := exists_unpack_append ha s
    rw [pack_unpack_append_short ha u hw]
    intro i hi
    have hX' := hX i (by simp at hi ⊢; omega)
    rwa [List.getElem_append_left hi] at hX'

theorem mlRandom_baseView_of_mlRandom (ha : 0 < a) {X : ℕ → Fin r}
    (hX : MLRandom r X) : MLRandom (r ^ a) (General.baseView r a X) := by
  intro U hU hbound
  obtain ⟨W, hW, hUW⟩ := hU
  have hV : IsUniformlyEffectivelyOpen (fun n => General.baseView r a ⁻¹' U n) := by
    refine ⟨fun p => W (p.1, pack r a p.2),
      hW.comp (Computable.fst.pair ((computable_pack a).comp Computable.snd)), fun n => ?_⟩
    change General.baseView r a ⁻¹' U n = {Y | ∃ v, W (n, pack r a v) ∧ Y ∈ KLBase.cylinder v}
    rw [hUW n]
    exact baseView_preimage_union ha (fun v => W (n, v))
  have hVbound : ∀ n, uniformMeasure r (General.baseView r a ⁻¹' U n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    rw [← Measure.map_apply (measurable_baseView a), map_baseView]
    · exact hbound n
    · rw [hUW n]
      exact measurableSet_cylinderUnion (fun v => W (n, v))
  exact hX _ hV hVbound

theorem mlRandom_of_mlRandom_baseView (ha : 0 < a) {X : ℕ → Fin r}
    (hX : MLRandom (r ^ a) (General.baseView r a X)) : MLRandom r X := by
  rw [mlRandom_iff_tests]
  intro T hT
  let W : ℕ × List (Fin (r ^ a)) → Prop := fun p =>
    accepts T.code p.1 (a * p.2.length) (unpack r a p.2) = true
  have hWc : ComputablePred W := by
    have h := (computable_accepts (r := r)).comp
      (((Computable.const T.code).pair (Computable.fst.pair
        (Primrec.nat_mul.to_comp.comp (Computable.const a)
          (Computable.list_length.comp Computable.snd)))).pair
        ((computable_unpack a).comp Computable.snd))
    exact (Computable.computablePred (p := W) (by
      refine h.of_eq ?_
      intro p
      rfl)).of_eq (fun p => by simp [W])
  let U : ℕ → Set (ℕ → Fin (r ^ a)) := fun n => {Y | ∃ v, W (n, v) ∧ Y ∈ KLBase.cylinder v}
  have hU : IsUniformlyEffectivelyOpen U := ⟨W, hWc.to_re, fun n => rfl⟩
  have hpre : ∀ n, General.baseView r a ⁻¹' U n = T.level n := by
    intro n
    ext X'
    simp only [Set.mem_preimage, Set.mem_setOf_eq, U, W]
    constructor
    · rintro ⟨v, hv, hX'⟩
      have hc := (baseView_mem_cylinder_iff ha X' v).mp hX'
      apply event_subset T.code n (a * v.length)
      change accepts T.code n (a * v.length) (inputPrefix X' (a * v.length)) = true
      have hpx : inputPrefix X' (a * v.length) = unpack r a v := by
        rw [← length_unpack]
        exact (inputPrefix_eq_iff_mem_cylinder X' _ (unpack r a v) rfl).mpr hc
      rw [hpx]
      exact hv
    · intro hX'
      obtain ⟨t, ht⟩ := (mem_programOpen_iff T.code n X').mp hX'
      have ht' := event_mono T.code n (show t ≤ a * t from Nat.le_mul_of_pos_left t ha) ht
      let v : List (Fin (r ^ a)) := (List.range t).map (General.baseView r a X')
      have hvlen : v.length = t := by simp [v]
      have hcyl : General.baseView r a X' ∈ KLBase.cylinder v := by
        intro i hi
        simp [v]
      refine ⟨v, ?_, hcyl⟩
      have hpre := (baseView_mem_cylinder_iff ha X' v).mp hcyl
      have heq := (inputPrefix_eq_iff_mem_cylinder X' _ (unpack r a v) rfl).mpr hpre
      rw [length_unpack, hvlen] at heq
      change accepts T.code n (a * v.length) (unpack r a v) = true
      rw [hvlen, ← heq]
      exact ht'
  have hbound : ∀ n, uniformMeasure (r ^ a) (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    rw [← map_baseView, Measure.map_apply (measurable_baseView a)
      (show MeasurableSet (U n) from measurableSet_cylinderUnion (fun v => W (n, v))), hpre n]
    exact T.measure_le n
  obtain ⟨n, hn⟩ := hX U hU hbound
  apply hn
  have : X ∈ General.baseView r a ⁻¹' U n := by rw [hpre n]; exact hT n
  exact this

/-- **Base invariance of Martin-Löf randomness** for related bases. -/
theorem mlRandom_baseView_iff (ha : 0 < a) (X : ℕ → Fin r) :
    MLRandom (r ^ a) (General.baseView r a X) ↔ MLRandom r X :=
  ⟨mlRandom_of_mlRandom_baseView ha, mlRandom_baseView_of_mlRandom ha⟩

end KLGen
