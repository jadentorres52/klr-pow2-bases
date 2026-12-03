module

public import KLBase.Digits
public import Klr.MartinLof
public import Klr.ComputableNonrandom
public import Klr.SplittingClopen
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Martin-Löf randomness does not depend on the base `2^a`

The base-`2^a` view is a measurable bijection from Cantor space onto
`ℕ → Fin (2^a)` which carries the fair-coin measure to the uniform measure.
Digit cylinders pull back to bit cylinders, and bit tests become digit tests
after bounded simulation, so the two notions of Martin-Löf randomness agree.
-/

@[expose] public section

namespace KLBase

open Klr MeasureTheory
open scoped ENNReal

variable {a : ℕ}

/-! ### The inverse of the base view -/

/-- The binary sequence whose base-`2^a` view is `Y`. -/
def unview (a : ℕ) (Y : ℕ → Fin (2 ^ a)) : Cantor :=
  fun i => (digitBits a (Y (i / a))).getD (i % a) false

theorem window_unview (ha : 0 < a) (Y : ℕ → Fin (2 ^ a)) (n : ℕ) :
    window a (unview a Y) n = digitBits a (Y n) := by
  apply List.ext_getElem
  · simp
  · intro j hj _
    simp only [window, List.getElem_map, List.getElem_range, unview]
    have hj' : j < a := by simpa using hj
    rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hj', Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj', List.getD_eq_getElem _ _ (by simpa using hj')]

theorem baseView_unview (ha : 0 < a) (Y : ℕ → Fin (2 ^ a)) : baseView a (unview a Y) = Y := by
  funext n
  rw [baseView_eq_toDigit, window_unview ha, toDigit_digitBits]

theorem unview_baseView (ha : 0 < a) (X : Cantor) : unview a (baseView a X) = X := by
  funext i
  simp only [unview, digitBits_baseView, window]
  have hi : i % a < a := Nat.mod_lt _ ha
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  rw [Nat.div_add_mod]

theorem baseView_injective (ha : 0 < a) : Function.Injective (baseView a) := by
  intro X X' h
  rw [← unview_baseView ha X, h, unview_baseView ha]

/-! ### Cylinders -/

theorem getD_unpack (v : List (Fin (2 ^ a))) {i j : ℕ} (hi : i < v.length) (hj : j < a) :
    (unpack a v).getD (a * i + j) false = (digitBits a (v[i]'hi)).getD j false := by
  have h := take_drop_unpack_append v [] hi
  simp only [List.append_nil] at h
  rw [← h]
  simp [List.getD_eq_getElem?_getD, hj, List.getElem?_drop]

theorem baseView_mem_cylinder_iff (ha : 0 < a) (X : Cantor) (v : List (Fin (2 ^ a))) :
    baseView a X ∈ cylinder v ↔ X ∈ Klr.cylinder (unpack a v) := by
  constructor
  · intro h p hp
    rw [length_unpack] at hp
    have hi : p / a < v.length := by
      rw [Nat.div_lt_iff_lt_mul ha, Nat.mul_comm]; exact hp
    have hpj := Nat.div_add_mod p a
    have hj : p % a < a := Nat.mod_lt _ ha
    rw [← hpj, getD_unpack v hi hj, ← h (p / a) hi, digitBits_baseView]
    simp only [window]
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  · intro h i hi
    rw [baseView_eq_toDigit]
    have hw : window a X i = digitBits a (v[i]) := by
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj' : j < a := by simpa using hj
        simp only [window, List.getElem_map, List.getElem_range]
        have hp : a * i + j < (unpack a v).length := by
          rw [length_unpack]
          calc a * i + j < a * i + a := by omega
            _ = a * (i + 1) := by ring
            _ ≤ a * v.length := Nat.mul_le_mul_left a hi
        rw [h (a * i + j) hp, getD_unpack v hi hj', List.getD_eq_getElem _ _ (by simpa using hj')]
    rw [hw, toDigit_digitBits]

theorem qcylinder_eq_pi {q : ℕ} (v : List (Fin q)) :
    cylinder v = Set.pi (Finset.range v.length : Set ℕ)
      (fun i => {d | ∀ h : i < v.length, d = v[i]}) := by
  ext Y
  simp only [cylinder, Set.mem_setOf_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
  exact ⟨fun h i hi h' => h i h', fun h i hi => h i hi hi⟩

theorem measurableSet_qcylinder {q : ℕ} (v : List (Fin q)) : MeasurableSet (cylinder v) := by
  rw [qcylinder_eq_pi]
  exact MeasurableSet.pi (Set.to_countable _) (fun _ _ => MeasurableSet.of_discrete)

theorem measurableSet_union_cylinders {q : ℕ} (W : List (Fin q) → Prop) :
    MeasurableSet {Y : ℕ → Fin q | ∃ v, W v ∧ Y ∈ cylinder v} := by
  have h : {Y : ℕ → Fin q | ∃ v, W v ∧ Y ∈ cylinder v} = ⋃ v, ⋃ (_ : W v), cylinder v := by
    ext Y
    simp
  rw [h]
  exact MeasurableSet.iUnion fun v => MeasurableSet.iUnion fun _ => measurableSet_qcylinder v

/-! ### The base view preserves measure -/

/-- Bits of a block, as a function on `Fin a`. -/
def blockOf (a : ℕ) (X : Cantor) (n : ℕ) (j : Fin a) : Bool := X (a * n + j)

/-- Digit of a block of bits given as a function on `Fin a`. -/
def digitOfBlock (a : ℕ) (w : Fin a → Bool) : Fin (2 ^ a) :=
  toDigit a ((List.range a).map fun j => if h : j < a then w ⟨j, h⟩ else false)

theorem baseView_eq_digitOfBlock (a : ℕ) (X : Cantor) (n : ℕ) :
    baseView a X n = digitOfBlock a (blockOf a X n) := by
  rw [baseView_eq_toDigit, digitOfBlock]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [dif_pos (List.mem_range.mp hj)]
  rfl

theorem measurable_digitOfBlock (a : ℕ) : Measurable (digitOfBlock a) :=
  measurable_of_countable _

theorem measurable_baseView (a : ℕ) : Measurable (baseView a) := by
  apply measurable_pi_lambda
  intro n
  have h : (fun X => baseView a X n) = digitOfBlock a ∘ (fun X => blockOf a X n) := by
    funext X
    exact baseView_eq_digitOfBlock a X n
  rw [h]
  exact (measurable_digitOfBlock a).comp (by unfold blockOf; fun_prop)

theorem digitOfBlock_preimage_singleton (ha : 0 < a) (d : Fin (2 ^ a)) :
    digitOfBlock a ⁻¹' {d} = {fun j : Fin a => (digitBits a d).getD j false} := by
  ext w
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  have hlen : ((List.range a).map fun j => if h : j < a then w ⟨j, h⟩ else false).length = a := by
    simp
  constructor
  · intro h
    funext j
    rw [← h, digitOfBlock, digitBits_toDigit hlen, List.getD_eq_getElem _ _ (by simpa using j.isLt)]
    simp
  · intro h
    rw [h, digitOfBlock]
    have : ((List.range a).map fun j => if hj : j < a then
        (digitBits a d).getD (⟨j, hj⟩ : Fin a) false else false) = digitBits a d := by
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp only [List.getElem_map, List.getElem_range]
        rw [dif_pos (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    rw [this, toDigit_digitBits]

theorem map_digitOfBlock (ha : 0 < a) :
    (Measure.infinitePi fun _ : Fin a => fairBit).map (digitOfBlock a) = digitMeasure (2 ^ a) := by
  apply Measure.ext_of_singleton
  intro d
  rw [Measure.map_apply (measurable_digitOfBlock a) (MeasurableSet.of_discrete),
    digitOfBlock_preimage_singleton ha, Measure.infinitePi_singleton_of_fintype]
  simp only [fairBit_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [digitMeasure, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  rw [one_div, ← ENNReal.inv_pow, Nat.cast_pow, Nat.cast_ofNat]

/-- **Measure preservation.** The base view carries fair-coin measure to the
uniform measure on `ℕ → Fin (2^a)`. -/
theorem map_baseView (ha : 0 < a) : fairCoin.map (baseView a) = uniformMeasure (2 ^ a) := by
  let f : ℕ × Fin a → ℕ := fun p => a * p.1 + p.2
  have hf : Function.Injective f := by
    rintro ⟨n, j⟩ ⟨m, k⟩ h
    have := mul_add_lt_inj j.isLt k.isLt h
    simp only [Prod.mk.injEq, Fin.ext_iff]
    exact this
  have h1 : fairCoin.map (fun X (p : ℕ × Fin a) => X (f p)) =
      Measure.infinitePi fun _ : ℕ × Fin a => fairBit := by
    unfold fairCoin
    exact Measure.map_infinitePi_infinitePi_of_inj hf
  have h2 := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin a) => fairBit)
  have h3 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => Measure.infinitePi fun _ : Fin a => fairBit)
    (f := fun _ : ℕ => digitOfBlock a) (fun _ => measurable_digitOfBlock a)
  have hcomp : baseView a = (fun Z (n : ℕ) => digitOfBlock a (Z n)) ∘
      (MeasurableEquiv.curry ℕ (Fin a) Bool) ∘ (fun X (p : ℕ × Fin a) => X (f p)) := by
    funext X n
    rw [baseView_eq_digitOfBlock]
    rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), h1, h2, h3]
  simp only [map_digitOfBlock ha]
  rfl

/-! ### Martin-Löf randomness transfers -/

theorem baseView_preimage_union (ha : 0 < a) (W : List (Fin (2 ^ a)) → Prop) :
    baseView a ⁻¹' {Y | ∃ v, W v ∧ Y ∈ cylinder v} = cylinderUnion (fun s => W (pack a s)) := by
  ext X
  simp only [Set.mem_preimage, Set.mem_setOf_eq, cylinderUnion]
  constructor
  · rintro ⟨v, hv, hX⟩
    refine ⟨unpack a v, by rwa [pack_unpack ha], (baseView_mem_cylinder_iff ha X v).mp hX⟩
  · rintro ⟨s, hs, hX⟩
    refine ⟨pack a s, hs, (baseView_mem_cylinder_iff ha X _).mpr ?_⟩
    obtain ⟨u, w, rfl, hw⟩ := exists_unpack_append ha s
    rw [pack_unpack_append_short ha u hw]
    intro i hi
    have hX' := hX i (by simp at hi ⊢; omega)
    rwa [List.getD_append _ _ _ _ hi] at hX'

theorem mlRandom_baseView_of_martinLofRandom (ha : 0 < a) {X : Cantor}
    (hX : MartinLofRandom X) : MLRandom (2 ^ a) (baseView a X) := by
  intro U hU hbound
  obtain ⟨W, hW, hUW⟩ := hU
  have hV : Klr.IsUniformlyEffectivelyOpen (fun n => baseView a ⁻¹' U n) := by
    refine ⟨fun p => W (p.1, pack a p.2),
      hW.comp (Computable.fst.pair ((computable_pack a).comp Computable.snd)), fun n => ?_⟩
    change baseView a ⁻¹' U n = cylinderUnion (fun s => W (n, pack a s))
    rw [hUW n]
    exact baseView_preimage_union ha (fun v => W (n, v))
  have hVbound : ∀ n, fairCoin (baseView a ⁻¹' U n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    rw [← Measure.map_apply (measurable_baseView a), map_baseView ha]
    · exact hbound n
    · rw [hUW n]; exact measurableSet_union_cylinders _
  obtain ⟨n, hn⟩ := (martinLofRandom_iff X).mp hX _ hV hVbound
  exact ⟨n, hn⟩

theorem martinLofRandom_of_mlRandom_baseView (ha : 0 < a) {X : Cantor}
    (hX : MLRandom (2 ^ a) (baseView a X)) : MartinLofRandom X := by
  intro T hT
  let W : ℕ × List (Fin (2 ^ a)) → Prop := fun p =>
    Splitting.accepts T.code p.1 (a * p.2.length) (unpack a p.2) = true
  have hWc : ComputablePred W := by
    have h := Splitting.computable_accepts.comp
      (((Computable.const T.code).pair (Computable.fst.pair
        (Primrec.nat_mul.to_comp.comp (Computable.const a)
          (Computable.list_length.comp Computable.snd)))).pair
        ((computable_unpack a).comp Computable.snd))
    exact (Computable.computablePred (p := W) (by
      refine h.of_eq ?_
      intro p
      rfl)).of_eq (fun p => by simp [W])
  let U : ℕ → Set (ℕ → Fin (2 ^ a)) := fun n => {Y | ∃ v, W (n, v) ∧ Y ∈ cylinder v}
  have hU : IsUniformlyEffectivelyOpen U := ⟨W, hWc.to_re, fun n => rfl⟩
  have hpre : ∀ n, baseView a ⁻¹' U n = T.level n := by
    intro n
    ext X'
    simp only [Set.mem_preimage, Set.mem_setOf_eq, U, W]
    constructor
    · rintro ⟨v, hv, hX'⟩
      have hc := (baseView_mem_cylinder_iff ha X' v).mp hX'
      apply Splitting.event_subset T.code n (a * v.length)
      change Splitting.accepts T.code n (a * v.length)
        (ScanRule.inputPrefix X' (a * v.length)) = true
      have hpx : ScanRule.inputPrefix X' (a * v.length) = unpack a v := by
        rw [← length_unpack]
        exact (PoolAdvice.inputPrefix_eq_iff_mem_cylinder X' _ (unpack a v) rfl).mpr hc
      rw [hpx]
      exact hv
    · intro hX'
      obtain ⟨t, ht⟩ := (Splitting.mem_programOpen_iff T.code n X').mp hX'
      have ht' := Splitting.event_mono T.code n (show t ≤ a * t from Nat.le_mul_of_pos_left t ha) ht
      let v : List (Fin (2 ^ a)) := (List.range t).map (baseView a X')
      have hvlen : v.length = t := by simp [v]
      have hcyl : baseView a X' ∈ cylinder v := by
        intro i hi
        simp [v]
      refine ⟨v, ?_, hcyl⟩
      have hpre := (baseView_mem_cylinder_iff ha X' v).mp hcyl
      have heq := (PoolAdvice.inputPrefix_eq_iff_mem_cylinder X' _ (unpack a v) rfl).mpr hpre
      rw [length_unpack, hvlen] at heq
      change Splitting.accepts T.code n (a * v.length) (unpack a v) = true
      rw [hvlen, ← heq]
      exact ht'
  have hbound : ∀ n, uniformMeasure (2 ^ a) (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    rw [← map_baseView ha, Measure.map_apply (measurable_baseView a)
      (measurableSet_union_cylinders _), hpre n]
    exact T.measure_le n
  obtain ⟨n, hn⟩ := hX U hU hbound
  apply hn
  have : X ∈ baseView a ⁻¹' U n := by rw [hpre n]; exact hT n
  exact this

/-- **Base invariance of Martin-Löf randomness** for bases `2^a`. -/
theorem mlRandom_baseView_iff (ha : 0 < a) (X : Cantor) :
    MLRandom (2 ^ a) (baseView a X) ↔ MartinLofRandom X :=
  ⟨martinLofRandom_of_mlRandom_baseView ha, mlRandom_baseView_of_martinLofRandom ha⟩

end KLBase
