module

public import KLGen.LM.Residue
public import Klr.Affine
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Logic.Function.DependsOn

/-!
# Finite-coordinate counting and finite-stage affine identities over `Fin 𝔯`

An injective choice of finitely many input coordinates has the uniform law on
digit assignments. Affine constraints over `ZMod 𝔭` act on the residues of the
digits. If the new constraint's map on the unread coordinates is surjective,
then for every condition on the digits of the observed coordinates, each
syndrome keeps exactly a `𝔭^-ρ` fraction of the assignments. This is the
`𝔯`-ary version of `Klr.FiniteMeasure`, `Klr.AffineObservation` and
`Klr.FiniteStage`: observations are digits, constraints are on residues.
-/

@[expose] public section

namespace KLGen

open MeasureTheory ProbabilityTheory KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} {ι : Type*}

/-! ### Finite coordinates of the uniform measure -/

/-- Read the finite collection of coordinates specified by `e`. -/
def coordinateDigits (e : ι → ℕ) (X : ℕ → Fin 𝔯) : ι → Fin 𝔯 := fun i => X (e i)

theorem measurable_coordinateDigits (e : ι → ℕ) :
    Measurable (coordinateDigits (𝔯 := 𝔯) e) := by
  unfold coordinateDigits
  fun_prop

variable [NeZero 𝔯]

/-- Distinct coordinates have precisely the product uniform law. -/
theorem uniformMeasure_map_coordinates [Fintype ι] (e : ι → ℕ) (he : Function.Injective e) :
    (uniformMeasure 𝔯).map (coordinateDigits e) = Measure.pi (fun _ : ι => digitMeasure 𝔯) := by
  unfold uniformMeasure coordinateDigits
  rw [Measure.map_infinitePi_infinitePi_of_inj he, Measure.infinitePi_eq_pi]

/-- The product uniform measure on a finite set assigns equal mass to every point. -/
theorem finite_product_apply [Fintype ι] (S : Set (ι → Fin 𝔯)) :
    (Measure.pi (fun _ : ι => digitMeasure 𝔯)) S =
      (Nat.card S : ℝ≥0∞) * ((𝔯 : ℝ≥0∞)⁻¹) ^ Fintype.card ι := by
  classical
  let _ := Fintype.ofFinite S
  calc
    (Measure.pi (fun _ : ι => digitMeasure 𝔯)) S =
        ∑ b ∈ S.toFinite.toFinset, (Measure.pi (fun _ : ι => digitMeasure 𝔯)) {b} := by
      rw [sum_measure_singleton, S.toFinite.coe_toFinset]
    _ = (S.toFinite.toFinset.card : ℝ≥0∞) * ((𝔯 : ℝ≥0∞)⁻¹) ^ Fintype.card ι := by
      simp [Measure.pi_singleton, digitMeasure_singleton]
    _ = _ := by rw [S.toFinite.card_toFinset, Nat.card_eq_fintype_card]

/-- Probability of any event depending on finitely many distinct coordinates. -/
theorem uniformMeasure_coordinate_event [Fintype ι] (e : ι → ℕ) (he : Function.Injective e)
    (S : Set (ι → Fin 𝔯)) :
    uniformMeasure 𝔯 {X | coordinateDigits e X ∈ S} =
      (Nat.card S : ℝ≥0∞) * ((𝔯 : ℝ≥0∞)⁻¹) ^ Fintype.card ι := by
  change uniformMeasure 𝔯 (coordinateDigits e ⁻¹' S) = _
  rw [← Measure.map_apply (measurable_coordinateDigits e) S.toFinite.measurableSet,
    uniformMeasure_map_coordinates e he, finite_product_apply]

theorem measurableSet_coordinate_event [Finite ι] (e : ι → ℕ) (S : Set (ι → Fin 𝔯)) :
    MeasurableSet {X : ℕ → Fin 𝔯 | coordinateDigits e X ∈ S} :=
  S.toFinite.measurableSet.preimage (measurable_coordinateDigits e)

/-- A finite cardinality ratio `𝔭^k` gives the same exact probability ratio. -/
theorem uniformMeasure_coordinate_factor_of_card [Finite ι] (e : ι → ℕ)
    (he : Function.Injective e) (A B : Set (ι → Fin 𝔯)) (k : ℕ) (hp : 𝔭 ≠ 0)
    (hcard : Nat.card A * 𝔭 ^ k = Nat.card B) :
    uniformMeasure 𝔯 {X | coordinateDigits e X ∈ A} =
      ((𝔭 : ℝ≥0∞)⁻¹) ^ k * uniformMeasure 𝔯 {X | coordinateDigits e X ∈ B} := by
  let _ := Fintype.ofFinite ι
  rw [uniformMeasure_coordinate_event e he, uniformMeasure_coordinate_event e he]
  have hc : (Nat.card A : ℝ≥0∞) * (𝔭 : ℝ≥0∞) ^ k = Nat.card B := by
    exact_mod_cast hcard
  rw [← hc]
  have hcancel : ((𝔭 : ℝ≥0∞)⁻¹) ^ k * (𝔭 : ℝ≥0∞) ^ k = 1 := by
    rw [← mul_pow, ENNReal.inv_mul_cancel (by exact_mod_cast hp) (ENNReal.natCast_ne_top 𝔭),
      one_pow]
  calc
    (Nat.card A : ℝ≥0∞) * ((𝔯 : ℝ≥0∞)⁻¹) ^ Fintype.card ι =
        (Nat.card A : ℝ≥0∞) * (((𝔭 : ℝ≥0∞)⁻¹) ^ k * (𝔭 : ℝ≥0∞) ^ k) *
          ((𝔯 : ℝ≥0∞)⁻¹) ^ Fintype.card ι := by rw [hcancel, mul_one]
    _ = _ := by ac_rfl

private def splitAssignmentEquiv {κ : Type*} (S : Set (ι → Fin 𝔯)) (T : Set (κ → Fin 𝔯)) :
    {z : ι ⊕ κ → Fin 𝔯 // (fun i => z (.inl i)) ∈ S ∧ (fun j => z (.inr j)) ∈ T} ≃ S × T where
  toFun z := (⟨fun i => z.val (.inl i), z.property.1⟩, ⟨fun j => z.val (.inr j), z.property.2⟩)
  invFun z := ⟨Sum.elim z.1.val z.2.val, z.1.property, z.2.property⟩
  left_inv z := by
    apply Subtype.ext
    funext k
    cases k <;> rfl
  right_inv z := by
    rcases z with ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    rfl

/-- Events on disjoint finite collections of coordinates are independent. -/
theorem uniformMeasure_coordinate_events_disjoint {κ : Type*} [Finite ι] [Finite κ]
    (e : ι → ℕ) (he : Function.Injective e) (f : κ → ℕ) (hf : Function.Injective f)
    (hdisjoint : ∀ i j, e i ≠ f j) (S : Set (ι → Fin 𝔯)) (T : Set (κ → Fin 𝔯)) :
    uniformMeasure 𝔯 {X | coordinateDigits e X ∈ S ∧ coordinateDigits f X ∈ T} =
      uniformMeasure 𝔯 {X | coordinateDigits e X ∈ S} *
        uniformMeasure 𝔯 {X | coordinateDigits f X ∈ T} := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let U : Set (ι ⊕ κ → Fin 𝔯) :=
    {z | (fun i => z (.inl i)) ∈ S ∧ (fun j => z (.inr j)) ∈ T}
  change uniformMeasure 𝔯 {X | coordinateDigits (Sum.elim e f) X ∈ U} = _
  rw [uniformMeasure_coordinate_event _ (he.sumElim hf hdisjoint),
    uniformMeasure_coordinate_event e he, uniformMeasure_coordinate_event f hf]
  have hcard : Nat.card U = Nat.card S * Nat.card T := by
    exact (Nat.card_congr (splitAssignmentEquiv S T)).trans (Nat.card_prod S T)
  rw [hcard, Nat.cast_mul, Fintype.card_sum, pow_add]
  ac_rfl

/-- Events depending on disjoint finite sets of input positions are independent. -/
theorem uniformMeasure_inter_of_disjoint_support (A B : Set (ℕ → Fin 𝔯)) (H I : Finset ℕ)
    (hA : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ A) (H : Set ℕ))
    (hB : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ B) (I : Set ℕ))
    (hdis : Disjoint H I) : uniformMeasure 𝔯 (A ∩ B) = uniformMeasure 𝔯 A * uniformMeasure 𝔯 B := by
  obtain ⟨P, hP⟩ := dependsOn_iff_exists_comp.mp hA
  obtain ⟨Q, hQ⟩ := dependsOn_iff_exists_comp.mp hB
  have heA : A = {X | coordinateDigits (fun i : H => i.val) X ∈ {o | P o}} := by
    ext X
    exact iff_of_eq (congrFun hP X)
  have heB : B = {X | coordinateDigits (fun i : I => i.val) X ∈ {o | Q o}} := by
    ext X
    exact iff_of_eq (congrFun hQ X)
  rw [heA, heB]
  apply uniformMeasure_coordinate_events_disjoint _ Subtype.val_injective _ Subtype.val_injective
  intro i j h
  apply Finset.disjoint_left.mp hdis i.property
  simpa only [h] using j.property

/-! ### Counting residue constraints after a fixed observation -/

namespace AffineObservation

variable (𝔭) in
/-- The residues of a digit assignment. -/
def resVec {κ : Type*} (x : κ → Fin 𝔯) : κ → ZMod 𝔭 := fun i => res 𝔭 (x i)

/-- The digits on the observed coordinates. -/
def observedPart {α : Type*} (O : Set ι) (x : ι → α) : O → α := fun i => x i.val

/-- The digits on the unread coordinates. -/
def unreadPart {α : Type*} (O : Set ι) (x : ι → α) : {i // i ∉ O} → α := fun i => x i.val

/-- Combine observed and unread assignments. -/
def merge {α : Type*} (O : Set ι) [DecidablePred (· ∈ O)] (o : O → α)
    (u : {i // i ∉ O} → α) : ι → α :=
  fun i => if h : i ∈ O then o ⟨i, h⟩ else u ⟨i, h⟩

@[simp] theorem observedPart_merge {α : Type*} (O : Set ι) [DecidablePred (· ∈ O)]
    (o : O → α) (u : {i // i ∉ O} → α) : observedPart O (merge O o u) = o := by
  funext i
  simp [observedPart, merge, i.property]

@[simp] theorem unreadPart_merge {α : Type*} (O : Set ι) [DecidablePred (· ∈ O)]
    (o : O → α) (u : {i // i ∉ O} → α) : unreadPart O (merge O o u) = u := by
  funext i
  simp [unreadPart, merge, i.property]

@[simp] theorem merge_parts {α : Type*} (O : Set ι) [DecidablePred (· ∈ O)] (x : ι → α) :
    merge O (observedPart O x) (unreadPart O x) = x := by
  funext i
  by_cases h : i ∈ O <;> simp [merge, observedPart, unreadPart, h]

variable [Fact 𝔭.Prime]

/-- Extend a residue vector on observed coordinates by zero elsewhere. -/
def extendObserved (O : Set ι) [DecidablePred (· ∈ O)] :
    (O → ZMod 𝔭) →ₗ[ZMod 𝔭] (ι → ZMod 𝔭) where
  toFun o i := if h : i ∈ O then o ⟨i, h⟩ else 0
  map_add' a b := by ext i; by_cases h : i ∈ O <;> simp [h]
  map_smul' a b := by ext i; by_cases h : i ∈ O <;> simp [h]

/-- Extend a residue vector on unread coordinates by zero on the observed coordinates. -/
def extendUnread (O : Set ι) [DecidablePred (· ∈ O)] :
    ({i // i ∉ O} → ZMod 𝔭) →ₗ[ZMod 𝔭] (ι → ZMod 𝔭) where
  toFun u i := if h : i ∈ O then 0 else u ⟨i, h⟩
  map_add' a b := by ext i; by_cases h : i ∈ O <;> simp [h]
  map_smul' a b := by ext i; by_cases h : i ∈ O <;> simp [h]

theorem resVec_eq_extend (O : Set ι) [DecidablePred (· ∈ O)] (x : ι → Fin 𝔯) :
    resVec 𝔭 x = extendObserved O (resVec 𝔭 (observedPart O x)) +
      extendUnread O (resVec 𝔭 (unreadPart O x)) := by
  funext i
  by_cases h : i ∈ O <;> simp [resVec, observedPart, unreadPart, extendObserved,
    extendUnread, h]

/-- An assignment vanishing on the observed coordinates is entirely its unread extension. -/
theorem extendUnread_unreadPart_of_observed_zero (O : Set ι) [DecidablePred (· ∈ O)]
    (x : ι → ZMod 𝔭) (hx : observedPart O x = 0) : extendUnread O (unreadPart O x) = x := by
  funext i
  by_cases h : i ∈ O
  · have := congrFun hx ⟨i, h⟩
    simp only [observedPart, Pi.zero_apply] at this
    simp [extendUnread, h, this]
  · simp [extendUnread, unreadPart, h]

/-- The remaining-column map after the coordinates in `O` have been observed. -/
def unreadMap {k : ℕ} (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭))
    (O : Set ι) [DecidablePred (· ∈ O)] :
    ({i // i ∉ O} → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭) :=
  D.comp (extendUnread O)

/-- A background condition on the observed digits. -/
def background (O : Set ι) (P : (O → Fin 𝔯) → Prop) : Set (ι → Fin 𝔯) :=
  {x | P (observedPart O x)}

/-- The background condition together with a specified affine syndrome of the residues. -/
def joint {k : ℕ} (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭))
    (O : Set ι) (P : (O → Fin 𝔯) → Prop) (y : Fin k → ZMod 𝔭) : Set (ι → Fin 𝔯) :=
  {x | P (observedPart O x) ∧ D (resVec 𝔭 x) = y}

/-- Every residue vector has `(𝔯 / 𝔭)^|κ|` digit lifts. -/
theorem card_resVec_fiber {κ : Type*} [Fintype κ] [DecidableEq κ] (hpr : 𝔭 ∣ 𝔯)
    (w : κ → ZMod 𝔭) :
    Fintype.card {u : κ → Fin 𝔯 // resVec 𝔭 u = w} = (𝔯 / 𝔭) ^ Fintype.card κ := by
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  let eqv : {u : κ → Fin 𝔯 // resVec 𝔭 u = w} ≃ ((i : κ) → {e : Fin 𝔯 // res 𝔭 e = w i}) :=
    { toFun := fun u i => ⟨u.val i, congrFun u.property i⟩
      invFun := fun g => ⟨fun i => (g i).val, funext fun i => (g i).property⟩
      left_inv := fun u => rfl
      right_inv := fun g => rfl }
  rw [Fintype.card_congr eqv, Fintype.card_pi]
  simp only [card_res_fiber hpr, Finset.prod_const, Finset.card_univ]

/-- A surjective linear constraint on residues keeps exactly a `𝔭^-k` fraction of the
digit assignments, whatever the residual syndrome. -/
theorem card_constraint_mul_pow {κ : Type*} [Fintype κ] [DecidableEq κ] (hpr : 𝔭 ∣ 𝔯) {k : ℕ}
    (L : (κ → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭)) (hL : Function.Surjective L)
    (z : Fin k → ZMod 𝔭) :
    Fintype.card {u : κ → Fin 𝔯 // L (resVec 𝔭 u) = z} * 𝔭 ^ k = 𝔯 ^ Fintype.card κ := by
  classical
  have hp : 𝔭 ≠ 0 := (Fact.out : 𝔭.Prime).ne_zero
  have : NeZero 𝔭 := ⟨hp⟩
  -- partition the assignments according to their residue vector
  have hsplit : Fintype.card {u : κ → Fin 𝔯 // L (resVec 𝔭 u) = z} =
      Fintype.card (Klr.Affine.Fiber L z) * (𝔯 / 𝔭) ^ Fintype.card κ := by
    let eqv : {u : κ → Fin 𝔯 // L (resVec 𝔭 u) = z} ≃
        Σ w : Klr.Affine.Fiber L z, {u : κ → Fin 𝔯 // resVec 𝔭 u = w.val} :=
      { toFun := fun u => ⟨⟨resVec 𝔭 u.val, u.property⟩, ⟨u.val, rfl⟩⟩
        invFun := fun x => ⟨x.2.val, by rw [x.2.property]; exact x.1.property⟩
        left_inv := fun u => rfl
        right_inv := fun x => by
          rcases x with ⟨⟨w, hw⟩, ⟨u, hu⟩⟩
          subst hu
          rfl }
    rw [Fintype.card_congr eqv, Fintype.card_sigma]
    simp only [card_resVec_fiber hpr, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hfib : Nat.card (Klr.Affine.Fiber L z) =
      Nat.card (ZMod 𝔭) ^ (Module.finrank (ZMod 𝔭) (κ → ZMod 𝔭) -
        Module.finrank (ZMod 𝔭) (Fin k → ZMod 𝔭)) :=
    Klr.Affine.card_fiber_of_surjective L hL z
  simp only [Module.finrank_pi, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Nat.card_zmod] at hfib
  have hk : k ≤ Fintype.card κ := by
    have := LinearMap.finrank_le_finrank_of_surjective hL
    simpa using this
  rw [hsplit, ← Nat.card_eq_fintype_card, hfib]
  have hrp : 𝔯 = 𝔭 * (𝔯 / 𝔭) := (Nat.mul_div_cancel' hpr).symm
  conv_rhs => rw [hrp, mul_pow]
  rw [show (𝔭 : ℕ) ^ Fintype.card κ = 𝔭 ^ (Fintype.card κ - k) * 𝔭 ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk]]
  ring

/-- Imposing any one syndrome keeps exactly a `𝔭^-k` fraction of every observed-digit
background. The identity remains valid when the background has no assignments. -/
theorem card_joint_mul_pow_eq_card_background [Finite ι] (hpr : 𝔭 ∣ 𝔯) {k : ℕ}
    (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭))
    (O : Set ι) [DecidablePred (· ∈ O)] (P : (O → Fin 𝔯) → Prop)
    (y : Fin k → ZMod 𝔭) (hD : Function.Surjective (unreadMap D O)) :
    Nat.card (joint D O P y) * 𝔭 ^ k = Nat.card (background O P) := by
  classical
  let _ := Fintype.ofFinite ι
  -- both sides split along the observed digits
  let eqvJ : joint D O P y ≃ Σ o : {o : O → Fin 𝔯 // P o},
      {u : {i // i ∉ O} → Fin 𝔯 //
        unreadMap D O (resVec 𝔭 u) = y - D (extendObserved O (resVec 𝔭 o.val))} :=
    { toFun := fun x => ⟨⟨observedPart O x.val, x.property.1⟩, ⟨unreadPart O x.val, by
        have h := x.property.2
        rw [resVec_eq_extend O x.val, map_add] at h
        change D (extendUnread O (resVec 𝔭 (unreadPart O x.val))) = _
        rw [← h]
        abel⟩⟩
      invFun := fun q => ⟨merge O q.1.val q.2.val, by
        refine ⟨by simpa using q.1.property, ?_⟩
        rw [resVec_eq_extend O, observedPart_merge, unreadPart_merge, map_add]
        change D (extendObserved O (resVec 𝔭 q.1.val)) + unreadMap D O (resVec 𝔭 q.2.val) = y
        rw [q.2.property]
        abel⟩
      left_inv := fun x => by
        apply Subtype.ext
        exact merge_parts O x.val
      right_inv := fun q => by
        rcases q with ⟨⟨o, ho⟩, ⟨u, hu⟩⟩
        apply Sigma.ext (Subtype.ext (observedPart_merge O o u))
        apply (Subtype.heq_iff_coe_eq (fun v => by simp only [observedPart_merge])).mpr
        exact unreadPart_merge O o u }
  let eqvB : background O P ≃ {o : O → Fin 𝔯 // P o} × ({i // i ∉ O} → Fin 𝔯) :=
    { toFun := fun x => (⟨observedPart O x.val, x.property⟩, unreadPart O x.val)
      invFun := fun q => ⟨merge O q.1.val q.2, by simpa [background] using q.1.property⟩
      left_inv := fun x => by apply Subtype.ext; exact merge_parts O x.val
      right_inv := fun q => by rcases q with ⟨⟨o, ho⟩, u⟩; simp }
  rw [Nat.card_congr eqvJ, Nat.card_congr eqvB, Nat.card_sigma, Nat.card_prod,
    Finset.sum_mul]
  simp only [Nat.card_eq_fintype_card]
  rw [Fintype.card_fun, Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  · rfl
  · apply Finset.sum_congr rfl
    intro o _
    exact card_constraint_mul_pow hpr (unreadMap D O) hD _
  all_goals rfl

end AffineObservation

/-! ### Finite-stage identities -/

namespace FiniteStage

open AffineObservation

/-- The residues of finitely many coordinates. -/
def coordinateValues (𝔭 : ℕ) (e : ι → ℕ) (X : ℕ → Fin 𝔯) : ι → ZMod 𝔭 :=
  fun i => res 𝔭 (X (e i))

theorem coordinateValues_eq (e : ι → ℕ) (X : ℕ → Fin 𝔯) :
    coordinateValues 𝔭 e X = resVec 𝔭 (coordinateDigits e X) := rfl

/-- An event specified by a condition on the digits of some of the finite coordinates. -/
def observedEvent (e : ι → ℕ) (O : Set ι) (P : (O → Fin 𝔯) → Prop) : Set (ℕ → Fin 𝔯) :=
  {X | P (observedPart O (coordinateDigits e X))}

/-- The event that a finite system of residue equations has the specified syndrome. -/
def affineEvent {k : ℕ} (e : ι → ℕ) (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭))
    (y : Fin k → ZMod 𝔭) : Set (ℕ → Fin 𝔯) :=
  {X | D (coordinateValues 𝔭 e X) = y}

theorem measurableSet_observedEvent [Finite ι] (e : ι → ℕ) (O : Set ι)
    (P : (O → Fin 𝔯) → Prop) : MeasurableSet (observedEvent e O P) :=
  measurableSet_coordinate_event e (background O P)

theorem measurableSet_affineEvent [Finite ι] {k : ℕ} (e : ι → ℕ)
    (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭)) (y : Fin k → ZMod 𝔭) :
    MeasurableSet (affineEvent (𝔯 := 𝔯) e D y) :=
  measurableSet_coordinate_event e {x | D (resVec 𝔭 x) = y}

/-- Any event depending only on the observed input positions has an observed-digit predicate. -/
theorem exists_observedEvent_of_dependsOn (e : ι → ℕ) (O : Set ι) (A : Set (ℕ → Fin 𝔯))
    (hA : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ A) (e '' O)) :
    ∃ P : (O → Fin 𝔯) → Prop, A = observedEvent e O P := by
  have hf : Function.FactorsThrough (fun X : ℕ → Fin 𝔯 => X ∈ A)
      (fun X => observedPart O (coordinateDigits e X)) := by
    intro X Y h
    apply hA
    rintro n ⟨i, hi, rfl⟩
    exact congrFun h ⟨i, hi⟩
  obtain ⟨P, hP⟩ := (Function.factorsThrough_iff _).mp hf
  refine ⟨P, ?_⟩
  ext X
  exact iff_of_eq (congrFun hP X)

@[simp] theorem observedEvent_and (e : ι → ℕ) (O : Set ι) (P Q : (O → Fin 𝔯) → Prop) :
    observedEvent e O (fun o => P o ∧ Q o) = observedEvent e O P ∩ observedEvent e O Q := rfl

variable [Fact 𝔭.Prime]

/-- Full unread rank gives an exact syndrome factor `𝔭^-k` for any observed background. -/
theorem uniformMeasure_observed_inter_affine [Finite ι] (hpr : 𝔭 ∣ 𝔯) (e : ι → ℕ)
    (he : Function.Injective e) {k : ℕ} (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭))
    (O : Set ι) [DecidablePred (· ∈ O)] (P : (O → Fin 𝔯) → Prop)
    (y : Fin k → ZMod 𝔭) (hD : Function.Surjective (unreadMap D O)) :
    uniformMeasure 𝔯 (observedEvent e O P ∩ affineEvent e D y) =
      ((𝔭 : ℝ≥0∞)⁻¹) ^ k * uniformMeasure 𝔯 (observedEvent e O P) := by
  exact uniformMeasure_coordinate_factor_of_card e he (joint D O P y) (background O P) k
    (Fact.out : 𝔭.Prime).ne_zero (card_joint_mul_pow_eq_card_background hpr D O P y hD)

/-- The exact factor persists after conditioning on any earlier observed-coordinate event. -/
theorem cond_observed_inter_affine [Finite ι] (hpr : 𝔭 ∣ 𝔯) (e : ι → ℕ)
    (he : Function.Injective e) {k : ℕ} (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭))
    (O : Set ι) [DecidablePred (· ∈ O)] (P Q : (O → Fin 𝔯) → Prop)
    (y : Fin k → ZMod 𝔭) (hD : Function.Surjective (unreadMap D O)) :
    (cond (uniformMeasure 𝔯) (observedEvent e O P)) (observedEvent e O Q ∩ affineEvent e D y) =
      ((𝔭 : ℝ≥0∞)⁻¹) ^ k * (cond (uniformMeasure 𝔯) (observedEvent e O P)) (observedEvent e O Q) := by
  rw [cond_apply (measurableSet_observedEvent e O P),
    cond_apply (measurableSet_observedEvent e O P), ← Set.inter_assoc,
    ← observedEvent_and,
    uniformMeasure_observed_inter_affine hpr e he D O (fun o => P o ∧ Q o) y hD]
  rw [observedEvent_and]
  ac_rfl

/-- The fixed transcript's requirements, as a predicate on observed digits. -/
def transcriptPredicate (v : List (Fin 𝔯)) {O : Set ι} (q : Fin v.length → O)
    (o : O → Fin 𝔯) : Prop :=
  ∀ i : Fin v.length, o (q i) = v[i.val]

/-- Once a finite adaptive transcript is fixed, its queries are fixed coordinates. -/
theorem transcriptEvent_eq_observedEvent (e : ι → ℕ) (O : Set ι)
    (π : KLBase.ScanRule 𝔯) (v : List (Fin 𝔯)) (q : Fin v.length → O)
    (hq : ∀ i, e (q i).val = π.query (v.take i.val)) :
    {X | π.transcript X v.length = v} = observedEvent e O (transcriptPredicate v q) := by
  ext X
  rw [Set.mem_setOf_eq, π.transcript_eq_iff]
  change (∀ i (hi : i < v.length), X (π.query (v.take i)) = v[i]) ↔
    ∀ i : Fin v.length, X (e (q i).val) = v[i.val]
  simp only [hq]
  exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩

/-- The finite-stage intersection identity: earlier constraints are encoded by `P`, their
coordinates and the transcript's queries lie in `O`, and the unread columns of the new
constraint have full row rank. -/
theorem cond_transcript_inter_affine [Finite ι] (hpr : 𝔭 ∣ 𝔯) (e : ι → ℕ)
    (he : Function.Injective e) {k : ℕ} (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭))
    (O : Set ι) [DecidablePred (· ∈ O)] (P : (O → Fin 𝔯) → Prop)
    (π : KLBase.ScanRule 𝔯) (v : List (Fin 𝔯)) (q : Fin v.length → O)
    (hq : ∀ i, e (q i).val = π.query (v.take i.val))
    (y : Fin k → ZMod 𝔭) (hD : Function.Surjective (unreadMap D O)) :
    (cond (uniformMeasure 𝔯) (observedEvent e O P))
        ({X | π.transcript X v.length = v} ∩ affineEvent e D y) =
      ((𝔭 : ℝ≥0∞)⁻¹) ^ k *
        (cond (uniformMeasure 𝔯) (observedEvent e O P)) {X | π.transcript X v.length = v} := by
  rw [transcriptEvent_eq_observedEvent e O π v q hq]
  exact cond_observed_inter_affine hpr e he D O P (transcriptPredicate v q) y hD

end FiniteStage

end KLGen
