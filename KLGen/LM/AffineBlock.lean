module

public import KLGen.LM.FiniteStage

/-!
# Disjoint affine blocks over `ZMod 𝔭` and finite-stage laws

An affine block is a finite support `S ⊆ ℕ` with a full-row-rank system of
linear equations over `ZMod 𝔭` on the residues of the digits in `S`. Its event
has uniform measure `𝔭^-rank`. If a scan has not yet destroyed the full row
rank of the unread columns, conditioning on a disjoint earlier background and
on the transcript cuts the probability by exactly `𝔭^-rank`.

This is the `𝔯`-ary version of `Klr.AffineBlock` and `Klr.AffineFamily`.
-/

@[expose] public section

namespace KLBase.ScanRule

variable {𝔯 : ℕ}

/-- The input positions queried along a prescribed finite transcript. -/
def queriedPositions (π : ScanRule 𝔯) (v : List (Fin 𝔯)) : Finset ℕ :=
  Finset.univ.image (fun i : Fin v.length => π.query (v.take i.val))

theorem query_mem_queriedPositions (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (i : Fin v.length) :
    π.query (v.take i.val) ∈ queriedPositions π v :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

@[simp] theorem queriedPositions_nil (π : ScanRule 𝔯) : queriedPositions π [] = ∅ := by
  simp [queriedPositions]

end KLBase.ScanRule

namespace KLGen

open MeasureTheory ProbabilityTheory KLBase AffineObservation FiniteStage
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯]



theorem inv_prime_pow_ne_zero (k : ℕ) : ((𝔭 : ℝ≥0∞)⁻¹) ^ k ≠ 0 :=
  pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 𝔭))

theorem inv_prime_pow_ne_top [Fact 𝔭.Prime] (k : ℕ) : ((𝔭 : ℝ≥0∞)⁻¹) ^ k ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Fact.out : 𝔭.Prime).ne_zero))

/-- A finite full-row-rank system of residue equations and its chosen syndrome. The
alphabet size `𝔯` is a parameter so that the event has a determined type. -/
structure AffineBlock (𝔯 𝔭 : ℕ) where
  support : Finset ℕ
  rank : ℕ
  matrix : (support → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin rank → ZMod 𝔭)
  fullRank : Function.Surjective matrix
  syndrome : Fin rank → ZMod 𝔭

namespace AffineBlock

/-- The input event satisfying a block's residue equations. -/
def event (B : AffineBlock 𝔯 𝔭) : Set (ℕ → Fin 𝔯) :=
  affineEvent (fun i : B.support => i.val) B.matrix B.syndrome

theorem measurableSet_event (B : AffineBlock 𝔯 𝔭) : MeasurableSet B.event :=
  measurableSet_affineEvent _ _ _

theorem dependsOn_event (B : AffineBlock 𝔯 𝔭) :
    DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ B.event) (B.support : Set ℕ) := by
  intro X Y h
  have hv : coordinateValues 𝔭 (fun i : B.support => i.val) X =
      coordinateValues 𝔭 (fun i : B.support => i.val) Y := by
    funext i
    simp only [coordinateValues, h i.val i.property]
  change (B.matrix (coordinateValues 𝔭 _ X) = B.syndrome) =
    (B.matrix (coordinateValues 𝔭 _ Y) = B.syndrome)
  rw [hv]

/-- The columns already read along the fixed transcript. -/
def observed (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) : Set B.support :=
  {i | i.val ∈ π.queriedPositions v}

instance (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) :
    DecidablePred (· ∈ B.observed π v) :=
  fun i => inferInstanceAs (Decidable (i.val ∈ π.queriedPositions v))

variable [Fact 𝔭.Prime]

/-- Full row rank of the columns still unread after this transcript. -/
def UnreadFullRank (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) : Prop :=
  Function.Surjective (unreadMap B.matrix (B.observed π v))

theorem unreadFullRank_nil (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) :
    B.UnreadFullRank π [] := by
  intro y
  obtain ⟨x, hx⟩ := B.fullRank y
  refine ⟨fun i => x i.val, ?_⟩
  change B.matrix (extendUnread (B.observed π []) (fun i => x i.val)) = y
  have he : extendUnread (B.observed π []) (fun i => x i.val) = x := by
    funext i
    change (if h : i ∈ B.observed π [] then 0 else x i) = x i
    simp [observed]
  rw [he, hx]

/-- Restriction from a larger finite ambient set to a block's coordinates. -/
def restrictCoordinates {S G : Finset ℕ} (h : S ⊆ G) :
    (G → ZMod 𝔭) →ₗ[ZMod 𝔭] (S → ZMod 𝔭) where
  toFun x i := x ⟨i.val, h i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extend a finite assignment by zero outside its support. -/
def extendCoordinates {S : Finset ℕ} (G : Finset ℕ) (x : S → ZMod 𝔭) : G → ZMod 𝔭 :=
  fun i => if h : i.val ∈ S then x ⟨i.val, h⟩ else 0

/-- To prove surjectivity of a remaining-column map, it suffices to lift every syndrome
through vectors vanishing on the observed coordinates. -/
theorem unreadMap_surjective_of_supported_lift {ι α : Type*} {k : ℕ}
    (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭))
    (O : Set ι) [DecidablePred (· ∈ O)] (L : α → (ι → ZMod 𝔭))
    (hzero : ∀ a, observedPart O (L a) = 0)
    (hsurj : Function.Surjective (fun a => D (L a))) :
    Function.Surjective (unreadMap D O) := by
  intro y
  obtain ⟨a, ha⟩ := hsurj y
  refine ⟨unreadPart O (L a), ?_⟩
  change D (extendUnread O (unreadPart O (L a))) = y
  have he : extendUnread O (unreadPart O (L a)) = L a := by
    funext i
    by_cases h : i ∈ O
    · have := congrFun (hzero a) ⟨i, h⟩
      simp only [observedPart, Pi.zero_apply] at this
      simp [extendUnread, h, this]
    · simp [extendUnread, unreadPart, h]
  rw [he]
  exact ha

variable [NeZero 𝔯] [hpr : Fact (𝔭 ∣ 𝔯)]

/-- An arbitrary earlier event on disjoint finite support satisfies the exact stage identity.
The full-rank hypothesis is solely about the new block's unread columns. -/
theorem finiteStage_identity_of_dependsOn (B : AffineBlock 𝔯 𝔭) (A : Set (ℕ → Fin 𝔯))
    (H : Finset ℕ) (hA : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ A) (H : Set ℕ))
    (hdis : Disjoint H B.support) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hfull : B.UnreadFullRank π v) :
    (cond (uniformMeasure 𝔯) A) ({X | π.transcript X v.length = v} ∩ B.event) =
      ((𝔭 : ℝ≥0∞)⁻¹) ^ B.rank * (cond (uniformMeasure 𝔯) A) {X | π.transcript X v.length = v} := by
  classical
  let G := H ∪ B.support ∪ π.queriedPositions v
  have hH : H ⊆ G := by intro n hn; simp [G, hn]
  have hS : B.support ⊆ G := by intro n hn; simp [G, hn]
  have hQ : π.queriedPositions v ⊆ G := by intro n hn; simp [G, hn]
  let e : G → ℕ := Subtype.val
  let O : Set G := {i | i.val ∉ B.support ∨ i.val ∈ π.queriedPositions v}
  let D := B.matrix.comp (restrictCoordinates hS)
  let L (u : {i : B.support // i ∉ B.observed π v} → ZMod 𝔭) : G → ZMod 𝔭 :=
    extendCoordinates G (extendUnread (B.observed π v) u)
  have hzero : ∀ u, observedPart O (L u) = 0 := by
    intro u
    funext i
    rcases i.property with hi | hi
    · simp [observedPart, L, extendCoordinates, hi]
    · by_cases hs : i.val.val ∈ B.support
      · simp only [observedPart, L, extendCoordinates, dite_eq_left hs]
        change (if h : (⟨i.val.val, hs⟩ : B.support) ∈ B.observed π v then 0
          else u ⟨⟨i.val.val, hs⟩, h⟩) = 0
        rw [dif_pos (show (⟨i.val.val, hs⟩ : B.support) ∈ B.observed π v from hi)]
      · simp [observedPart, L, extendCoordinates, hs]
  have hsurj : Function.Surjective (fun u => D (L u)) := by
    intro y
    obtain ⟨u, hu⟩ := hfull y
    refine ⟨u, ?_⟩
    have hrl : restrictCoordinates hS (L u) = extendUnread (B.observed π v) u := by
      funext i
      simp [restrictCoordinates, L, extendCoordinates, i.property]
    change B.matrix (restrictCoordinates hS (L u)) = y
    rw [hrl]
    exact hu
  have hD := unreadMap_surjective_of_supported_lift D O L hzero hsurj
  have hdep : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ A) (e '' O) := by
    apply hA.mono
    intro n hn
    exact ⟨⟨n, hH hn⟩, Or.inl (Finset.disjoint_left.mp hdis hn), rfl⟩
  obtain ⟨P, hP⟩ := exists_observedEvent_of_dependsOn e O A hdep
  let q : Fin v.length → O := fun i =>
    ⟨⟨π.query (v.take i.val), hQ (π.query_mem_queriedPositions v i)⟩,
      Or.inr (π.query_mem_queriedPositions v i)⟩
  have hq : ∀ i, e (q i).val = π.query (v.take i.val) := fun _ => rfl
  have hev : B.event = affineEvent (𝔯 := 𝔯) e D B.syndrome := by
    ext X
    change B.matrix (coordinateValues 𝔭 _ X) = B.syndrome ↔
      B.matrix (restrictCoordinates hS (coordinateValues 𝔭 e X)) = B.syndrome
    rfl
  have h := cond_transcript_inter_affine hpr.out e Subtype.val_injective D O P π v q hq
    B.syndrome hD
  rw [← hP] at h
  rw [hev]
  exact h

/-- The common support of finitely many earlier blocks. -/
def familySupport {κ : Type*} [Fintype κ] (B : κ → AffineBlock 𝔯 𝔭) : Finset ℕ :=
  Finset.univ.biUnion (fun k => (B k).support)

/-- The conjunction of all earlier block constraints. -/
def familyEvent {κ : Type*} (B : κ → AffineBlock 𝔯 𝔭) : Set (ℕ → Fin 𝔯) :=
  {X | ∀ k, X ∈ (B k).event}

theorem measurableSet_familyEvent {κ : Type*} [Countable κ] (B : κ → AffineBlock 𝔯 𝔭) :
    MeasurableSet (familyEvent B) := by
  have he : familyEvent B = ⋂ k, (B k).event := by
    ext X
    simp [familyEvent]
  rw [he]
  exact MeasurableSet.iInter (fun k => (B k).measurableSet_event)

theorem familyEvent_dependsOn {κ : Type*} [Fintype κ] (B : κ → AffineBlock 𝔯 𝔭) :
    DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ familyEvent B) (familySupport B : Set ℕ) := by
  intro X Y h
  apply propext
  change (∀ k, X ∈ (B k).event) ↔ (∀ k, Y ∈ (B k).event)
  have he (k : κ) : (X ∈ (B k).event) = (Y ∈ (B k).event) := by
    apply (B k).dependsOn_event
    intro n hn
    apply h n
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hn⟩
  simp_rw [he]

/-- The finite-stage law: the uniform measure conditioned on the earlier blocks. -/
noncomputable def finiteStageLaw {κ : Type*} (B : κ → AffineBlock 𝔯 𝔭) : Measure (ℕ → Fin 𝔯) :=
  cond (uniformMeasure 𝔯) (familyEvent B)

/-- The stage identity for an explicit finite family of old constraints and a new
disjoint block. It includes null transcript events without an extra case assumption. -/
theorem finiteStage_identity {κ : Type*} [Finite κ] (old : κ → AffineBlock 𝔯 𝔭)
    (B : AffineBlock 𝔯 𝔭) (hdis : ∀ k, Disjoint (old k).support B.support)
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (hfull : B.UnreadFullRank π v) :
    (finiteStageLaw old) ({X | π.transcript X v.length = v} ∩ B.event) =
      ((𝔭 : ℝ≥0∞)⁻¹) ^ B.rank * (finiteStageLaw old) {X | π.transcript X v.length = v} := by
  let _ := Fintype.ofFinite κ
  apply B.finiteStage_identity_of_dependsOn (familyEvent old) (familySupport old)
    (familyEvent_dependsOn old) _ π v hfull
  rw [Finset.disjoint_left]
  intro n hn hb
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
  exact Finset.disjoint_left.mp (hdis k) hk hb

/-- A nonnull earlier background makes the finite-stage law a probability measure. -/
theorem finiteStageLaw_isProbabilityMeasure {κ : Type*} (old : κ → AffineBlock 𝔯 𝔭)
    (h : uniformMeasure 𝔯 (familyEvent old) ≠ 0) : IsProbabilityMeasure (finiteStageLaw old) :=
  cond_isProbabilityMeasure h

/-- A full-row-rank block has exactly the expected uniform probability `𝔭^-rank`. -/
theorem uniformMeasure_event (B : AffineBlock 𝔯 𝔭) :
    uniformMeasure 𝔯 B.event = ((𝔭 : ℝ≥0∞)⁻¹) ^ B.rank := by
  have h := B.finiteStage_identity_of_dependsOn Set.univ ∅ (by
    intro X Y _
    rfl) (by simp) (monotoneScan 𝔯) [] (B.unreadFullRank_nil (monotoneScan 𝔯))
  simpa using h

theorem uniformMeasure_event_ne_zero (B : AffineBlock 𝔯 𝔭) : uniformMeasure 𝔯 B.event ≠ 0 := by
  rw [uniformMeasure_event]
  have hp : (𝔭 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top 𝔭
  exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hp)

/-- Before any new digit is read, each syndrome of a disjoint new block has its uniform mass. -/
theorem finiteStageLaw_event {κ : Type*} [Finite κ] (old : κ → AffineBlock 𝔯 𝔭)
    (B : AffineBlock 𝔯 𝔭) (hdis : ∀ k, Disjoint (old k).support B.support)
    (hold : uniformMeasure 𝔯 (familyEvent old) ≠ 0) :
    (finiteStageLaw old) B.event = ((𝔭 : ℝ≥0∞)⁻¹) ^ B.rank := by
  let _ := finiteStageLaw_isProbabilityMeasure old hold
  simpa using finiteStage_identity old B hdis (monotoneScan 𝔯) []
    (B.unreadFullRank_nil (monotoneScan 𝔯))

/-! ### Families of disjoint blocks -/

theorem uniformMeasure_finset_familyEvent {κ : Type*} (B : κ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) (J : Finset κ) :
    uniformMeasure 𝔯 {X | ∀ k ∈ J, X ∈ (B k).event} =
      ∏ k ∈ J, ((𝔭 : ℝ≥0∞)⁻¹) ^ (B k).rank := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert k J hk ih =>
    let A : Set (ℕ → Fin 𝔯) := {X | ∀ i ∈ J, X ∈ (B i).event}
    let H := J.biUnion (fun i => (B i).support)
    have hA : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ A) (H : Set ℕ) := by
      intro X Y hxy
      have he (i : κ) (hi : i ∈ J) : (X ∈ (B i).event) = (Y ∈ (B i).event) := by
        apply (B i).dependsOn_event
        intro n hn
        exact hxy n (Finset.mem_biUnion.mpr ⟨i, hi, hn⟩)
      apply propext
      constructor
      · intro hX i hi
        exact (iff_of_eq (he i hi)).mp (hX i hi)
      · intro hY i hi
        exact (iff_of_eq (he i hi)).mpr (hY i hi)
    have hd : Disjoint (B k).support H := by
      rw [Finset.disjoint_left]
      intro n hn hm
      obtain ⟨i, hi, hni⟩ := Finset.mem_biUnion.mp hm
      have hki : k ≠ i := by rintro rfl; exact hk hi
      exact Finset.disjoint_left.mp (hdis hki) hn hni
    have he : {X | ∀ i ∈ insert k J, X ∈ (B i).event} = (B k).event ∩ A := by
      ext X
      simp [A]
    rw [he, uniformMeasure_inter_of_disjoint_support (B k).event A (B k).support H
      (B k).dependsOn_event hA hd, (B k).uniformMeasure_event, Finset.prod_insert hk]
    exact congrArg (((𝔭 : ℝ≥0∞)⁻¹) ^ (B k).rank * ·) ih

/-- Exact measure of a finite family of pairwise disjoint block constraints. -/
theorem uniformMeasure_familyEvent {κ : Type*} [Fintype κ] (B : κ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) :
    uniformMeasure 𝔯 (familyEvent B) = ∏ k, ((𝔭 : ℝ≥0∞)⁻¹) ^ (B k).rank := by
  simpa [familyEvent] using uniformMeasure_finset_familyEvent B hdis Finset.univ

/-- Finite, disjoint, full-rank constraints always have a nonnull conjunction. -/
theorem uniformMeasure_familyEvent_ne_zero {κ : Type*} [Finite κ] (B : κ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) :
    uniformMeasure 𝔯 (familyEvent B) ≠ 0 := by
  let _ := Fintype.ofFinite κ
  rw [uniformMeasure_familyEvent B hdis]
  have hp : (𝔭 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top 𝔭
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hp))

theorem finiteStageLaw_isProbabilityMeasure_of_disjoint {κ : Type*} [Finite κ]
    (B : κ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) :
    IsProbabilityMeasure (finiteStageLaw B) :=
  finiteStageLaw_isProbabilityMeasure B (uniformMeasure_familyEvent_ne_zero B hdis)

/-- The new syndrome has its uniform probability under every valid previous finite stage. -/
theorem finiteStageLaw_event_of_disjoint {κ : Type*} [Finite κ] (old : κ → AffineBlock 𝔯 𝔭)
    (B : AffineBlock 𝔯 𝔭)
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support) :
    (finiteStageLaw old) B.event = ((𝔭 : ℝ≥0∞)⁻¹) ^ B.rank :=
  finiteStageLaw_event old B hnew (uniformMeasure_familyEvent_ne_zero old hold)

/-- Adding a disjoint block does not change a transcript probability while that block's
unread columns still have full row rank. Both sides are actual conditioned measures. -/
theorem nextStageLaw_transcript {κ : Type*} [Finite κ] (old : κ → AffineBlock 𝔯 𝔭)
    (B : AffineBlock 𝔯 𝔭)
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support)
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (hfull : B.UnreadFullRank π v) :
    (cond (uniformMeasure 𝔯) (familyEvent old ∩ B.event)) {X | π.transcript X v.length = v} =
      (finiteStageLaw old) {X | π.transcript X v.length = v} := by
  rw [← cond_cond_eq_cond_inter (measurableSet_familyEvent old) B.measurableSet_event]
  change (cond (finiteStageLaw old) B.event) {X | π.transcript X v.length = v} = _
  have hp : (𝔭 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top 𝔭
  have hp0 : (𝔭 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fact.out : 𝔭.Prime).ne_zero
  rw [cond_apply B.measurableSet_event, Set.inter_comm,
    finiteStage_identity old B hnew π v hfull,
    finiteStageLaw_event_of_disjoint old B hold hnew, ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr hp))
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hp0)), one_mul]

end AffineBlock

end KLGen
