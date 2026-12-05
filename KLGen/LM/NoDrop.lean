module

public import KLGen.LM.RemainingRank
public import KLGen.LM.ScanMeasure
public import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Transcript laws restricted to no rank drop

The finite-stage KLBase.cylinder identity extends to every Borel transcript event on
the event that the new block never loses full unread rank.  The proof first
intersects cylinders with finite-horizon survival events, passes to the
decreasing intersection, and then uses uniqueness of finite measures on the
prefix-KLBase.cylinder generator of (ℕ → Fin 𝔯) space.
-/

@[expose] public section

namespace KLGen

open MeasureTheory ProbabilityTheory KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

namespace StoppingTranscript

/-- Extending a transcript only shrinks its input event. -/
theorem inputEvent_subset_of_prefix (π : (ScanRule 𝔯)) {u v : List (Fin 𝔯)} (h : u <+: v) :
    inputEvent π v ⊆ inputEvent π u := by
  intro X hX
  change π.transcript X v.length = v at hX
  change π.transcript X u.length = u
  rw [← π.transcript_take X h.length_le, hX]
  exact (List.prefix_iff_eq_take.mp h).symm

end StoppingTranscript


namespace NoDrop

open StoppingTranscript

/-- Full unread rank remains after the first `n` observations. -/
def survivalEvent (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) (n : ℕ) : Set (ℕ → Fin 𝔯) :=
  {X | B.UnreadFullRank π (π.transcript X n)}

/-- The new block never loses full unread rank along the scan. -/
def noDropEvent (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) : Set (ℕ → Fin 𝔯) :=
  {X | ∀ n, B.UnreadFullRank π (π.transcript X n)}

/-- The event `T = ∞`, viewed as a Borel set of infinite answer transcripts. -/
def noDropTranscripts (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) : Set (ℕ → Fin 𝔯) :=
  {Y | ∀ n, B.UnreadFullRank π (inputPrefix Y n)}

theorem measurableSet_noDropTranscripts (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) :
    MeasurableSet (noDropTranscripts B π) := by
  change MeasurableSet {Y | ∀ n, B.UnreadFullRank π (inputPrefix Y n)}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun n => measurableSet_prefix_event (B.UnreadFullRank π) n)

theorem observationMap_preimage_noDropTranscripts (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) :
    π.observationMap ⁻¹' noDropTranscripts B π = noDropEvent B π := by
  ext X
  simp only [Set.mem_preimage, noDropTranscripts, noDropEvent, Set.mem_ofPred_eq,
    π.inputPrefix_observationMap]

theorem survivalEvent_antitone (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) :
    Antitone (survivalEvent B π) := by
  intro m n h X hX
  apply (B.unreadFullRank_iff_remainingRank π _).mpr
  apply le_antisymm (B.remainingRank_le π _)
  rw [← (B.unreadFullRank_iff_remainingRank π _).mp hX]
  exact B.remainingRank_transcript_antitone π X h

/-- Fixed-length extensions which retain full unread rank. -/
def survivingExtensions (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) (v : List (Fin 𝔯)) (n : ℕ) :
    Set (List (Fin 𝔯)) :=
  {w | w.length = n ∧ v <+: w ∧ B.UnreadFullRank π w}

theorem survivingExtensions_prefixFree (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯))
    (v : List (Fin 𝔯)) (n : ℕ) : PrefixFree (survivingExtensions B π v n) := by
  intro u w hu hw h
  exact h.eq_of_length (hu.1.trans hw.1.symm)

/-- A transcript KLBase.cylinder intersected with finite survival is a disjoint union of
full-rank extensions at that horizon. -/
theorem inputEvent_inter_survival_eq_union (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯))
    (v : List (Fin 𝔯)) (n : ℕ) (hn : v.length ≤ n) :
    inputEvent π v ∩ survivalEvent B π n =
      unionEvent π (survivingExtensions B π v n) := by
  ext X
  constructor
  · rintro ⟨hv, hfull⟩
    change π.transcript X v.length = v at hv
    have hw : π.transcript X n ∈ survivingExtensions B π v n := by
      refine ⟨π.length_transcript X n, ?_, hfull⟩
      simpa only [hv] using π.transcript_prefix X hn
    apply Set.mem_iUnion.mpr
    refine ⟨⟨π.transcript X n, hw⟩, ?_⟩
    change π.transcript X (π.transcript X n).length = π.transcript X n
    rw [π.length_transcript]
  · intro h
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
    refine ⟨inputEvent_subset_of_prefix π w.property.2.1 hw, ?_⟩
    change π.transcript X w.val.length = w.val at hw
    rw [w.property.1] at hw
    change B.UnreadFullRank π (π.transcript X n)
    rw [hw]
    exact w.property.2.2

theorem measurableSet_survivalEvent (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) (n : ℕ) :
    MeasurableSet (survivalEvent B π n) := by
  have h := inputEvent_inter_survival_eq_union B π [] n (by simp)
  have he : inputEvent π [] = Set.univ := by
    ext X
    simp [inputEvent]
  rw [he, Set.univ_inter] at h
  rw [h]
  exact measurableSet_unionEvent π _

theorem noDropEvent_eq_iInter (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) :
    noDropEvent B π = ⋂ n, survivalEvent B π n := by
  ext X
  simp [noDropEvent, survivalEvent]

theorem measurableSet_noDropEvent (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) :
    MeasurableSet (noDropEvent B π) := by
  rw [noDropEvent_eq_iInter]
  exact MeasurableSet.iInter (measurableSet_survivalEvent B π)

/-- No loss of full rank is exactly the absence of every finite strict rank decrease. -/
theorem mem_noDropEvent_iff_no_strict_rank_drop (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯))
    (X : (ℕ → Fin 𝔯)) :
    X ∈ noDropEvent B π ↔
      ∀ n, ¬B.remainingRank π (π.transcript X (n + 1)) <
        B.remainingRank π (π.transcript X n) := by
  constructor
  · intro h n
    rw [(B.unreadFullRank_iff_remainingRank π _).mp (h (n + 1)),
      (B.unreadFullRank_iff_remainingRank π _).mp (h n)]
    exact lt_irrefl _
  · intro h n
    exact (B.unreadFullRank_iff_remainingRank π _).mpr
      (B.remainingRank_eq_rank_of_no_drop π X n (fun k _ => h k))

/-- This is the event `T = ∞`: no finite first rank drop occurs. -/
theorem noDropEvent_eq_compl_rankDropTailEvent (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) :
    noDropEvent B π = (rankDropTailEvent B π 0)ᶜ := by
  classical
  rw [← unionEvent_rankDropTriggerTail]
  have htail : firstTriggerTail (rankDropTrigger B π) 0 =
      firstTrigger (rankDropTrigger B π) := by
    ext v
    simp [firstTriggerTail]
  rw [htail]
  ext X
  change (∀ n, B.UnreadFullRank π (π.transcript X n)) ↔
    X ∉ unionEvent π (firstTrigger (rankDropTrigger B π))
  rw [mem_unionEvent_firstTrigger_iff]
  constructor
  · intro h ⟨n, hn⟩
    exact ((rankDropTrigger_transcript_iff B π X n).mp hn).2 (h (n + 1))
  · intro h n
    induction n with
    | zero => simpa using B.unreadFullRank_nil π
    | succ n ih =>
      by_contra hbad
      exact h ⟨n, (rankDropTrigger_transcript_iff B π X n).mpr ⟨ih, hbad⟩⟩

/-- The actual old and new stage laws agree on every finite-horizon surviving KLBase.cylinder. -/
theorem nextStage_inputEvent_inter_survival {κ : Type*} [Finite κ]
    (old : κ → (AffineBlock 𝔯 𝔭)) (B : (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support)
    (π : (ScanRule 𝔯)) (v : List (Fin 𝔯)) (n : ℕ) (hn : v.length ≤ n) :
    (cond (uniformMeasure 𝔯) (AffineBlock.familyEvent old ∩ B.event))
        (inputEvent π v ∩ survivalEvent B π n) =
      (AffineBlock.finiteStageLaw old) (inputEvent π v ∩ survivalEvent B π n) := by
  rw [inputEvent_inter_survival_eq_union B π v n hn]
  exact nextStage_unionEvent old B hold hnew π
    (survivingExtensions_prefixFree B π v n) (fun _ hw => hw.2.2)

/-- The no-drop part of a KLBase.cylinder is the decreasing limit of its surviving refinements. -/
theorem inputEvent_inter_noDrop_eq_iInter (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) (v : List (Fin 𝔯)) :
    inputEvent π v ∩ noDropEvent B π =
      ⋂ n, inputEvent π v ∩ survivalEvent B π (n + v.length) := by
  ext X
  constructor
  · rintro ⟨hv, hfull⟩
    exact Set.mem_iInter.mpr (fun n => ⟨hv, hfull _⟩)
  · intro h
    have h' := Set.mem_iInter.mp h
    refine ⟨(h' 0).1, ?_⟩
    intro n
    exact survivalEvent_antitone B π (Nat.le_add_right n v.length) (h' n).2

/-- Continuity from above extends the finite-stage identity to each no-drop KLBase.cylinder. -/
theorem nextStage_inputEvent_inter_noDrop {κ : Type*} [Finite κ]
    (old : κ → (AffineBlock 𝔯 𝔭)) (B : (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support)
    (π : (ScanRule 𝔯)) (v : List (Fin 𝔯)) :
    (cond (uniformMeasure 𝔯) (AffineBlock.familyEvent old ∩ B.event))
        (inputEvent π v ∩ noDropEvent B π) =
      (AffineBlock.finiteStageLaw old) (inputEvent π v ∩ noDropEvent B π) := by
  have ha : Antitone (fun n => inputEvent π v ∩ survivalEvent B π (n + v.length)) := by
    intro m n h X hX
    exact ⟨hX.1, survivalEvent_antitone B π (Nat.add_le_add_right h _) hX.2⟩
  have hm (n : ℕ) : MeasurableSet (inputEvent π v ∩ survivalEvent B π (n + v.length)) :=
    (measurableSet_inputEvent π v).inter (measurableSet_survivalEvent B π _)
  let : IsFiniteMeasure (AffineBlock.finiteStageLaw old) := by
    unfold AffineBlock.finiteStageLaw
    infer_instance
  rw [inputEvent_inter_noDrop_eq_iInter,
    ha.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩,
    ha.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact iInf_congr fun n => nextStage_inputEvent_inter_survival old B hold hnew π v
    (n + v.length) (Nat.le_add_left _ _)

/-- Push forward the actual input measure after restricting it to inputs with no rank drop. -/
noncomputable def restrictedTranscriptLaw (μ : Measure (ℕ → Fin 𝔯)) (B : (AffineBlock 𝔯 𝔭))
    (π : (ScanRule 𝔯)) : Measure (ℕ → Fin 𝔯) :=
  (μ.restrict (noDropEvent B π)).map π.observationMap

instance (μ : Measure (ℕ → Fin 𝔯)) [IsFiniteMeasure μ] (B : (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) :
    IsFiniteMeasure (restrictedTranscriptLaw μ B π) := by
  unfold restrictedTranscriptLaw
  infer_instance

/-- The no-drop restriction can equivalently be taken after pushing forward to transcripts. -/
theorem restrictedTranscriptLaw_eq_restrict_map (μ : Measure (ℕ → Fin 𝔯)) (B : (AffineBlock 𝔯 𝔭))
    (π : (ScanRule 𝔯)) :
    restrictedTranscriptLaw μ B π =
      (μ.map π.observationMap).restrict (noDropTranscripts B π) := by
  rw [Measure.restrict_map π.measurable_observationMap (measurableSet_noDropTranscripts B π),
    observationMap_preimage_noDropTranscripts]
  rfl

theorem restrictedTranscriptLaw_apply (μ : Measure (ℕ → Fin 𝔯)) (B : (AffineBlock 𝔯 𝔭))
    (π : (ScanRule 𝔯)) {F : Set (ℕ → Fin 𝔯)} (hF : MeasurableSet F) :
    restrictedTranscriptLaw μ B π F = μ (π.observationMap ⁻¹' F ∩ noDropEvent B π) := by
  rw [restrictedTranscriptLaw, Measure.map_apply π.measurable_observationMap hF,
    Measure.restrict_apply (π.measurable_observationMap hF)]

/-- Equality of the two finite-stage transcript measures restricted to `T = ∞`.
The identity on cylinders is derived from the block rank condition, not assumed. -/
theorem nextStage_restrictedTranscriptLaw {κ : Type*} [Finite κ]
    (old : κ → (AffineBlock 𝔯 𝔭)) (B : (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support) (π : (ScanRule 𝔯)) :
    restrictedTranscriptLaw (cond (uniformMeasure 𝔯) (AffineBlock.familyEvent old ∩ B.event)) B π =
      restrictedTranscriptLaw (AffineBlock.finiteStageLaw old) B π := by
  apply measure_eq_of_cylinders
  intro v
  rw [restrictedTranscriptLaw_apply _ _ _ (measurableSet_cylinder v),
    restrictedTranscriptLaw_apply _ _ _ (measurableSet_cylinder v),
    π.observationMap_preimage_cylinder]
  exact nextStage_inputEvent_inter_noDrop old B hold hnew π v

/-- The Section 6 no-drop identity as equality of restrictions of the two actual
infinite transcript laws. -/
theorem nextStage_map_restrict_noDrop {κ : Type*} [Finite κ]
    (old : κ → (AffineBlock 𝔯 𝔭)) (B : (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support) (π : (ScanRule 𝔯)) :
    ((cond (uniformMeasure 𝔯) (AffineBlock.familyEvent old ∩ B.event)).map π.observationMap).restrict
        (noDropTranscripts B π) =
      ((AffineBlock.finiteStageLaw old).map π.observationMap).restrict (noDropTranscripts B π) := by
  rw [← restrictedTranscriptLaw_eq_restrict_map, ← restrictedTranscriptLaw_eq_restrict_map]
  exact nextStage_restrictedTranscriptLaw old B hold hnew π

/-- For every Borel transcript event `F`, the old and new stage laws give the same mass
to `F ∩ {T = ∞}`, interpreted through the actual infinite transcript map. -/
theorem nextStage_noDrop_borel {κ : Type*} [Finite κ]
    (old : κ → (AffineBlock 𝔯 𝔭)) (B : (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support) (π : (ScanRule 𝔯))
    {F : Set (ℕ → Fin 𝔯)} (hF : MeasurableSet F) :
    (cond (uniformMeasure 𝔯) (AffineBlock.familyEvent old ∩ B.event))
        (π.observationMap ⁻¹' F ∩ noDropEvent B π) =
      (AffineBlock.finiteStageLaw old) (π.observationMap ⁻¹' F ∩ noDropEvent B π) := by
  have h := congrArg (fun μ : Measure (ℕ → Fin 𝔯) => μ F)
    (nextStage_restrictedTranscriptLaw old B hold hnew π)
  simpa only [restrictedTranscriptLaw_apply _ _ _ hF] using h

end NoDrop

end KLGen
