module

public import KLGen.LM.AffineAnswerAlgebra
public import KLGen.LM.AffineAnswerMeasure

/-!
# Fair and forced next answers after arbitrary rank loss, over `Fin 𝔯`

The conditioning event contains a finite family of old block equations, one
disjoint block, and an actual adaptive transcript. No full-unread-rank
assumption is made. A kernel translation of residues proves that the next
residue is uniform when the queried column is redundant; otherwise all
compatible inputs agree on the next residue. In both cases same-residue swaps
at the queried coordinate make the digit uniform within its residue class.

The statements are mass identities for the uniform measure, valid also for
null histories.
-/

@[expose] public section

namespace KLBase.ScanRule

variable {𝔯 : ℕ}

open KLGen KLGen.StoppingTranscript

/-- The next query has not already appeared in the prescribed transcript. -/
theorem query_not_mem_queriedPositions (π : ScanRule 𝔯) (v : List (Fin 𝔯)) :
    π.query v ∉ π.queriedPositions v := by
  intro h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
  exact π.fresh v i.val i.isLt hi

/-- The query chosen from `v` is the only position added by its next answer. -/
theorem queriedPositions_snoc (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (b : Fin 𝔯) :
    π.queriedPositions (v ++ [b]) = insert (π.query v) (π.queriedPositions v) := by
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hq
    have hlen : i.val ≤ v.length := by simpa [Nat.lt_succ_iff] using i.isLt
    rcases lt_or_eq_of_le hlen with hlt | heq
    · apply Finset.mem_insert_of_mem
      refine Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, ?_⟩
      simpa only [List.take_append_of_le_length hlt.le] using hi
    · apply Finset.mem_insert.mpr
      left
      simpa [heq] using hi.symm
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · refine Finset.mem_image.mpr ⟨⟨v.length, by simp⟩, Finset.mem_univ _, ?_⟩
      simp
    · exact π.queriedPositions_mono (List.prefix_append v [b]) hq

/-- A prescribed transcript depends exactly on its finitely many queried coordinates. -/
theorem dependsOn_inputEvent (π : ScanRule 𝔯) (v : List (Fin 𝔯)) :
    DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ inputEvent π v) (π.queriedPositions v : Set ℕ) := by
  intro X Y hxy
  apply propext
  change π.transcript X v.length = v ↔ π.transcript Y v.length = v
  rw [π.transcript_eq_iff, π.transcript_eq_iff]
  constructor <;> intro h i hi
  · rw [← hxy _ (π.query_mem_queriedPositions v ⟨i, hi⟩)]
    exact h i hi
  · rw [hxy _ (π.query_mem_queriedPositions v ⟨i, hi⟩)]
    exact h i hi

/-- Inputs realizing the same transcript agree at every position it queried. -/
theorem inputEvent_agree (π : ScanRule 𝔯) (v : List (Fin 𝔯)) {X Y : ℕ → Fin 𝔯}
    (hX : X ∈ inputEvent π v) (hY : Y ∈ inputEvent π v)
    {q : ℕ} (hq : q ∈ π.queriedPositions v) : X q = Y q := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
  exact ((π.transcript_eq_iff X v).mp hX i.val i.isLt).trans
    ((π.transcript_eq_iff Y v).mp hY i.val i.isLt).symm

end KLBase.ScanRule

namespace KLGen

open MeasureTheory ProbabilityTheory KLBase AffineObservation FiniteStage StoppingTranscript
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime] [hpr : Fact (𝔭 ∣ 𝔯)]

namespace AffineBlock

/-- Within this block, the next query adds its column to the observed set. -/
theorem observed_snoc (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hq : π.query v ∈ B.support) (b : Fin 𝔯) :
    B.observed π (v ++ [b]) = insert ⟨π.query v, hq⟩ (B.observed π v) := by
  ext i
  simp [observed, π.queriedPositions_snoc, Subtype.ext_iff]

/-- The numerical rank after the next query is chosen before its answer is known. -/
theorem remainingRank_snoc_answer_independent (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯)
    (v : List (Fin 𝔯)) (b c : Fin 𝔯) :
    B.remainingRank π (v ++ [b]) = B.remainingRank π (v ++ [c]) := by
  apply congrArg (fun S : Submodule (ZMod 𝔭) (Fin B.rank → ZMod 𝔭) =>
    Module.finrank (ZMod 𝔭) S)
  apply AffineAnswer.unreadMap_range_congr
  simp only [observed, queriedPositions_append_singleton_eq π v b c]

/-- Numerical remaining rank after the next query, expressed by deleting its column. -/
theorem remainingRank_snoc_eq (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hq : π.query v ∈ B.support) (b : Fin 𝔯) :
    B.remainingRank π (v ++ [b]) = Module.finrank (ZMod 𝔭)
      (LinearMap.range (unreadMap B.matrix (insert ⟨π.query v, hq⟩ (B.observed π v)))) := by
  exact congrArg (fun S : Submodule (ZMod 𝔭) (Fin B.rank → ZMod 𝔭) =>
    Module.finrank (ZMod 𝔭) S)
    (AffineAnswer.unreadMap_range_congr B.matrix (B.observed_snoc π v hq b))

/-- The adaptive numerical rank-drop criterion, at any current remaining rank. -/
theorem rank_drop_iff_nextColumn_not_mem (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯)
    (v : List (Fin 𝔯)) (hq : π.query v ∈ B.support) :
    B.remainingRank π (v ++ [0]) < B.remainingRank π v ↔
      AffineAnswer.column B.matrix ⟨π.query v, hq⟩ ∉
        LinearMap.range (unreadMap B.matrix (insert ⟨π.query v, hq⟩ (B.observed π v))) := by
  rw [B.remainingRank_snoc_eq π v hq 0]
  exact AffineAnswer.rank_drop_iff_column_not_mem B.matrix (B.observed π v)
    ⟨π.query v, hq⟩ (π.query_not_mem_queriedPositions v)

end AffineBlock

namespace AffineAnswer

/-- Earlier equations, the current block equations, and the observed adaptive transcript. -/
def history {κ : Type*} (old : κ → AffineBlock 𝔯 𝔭) (B : AffineBlock 𝔯 𝔭)
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) : Set (ℕ → Fin 𝔯) :=
  (AffineBlock.familyEvent old ∩ B.event) ∩ inputEvent π v

theorem measurableSet_history {κ : Type*} [Countable κ] (old : κ → AffineBlock 𝔯 𝔭)
    (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) :
    MeasurableSet (history old B π v) :=
  ((AffineBlock.measurableSet_familyEvent old).inter B.measurableSet_event).inter
    (measurableSet_inputEvent π v)

/-- Extend a vector on the block by zero on all other input positions. -/
def blockVector (B : AffineBlock 𝔯 𝔭) (k : B.support → ZMod 𝔭) (n : ℕ) : ZMod 𝔭 :=
  if h : n ∈ B.support then k ⟨n, h⟩ else 0

@[simp] theorem blockVector_apply (B : AffineBlock 𝔯 𝔭) (k : B.support → ZMod 𝔭)
    (i : B.support) : blockVector B k i.val = k i := by
  simp [blockVector, i.property]

theorem coordinateValues_translate_blockVector (B : AffineBlock 𝔯 𝔭)
    (k : B.support → ZMod 𝔭) (X : ℕ → Fin 𝔯) :
    coordinateValues 𝔭 (fun i : B.support => i.val) (translate hpr.out (blockVector B k) X) =
      coordinateValues 𝔭 (fun i : B.support => i.val) X + k := by
  funext i
  simp [coordinateValues, res_translate]

theorem blockVector_eq_zero_on_queries (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯)
    (v : List (Fin 𝔯)) (k : B.support → ZMod 𝔭) (hk : observedPart (B.observed π v) k = 0) :
    ∀ n ∈ π.queriedPositions v, blockVector B k n = 0 := by
  intro n hn
  by_cases hs : n ∈ B.support
  · have hki : k ⟨n, hs⟩ = 0 := congrFun hk ⟨⟨n, hs⟩, hn⟩
    simpa [blockVector, hs] using hki
  · simp [blockVector, hs]

/-- An unread kernel vector preserves the entire compatible-history event. -/
theorem translate_mem_history {κ : Type*} (old : κ → AffineBlock 𝔯 𝔭) (B : AffineBlock 𝔯 𝔭)
    (hdis : ∀ j, Disjoint (old j).support B.support) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (k : B.support → ZMod 𝔭) (hkO : observedPart (B.observed π v) k = 0)
    (hkD : B.matrix k = 0) (X : ℕ → Fin 𝔯) :
    translate hpr.out (blockVector B k) X ∈ history old B π v ↔ X ∈ history old B π v := by
  have hold : translate hpr.out (blockVector B k) X ∈ AffineBlock.familyEvent old ↔
      X ∈ AffineBlock.familyEvent old := by
    apply forall_congr'
    intro j
    apply translate_mem_of_dependsOn hpr.out (old j).event (old j).support
      (old j).dependsOn_event
    intro n hn
    simp [blockVector, Finset.disjoint_left.mp (hdis j) hn]
  have hblock : translate hpr.out (blockVector B k) X ∈ B.event ↔ X ∈ B.event := by
    change B.matrix (coordinateValues 𝔭 _ (translate hpr.out (blockVector B k) X)) =
      B.syndrome ↔ _
    rw [coordinateValues_translate_blockVector, map_add, hkD, add_zero]
    rfl
  have htrans := translate_mem_of_dependsOn hpr.out (inputEvent π v) (π.queriedPositions v)
    (π.dependsOn_inputEvent v) (blockVector B k) (blockVector_eq_zero_on_queries B π v k hkO) X
  exact and_congr (and_congr hold hblock) htrans

/-- An event depending only on residues of some coordinates and digits of other
coordinates is invariant under same-residue swaps at a coordinate whose digit it ignores. -/
theorem swapAt_mem_of_res (H : Set (ℕ → Fin 𝔯)) (q : ℕ) (e e' : Fin 𝔯)
    (hres : res 𝔭 e = res 𝔭 e')
    (hH : ∀ X Y : ℕ → Fin 𝔯, (∀ n, n ≠ q → X n = Y n) → res 𝔭 (X q) = res 𝔭 (Y q) →
      (X ∈ H ↔ Y ∈ H)) (X : ℕ → Fin 𝔯) :
    swapAt q e e' X ∈ H ↔ X ∈ H := by
  apply hH
  · intro n hn
    simp [swapAt, hn]
  · simp only [swapAt, ↓reduceIte]
    by_cases h1 : X q = e
    · rw [h1, Equiv.swap_apply_left, hres]
    · by_cases h2 : X q = e'
      · rw [h2, Equiv.swap_apply_right, hres]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Block events depend only on residues. -/
theorem event_iff_of_res_eq (B : AffineBlock 𝔯 𝔭) (X Y : ℕ → Fin 𝔯)
    (h : ∀ n, res 𝔭 (X n) = res 𝔭 (Y n)) : X ∈ B.event ↔ Y ∈ B.event := by
  have hv : coordinateValues 𝔭 (fun i : B.support => i.val) X =
      coordinateValues 𝔭 (fun i : B.support => i.val) Y := by
    funext i
    exact h i.val
  change B.matrix (coordinateValues 𝔭 _ X) = B.syndrome ↔
    B.matrix (coordinateValues 𝔭 _ Y) = B.syndrome
  rw [hv]

/-- A same-residue swap at the next query preserves the compatible history. -/
theorem swapAt_mem_history {κ : Type*} (old : κ → AffineBlock 𝔯 𝔭) (B : AffineBlock 𝔯 𝔭)
    (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (e e' : Fin 𝔯) (hres : res 𝔭 e = res 𝔭 e')
    (X : ℕ → Fin 𝔯) :
    swapAt (π.query v) e e' X ∈ history old B π v ↔ X ∈ history old B π v := by
  apply swapAt_mem_of_res _ _ e e' hres
  intro X Y hXY hq
  have hres_all : ∀ n, res 𝔭 (X n) = res 𝔭 (Y n) := by
    intro n
    by_cases hn : n = π.query v
    · subst hn; exact hq
    · rw [hXY n hn]
  have hold : X ∈ AffineBlock.familyEvent old ↔ Y ∈ AffineBlock.familyEvent old :=
    forall_congr' fun j => event_iff_of_res_eq (old j) X Y hres_all
  have hblock := event_iff_of_res_eq B X Y hres_all
  have htrans : X ∈ inputEvent π v ↔ Y ∈ inputEvent π v := by
    apply iff_of_eq
    apply π.dependsOn_inputEvent v
    intro n hn
    apply hXY n
    intro h
    subst h
    exact π.query_not_mem_queriedPositions v hn
  exact and_congr (and_congr hold hblock) htrans

/-- Digits of the same residue at the next query always have equal mass. -/
theorem mass_next_digit_class {κ : Type*} [Countable κ] (old : κ → AffineBlock 𝔯 𝔭)
    (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (e e' : Fin 𝔯)
    (hres : res 𝔭 e = res 𝔭 e') :
    uniformMeasure 𝔯 (history old B π v ∩ digitEvent (π.query v) e) =
      uniformMeasure 𝔯 (history old B π v ∩ digitEvent (π.query v) e') :=
  mass_digit_eq_of_swap _ (measurableSet_history old B π v) _ e e'
    (swapAt_mem_history old B π v e e' hres)

/-- A redundant queried column gives a uniform next digit, regardless of how much row rank
has already been lost. -/
theorem mass_next_digit_of_column_mem {κ : Type*} [Countable κ]
    (old : κ → AffineBlock 𝔯 𝔭) (B : AffineBlock 𝔯 𝔭)
    (hdis : ∀ j, Disjoint (old j).support B.support) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hq : π.query v ∈ B.support)
    (hc : column B.matrix ⟨π.query v, hq⟩ ∈
      LinearMap.range (unreadMap B.matrix (insert ⟨π.query v, hq⟩ (B.observed π v))))
    (e : Fin 𝔯) :
    uniformMeasure 𝔯 (history old B π v ∩ digitEvent (π.query v) e) =
      ((𝔯 : ℝ≥0∞)⁻¹) * uniformMeasure 𝔯 (history old B π v) := by
  obtain ⟨k, hkO, hkD, hkq⟩ := (column_mem_iff_kernel_vector B.matrix (B.observed π v)
    ⟨π.query v, hq⟩ (π.query_not_mem_queriedPositions v)).mp hc
  apply mass_digit_eq_inv hpr.out _ (measurableSet_history old B π v) _ _ _ e
  · intro a
    refine ⟨blockVector B (a • k), ?_, translate_mem_history old B hdis π v (a • k) ?_ ?_⟩
    · simp [blockVector, hq, hkq]
    · rw [show observedPart (B.observed π v) (a • k) = a • observedPart (B.observed π v) k
        from rfl, hkO, smul_zero]
    · rw [map_smul, hkD, smul_zero]
  · intro e₁ e₂ hres
    exact swapAt_mem_history old B π v e₁ e₂ hres

/-- The next digit is uniform whenever this query does not strictly decrease the
block's current numerical remaining rank. -/
theorem mass_next_digit_of_no_rank_drop {κ : Type*} [Countable κ]
    (old : κ → AffineBlock 𝔯 𝔭) (B : AffineBlock 𝔯 𝔭)
    (hdis : ∀ j, Disjoint (old j).support B.support) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hq : π.query v ∈ B.support)
    (hnodrop : ¬B.remainingRank π (v ++ [0]) < B.remainingRank π v) (e : Fin 𝔯) :
    uniformMeasure 𝔯 (history old B π v ∩ digitEvent (π.query v) e) =
      ((𝔯 : ℝ≥0∞)⁻¹) * uniformMeasure 𝔯 (history old B π v) := by
  apply mass_next_digit_of_column_mem old B hdis π v hq _ e
  by_contra hc
  exact hnodrop ((B.rank_drop_iff_nextColumn_not_mem π v hq).mpr hc)

/-- At a rank drop, every two inputs satisfying the equations and the fixed transcript
give the same next residue. -/
theorem next_residues_eq_of_rank_drop {κ : Type*} (old : κ → AffineBlock 𝔯 𝔭)
    (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (hq : π.query v ∈ B.support)
    (hdrop : B.remainingRank π (v ++ [0]) < B.remainingRank π v)
    {X Y : ℕ → Fin 𝔯} (hX : X ∈ history old B π v) (hY : Y ∈ history old B π v) :
    res 𝔭 (X (π.query v)) = res 𝔭 (Y (π.query v)) := by
  apply answer_eq_of_column_not_mem B.matrix (B.observed π v) ⟨π.query v, hq⟩
    (π.query_not_mem_queriedPositions v)
    ((B.rank_drop_iff_nextColumn_not_mem π v hq).mp hdrop)
    (x := coordinateValues 𝔭 (fun i : B.support => i.val) X)
    (y := coordinateValues 𝔭 (fun i : B.support => i.val) Y)
  · funext i
    change res 𝔭 (X i.val.val) = res 𝔭 (Y i.val.val)
    rw [π.inputEvent_agree v hX.2 hY.2 i.property]
  · exact hX.1.2.trans hY.1.2.symm

/-- At a rank drop, the history forces one residue; the digits of that residue share the
mass equally and the other digits have mass zero. -/
theorem mass_next_digit_of_rank_drop {κ : Type*} [Countable κ]
    (old : κ → AffineBlock 𝔯 𝔭) (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hq : π.query v ∈ B.support)
    (hdrop : B.remainingRank π (v ++ [0]) < B.remainingRank π v) :
    ∃ s : ZMod 𝔭, ∀ e : Fin 𝔯,
      uniformMeasure 𝔯 (history old B π v ∩ digitEvent (π.query v) e) =
        if res 𝔭 e = s then ((𝔭 : ℝ≥0∞) / 𝔯) * uniformMeasure 𝔯 (history old B π v) else 0 := by
  by_cases hne : (history old B π v).Nonempty
  · obtain ⟨X, hX⟩ := hne
    refine ⟨res 𝔭 (X (π.query v)), fun e => ?_⟩
    apply mass_digit_of_forced hpr.out _ (measurableSet_history old B π v)
    · intro Y hY
      exact next_residues_eq_of_rank_drop old B π v hq hdrop hY hX
    · intro e₁ e₂ hres
      exact swapAt_mem_history old B π v e₁ e₂ hres
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, fun e => ?_⟩
    simp [hne]

/-- A fresh query outside every conditioned block gives a uniform next digit. -/
theorem mass_next_digit_of_free {κ : Type*} [Countable κ]
    (old : κ → AffineBlock 𝔯 𝔭) (B : AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) (v : List (Fin 𝔯))
    (hqB : π.query v ∉ B.support) (hqold : ∀ j, π.query v ∉ (old j).support) (e : Fin 𝔯) :
    uniformMeasure 𝔯 (history old B π v ∩ digitEvent (π.query v) e) =
      ((𝔯 : ℝ≥0∞)⁻¹) * uniformMeasure 𝔯 (history old B π v) := by
  have hz (a : ZMod 𝔭) (S : Finset ℕ) (hq : π.query v ∉ S) :
      ∀ n ∈ S, (Pi.single (π.query v) a : ℕ → ZMod 𝔭) n = 0 := by
    intro n hn
    have hne : n ≠ π.query v := by intro h; exact hq (h ▸ hn)
    simp [hne]
  apply mass_digit_eq_inv hpr.out _ (measurableSet_history old B π v) _ _ _ e
  · intro a
    refine ⟨Pi.single (π.query v) a, by simp, fun X => ?_⟩
    have hold : translate hpr.out (Pi.single (π.query v) a) X ∈ AffineBlock.familyEvent old ↔
        X ∈ AffineBlock.familyEvent old := by
      apply forall_congr'
      intro j
      exact translate_mem_of_dependsOn hpr.out (old j).event (old j).support
        (old j).dependsOn_event _ (hz a _ (hqold j)) X
    exact and_congr (and_congr hold
      (translate_mem_of_dependsOn hpr.out B.event B.support B.dependsOn_event _
        (hz a _ hqB) X))
      (translate_mem_of_dependsOn hpr.out (inputEvent π v) (π.queriedPositions v)
        (π.dependsOn_inputEvent v) _ (hz a _ (π.query_not_mem_queriedPositions v)) X)
  · intro e₁ e₂ hres
    exact swapAt_mem_history old B π v e₁ e₂ hres

end AffineAnswer

end KLGen
