module

public import KLGen.LM.StageHorizonChoiceBounds
public import KLGen.LM.StagePreHorizon
public import KLGen.LM.StagePrefixCode
public import KLGen.LM.StageSyndromeObjective
public import KLGen.LM.AffineDescription
public import KLGen.LM.FiniteStageData

/-!
# The result of one actual stage extension

The stage result contains an affine block, its reconstructed horizon, a
valid finite code and an actual short program producing that code. Its four
probability estimates refer to the actual previous and new conditional laws.
-/

@[expose] public section

noncomputable section

namespace KLGen.StageOneStep

open MeasureTheory ProbabilityTheory KLBase
open scoped BigOperators ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- The four estimates required of a new block after a fixed old prefix. -/
structure Bounds (old : ℕ → (AffineBlock 𝔯 𝔭)) (n : ℕ) (rules : List (Strategy 𝔯))
    (H : Fin rules.length → Set (ℕ → Fin 𝔯)) (error : ℚ) (C : (AffineBlock 𝔯 𝔭)) (V : ℕ) : Prop where
  early : ∀ i : Fin rules.length,
    (∫⁻ X, ENNReal.ofReal (EarlyLateWagers.earlyWager (fun _ => C)
      (rules.get i).normalize.scan (rules.get i).wager (fun _ => V) 0 X)
      ∂cond (PrefixStage.law old n) C.event) +
      cond (PrefixStage.law old n) C.event
        (LateDropBound.partialEvent C (rules.get i).normalize.scan V) ≤
        ENNReal.ofReal (4 * (error : ℝ))
  tail : ∀ i : Fin rules.length,
    cond (PrefixStage.law old n) C.event
      (StoppingTranscript.rankDropTailEvent C (rules.get i).normalize.scan V) ≤
        ENNReal.ofReal (2 * (error : ℝ))
  high : ∀ i : Fin rules.length,
    PrefixStage.law old n ((rules.get i).normalize.scan.observationMap ⁻¹' H i ∩
      NoDrop.noDropEvent C (rules.get i).normalize.scan) ≤ ENNReal.ofReal (error : ℝ)
  low : ∀ a ≤ n, ∀ i : Fin rules.length,
    PrefixStage.law old a (StagePreHorizon.lowDropInput (rules.get i) (H i) C) ≤
      ENNReal.ofReal (error : ℝ)

/-- The fully represented output of one successful stage. -/
structure Result (old : ℕ → (AffineBlock 𝔯 𝔭)) (n : ℕ) (rules : List (Strategy 𝔯))
    (H : Fin rules.length → Set (ℕ → Fin 𝔯)) (error : ℚ) (r level : ℕ) (G : List ℕ) where
  block : (AffineBlock 𝔯 𝔭)
  horizon : ℕ
  code : AffineCode.Data
  program : List Bool
  valid : AffineCode.valid 𝔭 code = true
  runs : code ∈ AffineDescription.run program
  code_rank : AffineCode.rank code = r
  block_rank : block.rank = r
  event_eq : AffineCode.event 𝔯 𝔭 code = block.event
  budget : 2 * program.length + level + 1 ≤ r
  support_subset : block.support ⊆ G.toFinset
  represented : ∃ d : FiniteStageData.BlockData, FiniteStageData.valid 𝔭 d = true ∧
    FiniteStageData.block 𝔯 𝔭 d = block ∧ FiniteStageData.pool d = G
  finite_cost : (∫ X, StageHorizonChoice.objective block
    (fun i : Fin rules.length => (rules.get i).normalize.scan)
    (fun i : Fin rules.length => StageFiniteWager.normalizedWager (rules.get i)) horizon X
    ∂cond (PrefixStage.law old n) block.event) < 4 * (error : ℝ)
  bounds : Bounds old n rules H error block horizon

/-- The input form of the low-drop event agrees with the rank-event API. -/
theorem lowDropInput_eq (s : (Strategy 𝔯)) (H : Set (ℕ → Fin 𝔯)) (C : (AffineBlock 𝔯 𝔭)) :
    StagePreHorizon.lowDropInput s H C =
      s.normalize.scan.observationMap ⁻¹' Hᶜ ∩ LateDropBound.hasDrop C s.normalize.scan := by
  simp only [StagePreHorizon.lowDropInput, Set.preimage_inter, Set.preimage_compl,
    NoDrop.observationMap_preimage_noDropTranscripts, LateDropBound.hasDrop]

/-- The input form of the high missed-pool event agrees with the horizon API. -/
theorem highMissInput_eq (s : (Strategy 𝔯)) (H : Set (ℕ → Fin 𝔯)) (G : List ℕ) :
    StagePreHorizon.highMissInput s H G =
      s.normalize.scan.observationMap ⁻¹' H ∩
        {X | 0 < PoolQuery.missedCount s.normalize.scan G.toFinset
          (s.normalize.scan.observationMap X)} := by
  ext X
  simp only [StagePreHorizon.highMissInput, Set.mem_preimage, StagePreHorizon.highPoolMiss,
    Set.mem_ofPred_eq, Set.mem_inter_iff, PoolQuery.missedCount_pos_iff, List.mem_toFinset]

/-- Changing the syndrome preserves the low-drop input event. -/
@[simp] theorem lowDropInput_withSyndrome (s : (Strategy 𝔯)) (H : Set (ℕ → Fin 𝔯))
    (C : (AffineBlock 𝔯 𝔭)) (y : Fin C.rank → ZMod 𝔭) :
    StagePreHorizon.lowDropInput s H (StageSyndrome.withSyndrome C y) =
      StagePreHorizon.lowDropInput s H C := rfl

/-- A positive-rank block with no drop must have an unread coordinate in
any containing pool. Hence its high no-drop event is covered by the same
high-miss event already bounded before horizon selection. -/
theorem high_noDrop_subset_highMiss (s : (Strategy 𝔯)) (H : Set (ℕ → Fin 𝔯))
    (C : (AffineBlock 𝔯 𝔭)) (G : List ℕ) (hCG : C.support ⊆ G.toFinset) (hr : 0 < C.rank) :
    s.normalize.scan.observationMap ⁻¹' H ∩ NoDrop.noDropEvent C s.normalize.scan ⊆
      StagePreHorizon.highMissInput s H G := by
  rw [highMissInput_eq]
  intro X hX
  refine ⟨hX.1, ?_⟩
  have hz : s.normalize.scan.observationMap X ∈
      NoDrop.noDropTranscripts C s.normalize.scan := by
    change X ∈ s.normalize.scan.observationMap ⁻¹' NoDrop.noDropTranscripts C s.normalize.scan
    rw [NoDrop.observationMap_preimage_noDropTranscripts]
    exact hX.2
  exact StageRank.noDropTranscripts_subset_missed C s.normalize.scan G.toFinset hCG hr hz

/-- The support of every concrete embedded candidate lies in the output pool. -/
theorem block_support_subset (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : SparseListSearch.Entry) (ha : SparseListSearch.GoodEntry 𝔭 G.length m r a)
    (y : Fin r → ZMod 𝔭) :
    (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y).support ⊆ G.toFinset := by
  intro p hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact List.mem_toFinset.mpr (List.get_mem _ _)

/-- The block produced by the finite syndrome minimizer. -/
def chosenBlock (rules : List (Strategy 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (hG : G.Nodup) {m r : ℕ} (a : SparseListSearch.Entry)
    (ha : SparseListSearch.GoodEntry 𝔭 G.length m r a) (V : ℕ) : (AffineBlock 𝔯 𝔭) :=
  StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha
    (SparseSearch.wordVector r (StageSyndromeObjective.chosen 𝔭 rules cs G a V))

@[simp] theorem withSyndrome_block (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : SparseListSearch.Entry) (ha : SparseListSearch.GoodEntry 𝔭 G.length m r a)
    (y z : Fin r → ZMod 𝔭) :
    StageSyndrome.withSyndrome (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y) z =
      StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha z := rfl

end KLGen.StageOneStep
