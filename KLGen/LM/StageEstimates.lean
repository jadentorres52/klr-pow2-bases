module

public import KLGen.LM.BlockRandomness
public import KLGen.LM.HorizonLaw
public import Klr.StageErrorBudget
public import KLGen.LM.LateDropBound

/-!
# The stage-construction contract and the separation reduction

`StageEstimates` records the actual finite-stage estimates (6)--(9), together
with horizon avoidance, for one scan and wager function beyond an arbitrary
finite block index.  It is a proposition about supplied blocks, not an assertion
that blocks with these properties exist.

These estimates imply the actual infinite-law early and late bounds, then
almost-sure summability of all forced wagers.  If they hold for every normalized
strategy and the block solutions have the stated effective description cover,
the final separating-sequence conclusion follows. `StageConstruction` now
supplies this contract using actual pools, candidates and short descriptions.
-/

@[expose] public section

namespace KLGen

open MeasureTheory KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- The Section 5 output needed for one strategy. Stage `j + 1` includes block `j`;
the finite exceptional prefix before `J` needs no estimates. -/
structure StageEstimates (B : ℕ → (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ)
    (V : ℕ → ℕ) (H : Set (ℕ → Fin 𝔯)) (J : ℕ) : Prop where
  measurableH : MeasurableSet H
  horizon_avoidance : ∀ j, J ≤ j → ∀ v, v.length = V j →
    ∀ k, j < k → (B k).UnreadFullRank π v
  early_and_partial : ∀ j, J ≤ j →
    (∫⁻ X, ENNReal.ofReal (EarlyLateWagers.earlyWager B π w V j X)
      ∂PrefixStage.law B (j + 1)) +
      PrefixStage.law B (j + 1) (LateDropBound.partialEvent (B j) π (V j)) ≤
        4 * Klr.StageErrorBudget.error j
  first_drop_tail : ∀ j, J ≤ j →
    PrefixStage.law B (j + 1) (StoppingTranscript.rankDropTailEvent (B j) π (V j)) ≤
      2 * Klr.StageErrorBudget.error j
  high_no_drop : ∀ j, J ≤ j →
    PrefixStage.law B j (π.observationMap ⁻¹' H ∩ NoDrop.noDropEvent (B j) π) ≤
      Klr.StageErrorBudget.error j
  later_low_drop : ∀ j, J ≤ j → ∀ k, j < k →
    PrefixStage.law B (j + 1)
      (π.observationMap ⁻¹' Hᶜ ∩ LateDropBound.hasDrop (B k) π) ≤ Klr.StageErrorBudget.error k

namespace StageEstimates

variable {B : ℕ → (AffineBlock 𝔯 𝔭)} {π : (ScanRule 𝔯)} {w : List (Fin 𝔯) → ℝ}
  {V : ℕ → ℕ} {H : Set (ℕ → Fin 𝔯)} {J : ℕ}

/-- The stage hypotheses give the paper's `8e_j` late-drop bound under the actual infinite law. -/
theorem late_bound (h : StageEstimates B π w V H J)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (j : ℕ) (hj : J ≤ j) :
    BlockProduct.law B hdis (DropEvents.lateEvent B π V j) ≤ 8 * Klr.StageErrorBudget.error j := by
  have hp : PrefixStage.law B (j + 1) (LateDropBound.partialEvent (B j) π (V j)) ≤
      4 * Klr.StageErrorBudget.error j :=
    (le_add_of_nonneg_left bot_le).trans (h.early_and_partial j hj)
  calc
    _ ≤ 4 * Klr.StageErrorBudget.error j + 2 * Klr.StageErrorBudget.error j +
        Klr.StageErrorBudget.error j +
        ∑' k : {k : ℕ // j < k}, Klr.StageErrorBudget.error k.val :=
      LateDropBound.law_lateEvent_le B hdis π V j H h.measurableH
        (4 * Klr.StageErrorBudget.error j) (2 * Klr.StageErrorBudget.error j)
        (Klr.StageErrorBudget.error j) Klr.StageErrorBudget.error
        (h.horizon_avoidance j hj) hp (h.first_drop_tail j hj)
        (h.high_no_drop j hj) (h.later_low_drop j hj)
    _ = _ := by rw [Klr.StageErrorBudget.tail_error]; ring

/-- Horizon avoidance transfers the early-wager expectation to the actual infinite law. -/
theorem early_bound (h : StageEstimates B π w V H J)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (j : ℕ) (hj : J ≤ j) :
    (∫⁻ X, ENNReal.ofReal (EarlyLateWagers.earlyWager B π w V j X)
      ∂BlockProduct.law B hdis) ≤ 4 * Klr.StageErrorBudget.error j := by
  rw [HorizonLaw.lintegral_earlyWager_eq_stage B hdis π w V j (h.horizon_avoidance j hj)]
  exact (le_add_of_nonneg_right bot_le).trans (h.early_and_partial j hj)

/-- The actual Section 5 estimates imply equation (11), including all initial exceptional blocks. -/
theorem ae_summable_forcedWager (h : StageEstimates B π w V H J)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) :
    ∀ᵐ X ∂BlockProduct.law B hdis, Summable (EarlyLateWagers.forcedWager B π w X) := by
  exact EarlyLateWagers.ae_summable_forcedWager_of_bounds (BlockProduct.law B hdis) B π w V J
    (fun j => 8 * Klr.StageErrorBudget.error j) (fun j => 4 * Klr.StageErrorBudget.error j)
    (Klr.StageErrorBudget.tsum_mul_error_lt_top 8 (by norm_num))
    (Klr.StageErrorBudget.tsum_mul_error_lt_top 4 (by norm_num))
    (h.late_bound hdis) (h.early_bound hdis)

end StageEstimates

/-- Stage estimates for every normalized strategy suffice for almost-sure KL randomness.
The Borel partition and the exceptional block cutoff may depend on the strategy. -/
theorem ae_klRandom_of_stage_estimates [Fact (1 < 𝔯)] (B : ℕ → (AffineBlock 𝔯 𝔭))
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) (V : ℕ → ℕ)
    (hstage : ∀ s : (Strategy 𝔯), ∃ (H : Set (ℕ → Fin 𝔯)) (J : ℕ),
      StageEstimates B s.normalize.scan s.wager V H J) :
    ∀ᵐ X ∂BlockProduct.law B hdis, KLRandom 𝔯 X := by
  apply BlockRandomness.ae_klRandom_of_forced_summable B hdis
  intro s
  obtain ⟨H, J, h⟩ := hstage s
  simp_rw [BlockRandomness.forcedWagers_eq]
  exact h.ae_summable_forcedWager hdis

end KLGen
