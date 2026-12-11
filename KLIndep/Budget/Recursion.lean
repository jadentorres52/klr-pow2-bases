module

public import KLIndep.Budget.Construction

/-!
# Dependent stage recursion keeping the `K|p|` description

A copy of `KLGen.ConfinedStageRecursion` whose selected extensions also carry the `K|p|`
description of `KLGen.ConfinedStageConstruction.DescK`. The property is part of the selected
structure before classical choice is applied, so it survives the choice of the diagonal blocks.
All proofs are those of `KLGen.ConfinedStageRecursion`.
-/

@[expose] public section

noncomputable section

namespace KLGen.ConfinedStageRecursionK

open MeasureTheory ProbabilityTheory StageRecursion KLBase ConfinedStageConstruction
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- A selected actual extension of one finite history, with the `K` description. -/
structure Chosen (K : ℕ) (s : ℕ → (Strategy 𝔯)) (H : ℕ → Set (ℕ → Fin 𝔯))
    (A : ℕ → ℕ → Prop) {n : ℕ} (h : History 𝔯 𝔭 n) where
  block : (AffineBlock 𝔯 𝔭)
  horizon : ℕ
  specification : Step s H h.blocks n (h.cutoff s)
    (Klr.StageErrorBudget.rational n) block horizon
  confined : ∀ p ∈ block.support, A n p
  descK : DescK 𝔯 K n block

variable (K : ℕ) (s : ℕ → (Strategy 𝔯)) (H : ℕ → Set (ℕ → Fin 𝔯))
  (A : ℕ → ℕ → Prop)
  (hstep : ∀ (old : ℕ → (AffineBlock 𝔯 𝔭)),
    Pairwise (fun i j => Disjoint (old i).support (old j).support) →
    ∀ n z : ℕ, ∃ (C : (AffineBlock 𝔯 𝔭)) (V : ℕ),
      Step s H old n z (Klr.StageErrorBudget.rational n) C V ∧
        (∀ p ∈ C.support, A n p) ∧ DescK 𝔯 K n C)

/-- Choice assembles the sequence from the nonempty family of extensions. -/
def chooseNext {n : ℕ} (h : History 𝔯 𝔭 n) : Chosen K s H A h :=
  Classical.choice (by
    obtain ⟨C, V, hCV, hCA, hCK⟩ := hstep h.blocks h.disjoint n (h.cutoff s)
    exact ⟨⟨C, V, hCV, hCA, hCK⟩⟩)

/-- The recursively constructed, padded finite history. -/
def histories : (n : ℕ) → History 𝔯 𝔭 n
  | 0 => History.empty
  | n + 1 =>
    let h := histories n
    let c := chooseNext K s H A hstep h
    h.extend s c.block c.horizon c.specification.above

/-- The actual new block selected at each stage. -/
def blocks (n : ℕ) : (AffineBlock 𝔯 𝔭) :=
  (chooseNext K s H A hstep (histories K s H A hstep n)).block

/-- The common protected-scan horizon selected at each stage. -/
def horizons (n : ℕ) : ℕ := (chooseNext K s H A hstep (histories K s H A hstep n)).horizon

theorem histories_succ_blocks (n : ℕ) :
    (histories K s H A hstep (n + 1)).blocks =
      Function.update (histories K s H A hstep n).blocks n (blocks K s H A hstep n) := rfl

theorem histories_succ_horizon (n : ℕ) :
    (histories K s H A hstep (n + 1)).horizon =
      Function.update (histories K s H A hstep n).horizon n (horizons K s H A hstep n) := rfl

theorem histories_blocks_eq (n j : ℕ) (hj : j < n) :
    (histories K s H A hstep n).blocks j = blocks K s H A hstep j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [histories_succ_blocks]
    by_cases hjn : j = n
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hjn]
      exact ih (by omega)

theorem histories_horizon_eq (n j : ℕ) (hj : j < n) :
    (histories K s H A hstep n).horizon j = horizons K s H A hstep j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [histories_succ_horizon]
    by_cases hjn : j = n
    · subst j
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hjn]
      exact ih (by omega)

theorem histories_law_eq (n a : ℕ) (ha : a ≤ n) :
    PrefixStage.law (histories K s H A hstep n).blocks a =
      PrefixStage.law (blocks K s H A hstep) a := by
  apply congrArg AffineBlock.finiteStageLaw
  funext j
  exact histories_blocks_eq K s H A hstep n j.val (lt_of_lt_of_le j.isLt ha)

theorem blocks_pairwise :
    Pairwise (fun i j => Disjoint (blocks K s H A hstep i).support
      (blocks K s H A hstep j).support) := by
  intro i j hij
  have hi : i < max i j + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have hj : j < max i j + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  have hd := (histories K s H A hstep (max i j + 1)).disjoint hij
  dsimp only at hd
  rwa [histories_blocks_eq K s H A hstep _ i hi, histories_blocks_eq K s H A hstep _ j hj] at hd

theorem selected_step (n : ℕ) :
    Step s H (histories K s H A hstep n).blocks n ((histories K s H A hstep n).cutoff s)
      (Klr.StageErrorBudget.rational n) (blocks K s H A hstep n) (horizons K s H A hstep n) :=
  (chooseNext K s H A hstep (histories K s H A hstep n)).specification

theorem blocks_confined (n : ℕ) :
    ∀ p ∈ (blocks K s H A hstep n).support, A n p :=
  (chooseNext K s H A hstep (histories K s H A hstep n)).confined

theorem blocks_descK (n : ℕ) : DescK 𝔯 K n (blocks K s H A hstep n) :=
  (chooseNext K s H A hstep (histories K s H A hstep n)).descK

theorem horizon_avoidance (i j k : ℕ) (hij : i ≤ j) (hjk : j < k)
    (v : List (Fin 𝔯)) (hv : v.length = horizons K s H A hstep j) :
    (blocks K s H A hstep k).UnreadFullRank (s i).normalize.scan v := by
  apply HorizonAvoidance.unreadFullRank_of_queryBound_le _ _ (horizons K s H A hstep j) _ v hv.le
  intro q hq
  have hb := History.queryBound_le_cutoff s (histories K s H A hstep k) ⟨j, hjk⟩ i hij
  rw [histories_horizon_eq K s H A hstep k j hjk] at hb
  exact hb.trans ((selected_step K s H A hstep k).above q hq)

theorem stageEstimates (hH : ∀ i, MeasurableSet (H i)) (i : ℕ) :
    StageEstimates (blocks K s H A hstep) (s i).normalize.scan
      (s i).wager (horizons K s H A hstep) (H i) i := by
  refine ⟨hH i, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hij v hv k hjk
    exact horizon_avoidance K s H A hstep i j k hij hjk v hv
  · intro j hij
    have h := (selected_step K s H A hstep j).early_and_partial i hij
    rw [histories_law_eq K s H A hstep j j le_rfl,
      ← PrefixStage.law_succ_eq_cond, ConfinedStageRecursion.earlyWager_single] at h
    have hb : ENNReal.ofReal (4 * (Klr.StageErrorBudget.rational j : ℝ)) =
        4 * Klr.StageErrorBudget.error j := by
      simpa only [Nat.cast_ofNat] using Klr.StageErrorBudget.ofReal_mul_rational 4 j
    rwa [hb] at h
  · intro j hij
    have h := (selected_step K s H A hstep j).first_drop_tail i hij
    rw [histories_law_eq K s H A hstep j j le_rfl,
      ← PrefixStage.law_succ_eq_cond] at h
    have hb : ENNReal.ofReal (2 * (Klr.StageErrorBudget.rational j : ℝ)) =
        2 * Klr.StageErrorBudget.error j := by
      simpa only [Nat.cast_ofNat] using Klr.StageErrorBudget.ofReal_mul_rational 2 j
    rwa [hb] at h
  · intro j hij
    have h := (selected_step K s H A hstep j).high_no_drop i hij
    rwa [histories_law_eq K s H A hstep j j le_rfl, Klr.StageErrorBudget.ofReal_rational] at h
  · intro j hij k hjk
    have h := (selected_step K s H A hstep k).earlier_low_drop
      (j + 1) (by omega) i (by omega)
    rwa [histories_law_eq K s H A hstep k (j + 1) (by omega),
      Klr.StageErrorBudget.ofReal_rational] at h

include hstep in
/-- The recursion with the `K` description: a full sequence with the stage estimates, both the
`2|p|` and the `K|p|` short descriptions, and the coordinate restrictions. -/
theorem exists_sequence (hH : ∀ i, MeasurableSet (H i)) :
    ∃ (B : ℕ → (AffineBlock 𝔯 𝔭)) (V : ℕ → ℕ),
      Pairwise (fun i j => Disjoint (B i).support (B j).support) ∧
      (∀ n, ∀ p ∈ (B n).support, A n p) ∧
      (∀ i, StageEstimates B (s i).normalize.scan (s i).wager V (H i) i) ∧
      (∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
          2 * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B n).event) ∧
      ∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
          AffineCode.rank c = (B n).rank ∧
          K * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B n).event := by
  refine ⟨blocks K s H A hstep, horizons K s H A hstep, blocks_pairwise K s H A hstep,
    blocks_confined K s H A hstep, stageEstimates K s H A hstep hH, ?_,
    blocks_descK K s H A hstep⟩
  intro n
  obtain ⟨p, c, hp, hc, _, hb, he⟩ := (selected_step K s H A hstep n).description
  exact ⟨p, c, hp, hc, hb, he⟩

end KLGen.ConfinedStageRecursionK

namespace KLGen.ConfinedStageConstruction

open MeasureTheory KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- The confined construction with the `K|p|` description budget. -/
theorem exists_sequenceK (K : ℕ) (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (A : ℕ → ℕ → Prop) (hpool : PoolSupply s H A) :
    ∃ (B : ℕ → (AffineBlock 𝔯 𝔭)) (V : ℕ → ℕ),
      Pairwise (fun i j => Disjoint (B i).support (B j).support) ∧
      (∀ n, ∀ p ∈ (B n).support, A n p) ∧
      (∀ i, StageEstimates B (s i).normalize.scan (s i).wager V (H i) i) ∧
      (∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
          2 * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B n).event) ∧
      ∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
          AffineCode.rank c = (B n).rank ∧
          K * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B n).event :=
  ConfinedStageRecursionK.exists_sequence K s H A
    (fun old hold n z => exists_stepK K s H hH A hpool old hold n z) hH

end KLGen.ConfinedStageConstruction
