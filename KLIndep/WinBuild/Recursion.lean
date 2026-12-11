module

public import KLIndep.WinBuild.Stage

/-!
# Dependent stage recursion keeping an arbitrary property of the new blocks

A copy of `KLGen.ConfinedStageRecursion` whose selected extensions carry a property `X n C` of the
new block. The property is part of the selected structure before classical choice is applied,
so it survives the choice of the diagonal blocks. All proofs are those of
`KLGen.ConfinedStageRecursion`.
-/

@[expose] public section

noncomputable section

namespace KLGen.ConfinedStageRecursionX

open MeasureTheory ProbabilityTheory StageRecursion KLBase ConfinedStageConstruction
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- A selected actual extension of one finite history, with the property `X`. -/
structure Chosen (s : ℕ → (Strategy 𝔯)) (H : ℕ → Set (ℕ → Fin 𝔯))
    (X : ℕ → AffineBlock 𝔯 𝔭 → Prop) {n : ℕ} (h : History 𝔯 𝔭 n) where
  block : (AffineBlock 𝔯 𝔭)
  horizon : ℕ
  specification : Step s H h.blocks n (h.cutoff s)
    (Klr.StageErrorBudget.rational n) block horizon
  extra : X n block

variable (s : ℕ → (Strategy 𝔯)) (H : ℕ → Set (ℕ → Fin 𝔯))
  (X : ℕ → AffineBlock 𝔯 𝔭 → Prop)
  (hstep : ∀ (old : ℕ → (AffineBlock 𝔯 𝔭)),
    Pairwise (fun i j => Disjoint (old i).support (old j).support) →
    ∀ n z : ℕ, ∃ (C : (AffineBlock 𝔯 𝔭)) (V : ℕ),
      Step s H old n z (Klr.StageErrorBudget.rational n) C V ∧ X n C)

/-- Choice assembles the sequence from the nonempty family of extensions. -/
def chooseNext {n : ℕ} (h : History 𝔯 𝔭 n) : Chosen s H X h :=
  Classical.choice (by
    obtain ⟨C, V, hCV, hCX⟩ := hstep h.blocks h.disjoint n (h.cutoff s)
    exact ⟨⟨C, V, hCV, hCX⟩⟩)

/-- The recursively constructed, padded finite history. -/
def histories : (n : ℕ) → History 𝔯 𝔭 n
  | 0 => History.empty
  | n + 1 =>
    let h := histories n
    let c := chooseNext s H X hstep h
    h.extend s c.block c.horizon c.specification.above

/-- The actual new block selected at each stage. -/
def blocks (n : ℕ) : (AffineBlock 𝔯 𝔭) :=
  (chooseNext s H X hstep (histories s H X hstep n)).block

/-- The common protected-scan horizon selected at each stage. -/
def horizons (n : ℕ) : ℕ := (chooseNext s H X hstep (histories s H X hstep n)).horizon

theorem histories_succ_blocks (n : ℕ) :
    (histories s H X hstep (n + 1)).blocks =
      Function.update (histories s H X hstep n).blocks n (blocks s H X hstep n) := rfl

theorem histories_succ_horizon (n : ℕ) :
    (histories s H X hstep (n + 1)).horizon =
      Function.update (histories s H X hstep n).horizon n (horizons s H X hstep n) := rfl

theorem histories_blocks_eq (n j : ℕ) (hj : j < n) :
    (histories s H X hstep n).blocks j = blocks s H X hstep j := by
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
    (histories s H X hstep n).horizon j = horizons s H X hstep j := by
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
    PrefixStage.law (histories s H X hstep n).blocks a =
      PrefixStage.law (blocks s H X hstep) a := by
  apply congrArg AffineBlock.finiteStageLaw
  funext j
  exact histories_blocks_eq s H X hstep n j.val (lt_of_lt_of_le j.isLt ha)

theorem blocks_pairwise :
    Pairwise (fun i j => Disjoint (blocks s H X hstep i).support
      (blocks s H X hstep j).support) := by
  intro i j hij
  have hi : i < max i j + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have hj : j < max i j + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  have hd := (histories s H X hstep (max i j + 1)).disjoint hij
  dsimp only at hd
  rwa [histories_blocks_eq s H X hstep _ i hi, histories_blocks_eq s H X hstep _ j hj] at hd

theorem selected_step (n : ℕ) :
    Step s H (histories s H X hstep n).blocks n ((histories s H X hstep n).cutoff s)
      (Klr.StageErrorBudget.rational n) (blocks s H X hstep n) (horizons s H X hstep n) :=
  (chooseNext s H X hstep (histories s H X hstep n)).specification

theorem blocks_extra (n : ℕ) : X n (blocks s H X hstep n) :=
  (chooseNext s H X hstep (histories s H X hstep n)).extra

theorem horizon_avoidance (i j k : ℕ) (hij : i ≤ j) (hjk : j < k)
    (v : List (Fin 𝔯)) (hv : v.length = horizons s H X hstep j) :
    (blocks s H X hstep k).UnreadFullRank (s i).normalize.scan v := by
  apply HorizonAvoidance.unreadFullRank_of_queryBound_le _ _ (horizons s H X hstep j) _ v hv.le
  intro q hq
  have hb := History.queryBound_le_cutoff s (histories s H X hstep k) ⟨j, hjk⟩ i hij
  rw [histories_horizon_eq s H X hstep k j hjk] at hb
  exact hb.trans ((selected_step s H X hstep k).above q hq)

theorem stageEstimates (hH : ∀ i, MeasurableSet (H i)) (i : ℕ) :
    StageEstimates (blocks s H X hstep) (s i).normalize.scan
      (s i).wager (horizons s H X hstep) (H i) i := by
  refine ⟨hH i, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hij v hv k hjk
    exact horizon_avoidance s H X hstep i j k hij hjk v hv
  · intro j hij
    have h := (selected_step s H X hstep j).early_and_partial i hij
    rw [histories_law_eq s H X hstep j j le_rfl,
      ← PrefixStage.law_succ_eq_cond, ConfinedStageRecursion.earlyWager_single] at h
    have hb : ENNReal.ofReal (4 * (Klr.StageErrorBudget.rational j : ℝ)) =
        4 * Klr.StageErrorBudget.error j := by
      simpa only [Nat.cast_ofNat] using Klr.StageErrorBudget.ofReal_mul_rational 4 j
    rwa [hb] at h
  · intro j hij
    have h := (selected_step s H X hstep j).first_drop_tail i hij
    rw [histories_law_eq s H X hstep j j le_rfl,
      ← PrefixStage.law_succ_eq_cond] at h
    have hb : ENNReal.ofReal (2 * (Klr.StageErrorBudget.rational j : ℝ)) =
        2 * Klr.StageErrorBudget.error j := by
      simpa only [Nat.cast_ofNat] using Klr.StageErrorBudget.ofReal_mul_rational 2 j
    rwa [hb] at h
  · intro j hij
    have h := (selected_step s H X hstep j).high_no_drop i hij
    rwa [histories_law_eq s H X hstep j j le_rfl, Klr.StageErrorBudget.ofReal_rational] at h
  · intro j hij k hjk
    have h := (selected_step s H X hstep k).earlier_low_drop
      (j + 1) (by omega) i (by omega)
    rwa [histories_law_eq s H X hstep k (j + 1) (by omega),
      Klr.StageErrorBudget.ofReal_rational] at h

include hstep in
/-- The recursion: a full sequence with the stage estimates, the `2|p|` short descriptions and the
property `X` of every block. -/
theorem exists_sequence (hH : ∀ i, MeasurableSet (H i)) :
    ∃ (B : ℕ → (AffineBlock 𝔯 𝔭)) (V : ℕ → ℕ),
      Pairwise (fun i j => Disjoint (B i).support (B j).support) ∧
      (∀ i, StageEstimates B (s i).normalize.scan (s i).wager V (H i) i) ∧
      (∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
          2 * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B n).event) ∧
      ∀ n, X n (B n) := by
  refine ⟨blocks s H X hstep, horizons s H X hstep, blocks_pairwise s H X hstep,
    stageEstimates s H X hstep hH, ?_, blocks_extra s H X hstep⟩
  intro n
  obtain ⟨p, c, hp, hc, _, hb, he⟩ := (selected_step s H X hstep n).description
  exact ⟨p, c, hp, hc, hb, he⟩

end KLGen.ConfinedStageRecursionX

namespace KLGen.ConfinedStageConstruction

open MeasureTheory KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- The construction driven by pools with a global property and per-stage budget constants. -/
theorem exists_sequenceQ (K : ℕ → ℕ) (L : ℕ → ℕ → ℕ) (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (Q : ℕ → ℕ → List ℕ → Prop) (hpool : PoolSupplyQ s H Q) :
    ∃ (B : ℕ → (AffineBlock 𝔯 𝔭)) (V : ℕ → ℕ),
      Pairwise (fun i j => Disjoint (B i).support (B j).support) ∧
      (∀ i, StageEstimates B (s i).normalize.scan (s i).wager V (H i) i) ∧
      (∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
          2 * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B n).event) ∧
      ∀ n, DescQ 𝔯 K L Q n (B n) :=
  ConfinedStageRecursionX.exists_sequence s H (DescQ 𝔯 K L Q)
    (fun old hold n z => exists_stepQ K L s H hH Q hpool old hold n z) hH

end KLGen.ConfinedStageConstruction
