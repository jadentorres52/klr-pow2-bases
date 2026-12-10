module

public import KLGen.LM.ConfinedStageConstruction

/-!
# The confined Liu–Meng construction with a `K|p|` description budget

The construction of `KLGen.ConfinedStageConstruction` gives, for each block `n`, a program `p` and
an affine code `c` for the block with `2 |p| + n + 1 ≤ rank c`. The constant `2` is not essential:
the rank is chosen in an eventual set of ranks, and the program has length `O(log rank)`
(`Klr.StageProgramLength`). This file reruns the last steps of the construction with an extra
eventual condition and obtains `K |p| + n + 1 ≤ rank c` for any fixed `K`
(`KLGen.ConfinedStageRecursionK.exists_sequence`):

* `Klr.StageProgramLength.eventually_programFor_stage_budgetK`: the eventual length bound with `K`;
* `KLGen.ConfinedStageConstruction.exists_preparedK`: the prepared stage with the `K` budget;
* `KLGen.StageOneStep.result_of_preparedK`: the coded stage result inherits it;
* `KLGen.ConfinedStageConstruction.exists_stepK`: one confined step with the `K` description;
* `KLGen.ConfinedStageRecursionK`: the dependent recursion keeping the `K` description.

All other parts of the construction are reused unchanged.
-/

@[expose] public section

noncomputable section

namespace Klr.AffineProgramLength

open Filter AffineDescription

/-- The eventual description budget with an arbitrary constant `K`. -/
theorem eventually_programFor_length_budgetK (e : Nat.Partrec.Code) (K k b level : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ n : ℕ, Nat.size n ≤ k * Nat.size r + b →
      K * (programFor e n).length + level + 1 ≤ r := by
  filter_upwards [eventually_linear_size_le (2 * K * k)
    (2 * K * Nat.size (Encodable.encode e) + 2 * K * b + level + 1)] with r hr
  intro n hn
  have hlen := programFor_length_le e n
  have h1 : K * (programFor e n).length ≤ K * (2 * (Nat.size (Encodable.encode e) + Nat.size n)) :=
    Nat.mul_le_mul_left K hlen
  have h2 : K * (2 * (Nat.size (Encodable.encode e) + Nat.size n)) ≤
      2 * K * Nat.size (Encodable.encode e) + 2 * K * (k * Nat.size r + b) := by
    have := Nat.mul_le_mul_left (2 * K) hn
    nlinarith
  nlinarith

end Klr.AffineProgramLength

namespace Klr.StageProgramLength

open Filter AffineDescription AffineProgramLength

/-- One fixed reconstruction program eventually meets the `K` budget for every candidate index
and every bounded horizon advice. -/
theorem eventually_programFor_stage_budgetK (e : Nat.Partrec.Code) (K B level : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ q b : ℕ, q < r ^ 24 → b ≤ B →
      K * (programFor e (Nat.pair r (Nat.pair q b))).length + level + 1 ≤ r := by
  filter_upwards [eventually_programFor_length_budgetK e K 96 (4 * Nat.size B + 4) level]
    with r hr
  intro q b hq hb
  exact hr _ (by simpa [Nat.add_assoc] using size_input_le B r q b hq hb)

end Klr.StageProgramLength

namespace KLGen.ConfinedStageConstruction

open Filter MeasureTheory StageChoice StagePreHorizon StagePrepared KLBase
open scoped BigOperators Topology

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- Rank selection with the `K` budget, retaining the supplied coordinate restriction. -/
theorem exists_preparedK (K : ℕ) (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (A : ℕ → ℕ → Prop) (hpool : PoolSupply s H A) :
      ∀ (old : ℕ → (AffineBlock 𝔯 𝔭)),
        Pairwise (fun i j => Disjoint (old i).support (old j).support) →
        ∀ (n z : ℕ), (∀ k < n, ∀ p ∈ (old k).support, p < z) → ∀ (error : ℚ), 0 < error →
          ∃ P : Prepared s H old n z error, (∀ b ∈ P.pool, A n b) ∧
            ∀ b, b ≤ Klr.StageHorizon.adviceBound error (n + 1) →
              K * (AffineDescription.programFor P.program
                (Nat.pair P.rank (Nat.pair P.index.val b))).length + n + 1 ≤ P.rank := by
  have hstage := eventual_candidates (𝔭 := 𝔭) s H hH A hpool
  intro old hold n z hz error he
  have heR : (0 : ℝ) < error := by exact_mod_cast he
  obtain ⟨η, hη, _, τ, hτ, hτlt, poolProgram, heventually⟩ :=
    hstage old hold n z hz (error : ℝ) heR
  obtain ⟨program, hprogram⟩ := StageReconstruction.exists_fixed_program (𝔭 := 𝔭)
    (protectedRules s n) (StagePrefixCode.prefixHeader old n) poolProgram error τ η
  have hlength := Klr.StageProgramLength.eventually_programFor_stage_budget
    program (Klr.StageHorizon.adviceBound error (n + 1)) n
  have hlengthK := Klr.StageProgramLength.eventually_programFor_stage_budgetK
    program K (Klr.StageHorizon.adviceBound error (n + 1)) n
  obtain ⟨r, hr, hbudget, hbudgetK⟩ := (heventually.and (hlength.and hlengthK)).exists
  obtain ⟨G, L, hG, hL, hGeval, hGA, q, hrpos, hq, hhigh, hscores⟩ := hr
  exact ⟨{
    listError := η
    density := τ
    listError_pos := hη
    density_pos := hτ
    density_lt := hτlt
    poolProgram := poolProgram
    program := program
    rank := r
    pool := G
    candidates := L
    goodPool := hG
    list_eval := hL
    pool_eval := hGeval
    index := q
    rank_pos := hrpos
    index_lt := hq
    program_correct := hprogram
    program_budget := fun b hb => hbudget q.val b hq hb
    high_miss := hhigh
    scores := hscores }, hGA, fun b hb => hbudgetK q.val b hq hb⟩

end KLGen.ConfinedStageConstruction

namespace KLGen.StageOneStep

open MeasureTheory ProbabilityTheory SparseListSearch StageCandidate StagePrepared KLBase
open scoped BigOperators ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- Prepared finite data with the `K` budget produce a fully coded stage result whose program
meets the `K` budget. -/
theorem result_of_preparedK (K : ℕ)
    (s : ℕ → (Strategy 𝔯)) (H : ℕ → Set (ℕ → Fin 𝔯)) (old : ℕ → (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n z : ℕ) {error : ℚ} (herror : 0 < error)
    (P : Prepared s H old n z error)
    (hK : ∀ b, b ≤ Klr.StageHorizon.adviceBound error (n + 1) →
      K * (AffineDescription.programFor P.program
        (Nat.pair P.rank (Nat.pair P.index.val b))).length + n + 1 ≤ P.rank)
    (hz : ∀ k < n, ∀ p ∈ (old k).support, p < z) :
    ∃ R : Result old n (protectedRules s n) (fun i => H i) error P.rank n P.pool,
      K * R.program.length + n + 1 ≤ P.rank := by
  let rules := protectedRules s n
  let cs := StagePrefixCode.prefixHeader old n
  let a := P.candidates.get P.index
  have ha : GoodEntry 𝔭 P.pool.length (Klr.SparseParameters.supportSize P.rank) P.rank a :=
    StageCandidateBridge.candidate_goodEntry P.goodPool.1 P.list_eval P.index
  let C₀ := block (𝔯 := 𝔯) P.pool.get P.goodPool.2.1.injective_get a ha 0
  have heq : StagePreHorizon.candidate (𝔯 := 𝔯) P.goodPool.1 P.goodPool.2.1
      P.list_eval P.index 0 = C₀ :=
    StageCandidateBridge.candidate_eq_block P.goodPool.1 P.goodPool.2.1
      P.list_eval P.index ha 0
  have hnew : ∀ k < n, Disjoint (old k).support C₀.support := by
    intro k hk
    apply Finset.disjoint_left.mpr
    intro p hpold hpnew
    have hpG := block_support_subset P.pool P.goodPool.2.1 a ha 0 hpnew
    exact (not_lt_of_ge (P.goodPool.2.2.1 p (List.mem_toFinset.mp hpG))) (hz k hk p hpold)
  have hwager : (∑ i : Fin rules.length, StageChoice.wagerCost (PrefixStage.law old n)
      (rules.get i) C₀) < (error : ℝ) := by
    have h := (P.scores 0).1
    rw [heq] at h
    have h' := (sum_protectedRules s n (fun i =>
      StageChoice.wagerCost (PrefixStage.law old n) (s i) C₀)).trans_lt h
    simpa only [rules, get_protectedRules] using h'
  have hhigh : (∑ i : Fin rules.length, (PrefixStage.law old n).real
      (StagePreHorizon.highMissInput (rules.get i) (H i) P.pool)) < (error : ℝ) := by
    have h' := (sum_protectedRules s n (fun i =>
      (PrefixStage.law old n).real (StagePreHorizon.highMissInput (s i) (H i) P.pool))).trans_lt
      (P.high_miss n le_rfl)
    simpa only [rules, get_protectedRules] using h'
  have hlow : ∀ k ≤ n, (∑ i : Fin rules.length, (PrefixStage.law old k).real
      (StagePreHorizon.lowDropInput (rules.get i) (H i) C₀)) < (error : ℝ) := by
    intro k hk
    have h := (P.scores 0).2 k hk
    rw [heq] at h
    have h' := (sum_protectedRules s n (fun i =>
      (PrefixStage.law old k).real (StagePreHorizon.lowDropInput (s i) (H i) C₀))).trans_lt h
    simpa only [rules, get_protectedRules] using h'
  obtain ⟨b, hb, V, hV, hpartial, htail⟩ := exists_computed_horizon old hold n rules
    (fun i => H i) cs (StagePrefixCode.law_prefixHeader old n) P.pool P.goodPool.2.1
    a ha herror hhigh (hlow n le_rfl)
  have hbounds := bounds_of_computed_horizon old hold n rules (fun i => H i) cs
    (StagePrefixCode.law_prefixHeader old n) P.pool P.goodPool.2.1 P.rank_pos a ha
    hnew hwager hhigh hlow V hpartial htail
  obtain ⟨c, hc, hvalid, hrank, hevent⟩ := StageSyndromeObjective.finish_halts
    rules cs P.pool P.goodPool.2.1 a ha V
  have hget : P.candidates.getD P.index.val default = a :=
    List.getD_eq_get P.candidates default P.index
  have hrun := StageReconstruction.mem_run_of_witnesses rules cs P.poolProgram
    error P.density P.listError
    (r := P.rank) (q := P.index.val) (b := b) (G := P.pool) (L := P.candidates)
    (V := V) (c := c)
    (by simpa only [Klr.SparseParameters.blockSize] using P.pool_eval) P.list_eval
    (by simpa only [hget] using hV) (by simpa only [hget] using hc)
  have hruns : c ∈ AffineDescription.run
      (AffineDescription.programFor P.program (Nat.pair P.rank (Nat.pair P.index.val b))) := by
    rw [P.program_correct]
    exact hrun
  have hb' : b ≤ Klr.StageHorizon.adviceBound error (n + 1) := by
    simpa only [rules, length_protectedRules] using hb
  exact ⟨{
    block := chosenBlock rules cs P.pool P.goodPool.2.1 a ha V
    horizon := V
    code := c
    program := AffineDescription.programFor P.program (Nat.pair P.rank (Nat.pair P.index.val b))
    valid := hvalid
    runs := hruns
    code_rank := hrank
    block_rank := rfl
    event_eq := hevent
    budget := P.program_budget b hb'
    support_subset := block_support_subset P.pool P.goodPool.2.1 a ha _
    represented := by
      let y := StageSyndromeObjective.chosen 𝔭 rules cs P.pool a V
      exact ⟨(P.pool, Klr.SparseParameters.supportSize P.rank, P.rank, a, y),
        (FiniteStageData.block_encode (𝔯 := 𝔯) P.pool P.goodPool.2.1 a ha y).1,
        (FiniteStageData.block_encode (𝔯 := 𝔯) P.pool P.goodPool.2.1 a ha y).2, rfl⟩
    finite_cost := by
      have hf := cost_lt_of_computed_horizon old hold n rules cs
        (StagePrefixCode.law_prefixHeader old n) P.pool P.goodPool.2.1 a ha
        hnew hwager V hpartial
      rw [StageSyndromeObjective.cost_eq_integral rules cs P.pool P.goodPool.2.1 a ha V
        (StageSyndromeObjective.chosen 𝔭 rules cs P.pool a V) 0,
        StagePrefixCode.law_prefixHeader old n] at hf
      exact hf
    bounds := hbounds }, hK b hb'⟩

end KLGen.StageOneStep

namespace KLGen.ConfinedStageConstruction

open Filter MeasureTheory StagePrepared KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

variable (𝔯) in
/-- The `K|p|` short-description property of a block at level `n`. -/
def DescK (K n : ℕ) (C : AffineBlock 𝔯 𝔭) : Prop :=
  ∃ (p : List Bool) (c : AffineCode.Data),
    c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
      AffineCode.rank c = C.rank ∧ K * p.length + n + 1 ≤ AffineCode.rank c ∧
      AffineCode.event 𝔯 𝔭 c = C.event

/-- Every finite history has a confined successful extension with the `K` description. -/
theorem exists_stepK (K : ℕ) (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (A : ℕ → ℕ → Prop) (hpool : PoolSupply s H A)
    (old : ℕ → (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n z : ℕ) :
    ∃ C V, StageRecursion.Step s H old n z (Klr.StageErrorBudget.rational n) C V ∧
      (∀ p ∈ C.support, A n p) ∧ DescK 𝔯 K n C := by
  let z' := max z ((PrefixStage.prefixSupport old n).sup id + 1)
  have hz : ∀ k < n, ∀ p ∈ (old k).support, p < z' := by
    intro k hk p hp
    have hmem : p ∈ PrefixStage.prefixSupport old n :=
      (PrefixStage.mem_prefixSupport old n p).mpr ⟨k, hk, hp⟩
    have hle : p ≤ (PrefixStage.prefixSupport old n).sup id :=
      Finset.le_sup (f := id) hmem
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)
  obtain ⟨P, hPA, hPK⟩ := exists_preparedK K s H hH A hpool old hold n z' hz
    (Klr.StageErrorBudget.rational n) (Klr.StageErrorBudget.rational_pos n)
  obtain ⟨R, hRK⟩ := StageOneStep.result_of_preparedK K s H old hold n z'
    (Klr.StageErrorBudget.rational_pos n) P hPK hz
  have hstep := R.to_step P.goodPool.2.2.1
  refine ⟨R.block, R.horizon, { hstep with above := ?_ }, ?_, ?_⟩
  · intro p hp
    exact (le_max_left z _).trans (hstep.above p hp)
  · intro p hp
    exact hPA p (List.mem_toFinset.mp (R.support_subset hp))
  · refine ⟨R.program, R.code, R.runs, R.valid, R.code_rank.trans R.block_rank.symm, ?_,
      R.event_eq⟩
    rw [R.code_rank]
    exact hRK

end KLGen.ConfinedStageConstruction
