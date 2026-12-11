module

public import KLIndep.Budget.Construction

/-!
# One stage of the Liu–Meng construction with window-confined pools

Copies of the last steps of `KLGen.ConfinedStageConstruction` in which the supplied pools carry a
global property `Q n w G` (for the multi-window pools: `G` lies in at most `w` windows) instead
of a property of each position, and the description budget `K w · |p| + L n w ≤ rank` uses
constants depending on the number `w` supplied for the stage. The rank is chosen after `w`, and
the length budget is eventual in the rank (`Klr.StageProgramLength`), so any such constants are
admissible. All analytic estimates are those of the original construction.
-/

@[expose] public section

noncomputable section

namespace KLGen.ConfinedStageConstruction

open Filter MeasureTheory StageChoice StagePreHorizon StagePrepared KLBase
open scoped BigOperators Topology

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- Good pools with a global property `Q n w G`, where `w` is supplied with the program. -/
def PoolSupplyQ (s : ℕ → (Strategy 𝔯)) (H : ℕ → Set (ℕ → Fin 𝔯))
    (Q : ℕ → ℕ → List ℕ → Prop) : Prop :=
  ∀ (n : ℕ) (η : ℝ), 0 < η → ∀ z : ℕ,
    ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧ ∃ w : ℕ,
      ∃ e : Nat.Partrec.Code, ∀ᶠ M : ℕ in atTop,
        ∃ G : List ℕ, PoolAdvice.encodePool G ∈ e.eval M ∧
          PoolConstruction.GoodPool (fun i => (s i).normalize.scan)
            H (n + 1) η z τ M G ∧ Q n w G

/-- Supplied pools with a global property give the same uniform candidate bounds. -/
theorem eventual_candidatesQ (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (Q : ℕ → ℕ → List ℕ → Prop) (hpool : PoolSupplyQ s H Q) :
      ∀ (B : ℕ → (AffineBlock 𝔯 𝔭)),
        Pairwise (fun i j => Disjoint (B i).support (B j).support) →
        ∀ (n z : ℕ), (∀ k < n, ∀ p ∈ (B k).support, p < z) → ∀ (ε : ℝ), 0 < ε →
          ∃ η : ℚ, 0 < η ∧
            ((n + 1 : ℕ) : ℝ) * (𝔭 : ℝ) ^ (∑ k : Fin n, (B k).rank) *
              ((η : ℝ) + η) < ε / 2 ∧
          ∃ τ : ℚ, 0 < τ ∧ τ < 1 / 4 ∧ ∃ w : ℕ,
          ∃ e : Nat.Partrec.Code, ∀ᶠ r : ℕ in atTop,
            ∃ (G : List ℕ) (L : SparseListSearch.CodeList)
              (hG : PoolConstruction.GoodPool (fun i => (s i).normalize.scan)
                H (n + 1) (η : ℝ) z τ (Klr.SparseParameters.blockSize r) G)
              (hL : L ∈ SparseListConstruction.construct 𝔭 τ η r),
              PoolAdvice.encodePool G ∈ e.eval (Klr.SparseParameters.blockSize r) ∧
              Q n w G ∧
              ∃ q : Fin L.length, 0 < r ∧ q.val < r ^ 24 ∧
                (∀ a ≤ n, (∑ i : Fin (n + 1),
                  (PrefixStage.law B a).real (highMissInput (s i) (H i) G)) < ε) ∧
                ∀ y : Fin r → ZMod 𝔭,
                  (∑ i : Fin (n + 1), wagerCost (PrefixStage.law B n) (s i)
                    (candidate (𝔯 := 𝔯) hG.1 hG.2.1 hL q y)) < ε ∧
                  ∀ a ≤ n, (∑ i : Fin (n + 1), (PrefixStage.law B a).real
                    (lowDropInput (s i) (H i) (candidate (𝔯 := 𝔯) hG.1 hG.2.1 hL q y))) < ε := by
  intro B hdis n z hz ε hε
  let d : ℝ := (𝔭 : ℝ) ^ (∑ k : Fin n, (B k).rank)
  let c : ℝ := ((n + 1 : ℕ) : ℝ) * d
  have hd : 0 < d := pow_pos (by exact_mod_cast (Fact.out : 𝔭.Prime).pos) _
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨η, hη0, hηsmall⟩ := exists_rat_btwn (show (0 : ℝ) < ε / (4 * c) by positivity)
  have hη : (0 : ℚ) < η := by exact_mod_cast hη0
  have hsmall : c * (η : ℝ) < ε / 4 := by
    have ht := (lt_div_iff₀ (show (0 : ℝ) < 4 * c by positivity)).mp hηsmall
    nlinarith
  have hbudget : c * ((η : ℝ) + η) < ε / 2 := by nlinarith
  have hhigh : c * (η : ℝ) < ε := hsmall.trans (by linarith)
  obtain ⟨τ, hτ, hτquarter, w, e, he⟩ := hpool n (η : ℝ) hη0 z
  refine ⟨η, hη, hbudget, τ, hτ, hτquarter, w, e, ?_⟩
  have hpools := tendsto_blockSize_nat.eventually he
  have hlists := SparseListConstruction.eventually_construct_good (𝔭 := 𝔭) τ η hτ hη
  have hwager := StageWeights.eventually_family_supportWager_bound_lt (n + 1)
    (show 0 < ε / 2 by positivity)
  filter_upwards [hpools, hlists, hwager, eventually_ge_atTop 1] with r hpr hlr hwr hr
  obtain ⟨G, hGeval, hG, hGA⟩ := hpr
  obtain ⟨L, hL, hgood⟩ := hlr
  have hrpos : 0 < r := hr
  have hJ : 0 < Klr.SparseParameters.listSize r := by
    unfold Klr.SparseParameters.listSize Klr.SparseParameters.blockSize
    positivity
  let := PrefixStage.law_isProbabilityMeasure B hdis n
  have hfair : StageWeights.FairOn (PrefixStage.law B n) G.toFinset :=
    fairOn_prefixLaw B n G.toFinset fun k hk => Finset.disjoint_left.mpr fun p hp hpG =>
      absurd (hG.2.2.1 p (List.mem_toFinset.mp hpG)) (not_le.mpr (hz k hk p hp))
  obtain ⟨q, hq⟩ := exists_candidate_joint_bound_of_goodPool (PrefixStage.law B n)
    hgood hJ hη.le s H (fun i _ => hH i) (η : ℝ) hG (fun _ _ => 0) hd.le hfair
  have hscore : (∑ i : Fin (n + 1),
      (wagerCost (PrefixStage.law B n) (s i) (candidate (𝔯 := 𝔯) hG.1 hG.2.1 hL q 0) +
        d * lowDropCost (H i)ᶜ (s i) (candidate (𝔯 := 𝔯) hG.1 hG.2.1 hL q 0))) < ε := by
    apply lt_of_le_of_lt hq
    rw [StageWeights.polynomial_supportWager_bound_eq]
    dsimp [c] at hbudget
    nlinarith
  refine ⟨G, L, hG, hL, hGeval, hGA, q, hrpos, ?_, ?_, ?_⟩
  · have hlen : L.length = r ^ 24 := by
      rw [hgood.1]
      simp only [Klr.SparseParameters.listSize, Klr.SparseParameters.blockSize, ← pow_mul]
    exact q.isLt.trans_eq hlen
  · intro a ha
    exact (highMiss_sum_lt_of_goodPool s H hH B hdis n hG a ha).trans hhigh
  · intro y
    apply sums_lt_of_joint_score s H hH B hdis n
    exact hscore



/-- Rank selection with the budget `K w · |p| + L n w`, retaining the global pool property. -/
theorem exists_preparedQ (K : ℕ → ℕ) (L : ℕ → ℕ → ℕ) (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (Q : ℕ → ℕ → List ℕ → Prop) (hpool : PoolSupplyQ s H Q) :
      ∀ (old : ℕ → (AffineBlock 𝔯 𝔭)),
        Pairwise (fun i j => Disjoint (old i).support (old j).support) →
        ∀ (n z : ℕ), (∀ k < n, ∀ p ∈ (old k).support, p < z) → ∀ (error : ℚ), 0 < error →
          ∃ (w : ℕ) (P : Prepared s H old n z error), Q n w P.pool ∧
            ∀ b, b ≤ Klr.StageHorizon.adviceBound error (n + 1) →
              K w * (AffineDescription.programFor P.program
                (Nat.pair P.rank (Nat.pair P.index.val b))).length + L n w + 1 ≤ P.rank := by
  have hstage := eventual_candidatesQ (𝔭 := 𝔭) s H hH Q hpool
  intro old hold n z hz error he
  have heR : (0 : ℝ) < error := by exact_mod_cast he
  obtain ⟨η, hη, _, τ, hτ, hτlt, w, poolProgram, heventually⟩ :=
    hstage old hold n z hz (error : ℝ) heR
  obtain ⟨program, hprogram⟩ := StageReconstruction.exists_fixed_program (𝔭 := 𝔭)
    (protectedRules s n) (StagePrefixCode.prefixHeader old n) poolProgram error τ η
  have hlength := Klr.StageProgramLength.eventually_programFor_stage_budget
    program (Klr.StageHorizon.adviceBound error (n + 1)) n
  have hlengthK := Klr.StageProgramLength.eventually_programFor_stage_budgetK
    program (K w) (Klr.StageHorizon.adviceBound error (n + 1)) (L n w)
  obtain ⟨r, hr, hbudget, hbudgetK⟩ := (heventually.and (hlength.and hlengthK)).exists
  obtain ⟨G, Lst, hG, hL, hGeval, hGQ, q, hrpos, hq, hhigh, hscores⟩ := hr
  exact ⟨w, {
    listError := η
    density := τ
    listError_pos := hη
    density_pos := hτ
    density_lt := hτlt
    poolProgram := poolProgram
    program := program
    rank := r
    pool := G
    candidates := Lst
    goodPool := hG
    list_eval := hL
    pool_eval := hGeval
    index := q
    rank_pos := hrpos
    index_lt := hq
    program_correct := hprogram
    program_budget := fun b hb => hbudget q.val b hq hb
    high_miss := hhigh
    scores := hscores }, hGQ, fun b hb => hbudgetK q.val b hq hb⟩

end KLGen.ConfinedStageConstruction

namespace KLGen.StageOneStep

open MeasureTheory ProbabilityTheory SparseListSearch StageCandidate StagePrepared KLBase
open scoped BigOperators ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- Prepared finite data with a budget `K |p| + L` produce a coded stage result meeting it. -/
theorem result_of_preparedL (K L : ℕ)
    (s : ℕ → (Strategy 𝔯)) (H : ℕ → Set (ℕ → Fin 𝔯)) (old : ℕ → (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n z : ℕ) {error : ℚ} (herror : 0 < error)
    (P : Prepared s H old n z error)
    (hK : ∀ b, b ≤ Klr.StageHorizon.adviceBound error (n + 1) →
      K * (AffineDescription.programFor P.program
        (Nat.pair P.rank (Nat.pair P.index.val b))).length + L ≤ P.rank)
    (hz : ∀ k < n, ∀ p ∈ (old k).support, p < z) :
    ∃ R : Result old n (protectedRules s n) (fun i => H i) error P.rank n P.pool,
      K * R.program.length + L ≤ P.rank := by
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
/-- The window-stage property of a block: its support lies in the pool of a stage supplied
with `w`, and it has a description meeting the budget `K w · |p| + L n w`. -/
def DescQ (K : ℕ → ℕ) (L : ℕ → ℕ → ℕ) (Q : ℕ → ℕ → List ℕ → Prop) (n : ℕ)
    (C : AffineBlock 𝔯 𝔭) : Prop :=
  ∃ (w : ℕ) (G : List ℕ), Q n w G ∧ C.support ⊆ G.toFinset ∧
    ∃ (p : List Bool) (c : AffineCode.Data),
      c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
        AffineCode.rank c = C.rank ∧ K w * p.length + L n w + 1 ≤ AffineCode.rank c ∧
        AffineCode.event 𝔯 𝔭 c = C.event

/-- Every finite history has an extension with the window-stage property. -/
theorem exists_stepQ (K : ℕ → ℕ) (L : ℕ → ℕ → ℕ) (s : ℕ → (Strategy 𝔯))
    (H : ℕ → Set (ℕ → Fin 𝔯)) (hH : ∀ i, MeasurableSet (H i))
    (Q : ℕ → ℕ → List ℕ → Prop) (hpool : PoolSupplyQ s H Q)
    (old : ℕ → (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (n z : ℕ) :
    ∃ C V, StageRecursion.Step s H old n z (Klr.StageErrorBudget.rational n) C V ∧
      DescQ 𝔯 K L Q n C := by
  let z' := max z ((PrefixStage.prefixSupport old n).sup id + 1)
  have hz : ∀ k < n, ∀ p ∈ (old k).support, p < z' := by
    intro k hk p hp
    have hmem : p ∈ PrefixStage.prefixSupport old n :=
      (PrefixStage.mem_prefixSupport old n p).mpr ⟨k, hk, hp⟩
    have hle : p ≤ (PrefixStage.prefixSupport old n).sup id :=
      Finset.le_sup (f := id) hmem
    exact lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _)
  obtain ⟨w, P, hPQ, hPK⟩ := exists_preparedQ K L s H hH Q hpool old hold n z' hz
    (Klr.StageErrorBudget.rational n) (Klr.StageErrorBudget.rational_pos n)
  obtain ⟨R, hRK⟩ := StageOneStep.result_of_preparedL (K w) (L n w + 1) s H old hold n z'
    (Klr.StageErrorBudget.rational_pos n) P (fun b hb => by
      have := hPK b hb; omega) hz
  have hstep := R.to_step P.goodPool.2.2.1
  refine ⟨R.block, R.horizon, { hstep with above := ?_ }, ?_⟩
  · intro p hp
    exact (le_max_left z _).trans (hstep.above p hp)
  · refine ⟨w, P.pool, hPQ, fun p hp => R.support_subset hp, R.program, R.code, R.runs,
      R.valid, R.code_rank.trans R.block_rank.symm, ?_, R.event_eq⟩
    rw [R.code_rank]
    have := hRK
    omega

end KLGen.ConfinedStageConstruction
