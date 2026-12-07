module

public import KLGen.LM.StageConditionalScan
public import KLGen.LM.StageHorizonChoice
public import KLGen.LM.StageRankCode

/-!
# The actual computable finite syndrome objective

This combines the executable support-wager and partial-rank tests with exact
finite conditional integration. For a fixed protected list of strategies,
the whole objective is uniformly computable in the pool, candidate, horizon,
and syndrome. Its values are the conditional integrals used in the analytic
syndrome-choice theorem.
-/

@[expose] public section

noncomputable section

namespace KLGen.StageSyndromeObjective

open MeasureTheory ProbabilityTheory SparseSearch SparseListSearch StageCandidate KLBase
open StageFiniteWager Klr.RationalComputability
open scoped BigOperators

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

variable (𝔭) in
/-- Rational value of the finite objective on one answer transcript. -/
def statistic (s : (Strategy 𝔯)) (G : List ℕ) (a : Entry) (v : List (Fin 𝔯)) : ℚ :=
  truncatedCandidate s.normalize.scan (StageFiniteWager.normalizedWager s) G a v +
    if StageRankCode.partialTest 𝔭 s.normalize.scan G a.2 v then 1 else 0

theorem computable_statistic (s : (Strategy 𝔯)) {α : Type*} [Primcodable α]
    {G : α → List ℕ} {a : α → Entry} {v : α → List (Fin 𝔯)}
    (hG : Computable G) (ha : Computable a) (hv : Computable v) :
    Computable (fun p => statistic 𝔭 s (G p) (a p) (v p)) := by
  have ht := computable_normalized_truncatedCandidate s hG ha hv
  have hp := StageRankCode.computable_partialTest (𝔭 := 𝔭) s.normalize.scan hG
    (Computable.snd.comp ha) hv
  exact (primrec_rat_add.to_comp.comp ht
    (Computable.cond hp (Computable.const (1 : ℚ)) (Computable.const 0))).of_eq
      fun _ => by simp only [statistic, Bool.cond_eq_ite]

variable (𝔭) in
/-- Actual conditional expectation of one strategy's finite objective. -/
def oneCost (s : (Strategy 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (a : Entry) (V : ℕ) (y : List ℕ) : ℚ :=
  StageConditionalScan.expectation 𝔭 cs G a.2 y s.normalize.scan V (statistic 𝔭 s G a)

theorem computable_oneCost (s : (Strategy 𝔯)) {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {G : α → List ℕ} {a : α → Entry}
    {V : α → ℕ} {y : α → List ℕ}
    (hcs : Computable cs) (hG : Computable G) (ha : Computable a)
    (hV : Computable V) (hy : Computable y) :
    Computable (fun p => oneCost 𝔭 s (cs p) (G p) (a p) (V p) (y p)) :=
  StageConditionalScan.computable_expectation (𝔭 := 𝔭) s.normalize.scan hcs hG
    (Computable.snd.comp ha) hy hV
    (computable_statistic (𝔭 := 𝔭) s (hG.comp Computable.fst) (ha.comp Computable.fst) Computable.snd).to₂

variable (𝔭) in
/-- Sum the exact conditional costs over the fixed protected strategy list. -/
def cost (rules : List (Strategy 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (a : Entry) (V : ℕ) (y : List ℕ) : ℚ :=
  (rules.map fun s => oneCost 𝔭 s cs G a V y).sum

theorem computable_cost (rules : List (Strategy 𝔯)) {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {G : α → List ℕ} {a : α → Entry}
    {V : α → ℕ} {y : α → List ℕ}
    (hcs : Computable cs) (hG : Computable G) (ha : Computable a)
    (hV : Computable V) (hy : Computable y) :
    Computable (fun p => cost 𝔭 rules (cs p) (G p) (a p) (V p) (y p)) := by
  induction rules with
  | nil => exact Computable.const 0
  | cons s rules ih =>
    exact primrec_rat_add.to_comp.comp (computable_oneCost (𝔭 := 𝔭) s hcs hG ha hV hy) ih

theorem statistic_transcript (s : (Strategy 𝔯)) (G : List ℕ) (hG : G.Nodup)
    {m r : ℕ} (a : Entry) (ha : GoodEntry 𝔭 G.length m r a)
    (z : Fin r → ZMod 𝔭) (V : ℕ) (X : (ℕ → Fin 𝔯)) :
    (statistic 𝔭 s G a (s.normalize.scan.transcript X V) : ℝ) =
      (truncated s.normalize.scan (StageFiniteWager.normalizedWager s)
        (block (𝔯 := 𝔯) G.get hG.injective_get a ha z).support (s.normalize.scan.transcript X V) : ℝ) +
      (LateDropBound.partialEvent (block (𝔯 := 𝔯) G.get hG.injective_get a ha z)
        s.normalize.scan V).indicator (fun _ => (1 : ℝ)) X := by
  rw [statistic, Rat.cast_add, truncatedCandidate_eq_block _ _ G hG a ha z]
  congr 1
  have he := StageRankCode.partialTest_eq_true (𝔭 := 𝔭) s.normalize.scan G hG a ha z
    (s.normalize.scan.transcript X V)
  change _ ↔ _ at he
  by_cases hx : X ∈ LateDropBound.partialEvent (block (𝔯 := 𝔯) G.get hG.injective_get a ha z)
      s.normalize.scan V
  · have ht := he.mpr hx
    simp only [ht, ite_true, Rat.cast_one, Set.indicator_of_mem hx]
  · have ht := mt he.mp hx
    simp only [ht, Bool.false_eq_true, ite_false, Rat.cast_zero, Set.indicator_of_notMem hx]

/-- The finite rational total is exactly the actual syndrome objective. -/
theorem cost_eq_integral (rules : List (Strategy 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : Entry) (ha : GoodEntry 𝔭 G.length m r a) (V : ℕ) (y : List ℕ)
    (z : Fin r → ZMod 𝔭) :
    (cost 𝔭 rules cs G a V y : ℝ) =
      ∫ X, StageHorizonChoice.objective (block (𝔯 := 𝔯) G.get hG.injective_get a ha z)
        (fun i : Fin rules.length => (rules.get i).normalize.scan)
        (fun i : Fin rules.length => StageFiniteWager.normalizedWager (rules.get i)) V X
        ∂cond (StageFiniteProbability.law 𝔯 𝔭 cs)
          (block (𝔯 := 𝔯) G.get hG.injective_get a ha (wordVector r y)).event := by
  let μ := cond (StageFiniteProbability.law 𝔯 𝔭 cs)
    (block (𝔯 := 𝔯) G.get hG.injective_get a ha (wordVector r y)).event
  have hs : (rules.map fun s => (oneCost 𝔭 s cs G a V y : ℝ)).sum =
      ∑ i : Fin rules.length, (oneCost 𝔭 (rules.get i) cs G a V y : ℝ) := by
    conv_lhs => rw [← List.ofFn_get rules, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [cost, Rat.cast_list_sum, List.map_map]
  change (rules.map fun s => (oneCost 𝔭 s cs G a V y : ℝ)).sum = _
  rw [hs]
  simp only [StageHorizonChoice.objective]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [oneCost, StageConditionalScan.expectation_eq_integral cs G hG a ha]
    exact integral_congr_ae (Filter.Eventually.of_forall
      (statistic_transcript (rules.get i) G hG a ha z V))
  · intro i _
    exact (StageHorizonChoice.integrable_truncated μ _ _ _ V
      (StageFiniteWager.normalizedWager_abs_le_half (rules.get i))).add
      ((integrable_const (1 : ℝ)).indicator (LateDropBound.measurableSet_partialEvent _ _ _))

variable (𝔭) in
/-- The chosen syndrome is a total finite computation, and is never advice. -/
noncomputable def chosen (rules : List (Strategy 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (a : Entry) (V : ℕ) : List ℕ :=
  StageSyndrome.choose 𝔭 (AffineCode.rank a.2) (cost 𝔭 rules cs G a V)

theorem computable_chosen (rules : List (Strategy 𝔯)) {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {G : α → List ℕ} {a : α → Entry} {V : α → ℕ}
    (hcs : Computable cs) (hG : Computable G) (ha : Computable a) (hV : Computable V) :
    Computable (fun p => chosen 𝔭 rules (cs p) (G p) (a p) (V p)) :=
  StageSyndrome.computable_choose (AffineCode.computable_rank.comp (Computable.snd.comp ha))
    (computable_cost (𝔭 := 𝔭) rules (hcs.comp Computable.fst) (hG.comp Computable.fst)
      (ha.comp Computable.fst) (hV.comp Computable.fst) Computable.snd).to₂

theorem chosen_min (rules : List (Strategy 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (a : Entry) (V : ℕ) (y : List ℕ)
    (hy : y ∈ SparseSearch.words 𝔭 (AffineCode.rank a.2)) :
    cost 𝔭 rules cs G a V (chosen 𝔭 rules cs G a V) ≤ cost 𝔭 rules cs G a V y :=
  StageSyndrome.choose_min _ _ y hy

/-- The computed syndrome is an exact minimizer of the actual conditional
integral, with respect to every mathematical syndrome vector. -/
theorem chosen_minimizes_integral (rules : List (Strategy 𝔯))
    (cs : List AffineCode.Data) (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : Entry) (ha : GoodEntry 𝔭 G.length m r a) (V : ℕ) :
    ∀ z : Fin r → ZMod 𝔭,
      (∫ X, StageHorizonChoice.objective (block (𝔯 := 𝔯) G.get hG.injective_get a ha 0)
        (fun i : Fin rules.length => (rules.get i).normalize.scan)
        (fun i : Fin rules.length => StageFiniteWager.normalizedWager (rules.get i)) V X
        ∂cond (StageFiniteProbability.law 𝔯 𝔭 cs)
          (block (𝔯 := 𝔯) G.get hG.injective_get a ha (wordVector r (chosen 𝔭 rules cs G a V))).event) ≤
      ∫ X, StageHorizonChoice.objective (block (𝔯 := 𝔯) G.get hG.injective_get a ha 0)
        (fun i : Fin rules.length => (rules.get i).normalize.scan)
        (fun i : Fin rules.length => StageFiniteWager.normalizedWager (rules.get i)) V X
        ∂cond (StageFiniteProbability.law 𝔯 𝔭 cs) (block (𝔯 := 𝔯) G.get hG.injective_get a ha z).event := by
  intro z
  let yz := List.ofFn (fun i : Fin r => (z i).val)
  have hyz : yz ∈ SparseSearch.words 𝔭 (AffineCode.rank a.2) := by
    rw [ha.2.2.2.1]
    exact SparseSearch.ofFn_val_mem_words z
  have hq := chosen_min rules cs G a V yz hyz
  have hreal : (cost 𝔭 rules cs G a V (chosen 𝔭 rules cs G a V) : ℝ) ≤
      (cost 𝔭 rules cs G a V yz : ℝ) := by exact_mod_cast hq
  rw [cost_eq_integral rules cs G hG a ha V (chosen 𝔭 rules cs G a V) 0,
    cost_eq_integral rules cs G hG a ha V yz 0] at hreal
  simpa only [yz, wordVector_ofFn] using hreal

variable (𝔭) in
/-- Finish the stage from a reconstructed horizon, with no syndrome or
certificate supplied as additional input. -/
noncomputable def finish (rules : List (Strategy 𝔯)) (cs : List AffineCode.Data)
    (p : (List ℕ × Entry) × ℕ) : Part AffineCode.Data :=
  StageCandidateCode.reconstruct (𝔯 := 𝔯) 𝔭 ((p.1.1, p.1.2.2), chosen 𝔭 rules cs p.1.1 p.1.2 p.2)

theorem partrec_finish (rules : List (Strategy 𝔯)) (cs : List AffineCode.Data) :
    Partrec (finish 𝔭 rules cs) := by
  have hG : Computable (fun p : (List ℕ × Entry) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have ha : Computable (fun p : (List ℕ × Entry) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  exact (StageCandidateCode.partrec_reconstruct (𝔯 := 𝔯) (𝔭 := 𝔭)).comp
    ((hG.pair (Computable.snd.comp ha)).pair
      (computable_chosen (𝔭 := 𝔭) rules (Computable.const cs) hG ha Computable.snd))

theorem finish_halts (rules : List (Strategy 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : Entry) (ha : GoodEntry 𝔭 G.length m r a) (V : ℕ) :
    ∃ c ∈ finish 𝔭 rules cs ((G, a), V),
      AffineCode.valid 𝔭 c = true ∧ AffineCode.rank c = r ∧
        AffineCode.event 𝔯 𝔭 c = (block (𝔯 := 𝔯) G.get hG.injective_get a ha
          (wordVector r (chosen 𝔭 rules cs G a V))).event :=
  StageCandidateCode.exists_reconstructed_code G hG a ha (chosen 𝔭 rules cs G a V)

end KLGen.StageSyndromeObjective
