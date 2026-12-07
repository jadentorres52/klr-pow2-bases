module

public import KLGen.LM.StageRankCode
public import KLGen.LM.StageFiniteScan
public import KLGen.LM.StageRankLimitMeasure

/-!
# Exact rational partial-rank and rank-drop probabilities

The finite rank predicates are evaluated on actual adaptive transcripts,
under the finitely conditioned affine law. Summing over a fixed finite list
of scans gives total computable rational sequences whose real values are
exactly the partial-rank and dropped-by-time masses used by the horizon
convergence theorem.
-/

@[expose] public section

namespace KLGen.StageRankProbability

open SparseListSearch StageRankCode Klr.RationalComputability KLBase
open scoped BigOperators

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

variable (𝔭) in
/-- Exact finite partial-rank probability for one scan. -/
def partialProbability (cs : List AffineCode.Data) (π : (ScanRule 𝔯))
    (G : List ℕ) (c : AffineCode.Data) (V : ℕ) : ℚ :=
  StageFiniteScan.probability 𝔭 cs π V (partialTest 𝔭 π G c)

variable (𝔭) in
/-- Exact finite probability that full unread rank has already been lost. -/
def dropProbability (cs : List AffineCode.Data) (π : (ScanRule 𝔯))
    (G : List ℕ) (c : AffineCode.Data) (V : ℕ) : ℚ :=
  StageFiniteScan.probability 𝔭 cs π V (dropTest 𝔭 π G c)

theorem computable_partialProbability (π : (ScanRule 𝔯)) {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {G : α → List ℕ}
    {c : α → AffineCode.Data} {V : α → ℕ}
    (hcs : Computable cs) (hG : Computable G) (hc : Computable c) (hV : Computable V) :
    Computable (fun p => partialProbability 𝔭 (cs p) π (G p) (c p) (V p)) :=
  StageFiniteScan.computable_probability (𝔭 := 𝔭) π hcs hV
    (computable_partialTest (𝔭 := 𝔭) π (hG.comp Computable.fst)
      (hc.comp Computable.fst) Computable.snd).to₂

theorem computable_dropProbability (π : (ScanRule 𝔯)) {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {G : α → List ℕ}
    {c : α → AffineCode.Data} {V : α → ℕ}
    (hcs : Computable cs) (hG : Computable G) (hc : Computable c) (hV : Computable V) :
    Computable (fun p => dropProbability 𝔭 (cs p) π (G p) (c p) (V p)) :=
  StageFiniteScan.computable_probability (𝔭 := 𝔭) π hcs hV
    (computable_dropTest (𝔭 := 𝔭) π (hG.comp Computable.fst)
      (hc.comp Computable.fst) Computable.snd).to₂

theorem partialProbability_eq_measureReal (cs : List AffineCode.Data) (π : (ScanRule 𝔯))
    (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : Entry) (ha : GoodEntry 𝔭 G.length m r a) (y : Fin r → ZMod 𝔭) (V : ℕ) :
    (partialProbability 𝔭 cs π G a.2 V : ℝ) =
      (StageFiniteProbability.law 𝔯 𝔭 cs).real (LateDropBound.partialEvent
        (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y) π V) := by
  rw [partialProbability, StageFiniteScan.probability_eq_measureReal]
  apply congrArg (StageFiniteProbability.law 𝔯 𝔭 cs).real
  ext X
  exact partialTest_eq_true π G hG a ha y (π.transcript X V)

theorem dropProbability_eq_measureReal (cs : List AffineCode.Data) (π : (ScanRule 𝔯))
    (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : Entry) (ha : GoodEntry 𝔭 G.length m r a) (y : Fin r → ZMod 𝔭) (V : ℕ) :
    (dropProbability 𝔭 cs π G a.2 V : ℝ) =
      (StageFiniteProbability.law 𝔯 𝔭 cs).real (StageRankLimit.droppedBy
        (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y) π V) := by
  rw [dropProbability, StageFiniteScan.probability_eq_measureReal]
  apply congrArg (StageFiniteProbability.law 𝔯 𝔭 cs).real
  ext X
  exact (dropTest_eq_true π G hG a ha y (π.transcript X V)).trans
    (StageRankLimit.mem_droppedBy_iff _ _ _ _).symm

variable (𝔭) in
/-- Sum over a fixed protected list. The scan list is part of the program,
while the old affine codes, pool, candidate code, and horizon vary. -/
def partialSum (rules : List (ScanRule 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (c : AffineCode.Data) (V : ℕ) : ℚ :=
  (rules.map fun π => partialProbability 𝔭 cs π G c V).sum

variable (𝔭) in
/-- Sum of finite dropped-by-time probabilities over the same protected list. -/
def dropSum (rules : List (ScanRule 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (c : AffineCode.Data) (V : ℕ) : ℚ :=
  (rules.map fun π => dropProbability 𝔭 cs π G c V).sum

theorem computable_partialSum (rules : List (ScanRule 𝔯)) {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {G : α → List ℕ}
    {c : α → AffineCode.Data} {V : α → ℕ}
    (hcs : Computable cs) (hG : Computable G) (hc : Computable c) (hV : Computable V) :
    Computable (fun p => partialSum 𝔭 rules (cs p) (G p) (c p) (V p)) := by
  induction rules with
  | nil => exact Computable.const 0
  | cons π rules ih =>
    exact primrec_rat_add.to_comp.comp (computable_partialProbability (𝔭 := 𝔭) π hcs hG hc hV) ih

theorem computable_dropSum (rules : List (ScanRule 𝔯)) {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {G : α → List ℕ}
    {c : α → AffineCode.Data} {V : α → ℕ}
    (hcs : Computable cs) (hG : Computable G) (hc : Computable c) (hV : Computable V) :
    Computable (fun p => dropSum 𝔭 rules (cs p) (G p) (c p) (V p)) := by
  induction rules with
  | nil => exact Computable.const 0
  | cons π rules ih =>
    exact primrec_rat_add.to_comp.comp (computable_dropProbability (𝔭 := 𝔭) π hcs hG hc hV) ih

theorem partialSum_eq_partialMass (rules : List (ScanRule 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : Entry) (ha : GoodEntry 𝔭 G.length m r a) (y : Fin r → ZMod 𝔭) (V : ℕ) :
    (partialSum 𝔭 rules cs G a.2 V : ℝ) = StageRankLimit.partialMass
      (StageFiniteProbability.law 𝔯 𝔭 cs)
      (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y) rules.get V := by
  have hsum : partialSum 𝔭 rules cs G a.2 V =
      ∑ i : Fin rules.length, partialProbability 𝔭 cs (rules.get i) G a.2 V := by
    unfold partialSum
    conv_lhs => rw [← List.ofFn_get rules, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact partialProbability_eq_measureReal cs (rules.get i) G hG a ha y V

theorem dropSum_eq_dropMass (rules : List (ScanRule 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : Entry) (ha : GoodEntry 𝔭 G.length m r a) (y : Fin r → ZMod 𝔭) (V : ℕ) :
    (dropSum 𝔭 rules cs G a.2 V : ℝ) = StageRankLimit.dropMass
      (StageFiniteProbability.law 𝔯 𝔭 cs)
      (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y) rules.get V := by
  have hsum : dropSum 𝔭 rules cs G a.2 V =
      ∑ i : Fin rules.length, dropProbability 𝔭 cs (rules.get i) G a.2 V := by
    unfold dropSum
    conv_lhs => rw [← List.ofFn_get rules, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hsum, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact dropProbability_eq_measureReal cs (rules.get i) G hG a ha y V

/-- Ordinary finite data accepted by the two horizon sequences. -/
abbrev Input := (List AffineCode.Data × List ℕ) × AffineCode.Data

variable (𝔭) in
/-- The actual rational sequence `u` for the horizon search. -/
def u (rules : List (ScanRule 𝔯)) (input : Input) (n : ℕ) : ℚ :=
  partialSum 𝔭 rules input.1.1 input.1.2 input.2 n

variable (𝔭) in
/-- The actual rational sequence `v` for the horizon search. -/
def v (rules : List (ScanRule 𝔯)) (input : Input) (n : ℕ) : ℚ :=
  dropSum 𝔭 rules input.1.1 input.1.2 input.2 n

theorem computable_u (rules : List (ScanRule 𝔯)) : Computable₂ (u 𝔭 rules) :=
  computable_partialSum rules
    (Computable.fst.comp (Computable.fst.comp Computable.fst))
    (Computable.snd.comp (Computable.fst.comp Computable.fst))
    (Computable.snd.comp Computable.fst) Computable.snd

theorem computable_v (rules : List (ScanRule 𝔯)) : Computable₂ (v 𝔭 rules) :=
  computable_dropSum rules
    (Computable.fst.comp (Computable.fst.comp Computable.fst))
    (Computable.snd.comp (Computable.fst.comp Computable.fst))
    (Computable.snd.comp Computable.fst) Computable.snd

/-- The horizon search is partial recursive for the actual finite rank
probabilities, uniformly in the old codes, pool, candidate, and integer advice. -/
theorem partrec_horizonSearch (rules : List (ScanRule 𝔯)) (error : ℚ) :
    Partrec (Klr.StageHorizon.search error (u 𝔭 rules) (v 𝔭 rules)) :=
  Klr.StageHorizon.partrec_search error (computable_u (𝔭 := 𝔭) rules) (computable_v (𝔭 := 𝔭) rules)

/-- The concrete finite probability sequences make the bounded-advice
horizon search halt for every checked candidate satisfying the two actual
high/low mass bounds. Every returned horizon has the required first-drop
tail estimate. -/
theorem exists_bounded_horizon_search
    (rules : List (ScanRule 𝔯)) (cs : List AffineCode.Data)
    (G : List ℕ) (hG : G.Nodup) {m r : ℕ}
    (a : Entry) (ha : GoodEntry 𝔭 G.length m r a) (y : Fin r → ZMod 𝔭)
    (H : Fin rules.length → Set (ℕ → Fin 𝔯)) {error : ℚ} (herror : 0 < error)
    [MeasureTheory.IsProbabilityMeasure (StageFiniteProbability.law 𝔯 𝔭 cs)]
    (hhigh : (∑ i : Fin rules.length, (StageFiniteProbability.law 𝔯 𝔭 cs).real
      ((rules.get i).observationMap ⁻¹' H i ∩
        {X | 0 < PoolQuery.missedCount (rules.get i) G.toFinset
          ((rules.get i).observationMap X)})) < (error : ℝ))
    (hlow : (∑ i : Fin rules.length, (StageFiniteProbability.law 𝔯 𝔭 cs).real
      ((rules.get i).observationMap ⁻¹' (H i)ᶜ ∩
        LateDropBound.hasDrop (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y)
          (rules.get i))) < (error : ℝ)) :
    ∃ advice, advice ≤ Klr.StageHorizon.adviceBound error rules.length ∧
      (Klr.StageHorizon.search error (u 𝔭 rules) (v 𝔭 rules) (((cs, G), a.2), advice)).Dom ∧
      ∀ horizon,
        horizon ∈ Klr.StageHorizon.search error (u 𝔭 rules) (v 𝔭 rules) (((cs, G), a.2), advice) →
        Klr.StageHorizon.Accepted error (u 𝔭 rules ((cs, G), a.2))
          (v 𝔭 rules ((cs, G), a.2)) advice horizon ∧
        (∑ i : Fin rules.length, (StageFiniteProbability.law 𝔯 𝔭 cs).real
          (StoppingTranscript.rankDropTailEvent
            (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y) (rules.get i) horizon)) <
          2 * (error : ℝ) := by
  have hsubset : (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y).support ⊆
      G.toFinset := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (List.get_mem _ _)
  have h := StageRankLimit.exists_bounded_advice_search_of_rank_probabilities
    (u := u 𝔭 rules) (v := v 𝔭 rules) herror ((cs, G), a.2)
    (StageFiniteProbability.law 𝔯 𝔭 cs)
    (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y) rules.get G.toFinset hsubset H
    (fun n => partialSum_eq_partialMass rules cs G hG a ha y n)
    (fun n => dropSum_eq_dropMass rules cs G hG a ha y n) hhigh hlow
  simpa only [Fintype.card_fin] using h

end KLGen.StageRankProbability
