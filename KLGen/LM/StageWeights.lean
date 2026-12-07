module

public import KLGen.LM.SparseListWeights
public import KLGen.LM.Normalize
public import KLGen.LM.HorizonLaw
public import KLGen.LM.BlockProductAnswer
public import KLGen.LM.DropEvents
public import KLGen.LM.EarlyLateWagers
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Actual all-time wager weights for a finite stage

For a fresh scan, a position receives at most one wager along any input.
The all-time absolute wager on a finite support is therefore a finite sum,
even though the relevant query times need not have a uniform finite bound.
Over `Fin 𝔯` only the *realized* squared fractions have a pathwise budget. At a
position read fairly (every answer has conditional mass `1/𝔯`) the expected
realized square is `(1/𝔯) Σ_e f(e)^2`, which dominates the squared scaled wager
`w = (1/𝔯) Σ_e |f(e)|` by Cauchy–Schwarz. Hence the expected square budget of
the wagers at fairly read positions is at most `1/2`.

The incidence estimate for the actual executable sparse list, Cauchy–Schwarz
and the arithmetic–geometric mean inequality then bound the average expected
all-time support wager under any law reading the pool fairly, in particular
the current finite affine stage law.
-/

@[expose] public section

namespace KLGen.StageWeights

open MeasureTheory KLBase
open scoped BigOperators ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- The absolute wager charged to a position, zero if that position is never
queried on this input. Freshness makes the series have at most one nonzero term. -/
noncomputable def wagerAt (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ) (a : ℕ) (X : (ℕ → Fin 𝔯)) : ℝ := by
  classical
  exact ∑' t : ℕ, if π.query (π.transcript X t) = a then |w (π.transcript X t)| else 0

/-- The all-time absolute wager charged to a finite support. -/
noncomputable def supportWager (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ)
    (S : Finset ℕ) (X : (ℕ → Fin 𝔯)) : ℝ :=
  ∑ a ∈ S, wagerAt π w a X

theorem wagerAt_nonneg (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ) (a : ℕ) (X : (ℕ → Fin 𝔯)) :
    0 ≤ wagerAt π w a X := by
  classical
  exact tsum_nonneg fun t => by split_ifs <;> positivity

theorem supportWager_nonneg (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ) (S : Finset ℕ) (X : (ℕ → Fin 𝔯)) :
    0 ≤ supportWager π w S X :=
  Finset.sum_nonneg fun a _ => wagerAt_nonneg π w a X

theorem wagerAt_eq_of_query (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ) (X : (ℕ → Fin 𝔯)) (t : ℕ) :
    wagerAt π w (π.query (π.transcript X t)) X = |w (π.transcript X t)| := by
  classical
  rw [wagerAt, tsum_eq_single t]
  · simp
  · intro s hst
    have hq : π.query (π.transcript X s) ≠ π.query (π.transcript X t) :=
      fun h => hst (π.query_injective X h)
    simp [hq]

theorem wagerAt_eq_zero_of_not_queried (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ)
    (a : ℕ) (X : (ℕ → Fin 𝔯)) (ha : ∀ t, π.query (π.transcript X t) ≠ a) :
    wagerAt π w a X = 0 := by
  classical
  simp [wagerAt, ha]

theorem measurable_wagerAt (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ) (a : ℕ) :
    Measurable (wagerAt π w a) := by
  classical
  apply Measurable.tsum
  intro t
  exact DropEvents.measurable_transcript_eval π t
    (fun v => if π.query v = a then |w v| else 0)

theorem measurable_supportWager (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ) (S : Finset ℕ) :
    Measurable (supportWager π w S) :=
  Finset.measurable_sum S fun a _ => measurable_wagerAt π w a

/-- All query times in a fixed finite support form a finite set, by freshness. -/
theorem finite_queryTimes (π : (ScanRule 𝔯)) (S : Finset ℕ) (X : (ℕ → Fin 𝔯)) :
    {t : ℕ | π.query (π.transcript X t) ∈ S}.Finite :=
  S.finite_toSet.preimage (π.query_injective X).injOn

noncomputable def queryTimes (π : (ScanRule 𝔯)) (S : Finset ℕ) (X : (ℕ → Fin 𝔯)) : Finset ℕ :=
  (finite_queryTimes π S X).toFinset

@[simp] theorem mem_queryTimes (π : (ScanRule 𝔯)) (S : Finset ℕ) (X : (ℕ → Fin 𝔯)) (t : ℕ) :
    t ∈ queryTimes π S X ↔ π.query (π.transcript X t) ∈ S := by
  simp [queryTimes]

/-- Reindexing by the actual fresh query times is exact, for any function that
vanishes at zero. Positions never queried contribute zero. -/
theorem sum_wagerAt_comp_eq (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ)
    (S : Finset ℕ) (X : (ℕ → Fin 𝔯)) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ a ∈ S, f (wagerAt π w a X)) =
      ∑ t ∈ queryTimes π S X, f |w (π.transcript X t)| := by
  classical
  let q : ℕ → ℕ := fun t => π.query (π.transcript X t)
  have hsub : (queryTimes π S X).image q ⊆ S := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact (mem_queryTimes π S X t).mp ht
  calc
    _ = ∑ a ∈ (queryTimes π S X).image q, f (wagerAt π w a X) := by
      symm
      apply Finset.sum_subset hsub
      intro a ha hnot
      have hn : ∀ t, q t ≠ a := by
        intro t ht
        exact hnot (Finset.mem_image.mpr ⟨t,
          (mem_queryTimes π S X t).mpr (by change q t ∈ S; rw [ht]; exact ha), ht⟩)
      rw [wagerAt_eq_zero_of_not_queried π w a X hn, hf]
    _ = ∑ t ∈ queryTimes π S X, f (wagerAt π w (q t) X) := by
      rw [Finset.sum_image]
      intro i _ j _ hij
      exact π.query_injective X hij
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      rw [show q t = π.query (π.transcript X t) from rfl, wagerAt_eq_of_query]

/-- The finite-position definition agrees with the paper's all-time sum over
queries into the support. -/
theorem supportWager_eq_tsum (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ)
    (S : Finset ℕ) (X : (ℕ → Fin 𝔯)) :
    supportWager π w S X =
      ∑' t : ℕ, if π.query (π.transcript X t) ∈ S then |w (π.transcript X t)| else 0 := by
  classical
  change (∑ a ∈ S, id (wagerAt π w a X)) = _
  rw [sum_wagerAt_comp_eq π w S X id rfl]
  rw [tsum_eq_sum (s := queryTimes π S X)]
  · apply Finset.sum_congr rfl
    intro t ht
    simp [(mem_queryTimes π S X t).mp ht]
  · intro t ht
    simp only [mem_queryTimes] at ht
    simp [ht]

/-- Finite query horizons contribute no more than the complete support wager. -/
theorem partial_supportWager_le (π : (ScanRule 𝔯)) (w : List (Fin 𝔯) → ℝ)
    (S : Finset ℕ) (X : (ℕ → Fin 𝔯)) (N : ℕ) :
    (∑ t ∈ Finset.range N,
      if π.query (π.transcript X t) ∈ S then |w (π.transcript X t)| else 0) ≤
        supportWager π w S X := by
  classical
  have hs : Summable (fun t : ℕ =>
      if π.query (π.transcript X t) ∈ S then |w (π.transcript X t)| else 0) := by
    apply summable_of_ne_finset_zero (s := queryTimes π S X)
    intro t ht
    simp only [mem_queryTimes] at ht
    simp [ht]
  rw [supportWager_eq_tsum]
  exact hs.sum_le_tsum _ (fun t _ => by split_ifs <;> positivity)

/-- The actual early rank-drop wager total is dominated by the finite
support-wager sum through the same horizon. -/
theorem earlyWager_le_partial_supportWager (B : ℕ → (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯))
    (w : List (Fin 𝔯) → ℝ) (V : ℕ → ℕ) (j : ℕ) (X : (ℕ → Fin 𝔯)) :
    EarlyLateWagers.earlyWager B π w V j X ≤
      ∑ t ∈ Finset.range (V j),
        if π.query (π.transcript X t) ∈ (B j).support then |w (π.transcript X t)| else 0 := by
  classical
  unfold EarlyLateWagers.earlyWager
  apply Finset.sum_le_sum
  intro t ht
  by_cases h : DropEvents.atTime B π j X t
  · simp only [EarlyLateWagers.blockWager, h, ↓reduceIte, h.1, le_refl]
  · simp only [EarlyLateWagers.blockWager, h, ↓reduceIte]
    split_ifs <;> positivity

/-- The actual early rank-drop wager total is dominated by the all-time
wager total on the block's support. -/
theorem earlyWager_le_supportWager (B : ℕ → (AffineBlock 𝔯 𝔭)) (π : (ScanRule 𝔯))
    (w : List (Fin 𝔯) → ℝ) (V : ℕ → ℕ) (j : ℕ) (X : (ℕ → Fin 𝔯)) :
    EarlyLateWagers.earlyWager B π w V j X ≤ supportWager π w (B j).support X :=
  (earlyWager_le_partial_supportWager B π w V j X).trans
    (partial_supportWager_le π w (B j).support X (V j))

/-! ### Expected square budget at fairly read positions -/

/-- Reads of positions in `G` are fair under `μ`, for every scan. -/
def FairOn (μ : Measure (ℕ → Fin 𝔯)) (G : Finset ℕ) : Prop :=
  ∀ (π : ScanRule 𝔯) (v : List (Fin 𝔯)), π.query v ∈ G → ∀ d : Fin 𝔯,
    μ (StoppingTranscript.inputEvent π (v ++ [d])) =
      (𝔯 : ℝ≥0∞)⁻¹ * μ (StoppingTranscript.inputEvent π v)

theorem FairOn.mono {μ : Measure (ℕ → Fin 𝔯)} {G H : Finset ℕ} (h : FairOn μ H) (hGH : G ⊆ H) :
    FairOn μ G := fun π v hv d => h π v (hGH hv) d

/-- Integrals of transcript functionals are finite sums over answer vectors. -/
theorem lintegral_transcript (μ : Measure (ℕ → Fin 𝔯)) (π : ScanRule 𝔯) (n : ℕ)
    (g : List (Fin 𝔯) → ℝ≥0∞) :
    ∫⁻ X, g (π.transcript X n) ∂μ =
      ∑ a : Fin n → Fin 𝔯, g (List.ofFn a) *
        μ (StoppingTranscript.inputEvent π (List.ofFn a)) := by
  have hmeas := HorizonLaw.measurable_prefixAnswers π n
  calc ∫⁻ X, g (π.transcript X n) ∂μ
      = ∫⁻ X, (fun a => g (List.ofFn a)) (HorizonLaw.prefixAnswers π n X) ∂μ := by
        simp only [HorizonLaw.ofFn_prefixAnswers]
    _ = ∫⁻ a, g (List.ofFn a) ∂(μ.map (HorizonLaw.prefixAnswers π n)) :=
        (lintegral_map (μ := μ) (f := fun a : Fin n → Fin 𝔯 => g (List.ofFn a))
          (measurable_of_countable _) hmeas).symm
    _ = ∑ a, g (List.ofFn a) * μ.map (HorizonLaw.prefixAnswers π n) {a} := lintegral_fintype _
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Measure.map_apply hmeas (measurableSet_singleton a),
          HorizonLaw.prefixAnswers_preimage_singleton]

/-- The next answer, as a function of the input. -/
theorem measurable_nextAnswer (π : ScanRule 𝔯) (n : ℕ) :
    Measurable (fun X : ℕ → Fin 𝔯 => X (π.query (π.transcript X n))) := by
  have h := DropEvents.measurable_transcript_eval π (n + 1)
    (fun u : List (Fin 𝔯) => u.getLastD 0)
  have heq : (fun X : ℕ → Fin 𝔯 => X (π.query (π.transcript X n))) =
      (fun X => (π.transcript X (n + 1)).getLastD 0) := by
    funext X
    simp [ScanRule.transcript_succ]
  rw [heq]
  exact h

theorem inputEvent_inter_next (π : ScanRule 𝔯) (v : List (Fin 𝔯)) (e : Fin 𝔯) :
    StoppingTranscript.inputEvent π v ∩ {X | X (π.query (π.transcript X v.length)) = e} =
      StoppingTranscript.inputEvent π (v ++ [e]) := by
  rw [BlockProductAnswer.inputEvent_snoc]
  ext X
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨hv, ?_⟩
    have hv' : π.transcript X v.length = v := hv
    change X (π.query (π.transcript X v.length)) = e at he
    rw [hv'] at he
    exact he
  · rintro ⟨hv, he⟩
    refine ⟨hv, ?_⟩
    have hv' : π.transcript X v.length = v := hv
    change X (π.query (π.transcript X v.length)) = e
    rw [hv']
    exact he

/-- Integrals of functionals of the transcript and the next answer. -/
theorem lintegral_transcript_next (μ : Measure (ℕ → Fin 𝔯)) (π : ScanRule 𝔯) (n : ℕ)
    (g : List (Fin 𝔯) → Fin 𝔯 → ℝ≥0∞) :
    ∫⁻ X, g (π.transcript X n) (X (π.query (π.transcript X n))) ∂μ =
      ∑ a : Fin n → Fin 𝔯, ∑ e : Fin 𝔯, g (List.ofFn a) e *
        μ (StoppingTranscript.inputEvent π (List.ofFn a ++ [e])) := by
  classical
  let D : Fin 𝔯 → Set (ℕ → Fin 𝔯) := fun e => {X | X (π.query (π.transcript X n)) = e}
  have hD : ∀ e, MeasurableSet (D e) := fun e =>
    measurable_nextAnswer π n (measurableSet_singleton e)
  have hpt : ∀ X, g (π.transcript X n) (X (π.query (π.transcript X n))) =
      ∑ e : Fin 𝔯, (D e).indicator (fun Y => g (π.transcript Y n) e) X := by
    intro X
    rw [Finset.sum_eq_single (X (π.query (π.transcript X n)))]
    · rw [Set.indicator_of_mem (show X ∈ D (X (π.query (π.transcript X n))) from rfl)]
    · intro e _ he
      rw [Set.indicator_of_notMem]
      exact fun h => he h.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hm : ∀ e, Measurable (fun Y => g (π.transcript Y n) e) := fun e =>
    DropEvents.measurable_transcript_eval π n (fun v => g v e)
  simp_rw [hpt]
  rw [lintegral_finsetSum _ (fun e _ => (hm e).indicator (hD e)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_indicator (hD e), lintegral_transcript (μ.restrict (D e)) π n (fun v => g v e)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Measure.restrict_apply' (hD e)]
  congr 2
  have := inputEvent_inter_next π (List.ofFn a) e
  rw [List.length_ofFn] at this
  exact this

variable [Fact (1 < 𝔯)]

/-- The realized squared normalized fraction at time `n`. -/
noncomputable def realizedSq (s : Strategy 𝔯) (X : ℕ → Fin 𝔯) (n : ℕ) : ℝ :=
  (s.reserved.pathFraction s.scan X n) ^ 2

/-- At a fairly read position, the expected squared scaled wager is at most the
expected realized squared fraction. -/
theorem lintegral_wager_sq_le (μ : Measure (ℕ → Fin 𝔯)) (s : Strategy 𝔯) (G : Finset ℕ)
    (hfair : FairOn μ G) (n : ℕ) :
    ∫⁻ X, ENNReal.ofReal (if s.scan.query (s.scan.transcript X n) ∈ G then
        (s.wager (s.scan.transcript X n)) ^ 2 else 0) ∂μ ≤
      ∫⁻ X, ENNReal.ofReal (realizedSq s X n) ∂μ := by
  classical
  have hr : (0 : ℝ) < 𝔯 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne 𝔯)
  rw [lintegral_transcript μ s.scan n
    (fun v => ENNReal.ofReal (if s.scan.query v ∈ G then (s.wager v) ^ 2 else 0))]
  have hpath : (fun X => ENNReal.ofReal (realizedSq s X n)) = fun X =>
      (fun v e => ENNReal.ofReal (((s.reserved.normalizedFraction v e : ℚ) : ℝ) ^ 2))
        (s.scan.transcript X n) (X (s.scan.query (s.scan.transcript X n))) := rfl
  rw [hpath, lintegral_transcript_next μ s.scan n
    (fun v e => ENNReal.ofReal (((s.reserved.normalizedFraction v e : ℚ) : ℝ) ^ 2))]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hq : s.scan.query (List.ofFn a) ∈ G
  · simp only [hq, if_true]
    simp_rw [hfair s.scan (List.ofFn a) hq]
    calc ENNReal.ofReal ((s.wager (List.ofFn a)) ^ 2) *
          μ (StoppingTranscript.inputEvent s.scan (List.ofFn a))
        ≤ ENNReal.ofReal ((𝔯 : ℝ)⁻¹ *
            ∑ e, ((s.reserved.normalizedFraction (List.ofFn a) e : ℚ) : ℝ) ^ 2) *
          μ (StoppingTranscript.inputEvent s.scan (List.ofFn a)) := by
          gcongr
          exact s.wager_sq_le (List.ofFn a)
      _ = ∑ e, ENNReal.ofReal (((s.reserved.normalizedFraction (List.ofFn a) e : ℚ) : ℝ) ^ 2) *
          ((𝔯 : ℝ≥0∞)⁻¹ * μ (StoppingTranscript.inputEvent s.scan (List.ofFn a))) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
            ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_natCast, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          ring
  · simp [hq]

theorem summable_realizedSq (s : Strategy 𝔯) (X : ℕ → Fin 𝔯) :
    Summable (realizedSq s X) :=
  summable_of_sum_range_le (c := (1 / 2 : ℝ)) (fun t => sq_nonneg _)
    (fun n => s.reserved.pathFraction_sq_sum_le s.scan X n)

theorem tsum_ofReal_realizedSq_le (s : Strategy 𝔯) (X : ℕ → Fin 𝔯) :
    (∑' t, ENNReal.ofReal (realizedSq s X t)) ≤ ENNReal.ofReal (1 / 2) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (f := realizedSq s X) (fun t => sq_nonneg _)
    (summable_realizedSq s X)]
  exact ENNReal.ofReal_le_ofReal (Real.tsum_le_of_sum_range_le (fun t => sq_nonneg _)
    (fun n => s.reserved.pathFraction_sq_sum_le s.scan X n))

/-- The all-time squared wagers charged to a finite support, as a time series. -/
theorem sum_wagerAt_sq_eq_tsum (s : Strategy 𝔯) (G : Finset ℕ) (X : ℕ → Fin 𝔯) :
    ENNReal.ofReal (∑ a ∈ G, (wagerAt s.scan s.wager a X) ^ 2) =
      ∑' t, ENNReal.ofReal (if s.scan.query (s.scan.transcript X t) ∈ G then
        (s.wager (s.scan.transcript X t)) ^ 2 else 0) := by
  classical
  rw [sum_wagerAt_comp_eq s.scan s.wager G X (fun x => x ^ 2) (by norm_num)]
  simp_rw [sq_abs]
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => sq_nonneg _)]
  rw [tsum_eq_sum (s := queryTimes s.scan G X)]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [if_pos ((mem_queryTimes s.scan G X t).mp ht)]
  · intro t ht
    rw [mem_queryTimes] at ht
    simp [ht]

/-- **Expected square budget.** Under a law reading `G` fairly, the expected sum of the
squared all-time wagers charged to `G` is at most `1/2`. -/
theorem lintegral_sum_wagerAt_sq_le (μ : Measure (ℕ → Fin 𝔯)) [IsProbabilityMeasure μ]
    (s : Strategy 𝔯) (G : Finset ℕ) (hfair : FairOn μ G) :
    ∫⁻ X, ENNReal.ofReal (∑ a ∈ G, (wagerAt s.scan s.wager a X) ^ 2) ∂μ ≤
      ENNReal.ofReal (1 / 2) := by
  classical
  simp_rw [sum_wagerAt_sq_eq_tsum s G]
  have hm1 : ∀ t, Measurable (fun X => ENNReal.ofReal
      (if s.scan.query (s.scan.transcript X t) ∈ G then (s.wager (s.scan.transcript X t)) ^ 2
        else 0)) := fun t =>
    DropEvents.measurable_transcript_eval s.scan t
      (fun v => ENNReal.ofReal (if s.scan.query v ∈ G then (s.wager v) ^ 2 else 0))
  have hm2 : ∀ t, Measurable (fun X => ENNReal.ofReal (realizedSq s X t)) := fun t => by
    have := DropEvents.measurable_transcript_eval s.scan (t + 1)
      (fun u : List (Fin 𝔯) => ENNReal.ofReal
        (((s.reserved.normalizedFraction u.dropLast (u.getLastD 0) : ℚ) : ℝ) ^ 2))
    have heq : (fun X => ENNReal.ofReal (realizedSq s X t)) = (fun X =>
        ENNReal.ofReal (((s.reserved.normalizedFraction (s.scan.transcript X (t + 1)).dropLast
          ((s.scan.transcript X (t + 1)).getLastD 0) : ℚ) : ℝ) ^ 2)) := by
      funext X
      simp [realizedSq, KLGen.ReservedRationalCapital.pathFraction, ScanRule.transcript_succ]
    rw [heq]
    exact this
  rw [lintegral_tsum (fun t => (hm1 t).aemeasurable)]
  calc ∑' t, ∫⁻ X, ENNReal.ofReal
        (if s.scan.query (s.scan.transcript X t) ∈ G then (s.wager (s.scan.transcript X t)) ^ 2
          else 0) ∂μ
      ≤ ∑' t, ∫⁻ X, ENNReal.ofReal (realizedSq s X t) ∂μ :=
        ENNReal.tsum_le_tsum fun t => lintegral_wager_sq_le μ s G hfair t
    _ = ∫⁻ X, ∑' t, ENNReal.ofReal (realizedSq s X t) ∂μ :=
        (lintegral_tsum (fun t => (hm2 t).aemeasurable)).symm
    _ ≤ ∫⁻ _X, ENNReal.ofReal (1 / 2) ∂μ := lintegral_mono fun X => tsum_ofReal_realizedSq_le s X
    _ = ENNReal.ofReal (1 / 2) := by simp

theorem wagerAt_le_half (s : Strategy 𝔯) (a : ℕ) (X : ℕ → Fin 𝔯) :
    wagerAt s.scan s.wager a X ≤ 1 / 2 := by
  classical
  by_cases h : ∃ t, s.scan.query (s.scan.transcript X t) = a
  · obtain ⟨t, rfl⟩ := h
    rw [wagerAt_eq_of_query]
    exact s.abs_wager_le_half _
  · push Not at h
    rw [wagerAt_eq_zero_of_not_queried s.scan s.wager a X h]
    norm_num

theorem supportWager_le_card (s : Strategy 𝔯) (S : Finset ℕ) (X : ℕ → Fin 𝔯) :
    supportWager s.scan s.wager S X ≤ S.card * (1 / 2) := by
  unfold supportWager
  calc ∑ a ∈ S, wagerAt s.scan s.wager a X ≤ ∑ _a ∈ S, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun a _ => wagerAt_le_half s a X
    _ = S.card * (1 / 2) := by simp

theorem integrable_supportWager (μ : Measure (ℕ → Fin 𝔯)) [IsFiniteMeasure μ]
    (s : Strategy 𝔯) (S : Finset ℕ) :
    Integrable (supportWager s.scan s.wager S) μ := by
  apply Integrable.of_bound (measurable_supportWager s.scan s.wager S).aestronglyMeasurable
    (S.card * (1 / 2))
  exact Filter.Eventually.of_forall fun X => by
    rw [Real.norm_eq_abs, abs_of_nonneg (supportWager_nonneg s.scan s.wager S X)]
    exact supportWager_le_card s S X

/-- The real-valued expected square budget. -/
theorem integral_sum_wagerAt_sq_le (μ : Measure (ℕ → Fin 𝔯)) [IsProbabilityMeasure μ]
    (s : Strategy 𝔯) (G : Finset ℕ) (hfair : FairOn μ G) :
    ∫ X, ∑ a ∈ G, (wagerAt s.scan s.wager a X) ^ 2 ∂μ ≤ 1 / 2 := by
  have hnn : 0 ≤ᵐ[μ] fun X => ∑ a ∈ G, (wagerAt s.scan s.wager a X) ^ 2 :=
    Filter.Eventually.of_forall fun X => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hmeas : AEStronglyMeasurable (fun X => ∑ a ∈ G, (wagerAt s.scan s.wager a X) ^ 2) μ :=
    (Finset.measurable_sum G fun a _ =>
      (measurable_wagerAt s.scan s.wager a).pow_const 2).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas]
  have h := lintegral_sum_wagerAt_sq_le μ s G hfair
  have hfin : (∫⁻ X, ENNReal.ofReal (∑ a ∈ G, (wagerAt s.scan s.wager a X) ^ 2) ∂μ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  calc (∫⁻ X, ENNReal.ofReal (∑ a ∈ G, (wagerAt s.scan s.wager a X) ^ 2) ∂μ).toReal
      ≤ (ENNReal.ofReal (1 / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    _ = 1 / 2 := ENNReal.toReal_ofReal (by norm_num)

/-- Injectively labeling a finite pool preserves the support sum exactly. -/
theorem supportWager_image {M : ℕ} (π : ScanRule 𝔯) (w : List (Fin 𝔯) → ℝ)
    (e : Fin M → ℕ) (he : Function.Injective e) (S : Finset (Fin M)) (X : ℕ → Fin 𝔯) :
    supportWager π w (S.image e) X = ∑ i ∈ S, wagerAt π w (e i) X := by
  classical
  unfold supportWager
  rw [Finset.sum_image]
  exact fun i _ j _ h => he h

/-- The arithmetic–geometric mean bound `√t ≤ (t/K + K)/2`. -/
theorem sqrt_le_amgm {t K : ℝ} (ht : 0 ≤ t) (hK : 0 < K) :
    Real.sqrt t ≤ (t / K + K) / 2 := by
  have hs := Real.sq_sqrt ht
  have hs0 := Real.sqrt_nonneg t
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), div_add' _ _ _ hK.ne', le_div_iff₀ hK]
  nlinarith [sq_nonneg (Real.sqrt t - K)]

/-- The incidence bound of the actual coded sparse list, in expectation, under any law
reading the pool fairly. -/
theorem average_integral_supportWager_le (μ : Measure (ℕ → Fin 𝔯)) [IsProbabilityMeasure μ]
    {M m r J : ℕ} {τ θ : ℚ} {L : SparseListSearch.CodeList}
    (hL : SparseListSearch.Good 𝔭 M m r J τ θ L) (hJ : 0 < J)
    (s : Strategy 𝔯) (e : Fin M → ℕ) (he : Function.Injective e)
    (hfair : FairOn μ (Finset.univ.image e)) :
    (∑ j : Fin L.length,
      ∫ X, supportWager s.scan s.wager ((SparseListWeights.support M (L.get j)).image e) X ∂μ) /
        J ≤ (2 * ((m : ℝ) / M)) * Real.sqrt ((M : ℝ) / 2) := by
  classical
  let Y : (ℕ → Fin 𝔯) → ℝ := fun X => ∑ i : Fin M, (wagerAt s.scan s.wager (e i) X) ^ 2
  have hY0 : ∀ X, 0 ≤ Y X := fun X => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hYimage : ∀ X, Y X = ∑ a ∈ Finset.univ.image e, (wagerAt s.scan s.wager a X) ^ 2 := by
    intro X
    rw [Finset.sum_image (fun i _ j _ h => he h)]
  have hpath : ∀ X, (∑ j : Fin L.length,
      supportWager s.scan s.wager ((SparseListWeights.support M (L.get j)).image e) X) / J ≤
      (2 * ((m : ℝ) / M)) * Real.sqrt ((M : ℝ) * Y X) := by
    intro X
    have h := SparseListWeights.average_supportWeight_le hL hJ
      (fun i => wagerAt s.scan s.wager (e i) X) (Y X)
      (fun i => wagerAt_nonneg s.scan s.wager (e i) X) le_rfl
    simpa only [supportWager_image s.scan s.wager e he, SparseListWeights.supportWeight] using h
  have hf : ∀ j : Fin L.length, Integrable
      (supportWager s.scan s.wager ((SparseListWeights.support M (L.get j)).image e)) μ :=
    fun j => integrable_supportWager μ s _
  have hYint : Integrable Y μ := by
    apply Integrable.of_bound ((Finset.measurable_sum _ fun i _ =>
      (measurable_wagerAt s.scan s.wager (e i)).pow_const 2).aestronglyMeasurable) (M * (1 / 2) ^ 2)
    exact Filter.Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY0 X)]
      calc Y X ≤ ∑ _i : Fin M, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
            have h0 := wagerAt_nonneg s.scan s.wager (e i) X
            have h1 := wagerAt_le_half s (e i) X
            nlinarith
        _ = M * (1 / 2) ^ 2 := by simp
  have hEY : ∫ X, Y X ∂μ ≤ 1 / 2 := by
    simpa only [hYimage] using integral_sum_wagerAt_sq_le μ s _ hfair
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    have hz : ∀ j : Fin L.length,
        (SparseListWeights.support 0 (L.get j)).image e = ∅ := fun j => by
      ext a
      simp only [Finset.mem_image, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro i
      exact i.elim0
    have h0 : ∀ j : Fin L.length, ∫ X, supportWager s.scan s.wager
        ((SparseListWeights.support 0 (L.get j)).image e) X ∂μ = 0 := by
      intro j
      rw [hz j]
      simp [supportWager]
    simp only [h0, Finset.sum_const_zero, zero_div]
    positivity
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  set K : ℝ := Real.sqrt ((M : ℝ) / 2) with hKdef
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hKsq : K ^ 2 = (M : ℝ) / 2 := Real.sq_sqrt (by positivity)
  have hc : 0 ≤ 2 * ((m : ℝ) / M) := by positivity
  calc (∑ j : Fin L.length,
        ∫ X, supportWager s.scan s.wager ((SparseListWeights.support M (L.get j)).image e) X ∂μ) /
          J
      = ∫ X, (∑ j : Fin L.length, supportWager s.scan s.wager
          ((SparseListWeights.support M (L.get j)).image e) X) / J ∂μ := by
        rw [integral_div, integral_finsetSum _ (fun j _ => hf j)]
    _ ≤ ∫ X, (2 * ((m : ℝ) / M)) * ((M * Y X / K + K) / 2) ∂μ := by
        apply integral_mono ((integrable_finsetSum _ (fun j _ => hf j)).div_const _)
          (((hYint.const_mul (M : ℝ)).div_const K |>.add (integrable_const K)).div_const 2
            |>.const_mul _)
        intro X
        exact (hpath X).trans (mul_le_mul_of_nonneg_left
          (sqrt_le_amgm (mul_nonneg hMpos.le (hY0 X)) hK) hc)
    _ = (2 * ((m : ℝ) / M)) * ((M * (∫ X, Y X ∂μ) / K + K) / 2) := by
        rw [integral_const_mul, integral_div, integral_add ((hYint.const_mul _).div_const K)
          (integrable_const K), integral_div, integral_const_mul, integral_const]
        simp
    _ ≤ (2 * ((m : ℝ) / M)) * ((M * (1 / 2) / K + K) / 2) := by
        gcongr
    _ = (2 * ((m : ℝ) / M)) * K := by
        congr 1
        have : (M : ℝ) * (1 / 2) = K ^ 2 := by rw [hKsq]; ring
        rw [this]
        field_simp
        ring

/-- The averaging estimate sums over any finite protected family of strategies; it
selects the same candidate family for all of them. -/
theorem average_integral_family_supportWager_le {ι : Type*} [Fintype ι]
    (μ : Measure (ℕ → Fin 𝔯)) [IsProbabilityMeasure μ]
    {M m r J : ℕ} {τ θ : ℚ} {L : SparseListSearch.CodeList}
    (hL : SparseListSearch.Good 𝔭 M m r J τ θ L) (hJ : 0 < J)
    (s : ι → Strategy 𝔯) (e : Fin M → ℕ) (he : Function.Injective e)
    (hfair : FairOn μ (Finset.univ.image e)) :
    (∑ j : Fin L.length, ∑ i : ι,
      ∫ X, supportWager (s i).scan (s i).wager
        ((SparseListWeights.support M (L.get j)).image e) X ∂μ) / J ≤
      (Fintype.card ι : ℝ) * ((2 * ((m : ℝ) / M)) * Real.sqrt ((M : ℝ) / 2)) := by
  rw [Finset.sum_comm, Finset.sum_div]
  calc
    _ ≤ ∑ _i : ι, (2 * ((m : ℝ) / M)) * Real.sqrt ((M : ℝ) / 2) :=
      Finset.sum_le_sum fun i _ =>
        average_integral_supportWager_le μ hL hJ (s i) e he hfair
    _ = _ := by simp

/-- The paper's polynomial choices give the exact inverse-square bound. -/
theorem polynomial_supportWager_bound_eq (r : ℕ) :
    (2 * ((Klr.SparseParameters.supportSize r : ℝ) / Klr.SparseParameters.blockSize r)) *
      Real.sqrt ((Klr.SparseParameters.blockSize r : ℝ) / 2) =
        Real.sqrt 2 / (r : ℝ) ^ 2 := by
  simp only [Klr.SparseParameters.supportSize, Klr.SparseParameters.blockSize, Nat.cast_pow]
  rw [Real.sqrt_div (by positivity),
    show (r : ℝ) ^ 8 = ((r : ℝ) ^ 4) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  by_cases hr : r = 0
  · simp [hr]
  · have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hs2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      apply (div_eq_iff hs).mpr
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = (2 / Real.sqrt 2) * (1 / (r : ℝ) ^ 2) := by field_simp
      _ = _ := by rw [hs2]; ring

/-- The simultaneous support-wager allowance can be made smaller than any
positive stage error by increasing the trial rank. -/
theorem eventually_family_supportWager_bound_lt (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℕ in Filter.atTop,
      (n : ℝ) * (Real.sqrt 2 / (r : ℝ) ^ 2) < ε := by
  have h : Filter.Tendsto (fun r : ℕ => (n : ℝ) * (Real.sqrt 2 / (r : ℝ) ^ 2))
      Filter.atTop (nhds 0) := by
    have ht := (Klr.SparseParameters.tendsto_nat_power 2 (by decide)).inv_tendsto_atTop
    simpa [div_eq_mul_inv, Nat.cast_pow] using
      (ht.const_mul (Real.sqrt 2)).const_mul (n : ℝ)
  exact h.eventually_lt_const hε

end KLGen.StageWeights
