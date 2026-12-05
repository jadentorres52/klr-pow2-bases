module

public import KLGen.LM.BlockProductAnswer
public import KLGen.LM.FairForced
public import KLGen.LM.StrategyCountability
public import KLGen.LM.EarlyLateWagers

/-!
# The probabilistic reduction for the separating construction, over `Fin 𝔯`

Under a disjoint affine-block law, children of the same residue always have
equal mass, and at a query where no block loses rank every child has mass
`1/𝔯` of its parent. The fair/forced criterion therefore defeats a normalized
strategy almost surely as soon as its absolute wagers at forced queries are
almost surely summable. Countability and success-preserving normalization give
almost-sure Kolmogorov–Loveland randomness.

The forced wagers are measured by the scaled absolute wager
`Strategy.wager s v = (1/𝔯) Σ_e |f(v)(e)|`, which is at most `1/2`.
-/

@[expose] public section

namespace KLGen.BlockRandomness

open MeasureTheory KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- Select exactly those histories at which the next query causes no block rank drop. -/
noncomputable def fairSelect (B : ℕ → AffineBlock 𝔯 𝔭) (π : ScanRule 𝔯) :
    List (Fin 𝔯) → Bool := by
  classical
  exact fun v => decide (¬BlockProductAnswer.forced B π v)

/-- The scaled absolute wager series of the normalized strategy, restricted to actual
rank-drop queries. -/
noncomputable def forcedWagers (B : ℕ → AffineBlock 𝔯 𝔭) (s : Strategy 𝔯)
    (X : ℕ → Fin 𝔯) (n : ℕ) : ℝ := by
  classical
  exact if BlockProductAnswer.forced B s.scan (s.scan.transcript X n)
    then |s.wager (s.scan.transcript X n)| else 0

/-- The fractions of the normalized strategy, as real numbers. -/
noncomputable def fraction (s : Strategy 𝔯) (v : List (Fin 𝔯)) (e : Fin 𝔯) : ℝ :=
  ((s.reserved.normalizedFraction v e : ℚ) : ℝ)

theorem forcedAmount_eq (B : ℕ → AffineBlock 𝔯 𝔭) (s : Strategy 𝔯) (X : ℕ → Fin 𝔯) (n : ℕ) :
    FairForced.forcedAmount (fairSelect B s.scan) (fraction s) (s.scan.transcript X n) =
      𝔯 * forcedWagers B s X n := by
  classical
  unfold FairForced.forcedAmount fairSelect forcedWagers fraction
  by_cases h : BlockProductAnswer.forced B s.scan (s.scan.transcript X n)
  · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, if_true,
      abs_of_nonneg (s.wager_nonneg _)]
    exact s.sum_abs_fraction_eq _
  · simp [h]

/-- The actual infinite block law satisfies the fair-step hypothesis. -/
theorem fairLaw (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) (π : ScanRule 𝔯) :
    FairForced.FairLaw (BlockProduct.law B hdis) π (fairSelect B π) := by
  intro v hv e
  have hnot : ¬BlockProductAnswer.forced B π v := by
    simpa only [fairSelect, decide_eq_true_eq] using hv
  exact BlockProductAnswer.child_mass_of_not_forced B hdis π v hnot e

/-- The actual infinite block law gives equal mass to children of equal residue. -/
theorem classLaw (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) (π : ScanRule 𝔯) :
    FairForced.ClassLaw 𝔭 (BlockProduct.law B hdis) π := by
  intro v e e' h
  exact BlockProductAnswer.child_mass_class B hdis π v e e' h

theorem law_isProbabilityMeasure (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support)) :
    IsProbabilityMeasure (BlockProduct.law B hdis) := by
  unfold BlockProduct.law
  infer_instance

/-- A normalized strategy fails under the actual block law if its forced wagers sum. -/
theorem ae_not_succeeds (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (s : Strategy 𝔯)
    (hforced : ∀ᵐ X ∂BlockProduct.law B hdis, Summable (forcedWagers B s X)) :
    ∀ᵐ X ∂BlockProduct.law B hdis, ¬s.normalize.Succeeds X := by
  have := law_isProbabilityMeasure B hdis
  have hbound := FairForced.ae_bounded_capital (𝔭 := 𝔭) (BlockProduct.law B hdis) s.scan
    (select := fairSelect B s.scan) (f := fraction s)
    (fun v => ((s.reserved.normalizedValue v : ℚ) : ℝ))
    (by simp)
    (fun v e => by
      simp only [fraction, KLGen.ReservedRationalCapital.normalizedValue_snoc]
      push_cast
      ring)
    (fun v e => by
      have h := (abs_le.mp (s.reserved.normalizedFraction_abs_le_half v e)).1
      unfold fraction
      have h' : ((-(1 / 2 : ℚ) : ℚ) : ℝ) ≤ ((s.reserved.normalizedFraction v e : ℚ) : ℝ) := by
        exact_mod_cast h
      simpa using h')
    (fun v => by
      unfold fraction
      have := s.reserved.normalizedFraction_sum v
      exact_mod_cast this)
    (fairLaw B hdis s.scan) (classLaw B hdis s.scan)
    (by
      filter_upwards [hforced] with X hX
      have hs := hX.mul_left (𝔯 : ℝ)
      exact hs.congr fun n => (forcedAmount_eq B s X n).symm)
  filter_upwards [hbound] with X hX
  obtain ⟨M, hM⟩ := hX
  intro hs
  obtain ⟨n, hn⟩ := hs M
  exact (not_lt_of_ge (hM n)) hn

/-- The concrete remaining probabilistic obligation for almost-sure KL randomness. -/
theorem ae_klRandom_of_forced_summable (B : ℕ → AffineBlock 𝔯 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (hforced : ∀ s : Strategy 𝔯, ∀ᵐ X ∂BlockProduct.law B hdis,
      Summable (forcedWagers B s X)) :
    ∀ᵐ X ∂BlockProduct.law B hdis, KLRandom 𝔯 X := by
  apply ae_klRandom_of_normalized
  intro s
  exact ae_not_succeeds B hdis s (hforced s)

/-- The forced wagers are the early/late forced wager series of the scaled wager. -/
theorem forcedWagers_eq (B : ℕ → AffineBlock 𝔯 𝔭) (s : Strategy 𝔯) (X : ℕ → Fin 𝔯) :
    forcedWagers B s X = EarlyLateWagers.forcedWager B s.normalize.scan s.wager X := by
  funext n
  rfl

end KLGen.BlockRandomness
