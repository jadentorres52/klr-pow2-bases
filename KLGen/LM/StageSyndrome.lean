module

public import KLGen.LM.AffineBlock
public import KLGen.LM.StageSyndromeComputable
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Averaging the actual conditional laws over all syndromes

For a new full-rank block disjoint from all old blocks, every syndrome has
probability `𝔭⁻ʳ` under the old finite-stage law. The equally weighted average
of the new conditional expectations is therefore exactly the old expectation.
This is the measure identity behind the computable syndrome minimization.
-/

@[expose] public section

namespace KLGen.StageSyndrome

open MeasureTheory ProbabilityTheory AffineBlock FiniteStage KLBase
open scoped BigOperators

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- Vary only the syndrome of the candidate block. -/
def withSyndrome (B : (AffineBlock 𝔯 𝔭)) (y : Fin B.rank → ZMod 𝔭) : (AffineBlock 𝔯 𝔭) :=
  { B with syndrome := y }

@[simp] theorem withSyndrome_support (B : (AffineBlock 𝔯 𝔭)) (y : Fin B.rank → ZMod 𝔭) :
    (withSyndrome B y).support = B.support := rfl

@[simp] theorem withSyndrome_rank (B : (AffineBlock 𝔯 𝔭)) (y : Fin B.rank → ZMod 𝔭) :
    (withSyndrome B y).rank = B.rank := rfl

theorem mem_withSyndrome_event (B : (AffineBlock 𝔯 𝔭)) (y : Fin B.rank → ZMod 𝔭) (X : (ℕ → Fin 𝔯)) :
    X ∈ (withSyndrome B y).event ↔
      B.matrix (coordinateValues 𝔭 (fun i : B.support => i.val) X) = y := Iff.rfl

/-- The syndrome events form an exact finite partition on every input. -/
theorem sum_syndrome_indicators (B : (AffineBlock 𝔯 𝔭)) (f : (ℕ → Fin 𝔯) → ℝ) (X : (ℕ → Fin 𝔯)) :
    (∑ y : Fin B.rank → ZMod 𝔭, (withSyndrome B y).event.indicator f X) = f X := by
  classical
  let y₀ := B.matrix (coordinateValues 𝔭 (fun i : B.support => i.val) X)
  rw [Finset.sum_eq_single y₀]
  · exact Set.indicator_of_mem rfl f
  · intro y _ hne
    apply Set.indicator_of_notMem
    intro h
    exact hne ((mem_withSyndrome_event B y X).mp h).symm
  · simp

theorem sum_setIntegral_syndromes (B : (AffineBlock 𝔯 𝔭)) {μ : Measure (ℕ → Fin 𝔯)}
    {f : (ℕ → Fin 𝔯) → ℝ} (hf : Integrable f μ) :
    (∑ y : Fin B.rank → ZMod 𝔭, ∫ X in (withSyndrome B y).event, f X ∂μ) =
      ∫ X, f X ∂μ := by
  simp_rw [← integral_indicator (withSyndrome B _).measurableSet_event]
  rw [← integral_finsetSum _ (fun y _ => hf.indicator (withSyndrome B y).measurableSet_event)]
  exact integral_congr_ae (Filter.Eventually.of_forall (sum_syndrome_indicators B f))

/-- Each actual new conditional law has the expected normalization factor. -/
theorem integral_cond_syndrome {κ : Type*} [Finite κ] (old : κ → (AffineBlock 𝔯 𝔭))
    (B : (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support)
    (y : Fin B.rank → ZMod 𝔭) (f : (ℕ → Fin 𝔯) → ℝ) :
    (∫ X, f X ∂cond (finiteStageLaw old) (withSyndrome B y).event) =
      (𝔭 : ℝ) ^ B.rank * ∫ X in (withSyndrome B y).event, f X ∂finiteStageLaw old := by
  rw [ProbabilityTheory.cond, integral_smul_measure,
    finiteStageLaw_event_of_disjoint old (withSyndrome B y) hold hnew]
  simp [ENNReal.toReal_inv, ENNReal.toReal_pow, smul_eq_mul]

/-- Exact averaging over all syndromes recovers the old-stage expectation. -/
theorem average_integral_cond_syndrome {κ : Type*} [Finite κ] (old : κ → (AffineBlock 𝔯 𝔭))
    (B : (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support)
    {f : (ℕ → Fin 𝔯) → ℝ} (hf : Integrable f (finiteStageLaw old)) :
    (∑ y : Fin B.rank → ZMod 𝔭,
      ∫ X, f X ∂cond (finiteStageLaw old) (withSyndrome B y).event) / (𝔭 : ℝ) ^ B.rank =
      ∫ X, f X ∂finiteStageLaw old := by
  simp_rw [integral_cond_syndrome old B hold hnew]
  rw [← Finset.mul_sum, sum_setIntegral_syndromes B hf]
  have hp : (0 : ℝ) < 𝔭 := by exact_mod_cast (Fact.out : 𝔭.Prime).pos
  exact mul_div_cancel_left₀ _ (by positivity)

/-- Some syndrome has objective no larger than the old expectation. The
computable minimizer attains at least this good a value. -/
theorem exists_integral_cond_syndrome_le {κ : Type*} [Finite κ] (old : κ → (AffineBlock 𝔯 𝔭))
    (B : (AffineBlock 𝔯 𝔭))
    (hold : Pairwise (fun i j => Disjoint (old i).support (old j).support))
    (hnew : ∀ k, Disjoint (old k).support B.support)
    {f : (ℕ → Fin 𝔯) → ℝ} (hf : Integrable f (finiteStageLaw old)) :
    ∃ y : Fin B.rank → ZMod 𝔭,
      (∫ X, f X ∂cond (finiteStageLaw old) (withSyndrome B y).event) ≤
        ∫ X, f X ∂finiteStageLaw old := by
  classical
  by_contra h
  push Not at h
  have hs := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin B.rank → ZMod 𝔭)))
    (fun y _ => (h y).le) ⟨0, Finset.mem_univ _, h 0⟩
  have ha := average_integral_cond_syndrome old B hold hnew hf
  have hp0 : (0 : ℝ) < 𝔭 := by exact_mod_cast (Fact.out : 𝔭.Prime).pos
  have hp : (0 : ℝ) < (𝔭 : ℝ) ^ B.rank := by positivity
  have hc : Fintype.card (Fin B.rank → ZMod 𝔭) = 𝔭 ^ B.rank := by simp
  rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul] at hs
  have he := (div_eq_iff (ne_of_gt hp)).mp ha
  push_cast at hs
  nlinarith

end KLGen.StageSyndrome
