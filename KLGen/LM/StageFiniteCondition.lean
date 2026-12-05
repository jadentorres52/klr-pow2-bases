module

public import KLGen.LM.StageFiniteProbability

/-!
# Exact conditional sums for arbitrary finite Boolean conditions

The new syndrome can be tested directly on finite input words before a
certified affine code is reconstructed. This general finite-prefix formula
computes its conditional expectations with exact rational arithmetic.
-/

@[expose] public section

namespace KLGen.StageFiniteCondition

open MeasureTheory ProbabilityTheory Klr.RationalComputability KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

def event (n : ℕ) (p : List (Fin 𝔯) → Bool) : Set (ℕ → Fin 𝔯) :=
  {X | p (inputPrefix X n) = true}

theorem measurableSet_event (n : ℕ) (p : List (Fin 𝔯) → Bool) :
    MeasurableSet (event n p) := by
  have hm : Measurable (fun X : (ℕ → Fin 𝔯) => p (inputPrefix X n)) := by
    simpa only [monotoneScan_transcript] using
      DropEvents.measurable_transcript_eval (monotoneScan 𝔯) n p
  exact hm (measurableSet_singleton true)

/-- A finite conditional sum, also defined when the condition is empty. -/
def expectation (n : ℕ) (p : List (Fin 𝔯) → Bool) (f : List (Fin 𝔯) → ℚ) : ℚ :=
  PoolAdvice.average n (fun s => if p s then f s else 0) /
    PoolAdvice.average n (fun s => if p s then 1 else 0)

theorem computable_expectation {α : Type*} [Primcodable α]
    {n : α → ℕ} {p : α → List (Fin 𝔯) → Bool} {f : α → List (Fin 𝔯) → ℚ}
    (hn : Computable n) (hp : Computable₂ p) (hf : Computable₂ f) :
    Computable (fun a => expectation (n a) (p a) (f a)) := by
  have hnum := PoolAdvice.computable_average (f := fun a s =>
    _root_.cond (p a s) (f a s) (0 : ℚ)) hn
    (Computable.cond hp hf (Computable.const (0 : ℚ)))
  have hden := PoolAdvice.computable_average (f := fun a s =>
    _root_.cond (p a s) (1 : ℚ) 0) hn
    (Computable.cond hp (Computable.const (1 : ℚ)) (Computable.const 0))
  exact (primrec_rat_div.to_comp.comp hnum hden).of_eq fun _ => by
    simp only [expectation, Bool.cond_eq_ite]

theorem average_eq_setIntegral (n : ℕ) (p : List (Fin 𝔯) → Bool) (f : List (Fin 𝔯) → ℚ) :
    (PoolAdvice.average n (fun s => if p s then f s else 0) : ℝ) =
      ∫ X in event n p, (f (inputPrefix X n) : ℝ) ∂(uniformMeasure 𝔯) := by
  rw [PoolAdvice.average_eq_integral, ← integral_indicator (measurableSet_event n p)]
  apply integral_congr_ae
  filter_upwards [] with X
  by_cases h : p (inputPrefix X n) = true <;> simp [event, Set.indicator, h]

theorem expectation_eq_integral (n : ℕ) (p : List (Fin 𝔯) → Bool) (f : List (Fin 𝔯) → ℚ) :
    (expectation n p f : ℝ) =
      ∫ X, (f (inputPrefix X n) : ℝ) ∂cond (uniformMeasure 𝔯) (event n p) := by
  rw [expectation, Rat.cast_div, average_eq_setIntegral, average_eq_setIntegral]
  simp [ProbabilityTheory.cond, integral_smul_measure, measureReal_def,
    ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

end KLGen.StageFiniteCondition
