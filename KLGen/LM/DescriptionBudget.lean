module

public import KLGen.QOpen
public import Klr.DescriptionBudget

/-!
# Description budgets for base-`𝔯` sequences

Descriptions are plain binary programs. There are `2^d` of length `d`, so
charging each program of length `d` the measure budget `2^(-(2*d+n+1))`
gives the total budget `2^(-n)` (`Klr.tsum_binary_description_budget`, which
is stated for an arbitrary measure space). Here the described events are
unions of cylinders in `ℕ → Fin 𝔯`, and a uniformly c.e. family of them with
these budgets is a Martin-Löf test for the uniform measure on `ℕ → Fin 𝔯`.
-/

@[expose] public section

namespace KLGen

open MeasureTheory KLBase
open scoped ENNReal

variable {𝔯 : ℕ} [NeZero 𝔯]

/-- One test level: the union of the events described by all binary programs. -/
def descriptionLevel (W : ℕ × List Bool × List (Fin 𝔯) → Prop) (n : ℕ) : Set (ℕ → Fin 𝔯) :=
  ⋃ p : List Bool, cylinderUnion (fun s => W (n, p, s))

/-- A single c.e. predicate on `(level, program, cylinder)` yields uniformly effective levels. -/
theorem descriptionLevel_uniform {W : ℕ × List Bool × List (Fin 𝔯) → Prop}
    (hW : REPred W) : IsUniformlyEffectivelyOpen (descriptionLevel W) := by
  have hc : Computable (fun a : (ℕ × List (Fin 𝔯)) × List Bool => (a.1.1, a.2, a.1.2)) :=
    (Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp Computable.fst))
  have hV : REPred (fun a : ℕ × List (Fin 𝔯) => ∃ p : List Bool, W (a.1, p, a.2)) :=
    Klr.rePred_exists (hW.comp hc)
  refine ⟨_, hV, fun n => ?_⟩
  ext X
  simp only [descriptionLevel, Set.mem_iUnion, cylinderUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, s, hps, hs⟩
    exact ⟨s, ⟨p, hps⟩, hs⟩
  · rintro ⟨s, ⟨p, hps⟩, hs⟩
    exact ⟨p, s, hps, hs⟩

/-- The description budget supplies the required bound at each level. -/
theorem descriptionLevel_measure_le (W : ℕ × List Bool × List (Fin 𝔯) → Prop) (n : ℕ)
    (hbound : ∀ p : List Bool, uniformMeasure 𝔯 (cylinderUnion (fun s => W (n, p, s))) ≤
      (1 / 2 : ℝ≥0∞) ^ (2 * p.length + n + 1)) :
    uniformMeasure 𝔯 (descriptionLevel W n) ≤ (1 / 2 : ℝ≥0∞) ^ n :=
  Klr.measure_iUnion_le_description_budget (uniformMeasure 𝔯) _ n hbound

/-- Membership in some sufficiently small described event at every level
witnesses failure of Martin-Löf randomness over `Fin 𝔯`. -/
theorem not_mlRandom_of_descriptions
    {W : ℕ × List Bool × List (Fin 𝔯) → Prop} (hW : REPred W)
    (hbound : ∀ (n : ℕ) (p : List Bool),
      uniformMeasure 𝔯 (cylinderUnion (fun s => W (n, p, s))) ≤
        (1 / 2 : ℝ≥0∞) ^ (2 * p.length + n + 1))
    {X : ℕ → Fin 𝔯} (hX : ∀ n, ∃ p, X ∈ cylinderUnion (fun s => W (n, p, s))) :
    ¬MLRandom 𝔯 X := by
  intro hR
  obtain ⟨n, hn⟩ := hR (descriptionLevel W) (descriptionLevel_uniform hW)
    (fun n => descriptionLevel_measure_le W n (hbound n))
  exact hn (Set.mem_iUnion.mpr (hX n))

end KLGen
