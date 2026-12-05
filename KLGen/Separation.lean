module

public import KLGen.LM.StageConstruction
public import KLGen.LM.StageEnumeration
public import KLGen.Agreement

/-!
# Kolmogorov–Loveland randomness is weaker than Martin-Löf randomness over `Fin r`

The base-`r` Liu–Meng construction (constraints modulo the least prime factor
of `r`) gives, for every alphabet size `r ≥ 2`, a sequence over `Fin r` that is
Kolmogorov–Loveland random but not Martin-Löf random.
-/

@[expose] public section

namespace KLGen

open KLBase

/-- For every `r ≥ 2` some base-`r` sequence is KL random but not ML random
(definitions of `KLBase/StatementGeneral.lean`). -/
theorem exists_klRandom_not_mlRandom {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    ∃ X : ℕ → Fin r, General.KLRandom r X ∧ ¬General.MLRandom r X := by
  haveI : Fact (1 < r) := ⟨hr⟩
  haveI : Fact (Nat.minFac r).Prime := ⟨Nat.minFac_prime (by omega)⟩
  haveI : Fact (Nat.minFac r ∣ r) := ⟨Nat.minFac_dvd r⟩
  obtain ⟨s, hs⟩ := StageEnumeration.exists_surjective (𝔯 := r)
  obtain ⟨H, hH, hstep⟩ := StageConstruction.exists_fixed_partitions_steps (𝔭 := Nat.minFac r) s
  obtain ⟨X, hX, hnX⟩ := StageRecursion.exists_separating_of_steps s H hstep hs hH
  exact ⟨X, (general_klRandom_iff X).mpr hX, fun h => hnX ((general_mlRandom_iff X).mp h)⟩

end KLGen
