module

public import KLGen.BlockRespecting
public import KLBase.ResiduePools

/-!
# Defeating block-respecting base-`r` strategies with two nonrandom residue classes

The Liu–Meng stage construction, over the alphabet `Fin r` with affine
constraints over `ZMod p` on the residues modulo a prime `p ∣ r`, is run
against all `a`-block-respecting base-`r` strategies. At even stages the
affine block uses only coordinates congruent to `ρ` modulo `M`, at odd stages
only coordinates congruent to `ρ + 1`. The resulting law defeats every
block-respecting strategy, while each of the two residue classes fails its own
Martin-Löf test.
-/

@[expose] public section

noncomputable section

namespace KLGen.ResidueConstruction

open KLBase

/-- The digits of `X` in the residue class `ρ` modulo `M`. -/
def sel {r : ℕ} (M ρ : ℕ) (X : ℕ → Fin r) : ℕ → Fin r := fun n => X (M * n + ρ)

/-- Alternating residue blocks yield a sequence resisting every block-respecting
strategy while both residue classes fail Martin-Löf randomness. -/
theorem exists_blockRespectingRandom_residues_not_mlRandom {r a M ρ : ℕ} [NeZero r]
    (hr : 2 ≤ r) (ha : 0 < a) (hρ : ρ + 1 < M) (hshare : ResiduePools.SharesBlock a M ρ) :
    ∃ X : ℕ → Fin r, BlockRespectingRandom a X ∧
      ¬MLRandom r (sel M ρ X) ∧ ¬MLRandom r (sel M (ρ + 1) X) := by
  sorry

end KLGen.ResidueConstruction
