import Mathlib.Analysis.SpecificLimits.Basic
import KLIndep.Expansion

/-!
# Reals written by digit sequences, and KL/ML randomness of reals (Phase 0, draft)

`realOf b Y = Σ Y n · b^-(n+1)`. If `Y` does not end in an infinite run of `b - 1`s, the base-`b`
expansion of `realOf b Y` is `Y` again (`expansion_realOf`). A real is KL-random in base `b` if its
base-`b` expansion is (`KLReal`), and likewise for ML randomness (`MLReal`).
-/

namespace KLIndep

open KLBase.General

/-- The real number in `[0,1]` written by a base-`b` digit sequence. -/
noncomputable def realOf (b : ℕ) (Y : ℕ → Fin b) : ℝ := ∑' n, (Y n : ℝ) / (b : ℝ) ^ (n + 1)

/-- KL randomness of a real in base `b ≥ 1`, via its base-`b` expansion. -/
def KLReal (b : ℕ) (hb : 0 < b) (x : ℝ) : Prop := KLRandom b (expansion b hb x)

/-- ML randomness of a real in base `b ≥ 1`, via its base-`b` expansion. -/
def MLReal (b : ℕ) (hb : 0 < b) (x : ℝ) : Prop :=
  haveI : NeZero b := ⟨hb.ne'⟩
  MLRandom b (expansion b hb x)

/-- `Y` does not end in an infinite run of the top digit `b - 1`. -/
def NotEventuallyTop (b : ℕ) (Y : ℕ → Fin b) : Prop := ∀ n, ∃ m, n ≤ m ∧ (Y m : ℕ) + 1 < b

end KLIndep
