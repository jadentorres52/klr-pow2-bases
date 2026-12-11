module

public import KLBase.StatementIndependent

/-!
# KL randomness of reals in bases 6 and 2

This file imports only `KLBase.StatementIndependent` (which imports only Mathlib) and uses its
definitions unchanged: `KLReal b x` is KL randomness (total computable nonmonotonic strategies) of
the base-`b` expansion of `x`, and `PartialKLReal b x` the same for partial computable strategies.

The radical criterion (`KLBase/StatementIndependentRadical.lean`) shows that an implication
`KL_b ⊆ KL_q` on `[0,1)` forces every prime factor of `q` to divide `b`. The pair `(b, q) = (6, 2)`
satisfies this condition and is not of the form `b = r^y`, `q = r^x`; nevertheless KL randomness in
base `6` does not imply KL randomness in base `2`. So the radical condition is not sufficient, and
bases `2` and `6` are incomparable. The proofs live in `KLIndep` (`KLIndep/Main62.lean`).
-/

@[expose] public section

namespace KLBase.Independent

/-- **KL randomness in base 6 does not imply KL randomness in base 2.** -/
def KL6NotKL2Statement : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 6 x ∧ ¬KLReal 2 x

/-- The same for KL randomness against partial computable strategies. -/
def KL6NotKL2StatementPartial : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ PartialKLReal 6 x ∧ ¬PartialKLReal 2 x

/-- **Bases 2 and 6 are incomparable.** -/
def Incomparable26Statement : Prop :=
  ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 2 x → KLReal 6 x) ∧
    ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 6 x → KLReal 2 x)

/-- **The radical condition is not sufficient**: some bases `b, q ≥ 2` with every prime factor of
`q` dividing `b` have KL randomness in base `b` not implying KL randomness in base `q`. -/
def RadicalNotSufficientStatement : Prop :=
  ∃ q b : ℕ, ∃ (_ : NeZero q) (_ : NeZero b), 2 ≤ q ∧ 2 ≤ b ∧
    (∀ p, p.Prime → p ∣ q → p ∣ b) ∧ ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal b x → KLReal q x)

end KLBase.Independent
