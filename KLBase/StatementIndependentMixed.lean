module

public import KLBase.StatementIndependent

/-!
# KL randomness of reals: base `b` against base `P b^k` with `P` coprime to `b`

This file imports only `KLBase.StatementIndependent` (which imports only Mathlib) and uses its
definitions unchanged: `KLReal b x` is KL randomness (total computable nonmonotonic strategies) of
the base-`b` expansion of `x`, and `PartialKLReal b x` the same for partial computable strategies.

For `b ≥ 2`, `P ≥ 2` coprime to `b` and `k ≥ 0`, some real in `[0,1)` is KL random in base `b` and
not in base `q = P b^k` (`k = 0` is the coprime case of `KLBase/StatementIndependentCoprime.lean`).
Instances with `gcd(b, q) > 1`: `(2, 6)`, `(2, 10)`, `(2, 12)`, `(3, 6)`, `(3, 15)`, `(10, 30)`, …
With `b = r^y` and `q = P r^x` (`gcd(P, r) = 1`) the same follows from base `r`, since KL
randomness in base `r` implies it in base `r^y`: e.g. `(4, 6)`, `(8, 12)`, `(9, 6)`. The proofs live
in `KLIndep` (`KLIndep/MainMixed.lean`).
-/

@[expose] public section

namespace KLBase.Independent

/-- **Base `b` against base `P b^k`**: for `b ≥ 2`, `P ≥ 2` coprime to `b` and `k ≥ 0`, KL
randomness of reals in base `b` does not imply KL randomness in base `q = P b^k`. -/
def IndependentMixedStatement : Prop :=
  ∀ (q b P k : ℕ) [NeZero q] [NeZero b], 2 ≤ P → 2 ≤ b → Nat.Coprime P b → q = P * b ^ k →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x

/-- The same for KL randomness against partial computable strategies. -/
def IndependentMixedStatementPartial : Prop :=
  ∀ (q b P k : ℕ) [NeZero q] [NeZero b], 2 ≤ P → 2 ≤ b → Nat.Coprime P b → q = P * b ^ k →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ PartialKLReal b x ∧ ¬PartialKLReal q x

/-- **Common roots**: for `b = r^y` and `q = P r^x` with `r ≥ 2`, `y ≥ 1` and `P ≥ 2` coprime to
`r`, KL randomness of reals in base `b` does not imply KL randomness in base `q`. -/
def IndependentRootStatement : Prop :=
  ∀ (q b P r x y : ℕ) [NeZero q] [NeZero b], 2 ≤ P → 2 ≤ r → 1 ≤ y → Nat.Coprime P r →
    b = r ^ y → q = P * r ^ x → ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ KLReal b z ∧ ¬KLReal q z

end KLBase.Independent
