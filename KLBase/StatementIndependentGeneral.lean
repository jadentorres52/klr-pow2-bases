module

public import KLBase.StatementIndependent

/-!
# KL randomness of reals: bases 2 and 3 against every base they do not divide

This file imports only `KLBase.StatementIndependent` (which imports only Mathlib) and uses its
definitions unchanged: `KLReal b x` is KL randomness (total computable nonmonotonic strategies) of
the base-`b` expansion of `x`, and `PartialKLReal b x` the same for partial computable strategies.

The statement generalizes `IndependentStatement`: for `q ∈ {2, 3}` and every base `b ≥ 2` not
divisible by `q`, some real in `[0,1)` is KL random in base `b` and not in base `q`. Instances:
`(b, q) = (2, 3), (3, 2), (4, 3), (5, 2), (5, 3), (7, 2), (7, 3), (9, 2), (10, 3), …`. The proofs
live in `KLIndep` (`KLIndep/MainGeneral.lean`).
-/

@[expose] public section

namespace KLBase.Independent

/-- **General theorem**: for `q ∈ {2, 3}` and every base `b ≥ 2` with `q ∤ b`, KL randomness of
reals in base `b` does not imply KL randomness in base `q`. -/
def IndependentGeneralStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], (q = 2 ∨ q = 3) → 2 ≤ b → ¬q ∣ b →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x

/-- The general theorem for KL randomness against partial computable strategies. -/
def IndependentGeneralStatementPartial : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], (q = 2 ∨ q = 3) → 2 ≤ b → ¬q ∣ b →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ PartialKLReal b x ∧ ¬PartialKLReal q x

end KLBase.Independent
