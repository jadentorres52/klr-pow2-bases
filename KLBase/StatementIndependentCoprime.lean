module

public import KLBase.StatementIndependent

/-!
# KL randomness of reals in coprime bases

This file imports only `KLBase.StatementIndependent` (which imports only Mathlib) and uses its
definitions unchanged: `KLReal b x` is KL randomness (total computable nonmonotonic strategies) of
the base-`b` expansion of `x`, and `PartialKLReal b x` the same for partial computable strategies.

The statement generalizes `IndependentStatement` and `IndependentGeneralStatement`: for every two
coprime bases `q, b ≥ 2`, some real in `[0,1)` is KL random in base `b` and not in base `q`.
By symmetry, KL randomness in base `b` and in base `q` are incomparable. Instances: `(2, 3)`,
`(2, 5)`, `(3, 4)`, `(4, 9)`, `(10, 3)`, `(10, 21)`, … The proofs live in `KLIndep`
(`KLIndep/MainCoprime.lean`).
-/

@[expose] public section

namespace KLBase.Independent

/-- **Coprime bases**: for coprime `q, b ≥ 2`, KL randomness of reals in base `b` does not imply
KL randomness in base `q`. -/
def IndependentCoprimeStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b → Nat.Coprime q b →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x

/-- The coprime theorem for KL randomness against partial computable strategies. -/
def IndependentCoprimeStatementPartial : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b → Nat.Coprime q b →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ PartialKLReal b x ∧ ¬PartialKLReal q x

/-- **Incomparability for coprime bases**: neither of KL randomness in base `b` and in base `q`
implies the other on `[0,1)`. -/
def IncomparableCoprimeStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b → Nat.Coprime q b →
    ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal b x → KLReal q x) ∧
      ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal q x → KLReal b x)

end KLBase.Independent
