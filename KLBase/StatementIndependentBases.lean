module

public import KLBase.StatementIndependent

/-!
# KL randomness of reals in multiplicatively independent bases

This file imports only `KLBase.StatementIndependent` (which imports only Mathlib) and uses its
definitions unchanged: `KLReal b x` is KL randomness (total computable nonmonotonic strategies) of
the base-`b` expansion of `x`, and `PartialKLReal b x` the same for partial computable strategies.

Bases `b, q ≥ 2` are multiplicatively independent when no positive power of `b` equals a positive
power of `q`. For such bases, KL randomness of reals in base `b` does not imply KL randomness in
base `q`, so the two notions are incomparable. Together with the dependent case this decides every
pair of bases: on `[0,1)`, KL randomness in base `b` implies KL randomness in base `q` exactly when
`q` is a power of `b`. The proofs live in `KLIndep` (`KLIndep/MainIndependentBases.lean`).
-/

@[expose] public section

namespace KLBase.Independent

/-- **Multiplicatively independent bases**: if no positive power of `b` equals a positive power of
`q`, KL randomness of reals in base `b` does not imply KL randomness in base `q`. -/
def IndependentBasesStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → b ^ m ≠ q ^ n) →
      ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x

/-- The same for KL randomness against partial computable strategies. -/
def IndependentBasesStatementPartial : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → b ^ m ≠ q ^ n) →
      ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ PartialKLReal b x ∧ ¬PartialKLReal q x

/-- **Incomparability**: KL randomness of reals in multiplicatively independent bases is
incomparable. -/
def IncomparableIndependentStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b →
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → b ^ m ≠ q ^ n) →
      ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal b x → KLReal q x) ∧
        ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal q x → KLReal b x)

/-- **Characterization**: for bases `b, q ≥ 2`, KL randomness of reals in `[0,1)` in base `b`
implies KL randomness in base `q` exactly when `q` is a positive power of `b`. -/
def InclusionCharacterizationStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b →
    ((∀ x : ℝ, 0 ≤ x → x < 1 → KLReal b x → KLReal q x) ↔ ∃ k, 1 ≤ k ∧ q = b ^ k)

/-- The characterization for KL randomness against partial computable strategies. -/
def InclusionCharacterizationStatementPartial : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b →
    ((∀ x : ℝ, 0 ≤ x → x < 1 → PartialKLReal b x → PartialKLReal q x) ↔ ∃ k, 1 ≤ k ∧ q = b ^ k)

end KLBase.Independent
