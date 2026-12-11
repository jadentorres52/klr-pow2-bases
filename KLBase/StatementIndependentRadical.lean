module

public import KLBase.StatementIndependent

/-!
# KL randomness of reals: the radical criterion

This file imports only `KLBase.StatementIndependent` (which imports only Mathlib) and uses its
definitions unchanged: `KLReal b x` is KL randomness (total computable nonmonotonic strategies) of
the base-`b` expansion of `x`, and `PartialKLReal b x` the same for partial computable strategies.

If some prime factor of `q` does not divide `b`, some real in `[0,1)` is KL random in base `b` and
not in base `q`. Equivalently: if KL randomness in base `b` implies KL randomness in base `q`, every
prime factor of `q` divides `b` (as for `q = b^k`, where the implication holds). If moreover some
prime factor of `b` does not divide `q`, the two notions are incomparable (e.g. 6 and 10, 12 and 10,
2 and 3). The proofs live in `KLIndep` (`KLIndep/MainRadical.lean`).
-/

@[expose] public section

namespace KLBase.Independent

/-- **Radical criterion**: if a prime factor of `q` does not divide `b`, KL randomness of reals in
base `b` does not imply KL randomness in base `q`. -/
def IndependentRadicalStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b → (∃ p, p.Prime ∧ p ∣ q ∧ ¬p ∣ b) →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal q x

/-- The radical criterion for KL randomness against partial computable strategies. -/
def IndependentRadicalStatementPartial : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b → (∃ p, p.Prime ∧ p ∣ q ∧ ¬p ∣ b) →
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ PartialKLReal b x ∧ ¬PartialKLReal q x

/-- **Necessary condition for an implication**: if KL randomness in base `b` implies KL randomness
in base `q` on `[0,1)`, then every prime factor of `q` divides `b`. -/
def InclusionRadicalStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b →
    (∀ x : ℝ, 0 ≤ x → x < 1 → KLReal b x → KLReal q x) → ∀ p, p.Prime → p ∣ q → p ∣ b

/-- **Incomparability**: if each of `b` and `q` has a prime factor not dividing the other, KL
randomness in base `b` and in base `q` are incomparable on `[0,1)`. -/
def IncomparableRadicalStatement : Prop :=
  ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b → (∃ p, p.Prime ∧ p ∣ q ∧ ¬p ∣ b) →
    (∃ p, p.Prime ∧ p ∣ b ∧ ¬p ∣ q) →
    ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal b x → KLReal q x) ∧
      ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal q x → KLReal b x)

end KLBase.Independent
