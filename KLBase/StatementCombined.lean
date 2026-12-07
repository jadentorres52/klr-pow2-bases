module

public import KLBase.StatementPartial
public import KLBase.StatementGeneral

/-!
# Related bases and partial strategies: the combined statement

* `PartialKLRandom q Y` (from `KLBase/StatementPartial.lean`): no partial computable
  nonmonotonic strategy succeeds on `Y : ℕ → Fin q`.
* `General.baseView r a X` (from `KLBase/StatementGeneral.lean`): the base-`r^a` expansion
  of the base-`r` sequence `X`.
-/

@[expose] public section

namespace KLBase

/-- For `r ≥ 2` and `a, c ≥ 1`: KL randomness against partial computable strategies in base
`r^a` implies it in base `r^c`, for every base-`r` sequence, exactly when `a ∣ c`. -/
def CombinedStatement : Prop :=
  ∀ r a c : ℕ, 2 ≤ r → 1 ≤ a → 1 ≤ c →
    ((∀ X : ℕ → Fin r, PartialKLRandom (r ^ a) (General.baseView r a X) →
        PartialKLRandom (r ^ c) (General.baseView r c X)) ↔ a ∣ c)

end KLBase
