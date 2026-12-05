module

public import KLGen.LM.StagePrepared

/-!
# Indices of the finite protected strategy list

The executable header lists exactly strategies `0, ..., n`. These lemmas
identify its list indices and finite sums with the corresponding stage indices.
-/

@[expose] public section

namespace KLGen.StagePrepared

open scoped BigOperators

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

@[simp] theorem get_protectedRules (s : ℕ → (Strategy 𝔯)) (n : ℕ)
    (i : Fin (protectedRules s n).length) :
    (protectedRules s n).get i = s i.val := by
  exact List.get_ofFn (fun j : Fin (n + 1) => s j.val) i

@[simp] theorem sum_protectedRules {α : Type*} [AddCommMonoid α]
    (s : ℕ → (Strategy 𝔯)) (n : ℕ) (f : ℕ → α) :
    (∑ i : Fin (protectedRules s n).length, f i.val) =
      ∑ i : Fin (n + 1), f i.val := by
  rw [length_protectedRules]

end KLGen.StagePrepared
