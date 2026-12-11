module

public import KLBase.StatementIndependent62
public import KLIndep.MainRadical
public import KLIndep.W62.Separation

/-!
# Proofs of the statements of `KLBase/StatementIndependent62.lean`

`KL_6 ⇏ KL_2` is `KLIndep.W62.exists_real_kl6_not_kl2` (blocks of the Liu–Meng construction confined
to windows of base-`6` positions where every binary blind spot has controlled carries; a binary
attacker that keeps all blind spots open and resolves them through joint hypotheses). `KL_2 ⇏ KL_6`
is the radical criterion (the prime `3` of `6` does not divide `2`).
-/

@[expose] public section

namespace KLBase.Independent

open KLIndep

/-- **KL randomness in base 6 does not imply KL randomness in base 2.** -/
theorem kl6NotKL2Statement : KL6NotKL2Statement := by
  obtain ⟨x, hx0, hx1, h6, h2⟩ := W62.exists_real_kl6_not_kl2
  exact ⟨x, hx0, hx1, (indep_klReal_iff 6 x).mpr h6, fun h => h2 ((indep_klReal_iff 2 x).mp h)⟩

/-- The same for partial computable strategies. -/
theorem kl6NotKL2StatementPartial : KL6NotKL2StatementPartial := by
  obtain ⟨x, hx0, hx1, h6, h2⟩ := kl6NotKL2Statement
  exact ⟨x, hx0, hx1, (partialTotalRealStatement 6 (by norm_num) x).mpr h6,
    fun h => h2 ((partialTotalRealStatement 2 (by norm_num) x).mp h)⟩

/-- **Bases 2 and 6 are incomparable.** -/
theorem incomparable26Statement : Incomparable26Statement := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx0, hx1, hx2, hx6⟩ := independentRadicalStatement 6 2 (by norm_num) (by norm_num)
      ⟨3, by norm_num, by norm_num, by norm_num⟩
    exact hx6 (h x hx0 hx1 hx2)
  · obtain ⟨x, hx0, hx1, h6, h2⟩ := kl6NotKL2Statement
    exact h2 (h x hx0 hx1 h6)

/-- **The radical condition is not sufficient.** -/
theorem radicalNotSufficientStatement : RadicalNotSufficientStatement := by
  refine ⟨2, 6, inferInstance, inferInstance, le_rfl, by norm_num, fun p hp hp2 => ?_, fun h => ?_⟩
  · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    rw [this]; norm_num
  · obtain ⟨x, hx0, hx1, h6, h2⟩ := kl6NotKL2Statement
    exact h2 (h x hx0 hx1 h6)

end KLBase.Independent
