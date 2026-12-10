module

public import KLBase.StatementIndependentMixed
public import KLIndep.MainCoprime
public import KLIndep.Corollaries
public import KLIndep.Gen3.Separation

/-!
# Proofs of the statements of `KLBase/StatementIndependentMixed.lean`

For `k = 0` the coprime theorem (`KLBase.Independent.independentCoprimeStatement`); for `k ≥ 1`
`KLIndep.Gen3.exists_real_klb_not_klq` (the blind-spot attack with the telescoping tower of
`KLIndep/Gen3/Tower.lean`), with the base case `(b^k)^n = 1 + P^t W` of
`KLIndep.Gen2.base_of_coprime`. Common roots follow from `klReal_pow_of_klReal`.
-/

@[expose] public section

namespace KLBase.Independent

open KLIndep

/-- The mixed case is admissible for the attack of `KLIndep.Gen3`. -/
theorem gen3_good {q b P k : ℕ} (hP : 2 ≤ P) (hb : 2 ≤ b) (hcop : Nat.Coprime P b) (hk : 1 ≤ k)
    (hq : q = P * b ^ k) : Gen3.Good q b := by
  have hbk : 2 ≤ b ^ k := (Nat.pow_le_pow_left hb k).trans' (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk)
  have hq2 : 2 ≤ q := by
    rw [hq]
    exact hP.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨⟨n, t, W⟩, hn, ht, heq, hW⟩ :=
    Gen2.base_of_coprime hP hbk (Nat.Coprime.pow_right k hcop)
  refine ⟨hq2, hb, ⟨⟨k, P, n, t, W, q⟩, hk, hP, hq, hn, ht, heq, hW, ?_⟩⟩
  exact (show q ≤ P ^ q from (Nat.lt_pow_self (by omega)).le)

/-- **KL randomness in base `b` does not imply it in base `P b^k`** (`P ≥ 2` coprime to `b`). -/
theorem independentMixedStatement : IndependentMixedStatement := by
  intro q b P k _ _ hP hb hcop hq
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [pow_zero, mul_one] at hq
    subst hq
    exact independentCoprimeStatement _ b hP hb hcop
  · obtain ⟨x, hx0, hx1, hxb, hxq⟩ := Gen3.exists_real_klb_not_klq (gen3_good hP hb hcop hk hq)
    exact ⟨x, hx0, hx1, (indep_klReal_iff b x).mpr hxb,
      fun h => hxq ((indep_klReal_iff q x).mp h)⟩

/-- The mixed theorem for partial computable strategies. -/
theorem independentMixedStatementPartial : IndependentMixedStatementPartial := by
  intro q b P k _ _ hP hb hcop hq
  obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentMixedStatement q b P k hP hb hcop hq
  have hq2 : 2 ≤ q := by
    rw [hq]
    exact hP.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) k))
  exact ⟨x, hx0, hx1, (partialTotalRealStatement b hb x).mpr hxb,
    fun h => hxq ((partialTotalRealStatement q hq2 x).mp h)⟩

/-- **Common roots**: `b = r^y`, `q = P r^x`, `P` coprime to `r`. -/
theorem independentRootStatement : IndependentRootStatement := by
  intro q b P r x y _ _ hP hr hy hcop hb hq
  have : NeZero r := ⟨by omega⟩
  obtain ⟨z, hz0, hz1, hzr, hzq⟩ := independentMixedStatement q r P x hP hr hcop hq
  subst hb
  exact ⟨z, hz0, hz1, klReal_pow_of_klReal r y (by omega) z hzr, hzq⟩

/-- **Bases 2 and 6**: KL randomness in base 2 does not imply KL randomness in base 6. -/
theorem exists_klReal_two_not_six : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 2 x ∧ ¬KLReal 6 x :=
  independentMixedStatement 6 2 3 1 (by norm_num) le_rfl (by norm_num) (by norm_num)

/-- **Bases 4 and 6**: KL randomness in base 4 does not imply KL randomness in base 6. -/
theorem exists_klReal_four_not_six : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 4 x ∧ ¬KLReal 6 x :=
  independentRootStatement 6 4 3 2 1 2 (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end KLBase.Independent
