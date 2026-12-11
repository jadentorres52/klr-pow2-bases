module

public import KLBase.StatementIndependentGeneral
public import KLIndep.Main
public import KLIndep.Gen.Separation

/-!
# Proofs of the statements of `KLBase/StatementIndependentGeneral.lean`

`KLIndep.Gen.exists_real_klb_not_klq` (the blind-spot attack for an attacker base `q ∈ {2, 3}`
against base-`b` Liu–Meng blocks, `q ∤ b`), transported to the frozen definitions by
`KLIndep/Agreement.lean`.
-/

@[expose] public section

namespace KLBase.Independent

open KLIndep

/-- **For `q ∈ {2, 3}` and `q ∤ b`, KL randomness of reals in base `b` does not imply it in base
`q`.** -/
theorem independentGeneralStatement : IndependentGeneralStatement := by
  intro q b _ _ hq hb hqb
  obtain ⟨x, hx0, hx1, hxb, hxq⟩ := Gen.exists_real_klb_not_klq ⟨hq, hb, hqb⟩
  exact ⟨x, hx0, hx1, (indep_klReal_iff b x).mpr hxb, fun h => hxq ((indep_klReal_iff q x).mp h)⟩

/-- The general theorem for partial computable strategies. -/
theorem independentGeneralStatementPartial : IndependentGeneralStatementPartial := by
  intro q b _ _ hq hb hqb
  obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentGeneralStatement q b hq hb hqb
  have hq2 : 2 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  exact ⟨x, hx0, hx1, (partialTotalRealStatement b hb x).mpr hxb,
    fun h => hxq ((partialTotalRealStatement q hq2 x).mp h)⟩

/-- The general theorem contains the main statement (bases 2 and 3). -/
theorem independentStatement_of_general (h : IndependentGeneralStatement) :
    IndependentStatement :=
  ⟨h 3 2 (Or.inr rfl) le_rfl (by norm_num), h 2 3 (Or.inl rfl) (by norm_num) (by norm_num)⟩

/-- **Every odd base against base 2.** -/
theorem exists_klReal_odd_not_two (b : ℕ) [NeZero b] (hb : 3 ≤ b) (hodd : ¬2 ∣ b) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal 2 x :=
  independentGeneralStatement 2 b (Or.inl rfl) (by omega) hodd

/-- **Every base not divisible by 3 against base 3.** -/
theorem exists_klReal_not_three (b : ℕ) [NeZero b] (hb : 2 ≤ b) (h3 : ¬3 ∣ b) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b x ∧ ¬KLReal 3 x :=
  independentGeneralStatement 3 b (Or.inr rfl) hb h3

end KLBase.Independent
