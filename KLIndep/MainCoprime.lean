module

public import KLBase.StatementIndependentCoprime
public import KLIndep.MainGeneral
public import KLIndep.Gen2.Separation
public import KLIndep.Gen2.Base

/-!
# Proofs of the statements of `KLBase/StatementIndependentCoprime.lean`

`KLIndep.Gen2.exists_real_klb_not_klq` (the blind-spot attack for a general attacker base `q`
against base-`b` Liu–Meng blocks, with the `8 q |p|` description budget of `KLIndep.Budget`),
for coprime bases by `KLIndep.Gen2.good_of_coprime`, transported to the frozen definitions by
`KLIndep/Agreement.lean`.
-/

@[expose] public section

namespace KLBase.Independent

open KLIndep

/-- **For coprime `q, b ≥ 2`, KL randomness of reals in base `b` does not imply it in base
`q`.** -/
theorem independentCoprimeStatement : IndependentCoprimeStatement := by
  intro q b _ _ hq hb hcop
  obtain ⟨x, hx0, hx1, hxb, hxq⟩ := Gen2.exists_real_klb_not_klq (Gen2.good_of_coprime hq hb hcop)
  exact ⟨x, hx0, hx1, (indep_klReal_iff b x).mpr hxb, fun h => hxq ((indep_klReal_iff q x).mp h)⟩

/-- The coprime theorem for partial computable strategies. -/
theorem independentCoprimeStatementPartial : IndependentCoprimeStatementPartial := by
  intro q b _ _ hq hb hcop
  obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentCoprimeStatement q b hq hb hcop
  exact ⟨x, hx0, hx1, (partialTotalRealStatement b hb x).mpr hxb,
    fun h => hxq ((partialTotalRealStatement q hq x).mp h)⟩

/-- **KL randomness in coprime bases is incomparable.** -/
theorem incomparableCoprimeStatement : IncomparableCoprimeStatement := by
  intro q b _ _ hq hb hcop
  constructor
  · intro h
    obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentCoprimeStatement q b hq hb hcop
    exact hxq (h x hx0 hx1 hxb)
  · intro h
    obtain ⟨x, hx0, hx1, hxq, hxb⟩ := independentCoprimeStatement b q hb hq hcop.symm
    exact hxb (h x hx0 hx1 hxq)

/-- The coprime theorem contains the general theorem for `q ∈ {2, 3}`. -/
theorem independentGeneralStatement_of_coprime (h : IndependentCoprimeStatement) :
    IndependentGeneralStatement := by
  intro q b _ _ hq hb hqb
  have hp : q.Prime := by rcases hq with rfl | rfl <;> norm_num
  exact h q b hp.two_le hb ((Nat.Prime.coprime_iff_not_dvd hp).mpr hqb)

/-- **Bases 4 and 3**: KL randomness in base 4 and in base 3 are incomparable. -/
theorem kl4_kl3_incomparable :
    ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 4 x → KLReal 3 x) ∧
      ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 3 x → KLReal 4 x) :=
  incomparableCoprimeStatement 3 4 (by norm_num) (by norm_num) (by norm_num)

/-- **Bases 10 and 3**: KL randomness in base 10 and in base 3 are incomparable. -/
theorem kl10_kl3_incomparable :
    ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 10 x → KLReal 3 x) ∧
      ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 3 x → KLReal 10 x) :=
  incomparableCoprimeStatement 3 10 (by norm_num) (by norm_num) (by norm_num)

end KLBase.Independent
