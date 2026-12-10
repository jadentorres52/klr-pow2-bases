module

public import KLIndep.Main

/-!
# Corollaries: powers of 2 against 3, powers of 3 against 2

KL randomness in base `r` implies KL randomness in every base `r^a` (the repository's
`KLGen.general_klRandom_baseView_of_klRandom`, Kjos-Hanssen's Prop. 1.2). Applied to the two
separating reals of `KLBase.Independent.independentStatement`:

* for every `a ≥ 1`, some real in `[0,1)` is KL random in base `2^a` and not in base 3;
* for every `a ≥ 1`, some real in `[0,1)` is KL random in base `3^a` and not in base 2.

In particular KL randomness in base 4 does not imply it in base 3, and KL randomness in base 9
does not imply it in base 2.
-/

@[expose] public section

namespace KLBase.Independent

open KLIndep

/-- KL randomness of a real in base `r` passes to base `r^a`. -/
theorem klReal_pow_of_klReal (r : ℕ) [NeZero r] (a : ℕ) (ha : 0 < a) (x : ℝ)
    (h : KLReal r x) : KLReal (r ^ a) x := by
  rw [indep_klReal_iff] at h ⊢
  unfold KLIndep.KLReal at h ⊢
  rw [expansion_pow_eq_baseView r (Nat.pos_of_ne_zero (NeZero.ne r)) a x]
  exact KLGen.general_klRandom_baseView_of_klRandom ha _ h

/-- **Every power of 2 against 3**: for `a ≥ 1`, some real in `[0,1)` is KL random in base `2^a`
and not in base 3. -/
theorem exists_klReal_two_pow_not_three (a : ℕ) (ha : 1 ≤ a) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal (2 ^ a) x ∧ ¬KLReal 3 x := by
  obtain ⟨⟨x, hx0, hx1, hx2, hx3⟩, _⟩ := independentStatement
  exact ⟨x, hx0, hx1, klReal_pow_of_klReal 2 a ha x hx2, hx3⟩

/-- **Every power of 3 against 2**: for `a ≥ 1`, some real in `[0,1)` is KL random in base `3^a`
and not in base 2. -/
theorem exists_klReal_three_pow_not_two (a : ℕ) (ha : 1 ≤ a) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal (3 ^ a) x ∧ ¬KLReal 2 x := by
  obtain ⟨_, ⟨x, hx0, hx1, hx3, hx2⟩⟩ := independentStatement
  exact ⟨x, hx0, hx1, klReal_pow_of_klReal 3 a ha x hx3, hx2⟩

/-- **Base 4 does not imply base 3.** -/
theorem exists_klReal_four_not_three :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 4 x ∧ ¬KLReal 3 x := by
  simpa using exists_klReal_two_pow_not_three 2 (by norm_num)

/-- **Base 9 does not imply base 2.** -/
theorem exists_klReal_nine_not_two :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 9 x ∧ ¬KLReal 2 x := by
  simpa using exists_klReal_three_pow_not_two 2 (by norm_num)

end KLBase.Independent
