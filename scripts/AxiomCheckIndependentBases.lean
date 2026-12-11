import KLIndep.MainIndependentBases

#print axioms KLIndep.WG.exists_klb_not_klq
#print axioms KLIndep.WG.exists_real_klb_not_klq
#print axioms KLIndep.WG.goodG_of
#print axioms KLIndep.WG.law_misled_le
#print axioms KLIndep.WG.law_coupledEventM_le
#print axioms KLIndep.WG.fracG
#print axioms KLBase.Independent.independentBasesStatement
#print axioms KLBase.Independent.independentBasesStatementPartial
#print axioms KLBase.Independent.incomparableIndependentStatement
#print axioms KLBase.Independent.inclusionCharacterizationStatement
#print axioms KLBase.Independent.inclusionCharacterizationStatementPartial

-- sanity: the frozen definitions are used unchanged
example : KLBase.Independent.IndependentBasesStatement =
    ∀ (q b : ℕ) [NeZero q] [NeZero b], 2 ≤ q → 2 ≤ b →
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → b ^ m ≠ q ^ n) →
        ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLBase.Independent.KLReal b x ∧
          ¬KLBase.Independent.KLReal q x := rfl

-- consequences: 6 does not imply 2; 2 implies 4; 4 does not imply 2; 12 and 18 are incomparable
example : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLBase.Independent.KLReal 6 x ∧
    ¬KLBase.Independent.KLReal 2 x :=
  KLBase.Independent.independentBasesStatement 2 6 le_rfl (by norm_num) (by
    intro m n hm hn h
    have h3 : 3 ∣ 6 ^ m := dvd_pow (by norm_num) (by omega)
    rw [h] at h3
    have := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) h3
    omega)
example : ∀ x : ℝ, 0 ≤ x → x < 1 → KLBase.Independent.KLReal 2 x →
    KLBase.Independent.KLReal 4 x :=
  (KLBase.Independent.inclusionCharacterizationStatement 4 2 (by norm_num) le_rfl).mpr
    ⟨2, by norm_num, by norm_num⟩
example : ¬∀ x : ℝ, 0 ≤ x → x < 1 → KLBase.Independent.KLReal 4 x →
    KLBase.Independent.KLReal 2 x := by
  rw [KLBase.Independent.inclusionCharacterizationStatement 2 4 le_rfl (by norm_num)]
  rintro ⟨k, hk, h⟩
  rcases Nat.lt_or_ge k 1 with h1 | h1
  · omega
  · have : 4 ≤ 4 ^ k := Nat.le_self_pow (by omega) 4
    omega
