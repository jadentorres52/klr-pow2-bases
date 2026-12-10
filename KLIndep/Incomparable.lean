module

public import KLIndep.Separation23
public import KLIndep.Separation32

/-!
# KL randomness in bases 2 and 3 is incomparable

Kjos-Hanssen's Remark 11.10 (arXiv:2611.39150) observes that his method gives nothing for the
multiplicatively independent bases 2 and 3. Neither implication holds.
-/

@[expose] public section

namespace KLIndep

/-- **KL randomness of reals in bases 2 and 3 is incomparable.** -/
theorem kl2_kl3_incomparable :
    (∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 2 (by norm_num) x ∧ ¬ KLReal 3 (by norm_num) x) ∧
      (∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 3 (by norm_num) x ∧ ¬ KLReal 2 (by norm_num) x) :=
  ⟨Separation23.exists_real_kl2_not_kl3, Separation32.exists_real_kl3_not_kl2⟩

/-- Neither base-2 nor base-3 KL randomness implies the other. -/
theorem not_kl2_imp_kl3_and_not_kl3_imp_kl2 :
    ¬ (∀ x : ℝ, KLReal 2 (by norm_num) x → KLReal 3 (by norm_num) x) ∧
      ¬ (∀ x : ℝ, KLReal 3 (by norm_num) x → KLReal 2 (by norm_num) x) := by
  obtain ⟨⟨x, _, _, hx2, hx3⟩, ⟨y, _, _, hy3, hy2⟩⟩ := kl2_kl3_incomparable
  exact ⟨fun h => hx3 (h x hx2), fun h => hy2 (h y hy3)⟩

end KLIndep
