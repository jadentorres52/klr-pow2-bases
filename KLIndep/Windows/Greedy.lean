module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A greedy choice of one block per clump

The method of conditional expectations, stated abstractly. Clump `t < w` offers `N t ≥ 1`
blocks. Choosing block `j` for clump `t` costs `A t j + C t j` and adds `α t • d i t j` to a
vector `U i` for each `i < ℓ`, where for every `t` and `i` the vectors `d i t j` sum to zero over
`j` and have norm at most `2`. Some choice keeps the total cost plus all squared norms below the
sum over `t` of the average costs plus `4 ℓ (α t)²`: at each step the average increment of
`‖U i‖²` is the average of `α t ^ 2 * ‖d i t j‖ ^ 2`, since the cross terms average to zero.
-/

@[expose] public section

namespace KLIndep.Windows

open scoped BigOperators RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Some index has value at most the average. -/
theorem exists_le_average {N : ℕ} (hN : 0 < N) (f : ℕ → ℝ) :
    ∃ j < N, f j ≤ (∑ k ∈ Finset.range N, f k) / N := by
  by_contra h
  push Not at h
  have hlt : ∑ k ∈ Finset.range N, (∑ k ∈ Finset.range N, f k) / N <
      ∑ k ∈ Finset.range N, f k :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hN.ne')
      fun k hk => h k (Finset.mem_range.mp hk)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  rw [mul_div_cancel₀ _ (by exact_mod_cast hN.ne')] at hlt
  exact lt_irrefl _ hlt

/-- The potential of a partial choice. -/
noncomputable def potential (ℓ : ℕ) (A C : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (d : ℕ → ℕ → ℕ → E)
    (ch : ℕ → ℕ) (t : ℕ) : ℝ :=
  (∑ s ∈ Finset.range t, (A s (ch s) + C s (ch s))) +
    ∑ i ∈ Finset.range ℓ, ‖∑ s ∈ Finset.range t, α s • d i s (ch s)‖ ^ 2

/-- The average cost of clump `t`. -/
noncomputable def stepBound (ℓ : ℕ) (N : ℕ → ℕ) (A C : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ j ∈ Finset.range (N t), (A t j + C t j)) / N t + 4 * ℓ * α t ^ 2

theorem potential_update (ℓ : ℕ) (A C : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (d : ℕ → ℕ → ℕ → E)
    (ch : ℕ → ℕ) (t j : ℕ) :
    potential ℓ A C α d (Function.update ch t j) (t + 1) =
      potential ℓ A C α d ch t + (A t j + C t j) +
        ∑ i ∈ Finset.range ℓ, (2 * α t * ⟪∑ s ∈ Finset.range t, α s • d i s (ch s), d i t j⟫ +
          α t ^ 2 * ‖d i t j‖ ^ 2) := by
  have hs : ∀ (f : ℕ → ℕ → E), (∑ s ∈ Finset.range t, α s • f s (Function.update ch t j s)) =
      ∑ s ∈ Finset.range t, α s • f s (ch s) := fun f =>
    Finset.sum_congr rfl fun s hs => by
      rw [Function.update_of_ne (Finset.mem_range.mp hs).ne]
  have hs' : (∑ s ∈ Finset.range t, (A s (Function.update ch t j s) +
      C s (Function.update ch t j s))) = ∑ s ∈ Finset.range t, (A s (ch s) + C s (ch s)) :=
    Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.mem_range.mp hs).ne]
  unfold potential
  rw [Finset.sum_range_succ, hs', Function.update_self]
  have hi : ∀ i, ‖∑ s ∈ Finset.range (t + 1), α s • d i s (Function.update ch t j s)‖ ^ 2 =
      ‖∑ s ∈ Finset.range t, α s • d i s (ch s)‖ ^ 2 +
        (2 * α t * ⟪∑ s ∈ Finset.range t, α s • d i s (ch s), d i t j⟫ +
          α t ^ 2 * ‖d i t j‖ ^ 2) := by
    intro i
    rw [Finset.sum_range_succ, hs (d i), Function.update_self, norm_add_sq_real,
      inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  simp_rw [hi]
  simp only [Finset.sum_add_distrib]
  ring

/-- The greedy choice. -/
theorem exists_greedy_choice (ℓ w : ℕ) (N : ℕ → ℕ) (hN : ∀ t < w, 0 < N t)
    (A C : ℕ → ℕ → ℝ) (α : ℕ → ℝ) (d : ℕ → ℕ → ℕ → E)
    (hd0 : ∀ i t, ∑ j ∈ Finset.range (N t), d i t j = 0)
    (hd2 : ∀ i t j, ‖d i t j‖ ≤ 2) :
    ∃ ch : ℕ → ℕ, (∀ t < w, ch t < N t) ∧
      potential ℓ A C α d ch w ≤ ∑ t ∈ Finset.range w, stepBound ℓ N A C α t := by
  induction w with
  | zero => exact ⟨fun _ => 0, fun t ht => absurd ht (Nat.not_lt_zero _), by simp [potential]⟩
  | succ w ih =>
    obtain ⟨ch, hch, hpot⟩ := ih (fun t ht => hN t (by omega))
    have hNw : 0 < N w := hN w (by omega)
    let inc : ℕ → ℝ := fun j => (A w j + C w j) +
      ∑ i ∈ Finset.range ℓ, (2 * α w * ⟪∑ s ∈ Finset.range w, α s • d i s (ch s), d i w j⟫ +
        α w ^ 2 * ‖d i w j‖ ^ 2)
    obtain ⟨j, hj, hjle⟩ := exists_le_average hNw inc
    refine ⟨Function.update ch w j, ?_, ?_⟩
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [Function.update_of_ne ht.ne]; exact hch t ht
      · rw [Function.update_self]; exact hj
    · rw [potential_update, Finset.sum_range_succ]
      have havg : (∑ k ∈ Finset.range (N w), inc k) / N w ≤ stepBound ℓ N A C α w := by
        have hNr : (0 : ℝ) < N w := by exact_mod_cast hNw
        unfold stepBound
        rw [div_le_iff₀ hNr, add_mul, div_mul_cancel₀ _ hNr.ne']
        have hcross : ∀ i, (∑ k ∈ Finset.range (N w),
            2 * α w * ⟪∑ s ∈ Finset.range w, α s • d i s (ch s), d i w k⟫) = 0 := by
          intro i
          rw [← Finset.mul_sum, ← inner_sum, hd0 i w, inner_zero_right, mul_zero]
        have hsq : ∀ i, (∑ k ∈ Finset.range (N w), α w ^ 2 * ‖d i w k‖ ^ 2) ≤
            4 * α w ^ 2 * N w := by
          intro i
          calc _ ≤ ∑ _k ∈ Finset.range (N w), α w ^ 2 * 4 := by
                apply Finset.sum_le_sum
                intro k _
                have h := hd2 i w k
                have : ‖d i w k‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (d i w k)]
                exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
            _ = _ := by simp; ring
        have hsplit : (∑ k ∈ Finset.range (N w), inc k) =
            (∑ k ∈ Finset.range (N w), (A w k + C w k)) +
              ∑ i ∈ Finset.range ℓ, ((∑ k ∈ Finset.range (N w),
                2 * α w * ⟪∑ s ∈ Finset.range w, α s • d i s (ch s), d i w k⟫) +
                ∑ k ∈ Finset.range (N w), α w ^ 2 * ‖d i w k‖ ^ 2) := by
          simp only [inc]
          rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range (N w))]
          congr 1
          exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
        rw [hsplit]
        simp only [hcross, zero_add]
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.range ℓ) => hsq i
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
        linarith
      linarith

end KLIndep.Windows
