module

public import Mathlib.Analysis.SpecificLimits.Basic
public import KLIndep.Expansion

/-!
# Reals written by digit sequences, and KL/ML randomness of reals (Phase 0)

`realOf b Y = Σ Y n · b^-(n+1)`. If `Y` does not end in an infinite run of `b - 1`s, the base-`b`
expansion of `realOf b Y` is `Y` again (`expansion_realOf`). A real is KL-random in base `b` if its
base-`b` expansion is (`KLReal`), and likewise for ML randomness (`MLReal`).
-/

@[expose] public section


namespace KLIndep

open KLBase.General

/-- The real number in `[0,1]` written by a base-`b` digit sequence. -/
noncomputable def realOf (b : ℕ) (Y : ℕ → Fin b) : ℝ := ∑' n, (Y n : ℝ) / (b : ℝ) ^ (n + 1)

/-- KL randomness of a real in base `b ≥ 1`, via its base-`b` expansion. -/
def KLReal (b : ℕ) (hb : 0 < b) (x : ℝ) : Prop := KLRandom b (expansion b hb x)

/-- ML randomness of a real in base `b ≥ 1`, via its base-`b` expansion. -/
def MLReal (b : ℕ) (hb : 0 < b) (x : ℝ) : Prop :=
  haveI : NeZero b := ⟨hb.ne'⟩
  MLRandom b (expansion b hb x)

/-- `Y` does not end in an infinite run of the top digit `b - 1`. -/
def NotEventuallyTop (b : ℕ) (Y : ℕ → Fin b) : Prop := ∀ n, ∃ m, n ≤ m ∧ (Y m : ℕ) + 1 < b

section

variable {b : ℕ} (hb : 2 ≤ b)
include hb

theorem one_lt_b : (1 : ℝ) < b := by exact_mod_cast hb

theorem summable_digits (Y : ℕ → Fin b) :
    Summable fun n => (Y n : ℝ) / (b : ℝ) ^ (n + 1) := by
  have hbR := one_lt_b hb
  have hb0 : (0 : ℝ) < b := by linarith
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR))
  rw [inv_pow, div_le_iff₀ (by positivity), pow_succ, ← mul_assoc, inv_mul_cancel₀ (by positivity),
    one_mul]
  exact_mod_cast (Y n).isLt.le

theorem realOf_nonneg (Y : ℕ → Fin b) : 0 ≤ realOf b Y :=
  tsum_nonneg fun n => by positivity

/-- The geometric series of top digits sums to one. -/
theorem tsum_top : ∑' n : ℕ, ((b : ℝ) - 1) / (b : ℝ) ^ (n + 1) = 1 := by
  have hbR := one_lt_b hb
  have hb0 : (0 : ℝ) < b := by linarith
  have h : ∀ n : ℕ, ((b : ℝ) - 1) / (b : ℝ) ^ (n + 1) = (((b : ℝ) - 1) / b) * ((b : ℝ)⁻¹) ^ n := by
    intro n
    rw [inv_pow, pow_succ]
    field_simp
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)]
  field_simp

/-- A digit sequence that is not all top digits writes a real `< 1`. -/
theorem realOf_lt_one (Y : ℕ → Fin b) (h : ∃ m, (Y m : ℕ) + 1 < b) : realOf b Y < 1 := by
  obtain ⟨m, hm⟩ := h
  have hbR := one_lt_b hb
  have hb0 : (0 : ℝ) < b := by linarith
  rw [← tsum_top hb]
  refine Summable.tsum_lt_tsum_of_nonneg (i := m) (fun n => by positivity) (fun n => ?_) ?_ ?_
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have : (Y n : ℕ) + 1 ≤ b := (Y n).isLt
    have : ((Y n : ℕ) : ℝ) + 1 ≤ b := by exact_mod_cast this
    linarith
  · apply div_lt_div_of_pos_right _ (by positivity)
    have : ((Y m : ℕ) : ℝ) + 1 < b := by exact_mod_cast hm
    linarith
  · have h2 : Summable fun n : ℕ => (((b : ℝ) - 1) / b) * ((b : ℝ)⁻¹) ^ n :=
      (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hbR)).mul_left _
    refine h2.congr fun n => ?_
    rw [inv_pow, pow_succ]
    field_simp

/-- Peeling off the first digit: `b · realOf Y = Y 0 + realOf (Y ∘ succ)`. -/
theorem mul_realOf (Y : ℕ → Fin b) :
    (b : ℝ) * realOf b Y = (Y 0 : ℝ) + realOf b (fun n => Y (n + 1)) := by
  have hb0 : (0 : ℝ) < b := by linarith [one_lt_b hb]
  unfold realOf
  rw [(summable_digits hb Y).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · field_simp
    ring
  · congr 1
    funext n
    rw [pow_succ]
    field_simp

/-- The integer written by the first `n` digits. -/
def prefixVal (b : ℕ) (Y : ℕ → Fin b) : ℕ → ℕ
  | 0 => 0
  | n + 1 => b * prefixVal b Y n + Y n

theorem pow_mul_realOf (Y : ℕ → Fin b) (n : ℕ) :
    (b : ℝ) ^ n * realOf b Y = (prefixVal b Y n : ℝ) + realOf b (fun k => Y (k + n)) := by
  induction n with
  | zero => simp [prefixVal]
  | succ n ih =>
    have h1 := mul_realOf hb (fun k => Y (k + n))
    simp only [zero_add] at h1
    rw [pow_succ, mul_comm ((b : ℝ) ^ n) b, mul_assoc, ih, mul_add, h1]
    simp only [prefixVal]
    push_cast
    have : (fun k => Y (k + 1 + n)) = (fun k => Y (k + (n + 1))) := by
      funext k; congr 1; ring
    rw [this]
    ring

/-- **Expansions of digit sequences.** If `Y` does not end in top digits, the base-`b` expansion
of the real it writes is `Y`. -/
theorem expansion_realOf (Y : ℕ → Fin b) (hY : NotEventuallyTop b Y) :
    expansion b (by omega) (realOf b Y) = Y := by
  funext n
  apply Fin.ext
  simp only [expansion, digitNat]
  have hsplit := pow_mul_realOf hb Y (n + 1)
  have htail0 := realOf_nonneg hb (fun k => Y (k + (n + 1)))
  have htail1 : realOf b (fun k => Y (k + (n + 1))) < 1 := by
    apply realOf_lt_one hb
    obtain ⟨m, hm, hm'⟩ := hY (n + 1)
    exact ⟨m - (n + 1), by rwa [Nat.sub_add_cancel hm]⟩
  have hfloor : ⌊(b : ℝ) ^ (n + 1) * realOf b Y⌋₊ = prefixVal b Y (n + 1) := by
    rw [hsplit, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  rw [hfloor]
  simp only [prefixVal]
  rw [Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (Y n).isLt

end

end KLIndep
