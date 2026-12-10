import Mathlib.Data.Real.Archimedean
import KLBase.StatementGeneral

/-!
# Base-`b` expansions of real numbers (Phase 0)

`digitNat b x n = ⌊b^(n+1) x⌋₊ mod b` is digit `n` (counting from 0) of `x`. For `x ∈ [0,1)` this
is the expansion that does not end in an infinite run of `b - 1`s, i.e. `b`-adic rationals get their
terminating expansion. The main lemma identifies the base-`b^k` expansion with the `baseView` of the
base-`b` expansion.
-/

namespace KLIndep

open KLBase.General

/-- Digit `n` (from 0) of the base-`b` expansion of `x`, as a natural number. -/
noncomputable def digitNat (b : ℕ) (x : ℝ) (n : ℕ) : ℕ := ⌊(b : ℝ) ^ (n + 1) * x⌋₊ % b

/-- The base-`b` expansion of `x` as a sequence over `Fin b`. -/
noncomputable def expansion (b : ℕ) (hb : 0 < b) (x : ℝ) : ℕ → Fin b :=
  fun n => ⟨digitNat b x n, Nat.mod_lt _ hb⟩

/-- One more digit: `⌊b^(m+1) x⌋₊ = b ⌊b^m x⌋₊ + (⌊b^(m+1) x⌋₊ mod b)`. -/
theorem floor_pow_succ (b : ℕ) (hb : 0 < b) (x : ℝ) (m : ℕ) :
    ⌊(b : ℝ) ^ (m + 1) * x⌋₊ = b * ⌊(b : ℝ) ^ m * x⌋₊ + ⌊(b : ℝ) ^ (m + 1) * x⌋₊ % b := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hdiv : ⌊(b : ℝ) ^ (m + 1) * x⌋₊ / b = ⌊(b : ℝ) ^ m * x⌋₊ := by
    rw [← Nat.floor_div_nat]
    congr 1
    field_simp
    ring
  have := Nat.div_add_mod (⌊(b : ℝ) ^ (m + 1) * x⌋₊) b
  rw [hdiv] at this
  omega

/-- `(b N + d) mod (b K) = b (N mod K) + d` for a digit `d < b`. -/
theorem mul_add_mod_mul (b N d K : ℕ) (hd : d < b) (hK : 0 < K) :
    (b * N + d) % (b * K) = b * (N % K) + d := by
  have hN := Nat.div_add_mod N K
  have h1 : b * N + d = (b * (N % K) + d) + (b * K) * (N / K) := by
    calc b * N + d = b * (K * (N / K) + N % K) + d := by rw [hN]
      _ = (b * (N % K) + d) + (b * K) * (N / K) := by ring
  have h2 : b * (N % K) + d < b * K := by
    have hlt := Nat.mod_lt N hK
    have : b * (N % K) + b ≤ b * K := by
      calc b * (N % K) + b = b * (N % K + 1) := by ring
        _ ≤ b * K := Nat.mul_le_mul_left _ hlt
    omega
  rw [h1, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt h2

/-- Appending a least significant digit. -/
theorem digitsVal_append_singleton (r : ℕ) (l : List (Fin r)) (d : Fin r) :
    digitsVal r (l ++ [d]) = r * digitsVal r l + d.val := by
  induction l with
  | nil => simp [digitsVal]
  | cons a l ih =>
    simp only [List.cons_append, digitsVal, List.length_append, List.length_singleton, ih,
      pow_succ]
    ring

/-- The last `k` digits of `⌊b^(m+k) x⌋₊` are the base-`b` digits `m, …, m+k-1` of `x`. -/
theorem floor_pow_add_mod (b : ℕ) (hb : 0 < b) (x : ℝ) (m k : ℕ) :
    ⌊(b : ℝ) ^ (m + k) * x⌋₊ % b ^ k =
      digitsVal b ((List.range k).map fun j => expansion b hb x (m + j)) := by
  induction k with
  | zero => simp [digitsVal]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, digitsVal_append_singleton, ← ih]
    have hstep := floor_pow_succ b hb x (m + k)
    have key := mul_add_mod_mul b ⌊(b : ℝ) ^ (m + k) * x⌋₊
      (⌊(b : ℝ) ^ (m + k + 1) * x⌋₊ % b) (b ^ k) (Nat.mod_lt _ hb) (pow_pos hb k)
    rw [← hstep] at key
    rw [show m + (k + 1) = m + k + 1 by ring, pow_succ, Nat.mul_comm (b ^ k) b, key]
    rfl

/-- **Base `b^a` versus base `b`.** For every real `x`, the base-`b^a` expansion of `x` is the
`baseView` of its base-`b` expansion. -/
theorem expansion_pow_eq_baseView (b : ℕ) (hb : 0 < b) (a : ℕ) (x : ℝ) :
    expansion (b ^ a) (pow_pos hb a) x = baseView b a (expansion b hb x) := by
  funext n
  apply Fin.ext
  simp only [expansion, digitNat, baseView]
  have h := floor_pow_add_mod b hb x (a * n) a
  rw [show a * n + a = a * (n + 1) by ring] at h
  push_cast
  rw [← pow_mul, h]

end KLIndep
