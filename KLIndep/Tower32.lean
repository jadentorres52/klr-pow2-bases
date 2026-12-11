module

public import KLIndep.Tower

/-!
# The blind-spot tower and the confined ternary positions (bases 3 and 2)

The base-2 attacker leaves the binary digits at the tower positions `rho2 i` unread. The ternary
Liu–Meng blocks live on the positions `apos3 m = 2 * texp2 m - 1`, where
`texp2 m = Σ_{i ≤ m} 2^(rho2 i - 3)`, so that `3^(apos3 m + 1) = 9^(texp2 m)`.

The arithmetic input is `9^(2^k) ≡ 1 + 2^(k+3) (mod 2^(k+4))`. It gives, for `i ≤ m`,
`3^(apos3 m + 1) mod 2^(rho2 i + 1) = vfac2 i + 2^(rho2 i)` with `vfac2 i` odd and
`200 * vfac2 i ≤ 2^(rho2 i + 1)`. A shift by `e / 2^(rho2 i + 1)` with `e ∈ {1, N - 1}` moves every
ternary position `apos3 m`, `m ≥ i`, by a fractional amount within `[0.32, 0.68]` (`frac_bounds32`).
-/

@[expose] public section

namespace KLIndep.Tower

/-- The blind-spot tower of binary positions. -/
def rho2 : ℕ → ℕ
  | 0 => 8
  | i + 1 => 4 * 2 ^ rho2 i + 10

/-- `texp2 m = Σ_{i ≤ m} 2^(rho2 i - 3)`. -/
def texp2 : ℕ → ℕ
  | 0 => 2 ^ (rho2 0 - 3)
  | m + 1 => texp2 m + 2 ^ (rho2 (m + 1) - 3)

/-- The confined ternary positions. -/
def apos3 (m : ℕ) : ℕ := 2 * texp2 m - 1

/-- `vfac2 0 = 1`, `vfac2 (i + 1) = 9^(texp2 i)`. -/
def vfac2 : ℕ → ℕ
  | 0 => 1
  | i + 1 => 9 ^ texp2 i

theorem eight_le_rho2 (i : ℕ) : 8 ≤ rho2 i := by
  cases i with
  | zero => simp [rho2]
  | succ i => simp only [rho2]; omega

theorem rho2_lt_succ (i : ℕ) : rho2 i < rho2 (i + 1) := by
  change rho2 i < 4 * 2 ^ rho2 i + 10
  have := Nat.lt_pow_self (show 1 < 2 by norm_num) (n := rho2 i)
  omega

theorem rho2_strictMono : StrictMono rho2 := strictMono_nat_of_lt_succ rho2_lt_succ

theorem le_rho2 (i : ℕ) : i ≤ rho2 i := rho2_strictMono.id_le i

theorem one_le_texp2 (m : ℕ) : 1 ≤ texp2 m := by
  induction m with
  | zero => simp only [texp2]; exact Nat.one_le_pow _ _ (by norm_num)
  | succ m ih =>
    simp only [texp2]
    generalize 2 ^ (rho2 (m + 1) - 3) = A
    omega

theorem texp2_lt_succ (m : ℕ) : texp2 m < texp2 (m + 1) := by
  simp only [texp2]
  have h : 0 < 2 ^ (rho2 (m + 1) - 3) := by positivity
  generalize 2 ^ (rho2 (m + 1) - 3) = A at h ⊢
  omega

theorem texp2_strictMono : StrictMono texp2 := strictMono_nat_of_lt_succ texp2_lt_succ

theorem apos3_add_one (m : ℕ) : apos3 m + 1 = 2 * texp2 m := by
  have := one_le_texp2 m
  simp only [apos3]
  omega

theorem apos3_strictMono : StrictMono apos3 := by
  intro m n h
  have h1 := apos3_add_one m
  have h2 := apos3_add_one n
  have := texp2_strictMono h
  omega

theorem le_apos3 (m : ℕ) : m ≤ apos3 m := apos3_strictMono.id_le m

theorem three_pow_apos3 (m : ℕ) : 3 ^ (apos3 m + 1) = 9 ^ texp2 m := by
  rw [apos3_add_one, pow_mul]
  norm_num

/-- `texp2 m ≤ 2^(rho2 m)`. -/
theorem texp2_le (m : ℕ) : texp2 m ≤ 2 ^ rho2 m := by
  induction m with
  | zero =>
    simp only [texp2]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  | succ m ih =>
    simp only [texp2]
    have h8 := eight_le_rho2 (m + 1)
    have hlt : rho2 m ≤ rho2 (m + 1) - 3 := by
      have : rho2 (m + 1) = 4 * 2 ^ rho2 m + 10 := rfl
      have := Nat.lt_pow_self (show 1 < 2 by norm_num) (n := rho2 m)
      omega
    have h1 : 2 ^ rho2 m ≤ 2 ^ (rho2 (m + 1) - 3) := Nat.pow_le_pow_right (by norm_num) hlt
    have h2 : 2 ^ rho2 (m + 1) = 8 * 2 ^ (rho2 (m + 1) - 3) := by
      rw [show 8 = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' (by omega)]
    generalize 2 ^ rho2 (m + 1) = A at h2 ⊢
    generalize 2 ^ (rho2 (m + 1) - 3) = A' at h1 h2 ⊢
    generalize 2 ^ rho2 m = A'' at ih h1
    omega

/-- The arithmetic input: `9^(2^k) = 1 + 2^(k+3) * (1 + 2 w)`. -/
theorem nine_pow_two_pow (k : ℕ) : ∃ w : ℕ, 9 ^ 2 ^ k = 1 + 2 ^ (k + 3) * (1 + 2 * w) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 2 ^ (k + 1) * (1 + 2 * w) ^ 2, ?_⟩
    rw [pow_succ, pow_mul, hw]
    ring

theorem nine_pow_modEq_one (k : ℕ) : 9 ^ 2 ^ k ≡ 1 [MOD 2 ^ (k + 3)] := by
  obtain ⟨w, hw⟩ := nine_pow_two_pow k
  rw [hw]
  exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨1 + 2 * w, by omega⟩ |>.symm

theorem nine_pow_texp2_modEq {i m : ℕ} (him : i ≤ m) :
    9 ^ texp2 m ≡ 9 ^ texp2 i [MOD 2 ^ (rho2 i + 1)] := by
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m him ih =>
    simp only [texp2, pow_add]
    have hk : 9 ^ 2 ^ (rho2 (m + 1) - 3) ≡ 1 [MOD 2 ^ (rho2 i + 1)] := by
      have h := nine_pow_modEq_one (rho2 (m + 1) - 3)
      have h8 := eight_le_rho2 (m + 1)
      have hle : rho2 i + 1 ≤ rho2 (m + 1) - 3 + 3 := by
        have : rho2 i < rho2 (m + 1) := rho2_strictMono (by omega)
        omega
      exact h.of_dvd (Nat.pow_dvd_pow 2 hle)
    calc 9 ^ texp2 m * 9 ^ 2 ^ (rho2 (m + 1) - 3) ≡ 9 ^ texp2 i * 1 [MOD 2 ^ (rho2 i + 1)] :=
          Nat.ModEq.mul ih hk
      _ = 9 ^ texp2 i := mul_one _

theorem vfac2_odd (i : ℕ) : vfac2 i % 2 = 1 := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [vfac2]
    rw [Nat.pow_mod]
    norm_num

theorem nine_pow_texp2_eq (i : ℕ) : 9 ^ texp2 i = vfac2 i * 9 ^ 2 ^ (rho2 i - 3) := by
  cases i with
  | zero => simp [texp2, vfac2]
  | succ i => simp [texp2, vfac2, pow_add]

/-- `200 * vfac2 i ≤ 2^(rho2 i + 1)`. -/
theorem vfac2_small (i : ℕ) : 200 * vfac2 i ≤ 2 ^ (rho2 i + 1) := by
  cases i with
  | zero => simp [vfac2, rho2]
  | succ i =>
    simp only [vfac2]
    have ht := texp2_le i
    have h9 : 9 ^ texp2 i ≤ 9 ^ 2 ^ rho2 i := Nat.pow_le_pow_right (by norm_num) ht
    have h916 : 9 ^ 2 ^ rho2 i ≤ 16 ^ 2 ^ rho2 i := Nat.pow_le_pow_left (by norm_num) _
    have hr : rho2 (i + 1) + 1 = 4 * 2 ^ rho2 i + 11 := by simp [rho2]
    rw [hr, pow_add, pow_mul]
    norm_num
    omega

/-- The residue of `3^(apos3 m + 1)` modulo `2^(rho2 i + 1)` for `i ≤ m`. -/
theorem three_pow_apos3_mod {i m : ℕ} (him : i ≤ m) :
    3 ^ (apos3 m + 1) % 2 ^ (rho2 i + 1) = vfac2 i + 2 ^ rho2 i := by
  rw [three_pow_apos3, nine_pow_texp2_modEq him, nine_pow_texp2_eq]
  obtain ⟨w, hw⟩ := nine_pow_two_pow (rho2 i - 3)
  have h8 := eight_le_rho2 i
  have hk : rho2 i - 3 + 3 = rho2 i := by omega
  rw [hw, hk]
  have hv := vfac2_small i
  have hv2 := vfac2_odd i
  have h2 : 2 ^ (rho2 i + 1) = 2 * 2 ^ rho2 i := by rw [pow_succ]; ring
  obtain ⟨q, hq⟩ : ∃ q, vfac2 i = 2 * q + 1 := ⟨vfac2 i / 2, by omega⟩
  have hexp : vfac2 i * (1 + 2 ^ rho2 i * (1 + 2 * w)) =
      vfac2 i + 2 ^ rho2 i + 2 ^ (rho2 i + 1) * (q + vfac2 i * w) := by
    rw [h2, hq]
    ring
  rw [hexp, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  rw [h2] at hv ⊢
  omega

/-- The carry fractions of the two admissible shifts lie in `[0.32, 0.68]`. -/
theorem frac_bounds32 {i m : ℕ} (him : i ≤ m) {e : ℕ}
    (he : e = 1 ∨ e = 2 ^ (rho2 i + 1) - 1) :
    32 * 2 ^ (rho2 i + 1) ≤ 100 * (3 ^ (apos3 m + 1) * e % 2 ^ (rho2 i + 1)) ∧
      100 * (3 ^ (apos3 m + 1) * e % 2 ^ (rho2 i + 1)) ≤ 68 * 2 ^ (rho2 i + 1) := by
  set N := 2 ^ (rho2 i + 1) with hN
  have hR := three_pow_apos3_mod him
  rw [← hN] at hR
  rw [Nat.mul_mod, hR]
  have hv := vfac2_small i
  rw [← hN] at hv
  have h2 : N = 2 * 2 ^ rho2 i := by rw [hN, pow_succ]; ring
  have hpos : 1 ≤ 2 ^ rho2 i := Nat.one_le_pow _ _ (by norm_num)
  set R := vfac2 i + 2 ^ rho2 i with hRdef
  have hRlt : R < N := by omega
  rcases he with rfl | rfl
  · rw [Nat.mod_eq_of_lt (show 1 < N by omega), mul_one, Nat.mod_eq_of_lt hRlt]
    omega
  · rw [Nat.mod_eq_of_lt (show N - 1 < N by omega)]
    have hd : R * (N - 1) = (N - R) + N * (R - 1) := by
      have hR1 : 1 ≤ R := by omega
      zify [hR1, show 1 ≤ N by omega, show R ≤ N by omega]
      ring
    rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

theorem primrec_rho2 : Primrec rho2 := by
  have h := Primrec.nat_rec₁ 8 (f := fun (_ : ℕ) (r : ℕ) => 4 * 2 ^ r + 10)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (primrec_pow.comp (Primrec.const 2) Primrec.snd)) (Primrec.const 10)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [rho2, ← ih]

theorem primrec_texp2 : Primrec texp2 := by
  have h := Primrec.nat_rec₁ (2 ^ (rho2 0 - 3))
    (f := fun (n : ℕ) (t : ℕ) => t + 2 ^ (rho2 (n + 1) - 3))
    (Primrec.nat_add.comp Primrec.snd (primrec_pow.comp (Primrec.const 2)
      (Primrec.nat_sub.comp (primrec_rho2.comp (Primrec.succ.comp Primrec.fst))
        (Primrec.const 3)))).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [texp2, ← ih]

theorem primrec_apos3 : Primrec apos3 :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_texp2) (Primrec.const 1)

theorem computable_apos3 : Computable apos3 := primrec_apos3.to_comp

end KLIndep.Tower
