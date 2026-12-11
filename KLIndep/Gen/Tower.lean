module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Partrec
public import Mathlib.Tactic

/-!
# The blind-spot tower for an attacker base `q ∈ {2, 3}` and a block base `b` with `q ∤ b`

`u = b²` satisfies `u ≡ 1 (mod q)` (and `u ≡ 1 (mod 8)` when `q = 2`). Write
`u = 1 + q^s y` with `q ∤ y` (`ss`, `yy`). Lifting the exponent gives
`u^(q^k) = 1 + q^(s+k) (y + q z)` (`lte`).

The attacker leaves its base-`q` digits at the tower positions `rho i` unread; the base-`b` blocks
live on the positions `apos m = 2 texp m - 1` with `texp m = Σ_{i ≤ m} q^(rho i - s)`, so that
`b^(apos m + 1) = u^(texp m)`. For `i ≤ m`,
`b^(apos m + 1) mod q^(rho i + 1) = vfac i + q^(rho i) (y mod q)` with `300 vfac i ≤ q^(rho i + 1)`
(`b_pow_apos_mod`). Consequently a shift of the real by `e / q^(rho i + 1)` with `e = j` or
`e = q^(rho i + 1) - j`, `0 < j < q`, moves every base-`b` position `apos m`, `m ≥ i`, by a
fractional amount within `[0.32, 0.68]` (`frac_bounds`).
-/

@[expose] public section

namespace KLIndep.Gen

/-- Admissible bases: attacker base `q ∈ {2, 3}`, block base `b ≥ 2` with `q ∤ b`. -/
structure Good (q b : ℕ) : Prop where
  hq : q = 2 ∨ q = 3
  hb : 2 ≤ b
  hqb : ¬q ∣ b

/-- The exponent of `q` in `b² - 1` (for `q, b ≥ 2`). -/
def ss (q b : ℕ) : ℕ := Nat.findGreatest (fun s => q ^ s ∣ b ^ 2 - 1) (b ^ 2)

/-- The cofactor of `q^ss` in `b² - 1`. -/
def yy (q b : ℕ) : ℕ := (b ^ 2 - 1) / q ^ ss q b

/-- The blind-spot tower of base-`q` positions. -/
def rho (q b : ℕ) : ℕ → ℕ
  | 0 => ss q b + 9
  | i + 1 => b ^ 2 * q ^ rho q b i + ss q b + 10

/-- `texp m = Σ_{i ≤ m} q^(rho i - ss)`. -/
def texp (q b : ℕ) : ℕ → ℕ
  | 0 => q ^ (rho q b 0 - ss q b)
  | m + 1 => texp q b m + q ^ (rho q b (m + 1) - ss q b)

/-- The confined base-`b` positions. -/
def apos (q b : ℕ) (m : ℕ) : ℕ := 2 * texp q b m - 1

/-- `vfac 0 = 1`, `vfac (i + 1) = (b²)^(texp i)`. -/
def vfac (q b : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => (b ^ 2) ^ texp q b i

section Arithmetic

variable {q b : ℕ} (H : Good q b)
include H

theorem two_le_q : 2 ≤ q := by rcases H.hq with rfl | rfl <;> norm_num

theorem q_le_three : q ≤ 3 := by rcases H.hq with rfl | rfl <;> norm_num

theorem q_prime : q.Prime := by rcases H.hq with rfl | rfl <;> norm_num

theorem one_le_b_sq_sub : 3 ≤ b ^ 2 - 1 := by
  have := H.hb
  have : 4 ≤ b ^ 2 := by nlinarith
  omega

/-- `q ∣ b² - 1`, and `8 ∣ b² - 1` when `q = 2`. -/
theorem dvd_b_sq_sub : q ^ (if q = 2 then 3 else 1) ∣ b ^ 2 - 1 := by
  have hb := H.hb
  have hqb := H.hqb
  rcases H.hq with rfl | rfl
  · simp only [ite_true]
    have hodd : b % 2 = 1 := by omega
    have h8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    have hsq : b ^ 2 % 8 = 1 := by
      rw [Nat.pow_mod]
      rcases h8 with h | h | h | h <;> rw [h]
    have : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · simp only [show (3 : ℕ) ≠ 2 by norm_num, ite_false, pow_one]
    have h3 : b % 3 = 1 ∨ b % 3 = 2 := by omega
    have hsq : b ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      rcases h3 with h | h <;> rw [h]
    have : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact Nat.dvd_of_mod_eq_zero (by omega)

theorem ss_ge : (if q = 2 then 3 else 1) ≤ ss q b := by
  have := H.hb
  have : 4 ≤ b ^ 2 := by nlinarith
  exact Nat.le_findGreatest (P := fun s => q ^ s ∣ b ^ 2 - 1) (by split_ifs <;> omega)
    (dvd_b_sq_sub H)

theorem one_le_ss : 1 ≤ ss q b := by
  have := ss_ge H
  split_ifs at this <;> omega

omit H in
theorem pow_ss_dvd : q ^ ss q b ∣ b ^ 2 - 1 :=
  Nat.findGreatest_spec (P := fun s => q ^ s ∣ b ^ 2 - 1) (Nat.zero_le _) (by simp)

theorem not_pow_ss_succ_dvd : ¬q ^ (ss q b + 1) ∣ b ^ 2 - 1 := by
  have hq := two_le_q H
  by_cases hle : ss q b + 1 ≤ b ^ 2
  · exact Nat.findGreatest_is_greatest (P := fun s => q ^ s ∣ b ^ 2 - 1) (Nat.lt_succ_self _) hle
  · intro hd
    have h1 := Nat.le_of_dvd (by have := one_le_b_sq_sub H; omega) hd
    have h2 : b ^ 2 < q ^ (ss q b + 1) :=
      lt_of_lt_of_le (Nat.lt_pow_self (by omega)) (Nat.pow_le_pow_right (by omega) (by omega))
    omega

theorem b_sq_eq : b ^ 2 = 1 + q ^ ss q b * yy q b := by
  have hd := pow_ss_dvd (q := q) (b := b)
  have h3 := one_le_b_sq_sub H
  unfold yy
  rw [Nat.mul_div_cancel' hd]
  omega

theorem yy_mod_ne : yy q b % q ≠ 0 := by
  intro h
  apply not_pow_ss_succ_dvd H
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
  refine ⟨k, ?_⟩
  have := b_sq_eq H
  rw [hk] at this
  have h4 : b ^ 2 - 1 = q ^ ss q b * (q * k) := by omega
  rw [h4, pow_succ]
  ring

theorem yy_mod_lt : yy q b % q < q := Nat.mod_lt _ (by have := two_le_q H; omega)

/-- **Lifting the exponent**: `(b²)^(q^k) = 1 + q^(ss + k) (yy + q z)`. -/
theorem lte (k : ℕ) : ∃ z : ℕ, (b ^ 2) ^ q ^ k = 1 + q ^ (ss q b + k) * (yy q b + q * z) := by
  have hs := ss_ge H
  induction k with
  | zero => exact ⟨0, by simp [b_sq_eq H]⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    set Y := yy q b + q * z with hY
    rw [pow_succ q k, pow_mul, hz]
    rcases H.hq with rfl | rfl
    · simp only [ite_true] at hs
      obtain ⟨j, hj⟩ : ∃ j, ss 2 b + k = j + 2 := ⟨ss 2 b + k - 2, by omega⟩
      refine ⟨z + 2 ^ j * Y ^ 2, ?_⟩
      rw [show ss 2 b + (k + 1) = j + 3 by omega, hj]
      ring
    · simp only [show (3 : ℕ) ≠ 2 by norm_num, ite_false] at hs
      obtain ⟨j, hj⟩ : ∃ j, ss 3 b + k = j + 1 := ⟨ss 3 b + k - 1, by omega⟩
      refine ⟨z + 3 ^ j * Y ^ 2 + 3 ^ (2 * j) * Y ^ 3, ?_⟩
      rw [show ss 3 b + (k + 1) = j + 2 by omega, hj]
      ring

theorem u_pow_modEq_one (k : ℕ) : (b ^ 2) ^ q ^ k ≡ 1 [MOD q ^ (ss q b + k)] := by
  obtain ⟨z, hz⟩ := lte H k
  rw [hz]
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨yy q b + q * z, by omega⟩).symm

omit H in
theorem nine_le_rho (i : ℕ) : ss q b + 9 ≤ rho q b i := by
  cases i with
  | zero => simp [rho]
  | succ i => simp only [rho]; omega

theorem rho_lt_succ (i : ℕ) : rho q b i < rho q b (i + 1) := by
  change rho q b i < b ^ 2 * q ^ rho q b i + ss q b + 10
  have hq := two_le_q H
  have h1 := Nat.lt_pow_self (show 1 < q by omega) (n := rho q b i)
  have h2 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (by have := H.hb; omega)
  have h3 : q ^ rho q b i ≤ b ^ 2 * q ^ rho q b i := Nat.le_mul_of_pos_left _ h2
  omega

theorem rho_strictMono : StrictMono (rho q b) := strictMono_nat_of_lt_succ (rho_lt_succ H)

theorem le_rho (i : ℕ) : i ≤ rho q b i := (rho_strictMono H).id_le i

theorem one_le_texp (m : ℕ) : 1 ≤ texp q b m := by
  have hq := two_le_q H
  induction m with
  | zero => simp only [texp]; exact Nat.one_le_pow _ _ (by omega)
  | succ m ih =>
    simp only [texp]
    generalize q ^ (rho q b (m + 1) - ss q b) = A
    omega

theorem texp_lt_succ (m : ℕ) : texp q b m < texp q b (m + 1) := by
  have hq := two_le_q H
  simp only [texp]
  have h : 0 < q ^ (rho q b (m + 1) - ss q b) := pow_pos (by omega) _
  generalize q ^ (rho q b (m + 1) - ss q b) = A at h ⊢
  omega

theorem texp_strictMono : StrictMono (texp q b) := strictMono_nat_of_lt_succ (texp_lt_succ H)

theorem apos_add_one (m : ℕ) : apos q b m + 1 = 2 * texp q b m := by
  have := one_le_texp H m
  simp only [apos]
  omega

theorem apos_strictMono : StrictMono (apos q b) := by
  intro m n h
  have h1 := apos_add_one H m
  have h2 := apos_add_one H n
  have := texp_strictMono H h
  omega

theorem le_apos (m : ℕ) : m ≤ apos q b m := (apos_strictMono H).id_le m

theorem b_pow_apos (m : ℕ) : b ^ (apos q b m + 1) = (b ^ 2) ^ texp q b m := by
  rw [apos_add_one H, pow_mul]

/-- `texp m ≤ q^(rho m)`. -/
theorem texp_le (m : ℕ) : texp q b m ≤ q ^ rho q b m := by
  have hq := two_le_q H
  induction m with
  | zero =>
    simp only [texp]
    exact Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  | succ m ih =>
    simp only [texp]
    have h9 := nine_le_rho (q := q) (b := b) (m + 1)
    have hlt : rho q b m ≤ rho q b (m + 1) - ss q b - 1 := by
      have h1 : rho q b (m + 1) = b ^ 2 * q ^ rho q b m + ss q b + 10 := rfl
      have h2 := Nat.lt_pow_self (show 1 < q by omega) (n := rho q b m)
      have h3 : 1 ≤ b ^ 2 := Nat.one_le_pow _ _ (by have := H.hb; omega)
      have h4 : q ^ rho q b m ≤ b ^ 2 * q ^ rho q b m := Nat.le_mul_of_pos_left _ h3
      omega
    have h1 : q ^ rho q b m ≤ q ^ (rho q b (m + 1) - ss q b - 1) :=
      Nat.pow_le_pow_right (by omega) hlt
    have h2 : q ^ (rho q b (m + 1) - ss q b) = q * q ^ (rho q b (m + 1) - ss q b - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hs1 := one_le_ss H
    have h3 : q * q ^ (rho q b (m + 1) - ss q b) ≤ q ^ rho q b (m + 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize q ^ rho q b (m + 1) = A at h3 ⊢
    generalize q ^ (rho q b (m + 1) - ss q b) = A' at h2 h3 ⊢
    generalize q ^ (rho q b (m + 1) - ss q b - 1) = A'' at h1 h2
    generalize q ^ rho q b m = A''' at ih h1
    have h5 : 2 * A'' ≤ A' := by rw [h2]; exact Nat.mul_le_mul_right _ (by omega)
    have h6 : 2 * A' ≤ q * A' := Nat.mul_le_mul_right _ (by omega)
    omega

/-- `(b²)^(texp m) ≡ (b²)^(texp i) (mod q^(rho i + 1))` for `i ≤ m`. -/
theorem u_pow_texp_modEq {i m : ℕ} (him : i ≤ m) :
    (b ^ 2) ^ texp q b m ≡ (b ^ 2) ^ texp q b i [MOD q ^ (rho q b i + 1)] := by
  have hq := two_le_q H
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m him ih =>
    rw [show texp q b (m + 1) = texp q b m + q ^ (rho q b (m + 1) - ss q b) from rfl,
      pow_add (b ^ 2)]
    have hk : (b ^ 2) ^ q ^ (rho q b (m + 1) - ss q b) ≡ 1 [MOD q ^ (rho q b i + 1)] := by
      have h := u_pow_modEq_one H (rho q b (m + 1) - ss q b)
      have h9 := nine_le_rho (q := q) (b := b) (m + 1)
      have hle : rho q b i + 1 ≤ ss q b + (rho q b (m + 1) - ss q b) := by
        have : rho q b i < rho q b (m + 1) := rho_strictMono H (by omega)
        omega
      exact h.of_dvd (Nat.pow_dvd_pow q hle)
    calc (b ^ 2) ^ texp q b m * (b ^ 2) ^ q ^ (rho q b (m + 1) - ss q b)
        ≡ (b ^ 2) ^ texp q b i * 1 [MOD q ^ (rho q b i + 1)] := Nat.ModEq.mul ih hk
      _ = (b ^ 2) ^ texp q b i := mul_one _

theorem b_sq_mod : b ^ 2 % q = 1 := by
  have := b_sq_eq H
  have hs := one_le_ss H
  have hq := two_le_q H
  rw [this]
  obtain ⟨k, hk⟩ : q ∣ q ^ ss q b := dvd_pow_self q (by omega)
  rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem vfac_mod (i : ℕ) : vfac q b i % q = 1 := by
  have hq := two_le_q H
  cases i with
  | zero => change 1 % q = 1; exact Nat.mod_eq_of_lt (by omega)
  | succ i =>
    simp only [vfac]
    rw [Nat.pow_mod, b_sq_mod H, one_pow]
    exact Nat.mod_eq_of_lt (by omega)

omit H in
theorem u_pow_texp_eq (i : ℕ) :
    (b ^ 2) ^ texp q b i = vfac q b i * (b ^ 2) ^ q ^ (rho q b i - ss q b) := by
  cases i with
  | zero => simp [texp, vfac]
  | succ i => simp [texp, vfac, pow_add]

/-- `300 * vfac i ≤ q^(rho i + 1)`. -/
theorem vfac_small (i : ℕ) : 300 * vfac q b i ≤ q ^ (rho q b i + 1) := by
  have hq := two_le_q H
  cases i with
  | zero =>
    change 300 * 1 ≤ q ^ (ss q b + 9 + 1)
    calc 300 * 1 ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (ss q b + 9 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ q ^ (ss q b + 9 + 1) := Nat.pow_le_pow_left hq _
  | succ i =>
    simp only [vfac]
    have ht := texp_le H i
    set B := b ^ 2
    have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := H.hb; omega)
    have h1 : B ^ texp q b i ≤ B ^ q ^ rho q b i := Nat.pow_le_pow_right hB ht
    have h2 : B ≤ q ^ B := (Nat.lt_pow_self (by omega)).le
    have h3 : B ^ q ^ rho q b i ≤ (q ^ B) ^ q ^ rho q b i := Nat.pow_le_pow_left h2 _
    have hr : rho q b (i + 1) + 1 = B * q ^ rho q b i + (ss q b + 11) := by
      simp only [rho, B]
      ring
    rw [hr, pow_add]
    have h4 : 300 ≤ q ^ (ss q b + 11) :=
      calc 300 ≤ 2 ^ 11 := by norm_num
        _ ≤ 2 ^ (ss q b + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ q ^ (ss q b + 11) := Nat.pow_le_pow_left hq _
    calc 300 * B ^ texp q b i ≤ q ^ (ss q b + 11) * (q ^ B) ^ q ^ rho q b i :=
          Nat.mul_le_mul h4 (h1.trans h3)
      _ = q ^ (B * q ^ rho q b i) * q ^ (ss q b + 11) := by rw [← pow_mul]; ring

/-- The residue of `b^(apos m + 1)` modulo `q^(rho i + 1)` for `i ≤ m`. -/
theorem b_pow_apos_mod {i m : ℕ} (him : i ≤ m) :
    b ^ (apos q b m + 1) % q ^ (rho q b i + 1) = vfac q b i + q ^ rho q b i * (yy q b % q) := by
  have hq := two_le_q H
  rw [b_pow_apos H, u_pow_texp_modEq H him, u_pow_texp_eq]
  obtain ⟨z, hz⟩ := lte H (rho q b i - ss q b)
  have h9 := nine_le_rho (q := q) (b := b) i
  have hk : ss q b + (rho q b i - ss q b) = rho q b i := by omega
  rw [hz, hk]
  have hv := vfac_small H i
  have hvq := vfac_mod H i
  have hP : q ^ (rho q b i + 1) = q * q ^ rho q b i := by rw [pow_succ]; ring
  obtain ⟨a, ha⟩ : ∃ a, vfac q b i = q * a + 1 := ⟨vfac q b i / q, by
    have := Nat.div_add_mod (vfac q b i) q
    omega⟩
  obtain ⟨c, hc⟩ : ∃ c, yy q b = q * c + yy q b % q := ⟨yy q b / q, by
    have := Nat.div_add_mod (yy q b) q
    omega⟩
  set w := yy q b % q with hw
  have hwlt := yy_mod_lt H
  have hexp : vfac q b i * (1 + q ^ rho q b i * (yy q b + q * z)) =
      (vfac q b i + q ^ rho q b i * w) +
        q ^ (rho q b i + 1) * (a * (yy q b + q * z) + c + z) := by
    rw [hP, hc, ha]
    ring
  rw [hexp, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have hP' : q ^ rho q b i * w + q ^ rho q b i ≤ q ^ (rho q b i + 1) := by
    rw [hP]
    have : w + 1 ≤ q := hwlt
    nlinarith
  have hpos : 1 ≤ q ^ rho q b i := Nat.one_le_pow _ _ (by omega)
  have : vfac q b i < q ^ rho q b i := by
    rw [hP] at hv
    have : q ≤ 3 := q_le_three H
    nlinarith
  omega

omit H in
/-- `(R (N - j)) mod N = (N - j R) mod N` for `j R ≤ N`. -/
theorem mul_sub_mod (N R j : ℕ) (hR : 1 ≤ R) (hj : j * R ≤ N) (hjN : j ≤ N) :
    R * (N - j) % N = (N - j * R) % N := by
  have hd : R * (N - j) = (N - j * R) + N * (R - 1) := by
    zify [hR, hj, hjN]
    ring
  rw [hd, Nat.add_mul_mod_self_left]

/-- **The carry fractions of the admissible shifts lie in `[0.32, 0.68]`.** -/
theorem frac_bounds {i m : ℕ} (him : i ≤ m) {e : ℕ}
    (he : ∃ j, 0 < j ∧ j < q ∧ (e = j ∨ e = q ^ (rho q b i + 1) - j)) :
    32 * q ^ (rho q b i + 1) ≤ 100 * (b ^ (apos q b m + 1) * e % q ^ (rho q b i + 1)) ∧
      100 * (b ^ (apos q b m + 1) * e % q ^ (rho q b i + 1)) ≤ 68 * q ^ (rho q b i + 1) := by
  have hq2 := two_le_q H
  set N := q ^ (rho q b i + 1) with hN
  have hR := b_pow_apos_mod H him
  rw [← hN] at hR
  rw [Nat.mul_mod, hR]
  have hv := vfac_small H i
  rw [← hN] at hv
  set P := q ^ rho q b i with hPdef
  have hP : N = q * P := by rw [hN, hPdef, pow_succ]; ring
  have hpos : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hwne := yy_mod_ne H
  have hwlt := yy_mod_lt H
  set w := yy q b % q with hw
  set v := vfac q b i with hvdef
  obtain ⟨j, hj0, hjq, hje⟩ := he
  rcases H.hq with rfl | rfl
  · -- `q = 2`: `j = 1`, `w = 1`
    have hj1 : j = 1 := by omega
    have hw1 : w = 1 := by omega
    subst hj1
    rw [hw1, mul_one] at *
    have hRlt : v + P < N := by omega
    rcases hje with rfl | rfl
    · rw [Nat.mod_eq_of_lt (show 1 < N by omega), mul_one, Nat.mod_eq_of_lt hRlt]
      omega
    · rw [Nat.mod_eq_of_lt (show N - 1 < N by omega),
        mul_sub_mod N (v + P) 1 (by omega) (by omega) (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
  · -- `q = 3`: `j, w ∈ {1, 2}`
    have hj : j = 1 ∨ j = 2 := by omega
    have hw' : w = 1 ∨ w = 2 := by omega
    rcases hw' with hw1 | hw2
    · rw [hw1, mul_one] at *
      have hRlt : 2 * (v + P) < N := by omega
      rcases hj with rfl | rfl <;> rcases hje with rfl | rfl
      · rw [Nat.mod_eq_of_lt (show 1 < N by omega), mul_one, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (show N - 1 < N by omega),
          mul_sub_mod N (v + P) 1 (by omega) (by omega) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (show 2 < N by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (show N - 2 < N by omega),
          mul_sub_mod N (v + P) 2 (by omega) (by omega) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
    · rw [hw2] at *
      have hRlt : v + P * 2 < N := by omega
      have h2R : (v + P * 2) * 2 % N = 2 * v + P := by
        have : (v + P * 2) * 2 = (2 * v + P) + N := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hsub : (v + P * 2) * (N - 2) % N = N - (2 * v + P) := by
        have hd : (v + P * 2) * (N - 2) = (N - (2 * v + P)) + N * (v + P * 2 - 2) := by
          have h1 : 2 ≤ v + P * 2 := by omega
          have h2 : 2 * v + P ≤ N := by omega
          have h3 : 2 ≤ N := by omega
          have h4 : (N : ℤ) = 3 * P := by exact_mod_cast hP
          zify [h1, h2, h3]
          rw [h4]
          ring
        rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rcases hj with rfl | rfl <;> rcases hje with rfl | rfl
      · rw [Nat.mod_eq_of_lt (show 1 < N by omega), mul_one, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (show N - 1 < N by omega),
          mul_sub_mod N (v + P * 2) 1 (by omega) (by omega) (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (show 2 < N by omega), h2R]
        omega
      · rw [Nat.mod_eq_of_lt (show N - 2 < N by omega), hsub]
        omega

end Arithmetic

/-! ### Computability -/

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_rho (q b : ℕ) : Primrec (rho q b) := by
  have h := Primrec.nat_rec₁ (ss q b + 9)
    (f := fun (_ : ℕ) (r : ℕ) => b ^ 2 * q ^ r + ss q b + 10)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (b ^ 2))
      (primrec_pow.comp (Primrec.const q) Primrec.snd)) (Primrec.const (ss q b)))
      (Primrec.const 10)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [rho, ← ih]

theorem primrec_texp (q b : ℕ) : Primrec (texp q b) := by
  have h := Primrec.nat_rec₁ (q ^ (rho q b 0 - ss q b))
    (f := fun (n : ℕ) (t : ℕ) => t + q ^ (rho q b (n + 1) - ss q b))
    (Primrec.nat_add.comp Primrec.snd (primrec_pow.comp (Primrec.const q)
      (Primrec.nat_sub.comp ((primrec_rho q b).comp (Primrec.succ.comp Primrec.fst))
        (Primrec.const (ss q b))))).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [texp, ← ih]

theorem primrec_apos (q b : ℕ) : Primrec (apos q b) :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_texp q b))
    (Primrec.const 1)

theorem computable_apos (q b : ℕ) : Computable (apos q b) := (primrec_apos q b).to_comp

end KLIndep.Gen
