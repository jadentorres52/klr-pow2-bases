module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Partrec
public import Mathlib.Tactic

/-!
# The blind-spot tower and the confined binary positions (bases 2 and 3)

The base-3 attacker leaves the ternary digits at the tower positions `rho i` unread until it can
predict them. The binary Liu–Meng blocks live on the positions `apos m = 2 * texp m - 1`, where
`texp m = Σ_{i ≤ m} 3^(rho i - 1)`, so that `2^(apos m + 1) = 4^(texp m)`.

The only arithmetic input is `4^(3^k) ≡ 1 + 3^(k+1) (mod 3^(k+2))`. It gives, for `i ≤ m`,
`2^(apos m + 1) mod 3^(rho i + 1) = vfac i + 3^(rho i)` with `300 * vfac i ≤ 3^(rho i + 1)`.
Consequently a shift of the real by `e / 3^(rho i + 1)` with `e ∈ {1, 2, N - 1, N - 2}`
(`N = 3^(rho i + 1)`) moves every binary position `apos m`, `m ≥ i`, by a fractional amount within
`[0.32, 0.68]` (`frac_bounds`).
-/

@[expose] public section

namespace KLIndep.Tower

/-- The blind-spot tower of ternary positions. -/
def rho : ℕ → ℕ
  | 0 => 5
  | i + 1 => 2 * 3 ^ rho i + 6

/-- `texp m = Σ_{i ≤ m} 3^(rho i - 1)`. -/
def texp : ℕ → ℕ
  | 0 => 3 ^ (rho 0 - 1)
  | m + 1 => texp m + 3 ^ (rho (m + 1) - 1)

/-- The confined binary positions. -/
def apos (m : ℕ) : ℕ := 2 * texp m - 1

/-- `vfac 0 = 1`, `vfac (i + 1) = 4^(texp i)`. -/
def vfac : ℕ → ℕ
  | 0 => 1
  | i + 1 => 4 ^ texp i

theorem five_le_rho (i : ℕ) : 5 ≤ rho i := by
  cases i with
  | zero => simp [rho]
  | succ i => simp only [rho]; omega

theorem rho_lt_succ (i : ℕ) : rho i < rho (i + 1) := by
  change rho i < 2 * 3 ^ rho i + 6
  have := Nat.lt_pow_self (show 1 < 3 by norm_num) (n := rho i)
  omega

theorem rho_strictMono : StrictMono rho := strictMono_nat_of_lt_succ rho_lt_succ

theorem le_rho (i : ℕ) : i ≤ rho i := rho_strictMono.id_le i

theorem one_le_texp (m : ℕ) : 1 ≤ texp m := by
  induction m with
  | zero => simp only [texp]; exact Nat.one_le_pow _ _ (by norm_num)
  | succ m ih =>
    simp only [texp]
    generalize 3 ^ (rho (m + 1) - 1) = A
    omega

theorem texp_lt_succ (m : ℕ) : texp m < texp (m + 1) := by
  simp only [texp]
  have h : 0 < 3 ^ (rho (m + 1) - 1) := by positivity
  generalize 3 ^ (rho (m + 1) - 1) = A at h ⊢
  omega

theorem texp_strictMono : StrictMono texp := strictMono_nat_of_lt_succ texp_lt_succ

theorem apos_add_one (m : ℕ) : apos m + 1 = 2 * texp m := by
  have := one_le_texp m
  simp only [apos]
  omega

theorem apos_strictMono : StrictMono apos := by
  intro m n h
  have h1 := apos_add_one m
  have h2 := apos_add_one n
  have := texp_strictMono h
  omega

theorem le_apos (m : ℕ) : m ≤ apos m := apos_strictMono.id_le m

theorem two_pow_apos (m : ℕ) : 2 ^ (apos m + 1) = 4 ^ texp m := by
  rw [apos_add_one, pow_mul]
  norm_num

/-- `texp m ≤ 3^(rho m)`. -/
theorem texp_le (m : ℕ) : texp m ≤ 3 ^ rho m := by
  induction m with
  | zero =>
    simp only [texp]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  | succ m ih =>
    simp only [texp]
    have h5 := five_le_rho (m + 1)
    have hlt : rho m ≤ rho (m + 1) - 1 := by have := rho_lt_succ m; omega
    have h1 : 3 ^ rho m ≤ 3 ^ (rho (m + 1) - 1) := Nat.pow_le_pow_right (by norm_num) hlt
    have h2 : 3 ^ rho (m + 1) = 3 * 3 ^ (rho (m + 1) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    generalize 3 ^ rho (m + 1) = A at h2 ⊢
    generalize 3 ^ (rho (m + 1) - 1) = A' at h1 h2 ⊢
    generalize 3 ^ rho m = A'' at ih h1
    omega

/-- The single arithmetic input: `4^(3^k) = 1 + 3^(k+1) * (1 + 3 w)`. -/
theorem four_pow_three_pow (k : ℕ) : ∃ w : ℕ, 4 ^ 3 ^ k = 1 + 3 ^ (k + 1) * (1 + 3 * w) := by
  induction k with
  | zero => exact ⟨0, by norm_num⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 3 ^ k * (1 + 3 * w) ^ 2 + 3 ^ (2 * k) * (1 + 3 * w) ^ 3, ?_⟩
    rw [pow_succ, pow_mul, hw]
    ring

theorem four_pow_modEq_one (k : ℕ) : 4 ^ 3 ^ k ≡ 1 [MOD 3 ^ (k + 1)] := by
  obtain ⟨w, hw⟩ := four_pow_three_pow k
  rw [hw]
  exact (Nat.modEq_iff_dvd' (by omega)).mpr ⟨1 + 3 * w, by omega⟩ |>.symm

/-- `4^(texp m) ≡ 4^(texp i) (mod 3^(rho i + 1))` for `i ≤ m`. -/
theorem four_pow_texp_modEq {i m : ℕ} (him : i ≤ m) :
    4 ^ texp m ≡ 4 ^ texp i [MOD 3 ^ (rho i + 1)] := by
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m him ih =>
    simp only [texp, pow_add]
    have hk : 4 ^ 3 ^ (rho (m + 1) - 1) ≡ 1 [MOD 3 ^ (rho i + 1)] := by
      have h := four_pow_modEq_one (rho (m + 1) - 1)
      have h5 := five_le_rho (m + 1)
      have hle : rho i + 1 ≤ rho (m + 1) - 1 + 1 := by
        have : rho i < rho (m + 1) := rho_strictMono (by omega)
        omega
      exact h.of_dvd (Nat.pow_dvd_pow 3 hle)
    calc 4 ^ texp m * 4 ^ 3 ^ (rho (m + 1) - 1) ≡ 4 ^ texp i * 1 [MOD 3 ^ (rho i + 1)] :=
          Nat.ModEq.mul ih hk
      _ = 4 ^ texp i := mul_one _

theorem vfac_mod_three (i : ℕ) : vfac i % 3 = 1 := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [vfac]
    rw [Nat.pow_mod]
    norm_num

theorem four_pow_texp_eq (i : ℕ) : 4 ^ texp i = vfac i * 4 ^ 3 ^ (rho i - 1) := by
  cases i with
  | zero => simp [texp, vfac]
  | succ i => simp [texp, vfac, pow_add]

/-- `300 * vfac i ≤ 3^(rho i + 1)`. -/
theorem vfac_small (i : ℕ) : 300 * vfac i ≤ 3 ^ (rho i + 1) := by
  cases i with
  | zero => simp [vfac, rho]
  | succ i =>
    simp only [vfac]
    have ht := texp_le i
    have h4 : 4 ^ texp i ≤ 4 ^ 3 ^ rho i := Nat.pow_le_pow_right (by norm_num) ht
    have h49 : 4 ^ 3 ^ rho i ≤ 9 ^ 3 ^ rho i := Nat.pow_le_pow_left (by norm_num) _
    have hr : rho (i + 1) + 1 = 2 * 3 ^ rho i + 7 := by simp [rho]
    rw [hr, pow_add, pow_mul]
    norm_num
    omega

/-- The residue of `2^(apos m + 1)` modulo `3^(rho i + 1)` for `i ≤ m`. -/
theorem two_pow_apos_mod {i m : ℕ} (him : i ≤ m) :
    2 ^ (apos m + 1) % 3 ^ (rho i + 1) = vfac i + 3 ^ rho i := by
  rw [two_pow_apos, four_pow_texp_modEq him, four_pow_texp_eq]
  obtain ⟨w, hw⟩ := four_pow_three_pow (rho i - 1)
  have h5 := five_le_rho i
  have hk : rho i - 1 + 1 = rho i := by omega
  rw [hw, hk]
  have hv := vfac_small i
  have hv3 := vfac_mod_three i
  have h3 : 3 ^ (rho i + 1) = 3 * 3 ^ rho i := by rw [pow_succ]; ring
  obtain ⟨q, hq⟩ : ∃ q, vfac i = 3 * q + 1 := ⟨vfac i / 3, by omega⟩
  have hexp : vfac i * (1 + 3 ^ rho i * (1 + 3 * w)) =
      vfac i + 3 ^ rho i + 3 ^ (rho i + 1) * (q + vfac i * w) := by
    rw [h3, hq]
    ring
  rw [hexp, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  rw [h3] at hv ⊢
  omega

/-- The carry fractions of the four admissible shifts lie in `[0.32, 0.68]`. -/
theorem frac_bounds {i m : ℕ} (him : i ≤ m) {e : ℕ}
    (he : e = 1 ∨ e = 2 ∨ e = 3 ^ (rho i + 1) - 1 ∨ e = 3 ^ (rho i + 1) - 2) :
    32 * 3 ^ (rho i + 1) ≤ 100 * (2 ^ (apos m + 1) * e % 3 ^ (rho i + 1)) ∧
      100 * (2 ^ (apos m + 1) * e % 3 ^ (rho i + 1)) ≤ 68 * 3 ^ (rho i + 1) := by
  set N := 3 ^ (rho i + 1) with hN
  have hR := two_pow_apos_mod him
  rw [← hN] at hR
  rw [Nat.mul_mod, hR]
  have hv := vfac_small i
  rw [← hN] at hv
  have h3 : N = 3 * 3 ^ rho i := by rw [hN, pow_succ]; ring
  have hpos : 1 ≤ 3 ^ rho i := Nat.one_le_pow _ _ (by norm_num)
  set R := vfac i + 3 ^ rho i with hRdef
  have hRlt : 2 * R < N := by omega
  rcases he with rfl | rfl | rfl | rfl
  · rw [Nat.mod_eq_of_lt (show 1 < N by omega), mul_one, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show 2 < N by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show N - 1 < N by omega)]
    have hd : R * (N - 1) = (N - R) + N * (R - 1) := by
      have hR1 : 1 ≤ R := by omega
      zify [hR1, show 1 ≤ N by omega, show R ≤ N by omega]
      ring
    rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show N - 2 < N by omega)]
    have he2 : R * (N - 2) = (N - 2 * R) + N * (R - 1) := by
      have hR1 : 1 ≤ R := by omega
      zify [hR1, show 2 ≤ N by omega, show 2 * R ≤ N by omega]
      ring
    rw [he2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### Computability -/

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_rho : Primrec rho := by
  have h := Primrec.nat_rec₁ 5 (f := fun (_ : ℕ) (r : ℕ) => 2 * 3 ^ r + 6)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_pow.comp (Primrec.const 3) Primrec.snd)) (Primrec.const 6)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [rho, ← ih]

theorem primrec_texp : Primrec texp := by
  have h := Primrec.nat_rec₁ (3 ^ (rho 0 - 1))
    (f := fun (n : ℕ) (t : ℕ) => t + 3 ^ (rho (n + 1) - 1))
    (Primrec.nat_add.comp Primrec.snd (primrec_pow.comp (Primrec.const 3)
      (Primrec.nat_sub.comp (primrec_rho.comp (Primrec.succ.comp Primrec.fst))
        (Primrec.const 1)))).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [texp, ← ih]

theorem primrec_apos : Primrec apos :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_texp) (Primrec.const 1)

theorem computable_apos : Computable apos := primrec_apos.to_comp

end KLIndep.Tower
