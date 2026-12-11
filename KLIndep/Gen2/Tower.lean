module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Partrec
public import Mathlib.Tactic

/-!
# The blind-spot tower for a general attacker base `q`

The attacker base is any `q ≥ 2`; the block base is `b ≥ 2`. The tower needs a *base case*
`b^nb = 1 + q^tb W` with `nb ≥ 1`, `tb ≥ 2` and `W` coprime to `q` (`BaseSpec`); it exists when
`q` and `b` are coprime (`KLIndep.Gen2.base_of_coprime`). Put `u = b^nb`. Lifting the exponent
modulo the (possibly composite) `q` gives `u^(q^k) = 1 + q^(tb+k) (W + q z)` (`lte`): from
`(1 + a)^q = 1 + q a + a² Q` with `a = q^t Y` and `t ≥ 2`.

The attacker leaves its base-`q` digits at the tower positions `rho i` unread; the base-`b` blocks
live on the positions `apos m = nb · texp m - 1` with `texp m = Σ_{i ≤ m} q^(rho i - tb)`, so that
`b^(apos m + 1) = u^(texp m)`. For `i ≤ m`,
`b^(apos m + 1) mod q^(rho i + 1) = vfac i + q^(rho i) (W mod q)` with `2 q vfac i ≤ q^(rho i)`
(`b_pow_apos_mod`). Since `W mod q` is a unit modulo `q`, a shift of the real by `e / q^(rho i + 1)`
with `e = j` or `e = q^(rho i + 1) - j`, `0 < j < q`, moves every base-`b` position `apos m`,
`m ≥ i`, by a fractional amount `F / N` with `1/(2q) ≤ F/N ≤ 1 - 1/(2q)` (`frac_bounds`).
-/

@[expose] public section

namespace KLIndep.Gen2

/-- The base case of the tower: `t = (nb, tb, W)` with `b^nb = 1 + q^tb W`, `nb ≥ 1`, `tb ≥ 2`,
`W` coprime to `q`. -/
def BaseSpec (q b : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  1 ≤ t.1 ∧ 2 ≤ t.2.1 ∧ b ^ t.1 = 1 + q ^ t.2.1 * t.2.2 ∧ Nat.Coprime t.2.2 q

/-- Admissible bases: attacker base `q ≥ 2`, block base `b ≥ 2`, and a base case. -/
structure Good (q b : ℕ) : Prop where
  hq : 2 ≤ q
  hb : 2 ≤ b
  base : ∃ t, BaseSpec q b t

open Classical in
/-- A chosen base case. -/
noncomputable def tri (q b : ℕ) : ℕ × ℕ × ℕ :=
  if h : ∃ t, BaseSpec q b t then Classical.choose h else (1, 2, 0)

/-- The exponent of the base case. -/
noncomputable def nb (q b : ℕ) : ℕ := (tri q b).1

/-- The power of `q` in the base case. -/
noncomputable def tb (q b : ℕ) : ℕ := (tri q b).2.1

/-- The cofactor of the base case. -/
noncomputable def wb (q b : ℕ) : ℕ := (tri q b).2.2

/-- `u = b^nb`. -/
noncomputable def uu (q b : ℕ) : ℕ := b ^ nb q b

/-- The blind-spot tower of base-`q` positions. -/
noncomputable def rho (q b : ℕ) : ℕ → ℕ
  | 0 => tb q b + 9
  | i + 1 => uu q b * q ^ rho q b i + tb q b + 10

/-- `texp m = Σ_{i ≤ m} q^(rho i - tb)`. -/
noncomputable def texp (q b : ℕ) : ℕ → ℕ
  | 0 => q ^ (rho q b 0 - tb q b)
  | m + 1 => texp q b m + q ^ (rho q b (m + 1) - tb q b)

/-- The confined base-`b` positions. -/
noncomputable def apos (q b : ℕ) (m : ℕ) : ℕ := nb q b * texp q b m - 1

/-- `vfac 0 = 1`, `vfac (i + 1) = u^(texp i)`. -/
noncomputable def vfac (q b : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => uu q b ^ texp q b i

/-- `(1 + a)^n = 1 + n a + a² Q`. -/
theorem one_add_pow_eq (a n : ℕ) : ∃ Q : ℕ, (1 + a) ^ n = 1 + n * a + a ^ 2 * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨n + Q + a * Q, ?_⟩
    rw [pow_succ, hQ]
    ring

section Arithmetic

variable {q b : ℕ} (H : Good q b)
include H

theorem spec : BaseSpec q b (tri q b) := by
  unfold tri
  rw [dite_eq_left H.base]
  exact Classical.choose_spec H.base

theorem two_le_q : 2 ≤ q := H.hq

theorem one_le_nb : 1 ≤ nb q b := (spec H).1

theorem two_le_tb : 2 ≤ tb q b := (spec H).2.1

theorem uu_eq : uu q b = 1 + q ^ tb q b * wb q b := (spec H).2.2.1

theorem wb_coprime : Nat.Coprime (wb q b) q := (spec H).2.2.2

theorem one_le_uu : 1 ≤ uu q b := Nat.one_le_pow _ _ (by have := H.hb; omega)

theorem wb_mod_coprime : Nat.Coprime (wb q b % q) q :=
  (ZMod.coprime_mod_iff_coprime _ _).mpr (wb_coprime H)

theorem wb_mod_lt : wb q b % q < q := Nat.mod_lt _ (by have := two_le_q H; omega)

/-- **Lifting the exponent** modulo `q`: `u^(q^k) = 1 + q^(tb + k) (W + q z)`. -/
theorem lte (k : ℕ) : ∃ z : ℕ, uu q b ^ q ^ k = 1 + q ^ (tb q b + k) * (wb q b + q * z) := by
  have ht := two_le_tb H
  induction k with
  | zero => exact ⟨0, by simp [uu_eq H]⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨Q, hQ⟩ := one_add_pow_eq (q ^ (tb q b + k) * (wb q b + q * z)) q
    obtain ⟨j, hj⟩ : ∃ j, tb q b + k = j + 2 := ⟨tb q b + k - 2, by omega⟩
    refine ⟨z + q ^ j * (wb q b + q * z) ^ 2 * Q, ?_⟩
    rw [pow_succ q k, pow_mul, hz, hQ, show tb q b + (k + 1) = j + 3 by omega, hj]
    ring

theorem u_pow_modEq_one (k : ℕ) : uu q b ^ q ^ k ≡ 1 [MOD q ^ (tb q b + k)] := by
  obtain ⟨z, hz⟩ := lte H k
  rw [hz]
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨wb q b + q * z, by omega⟩).symm

omit H in
theorem nine_le_rho (i : ℕ) : tb q b + 9 ≤ rho q b i := by
  cases i with
  | zero => simp [rho]
  | succ i => simp only [rho]; omega

theorem rho_lt_succ (i : ℕ) : rho q b i < rho q b (i + 1) := by
  change rho q b i < uu q b * q ^ rho q b i + tb q b + 10
  have hq := two_le_q H
  have h1 := Nat.lt_pow_self (show 1 < q by omega) (n := rho q b i)
  have h3 : q ^ rho q b i ≤ uu q b * q ^ rho q b i := Nat.le_mul_of_pos_left _ (one_le_uu H)
  omega

theorem rho_strictMono : StrictMono (rho q b) := strictMono_nat_of_lt_succ (rho_lt_succ H)

theorem le_rho (i : ℕ) : i ≤ rho q b i := (rho_strictMono H).id_le i

theorem one_le_texp (m : ℕ) : 1 ≤ texp q b m := by
  have hq := two_le_q H
  induction m with
  | zero => simp only [texp]; exact Nat.one_le_pow _ _ (by omega)
  | succ m ih =>
    simp only [texp]
    generalize q ^ (rho q b (m + 1) - tb q b) = A
    omega

theorem texp_lt_succ (m : ℕ) : texp q b m < texp q b (m + 1) := by
  have hq := two_le_q H
  simp only [texp]
  have h : 0 < q ^ (rho q b (m + 1) - tb q b) := pow_pos (by omega) _
  generalize q ^ (rho q b (m + 1) - tb q b) = A at h ⊢
  omega

theorem texp_strictMono : StrictMono (texp q b) := strictMono_nat_of_lt_succ (texp_lt_succ H)

theorem apos_add_one (m : ℕ) : apos q b m + 1 = nb q b * texp q b m := by
  have h1 := one_le_texp H m
  have h2 := one_le_nb H
  have : 1 ≤ nb q b * texp q b m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simp only [apos]
  omega

theorem apos_strictMono : StrictMono (apos q b) := by
  intro m n h
  have h1 := apos_add_one H m
  have h2 := apos_add_one H n
  have h3 := texp_strictMono H h
  have h4 : nb q b * texp q b m < nb q b * texp q b n :=
    Nat.mul_lt_mul_of_pos_left h3 (one_le_nb H)
  omega

theorem le_apos (m : ℕ) : m ≤ apos q b m := (apos_strictMono H).id_le m

theorem b_pow_apos (m : ℕ) : b ^ (apos q b m + 1) = uu q b ^ texp q b m := by
  rw [apos_add_one H, pow_mul]
  rfl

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
    have hlt : rho q b m ≤ rho q b (m + 1) - tb q b - 1 := by
      have h1 : rho q b (m + 1) = uu q b * q ^ rho q b m + tb q b + 10 := rfl
      have h2 := Nat.lt_pow_self (show 1 < q by omega) (n := rho q b m)
      have h4 : q ^ rho q b m ≤ uu q b * q ^ rho q b m := Nat.le_mul_of_pos_left _ (one_le_uu H)
      omega
    have h1 : q ^ rho q b m ≤ q ^ (rho q b (m + 1) - tb q b - 1) :=
      Nat.pow_le_pow_right (by omega) hlt
    have h2 : q ^ (rho q b (m + 1) - tb q b) = q * q ^ (rho q b (m + 1) - tb q b - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hs1 : 1 ≤ tb q b := by have := two_le_tb H; omega
    have h3 : q * q ^ (rho q b (m + 1) - tb q b) ≤ q ^ rho q b (m + 1) := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize q ^ rho q b (m + 1) = A at h3 ⊢
    generalize q ^ (rho q b (m + 1) - tb q b) = A' at h2 h3 ⊢
    generalize q ^ (rho q b (m + 1) - tb q b - 1) = A'' at h1 h2
    generalize q ^ rho q b m = A''' at ih h1
    have h5 : 2 * A'' ≤ A' := by rw [h2]; exact Nat.mul_le_mul_right _ (by omega)
    have h6 : 2 * A' ≤ q * A' := Nat.mul_le_mul_right _ (by omega)
    omega

/-- `u^(texp m) ≡ u^(texp i) (mod q^(rho i + 1))` for `i ≤ m`. -/
theorem u_pow_texp_modEq {i m : ℕ} (him : i ≤ m) :
    uu q b ^ texp q b m ≡ uu q b ^ texp q b i [MOD q ^ (rho q b i + 1)] := by
  have hq := two_le_q H
  induction m, him using Nat.le_induction with
  | base => rfl
  | succ m him ih =>
    rw [show texp q b (m + 1) = texp q b m + q ^ (rho q b (m + 1) - tb q b) from rfl,
      pow_add (uu q b)]
    have hk : uu q b ^ q ^ (rho q b (m + 1) - tb q b) ≡ 1 [MOD q ^ (rho q b i + 1)] := by
      have h := u_pow_modEq_one H (rho q b (m + 1) - tb q b)
      have h9 := nine_le_rho (q := q) (b := b) (m + 1)
      have hle : rho q b i + 1 ≤ tb q b + (rho q b (m + 1) - tb q b) := by
        have : rho q b i < rho q b (m + 1) := rho_strictMono H (by omega)
        omega
      exact h.of_dvd (Nat.pow_dvd_pow q hle)
    calc uu q b ^ texp q b m * uu q b ^ q ^ (rho q b (m + 1) - tb q b)
        ≡ uu q b ^ texp q b i * 1 [MOD q ^ (rho q b i + 1)] := Nat.ModEq.mul ih hk
      _ = uu q b ^ texp q b i := mul_one _

theorem uu_mod : uu q b % q = 1 := by
  have := uu_eq H
  have hs : 1 ≤ tb q b := by have := two_le_tb H; omega
  have hq := two_le_q H
  rw [this]
  obtain ⟨k, hk⟩ : q ∣ q ^ tb q b := dvd_pow_self q (by omega)
  rw [hk, mul_assoc, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem vfac_mod (i : ℕ) : vfac q b i % q = 1 := by
  have hq := two_le_q H
  cases i with
  | zero => change 1 % q = 1; exact Nat.mod_eq_of_lt (by omega)
  | succ i =>
    simp only [vfac]
    rw [Nat.pow_mod, uu_mod H, one_pow]
    exact Nat.mod_eq_of_lt (by omega)

omit H in
theorem u_pow_texp_eq (i : ℕ) :
    uu q b ^ texp q b i = vfac q b i * uu q b ^ q ^ (rho q b i - tb q b) := by
  cases i with
  | zero => simp [texp, vfac]
  | succ i => simp [texp, vfac, pow_add]

/-- `2 q vfac i ≤ q^(rho i)`. -/
theorem vfac_small (i : ℕ) : 2 * q * vfac q b i ≤ q ^ rho q b i := by
  have hq := two_le_q H
  have hq2 : 2 * q ≤ q ^ (tb q b + 9) :=
    calc 2 * q ≤ q * q := Nat.mul_le_mul_right _ hq
      _ = q ^ 2 := (sq q).symm
      _ ≤ q ^ (tb q b + 9) := Nat.pow_le_pow_right (by omega) (by omega)
  cases i with
  | zero => change 2 * q * 1 ≤ q ^ (tb q b + 9); omega
  | succ i =>
    simp only [vfac]
    have ht := texp_le H i
    set B := uu q b
    have hB : 1 ≤ B := one_le_uu H
    have h1 : B ^ texp q b i ≤ B ^ q ^ rho q b i := Nat.pow_le_pow_right hB ht
    have h2 : B ≤ q ^ B := (Nat.lt_pow_self (by omega)).le
    have h3 : B ^ q ^ rho q b i ≤ (q ^ B) ^ q ^ rho q b i := Nat.pow_le_pow_left h2 _
    have hr : rho q b (i + 1) = B * q ^ rho q b i + (tb q b + 10) := by
      simp only [rho, B]
      ring
    rw [hr, pow_add]
    have h4 : 2 * q ≤ q ^ (tb q b + 10) :=
      hq2.trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc 2 * q * B ^ texp q b i ≤ q ^ (tb q b + 10) * (q ^ B) ^ q ^ rho q b i :=
          Nat.mul_le_mul h4 (h1.trans h3)
      _ = q ^ (B * q ^ rho q b i) * q ^ (tb q b + 10) := by rw [← pow_mul]; ring

/-- The residue of `b^(apos m + 1)` modulo `q^(rho i + 1)` for `i ≤ m`. -/
theorem b_pow_apos_mod {i m : ℕ} (him : i ≤ m) :
    b ^ (apos q b m + 1) % q ^ (rho q b i + 1) = vfac q b i + q ^ rho q b i * (wb q b % q) := by
  have hq := two_le_q H
  rw [b_pow_apos H, u_pow_texp_modEq H him, u_pow_texp_eq]
  obtain ⟨z, hz⟩ := lte H (rho q b i - tb q b)
  have h9 := nine_le_rho (q := q) (b := b) i
  have hk : tb q b + (rho q b i - tb q b) = rho q b i := by omega
  rw [hz, hk]
  have hv := vfac_small H i
  have hvq := vfac_mod H i
  have hP : q ^ (rho q b i + 1) = q * q ^ rho q b i := by rw [pow_succ]; ring
  obtain ⟨a, ha⟩ : ∃ a, vfac q b i = q * a + 1 := ⟨vfac q b i / q, by
    have := Nat.div_add_mod (vfac q b i) q
    omega⟩
  obtain ⟨c, hc⟩ : ∃ c, wb q b = q * c + wb q b % q := ⟨wb q b / q, by
    have := Nat.div_add_mod (wb q b) q
    omega⟩
  set w := wb q b % q with hw
  have hwlt := wb_mod_lt H
  have hexp : vfac q b i * (1 + q ^ rho q b i * (wb q b + q * z)) =
      (vfac q b i + q ^ rho q b i * w) +
        q ^ (rho q b i + 1) * (a * (wb q b + q * z) + c + z) := by
    rw [hP, hc, ha]
    ring
  rw [hexp, Nat.add_mul_mod_self_left]
  apply Nat.mod_eq_of_lt
  have hP' : q ^ rho q b i * w + q ^ rho q b i ≤ q ^ (rho q b i + 1) := by
    have : w + 1 ≤ q := hwlt
    calc q ^ rho q b i * w + q ^ rho q b i = q ^ rho q b i * (w + 1) := by ring
      _ ≤ q ^ rho q b i * q := Nat.mul_le_mul_left _ this
      _ = q ^ (rho q b i + 1) := (pow_succ q _).symm
  have hpos : 1 ≤ q ^ rho q b i := Nat.one_le_pow _ _ (by omega)
  have : vfac q b i < q ^ rho q b i := by
    have h2 : vfac q b i ≤ 2 * q * vfac q b i := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : vfac q b i ≠ 2 * q * vfac q b i ∨ vfac q b i = 0 := by
      by_cases h0 : vfac q b i = 0
      · exact Or.inr h0
      · left; intro h; have : 2 * q * vfac q b i = 1 * vfac q b i := by omega
        have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) this
        omega
    omega
  omega

omit H in
/-- `(R (N - j)) mod N = N - (R j mod N)` when `R j` is not a multiple of `N`. -/
theorem mul_sub_mod' {N R j : ℕ} (hj : j < N) (hF : 0 < R * j % N) :
    R * (N - j) % N = N - R * j % N := by
  have hN : 0 < N := by omega
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · simp [h] at hF
    · exact h
  set a := R * j / N
  set F := R * j % N
  have hdm : N * a + F = R * j := Nat.div_add_mod (R * j) N
  have hFN : F < N := Nat.mod_lt _ hN
  have haR : a + 1 ≤ R := by
    have h1 : R * j < R * N := Nat.mul_lt_mul_of_pos_left hj hR
    have h2 : N * a < N * R := by rw [mul_comm N R]; omega
    have := Nat.lt_of_mul_lt_mul_left h2
    omega
  have hd : R * (N - j) = N * (R - a - 1) + (N - F) := by
    have e1 : R * (N - j) = R * N - R * j := Nat.mul_sub R N j
    have e2 : N * (R - a - 1) = N * R - N * a - N := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_one]
    have e3 : N * a + N ≤ N * R := by
      have := Nat.mul_le_mul_left N haR
      rw [Nat.mul_add, mul_one] at this
      exact this
    have e4 : R * j ≤ R * N := Nat.mul_le_mul_left R hj.le
    rw [e1, e2, mul_comm R N] at *
    omega
  rw [hd, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- **The carry fractions of the admissible shifts lie in `[1/(2q), 1 - 1/(2q)]`.** -/
theorem frac_bounds {i m : ℕ} (him : i ≤ m) {e : ℕ}
    (he : ∃ j, 0 < j ∧ j < q ∧ (e = j ∨ e = q ^ (rho q b i + 1) - j)) :
    q ^ (rho q b i + 1) ≤ 2 * q * (b ^ (apos q b m + 1) * e % q ^ (rho q b i + 1)) ∧
      2 * q * (b ^ (apos q b m + 1) * e % q ^ (rho q b i + 1)) + q ^ (rho q b i + 1) ≤
        2 * q * q ^ (rho q b i + 1) := by
  have hq2 := two_le_q H
  set N := q ^ (rho q b i + 1) with hN
  have hR := b_pow_apos_mod H him
  rw [← hN] at hR
  rw [Nat.mul_mod, hR]
  have hv := vfac_small H i
  set P := q ^ rho q b i with hPdef
  have hP : N = q * P := by rw [hN, hPdef, pow_succ]; ring
  have hpos : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hwc := wb_mod_coprime H
  have hwlt := wb_mod_lt H
  set w := wb q b % q with hw
  set v := vfac q b i with hvdef
  obtain ⟨j, hj0, hjq, hje⟩ := he
  have hjN : j < N := by
    have : q ≤ N := by rw [hP]; exact Nat.le_mul_of_pos_right _ hpos
    omega
  -- the residue for the shift `j`
  set r := w * j % q with hr
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      have hdvd : q ∣ j * w := by rw [mul_comm]; exact Nat.dvd_of_mod_eq_zero h
      have := (Nat.Coprime.dvd_of_dvd_mul_right hwc.symm hdvd)
      have := Nat.le_of_dvd hj0 this
      omega
    · exact h
  have hrq : r < q := Nat.mod_lt _ (by omega)
  have hvj : 2 * q * (v * j) ≤ P * j := by
    calc 2 * q * (v * j) = (2 * q * v) * j := by ring
      _ ≤ P * j := Nat.mul_le_mul_right _ hv
  have hPj : P * j ≤ P * (q - 1) := Nat.mul_le_mul_left _ (by omega)
  have hRj : (v + P * w) * j % N = v * j + P * r := by
    have hwj : w * j = q * (w * j / q) + r := (Nat.div_add_mod (w * j) q).symm
    have : (v + P * w) * j = (v * j + P * r) + N * (w * j / q) := by
      rw [hP]
      have : P * w * j = P * (w * j) := by ring
      calc (v + P * w) * j = v * j + P * (w * j) := by ring
        _ = v * j + P * (q * (w * j / q) + r) := by rw [← hwj]
        _ = (v * j + P * r) + q * P * (w * j / q) := by ring
    rw [this, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have h1 : P * r ≤ P * (q - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * (v * j) ≤ P := by
      have : 2 * q * (v * j) ≤ P * q := hvj.trans (Nat.mul_le_mul_left _ hjq.le)
      have h3 : 2 * (v * j) * q ≤ P * q := by linarith
      exact Nat.le_of_mul_le_mul_right h3 (by omega)
    have h4 : P * (q - 1) + P = q * P := by
      rw [mul_comm q P, ← Nat.mul_succ]; congr 1; omega
    rw [hP]
    omega
  have hlow : N ≤ 2 * q * (v * j + P * r) := by
    have : P ≤ P * r := Nat.le_mul_of_pos_right _ hr0
    rw [hP]
    calc q * P ≤ q * (P * r) := Nat.mul_le_mul_left _ this
      _ ≤ 2 * q * (v * j + P * r) :=
        Nat.mul_le_mul (by omega : q ≤ 2 * q) (by omega : P * r ≤ v * j + P * r)
  have hhigh : 2 * q * (v * j + P * r) + N ≤ 2 * q * N := by
    have h1 : P * r ≤ P * (q - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 2 * q * (P * r) ≤ 2 * q * (P * (q - 1)) := Nat.mul_le_mul_left _ h1
    have h3 : 2 * q * (v * j) ≤ P * (q - 1) := hvj.trans hPj
    have h4 : P * (q - 1) + P = q * P := by
      rw [mul_comm q P, ← Nat.mul_succ]; congr 1; omega
    rw [hP]
    have h5 : 2 * q * (v * j + P * r) = 2 * q * (v * j) + 2 * q * (P * r) := by ring
    have h6 : 2 * q * (P * (q - 1)) + 2 * q * P = 2 * q * (q * P) := by
      rw [← Nat.mul_add, h4]
    have h7 : 2 * q * (q * P) = q * P + (2 * q - 1) * (q * P) := by
      have : 2 * q = (2 * q - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    nlinarith
  rcases hje with rfl | rfl
  · rw [Nat.mod_eq_of_lt hjN, hRj]
    exact ⟨hlow, hhigh⟩
  · have hjN' : N - j < N := by omega
    rw [Nat.mod_eq_of_lt hjN']
    have hF0 : 0 < (v + P * w) * j % N := by
      rw [hRj]
      have : 1 ≤ P * r := Nat.mul_pos hpos hr0
      omega
    rw [mul_sub_mod' hjN hF0, hRj]
    have hle : v * j + P * r ≤ N := by
      have := Nat.mod_lt ((v + P * w) * j) (by omega : 0 < N)
      rw [hRj] at this
      omega
    have e1 : 2 * q * (N - (v * j + P * r)) = 2 * q * N - 2 * q * (v * j + P * r) :=
      Nat.mul_sub _ _ _
    rw [e1]
    have hNq : N ≤ 2 * q * N := Nat.le_mul_of_pos_left _ (by omega)
    constructor <;> omega

end Arithmetic

/-! ### Computability -/

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_rho (q b : ℕ) : Primrec (rho q b) := by
  have h := Primrec.nat_rec₁ (tb q b + 9)
    (f := fun (_ : ℕ) (r : ℕ) => uu q b * q ^ r + tb q b + 10)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const (uu q b))
      (primrec_pow.comp (Primrec.const q) Primrec.snd)) (Primrec.const (tb q b)))
      (Primrec.const 10)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [rho, ← ih]

theorem primrec_texp (q b : ℕ) : Primrec (texp q b) := by
  have h := Primrec.nat_rec₁ (q ^ (rho q b 0 - tb q b))
    (f := fun (n : ℕ) (t : ℕ) => t + q ^ (rho q b (n + 1) - tb q b))
    (Primrec.nat_add.comp Primrec.snd (primrec_pow.comp (Primrec.const q)
      (Primrec.nat_sub.comp ((primrec_rho q b).comp (Primrec.succ.comp Primrec.fst))
        (Primrec.const (tb q b))))).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [texp, ← ih]

theorem primrec_apos (q b : ℕ) : Primrec (apos q b) :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const (nb q b)) (primrec_texp q b))
    (Primrec.const 1)

theorem computable_apos (q b : ℕ) : Computable (apos q b) := (primrec_apos q b).to_comp

end KLIndep.Gen2
