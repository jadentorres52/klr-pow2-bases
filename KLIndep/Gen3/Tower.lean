module

public import KLIndep.Gen2.Base

/-!
# The blind-spot tower for an attacker base `q = P b^k` with `k ≥ 1` and `gcd(P, b) = 1`

Data (`Spec`): `q = P b^k`, `(b^k)^n = 1 + P^t W` with `n ≥ 1`, `t ≥ 2`, `W` coprime to `P`
(the base case of `KLIndep.Gen2.base_of_coprime` for `P` and `b^k`), and `c` with `q ≤ P^c`.
Put `u = (b^k)^n` and `M = P^c`.

The blind spots are `rho (i + 1) = rho i + n P^(rho i + 1 - c - t)`, the block positions
`apos m = k (rho (m + 1) + 1) - 1`. The exponents telescope:
`b^(apos m + 1) = (b^k)^(rho i + 1) · ∏_{i ≤ j ≤ m} u^(P^(rho j + 1 - c - t))`, and lifting the
exponent modulo `P` gives, for `i ≤ m`,
`(b^k)^(rho (m+1) - rho i) ≡ 1 + P^(rho i + 1 - c) (W + P z)` modulo `P^(rho i + 1)` (`A_modEq`).
Since `q^(rho i + 1) = P^(rho i + 1) (b^k)^(rho i + 1)`, a shift of the real by
`e / q^(rho i + 1)` (`e = j` or `q^(rho i + 1) - j`, `0 < j < q`) moves the base-`b` position
`apos m` by the fraction `j / P^(rho i + 1) + j (W + P z) / P^c (mod 1)`, which lies in
`[1/(2M), 1 - 1/(2M)]` because `W + P z` is a unit modulo `P` and `j < q ≤ M` (`frac_bounds`).
-/

@[expose] public section

namespace KLIndep.Gen3

/-- The data of the mixed case. -/
structure MixedData where
  k : ℕ
  P : ℕ
  n : ℕ
  t : ℕ
  W : ℕ
  c : ℕ

/-- The specification of the mixed case. -/
def Spec (q b : ℕ) (d : MixedData) : Prop :=
  1 ≤ d.k ∧ 2 ≤ d.P ∧ q = d.P * b ^ d.k ∧ 1 ≤ d.n ∧ 2 ≤ d.t ∧
    (b ^ d.k) ^ d.n = 1 + d.P ^ d.t * d.W ∧ Nat.Coprime d.W d.P ∧ q ≤ d.P ^ d.c

/-- Admissible bases for the mixed case. -/
structure Good (q b : ℕ) : Prop where
  hq : 2 ≤ q
  hb : 2 ≤ b
  spec : ∃ d, Spec q b d

open Classical in
/-- Chosen data. -/
noncomputable def dat (q b : ℕ) : MixedData :=
  if h : ∃ d, Spec q b d then Classical.choose h else ⟨1, 2, 1, 2, 0, 1⟩

/-- `k`. -/
noncomputable def kk (q b : ℕ) : ℕ := (dat q b).k
/-- `P`. -/
noncomputable def PP (q b : ℕ) : ℕ := (dat q b).P
/-- `n`. -/
noncomputable def nn (q b : ℕ) : ℕ := (dat q b).n
/-- `t`. -/
noncomputable def tt (q b : ℕ) : ℕ := (dat q b).t
/-- `W`. -/
noncomputable def ww (q b : ℕ) : ℕ := (dat q b).W
/-- `c`. -/
noncomputable def cexp (q b : ℕ) : ℕ := (dat q b).c

/-- The carry constant `M = P^c ≥ q`. -/
noncomputable def Mq (q b : ℕ) : ℕ := PP q b ^ cexp q b

/-- `u = (b^k)^n`. -/
noncomputable def uu (q b : ℕ) : ℕ := (b ^ kk q b) ^ nn q b

/-- The blind spots. -/
noncomputable def rho (q b : ℕ) : ℕ → ℕ
  | 0 => 2 * tt q b + 2 * cexp q b + 9
  | i + 1 => rho q b i + nn q b * PP q b ^ (rho q b i + 1 - cexp q b - tt q b)

/-- The block positions: `apos m + 1 = k (rho (m + 1) + 1)`. -/
noncomputable def apos (q b : ℕ) (m : ℕ) : ℕ := kk q b * (rho q b (m + 1) + 1) - 1

/-- `(1 + P^t W)^(P^k) = 1 + P^(t+k) (W + P z)` for `t ≥ 2`. -/
theorem lte_gen (P t W : ℕ) (ht : 2 ≤ t) (k : ℕ) :
    ∃ z : ℕ, (1 + P ^ t * W) ^ P ^ k = 1 + P ^ (t + k) * (W + P * z) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨Q, hQ⟩ := Gen2.one_add_pow_eq (P ^ (t + k) * (W + P * z)) P
    obtain ⟨j, hj⟩ : ∃ j, t + k = j + 2 := ⟨t + k - 2, by omega⟩
    refine ⟨z + P ^ j * (W + P * z) ^ 2 * Q, ?_⟩
    rw [pow_succ P k, pow_mul, hz, hQ, show t + (k + 1) = j + 3 by omega, hj]
    ring

/-- `2 x ≤ 2^x`. -/
theorem two_mul_le_two_pow : ∀ x : ℕ, 2 * x ≤ 2 ^ x
  | 0 => by norm_num
  | 1 => by norm_num
  | x + 2 => by
    have h := two_mul_le_two_pow (x + 1)
    have h2 : 2 ≤ 2 ^ (x + 1) := Nat.le_self_pow (by omega) 2
    rw [pow_succ]
    omega

section Arithmetic

variable {q b : ℕ} (H : Good q b)
include H

theorem spec : Spec q b (dat q b) := by
  unfold dat
  rw [dite_eq_left H.spec]
  exact Classical.choose_spec H.spec

theorem two_le_q : 2 ≤ q := H.hq

theorem one_le_k : 1 ≤ kk q b := (spec H).1

theorem two_le_P : 2 ≤ PP q b := (spec H).2.1

theorem q_eq : q = PP q b * b ^ kk q b := (spec H).2.2.1

theorem one_le_n : 1 ≤ nn q b := (spec H).2.2.2.1

theorem two_le_t : 2 ≤ tt q b := (spec H).2.2.2.2.1

theorem u_eq : uu q b = 1 + PP q b ^ tt q b * ww q b := (spec H).2.2.2.2.2.1

theorem ww_coprime : Nat.Coprime (ww q b) (PP q b) := (spec H).2.2.2.2.2.2.1

theorem q_le_M : q ≤ Mq q b := (spec H).2.2.2.2.2.2.2

theorem one_le_M : 1 ≤ Mq q b := le_trans (by have := H.hq; omega) (q_le_M H)

theorem lte (k : ℕ) :
    ∃ z : ℕ, uu q b ^ PP q b ^ k = 1 + PP q b ^ (tt q b + k) * (ww q b + PP q b * z) := by
  rw [u_eq H]
  exact lte_gen _ _ _ (two_le_t H) k

omit H in
theorem rho_succ (i : ℕ) :
    rho q b (i + 1) = rho q b i + nn q b * PP q b ^ (rho q b i + 1 - cexp q b - tt q b) := rfl

omit H in
theorem nine_le_rho (i : ℕ) : 2 * tt q b + 2 * cexp q b + 9 ≤ rho q b i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [rho_succ]; omega

/-- `rho i + 11 ≤ P^(rho i + 1 - c - t)`. -/
theorem rho_add_le_pow (i : ℕ) :
    rho q b i + 11 ≤ PP q b ^ (rho q b i + 1 - cexp q b - tt q b) := by
  have h9 := nine_le_rho (q := q) (b := b) i
  set x := rho q b i + 1 - cexp q b - tt q b with hx
  have h1 : rho q b i + 11 ≤ 2 * x := by omega
  have h2 := two_mul_le_two_pow x
  have h3 : 2 ^ x ≤ PP q b ^ x := Nat.pow_le_pow_left (two_le_P H) x
  omega

/-- `2 rho i + 11 ≤ rho (i + 1)`. -/
theorem rho_gap (i : ℕ) : 2 * rho q b i + 11 ≤ rho q b (i + 1) := by
  rw [rho_succ]
  have h1 := rho_add_le_pow H i
  have h2 : PP q b ^ (rho q b i + 1 - cexp q b - tt q b) ≤
      nn q b * PP q b ^ (rho q b i + 1 - cexp q b - tt q b) :=
    Nat.le_mul_of_pos_left _ (one_le_n H)
  omega

theorem rho_lt_succ (i : ℕ) : rho q b i < rho q b (i + 1) := by
  have := rho_gap H i
  omega

theorem rho_strictMono : StrictMono (rho q b) := strictMono_nat_of_lt_succ (rho_lt_succ H)

theorem le_rho (i : ℕ) : i ≤ rho q b i := (rho_strictMono H).id_le i

theorem apos_add_one (m : ℕ) : apos q b m + 1 = kk q b * (rho q b (m + 1) + 1) := by
  have h1 := one_le_k H
  have : 1 ≤ kk q b * (rho q b (m + 1) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simp only [apos]
  omega

theorem apos_strictMono : StrictMono (apos q b) := by
  intro m m' h
  have h1 := apos_add_one H m
  have h2 := apos_add_one H m'
  have h3 : rho q b (m + 1) < rho q b (m' + 1) := rho_strictMono H (by omega)
  have h4 : kk q b * (rho q b (m + 1) + 1) < kk q b * (rho q b (m' + 1) + 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (one_le_k H)
  omega

theorem le_apos (m : ℕ) : m ≤ apos q b m := (apos_strictMono H).id_le m

/-- The window after `apos m` stays below `apos (m + 1)`. -/
theorem apos_gap (m : ℕ) : 2 * apos q b m + 7 < apos q b (m + 1) := by
  have h1 := apos_add_one H m
  have h2 := apos_add_one H (m + 1)
  have hg := rho_gap H (m + 1)
  have hk := one_le_k H
  set R := rho q b (m + 1)
  set R' := rho q b (m + 1 + 1)
  set k := kk q b
  have e1 : k * (R + 1) = k * R + k := by ring
  have e2 : k * (R' + 1) = k * R' + k := by ring
  have h3 : k * (2 * R + 11) ≤ k * R' := Nat.mul_le_mul_left k hg
  have e3 : k * (2 * R + 11) = 2 * (k * R) + 11 * k := by ring
  omega

/-- `b^(apos m + 1) = (b^k)^(rho (m + 1) + 1)`. -/
theorem b_pow_apos (m : ℕ) : b ^ (apos q b m + 1) = (b ^ kk q b) ^ (rho q b (m + 1) + 1) := by
  rw [apos_add_one H, pow_mul]

omit H in
/-- One step of the telescoping product. -/
theorem step_eq (j : ℕ) : (b ^ kk q b) ^ (rho q b (j + 1) - rho q b j) =
    uu q b ^ PP q b ^ (rho q b j + 1 - cexp q b - tt q b) := by
  rw [rho_succ, Nat.add_sub_cancel_left, pow_mul]
  rfl

theorem step_modEq_one (j : ℕ) :
    uu q b ^ PP q b ^ (rho q b j + 1 - cexp q b - tt q b) ≡ 1
      [MOD PP q b ^ (rho q b j + 1 - cexp q b)] := by
  obtain ⟨z, hz⟩ := lte H (rho q b j + 1 - cexp q b - tt q b)
  have h9 := nine_le_rho (q := q) (b := b) j
  have hL : tt q b + (rho q b j + 1 - cexp q b - tt q b) = rho q b j + 1 - cexp q b := by omega
  rw [hz, hL]
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨ww q b + PP q b * z, by omega⟩).symm

/-- **The telescoped residue**: `(b^k)^(rho (m+1) - rho i) ≡ 1 + P^(rho i + 1 - c) (W + P z)`
modulo `P^(rho i + 1)` for `i ≤ m`. -/
theorem A_modEq {i m : ℕ} (him : i ≤ m) :
    ∃ z, (b ^ kk q b) ^ (rho q b (m + 1) - rho q b i) ≡
      1 + PP q b ^ (rho q b i + 1 - cexp q b) * (ww q b + PP q b * z)
        [MOD PP q b ^ (rho q b i + 1)] := by
  obtain ⟨z, hz⟩ := lte H (rho q b i + 1 - cexp q b - tt q b)
  have h9 := nine_le_rho (q := q) (b := b) i
  have hL : tt q b + (rho q b i + 1 - cexp q b - tt q b) = rho q b i + 1 - cexp q b := by omega
  refine ⟨z, ?_⟩
  induction m, him using Nat.le_induction with
  | base =>
    rw [step_eq, hz, hL]
  | succ m him ih =>
    have hmono : rho q b (m + 1) ≤ rho q b (m + 1 + 1) := (rho_lt_succ H _).le
    have hi : rho q b i ≤ rho q b (m + 1) := (rho_strictMono H).monotone (by omega)
    have hsplit : rho q b (m + 1 + 1) - rho q b i =
        (rho q b (m + 1) - rho q b i) + (rho q b (m + 1 + 1) - rho q b (m + 1)) := by omega
    rw [hsplit, pow_add (b ^ kk q b), step_eq]
    have hle : rho q b i + 1 ≤ rho q b (m + 1) + 1 - cexp q b := by
      have h1 := rho_gap H i
      have h2 : rho q b (i + 1) ≤ rho q b (m + 1) := (rho_strictMono H).monotone (by omega)
      omega
    have h1 : uu q b ^ PP q b ^ (rho q b (m + 1) + 1 - cexp q b - tt q b) ≡ 1
        [MOD PP q b ^ (rho q b i + 1)] :=
      (step_modEq_one H (m + 1)).of_dvd (Nat.pow_dvd_pow _ hle)
    calc (b ^ kk q b) ^ (rho q b (m + 1) - rho q b i) *
          uu q b ^ PP q b ^ (rho q b (m + 1) + 1 - cexp q b - tt q b)
        ≡ (1 + PP q b ^ (rho q b i + 1 - cexp q b) * (ww q b + PP q b * z)) * 1
          [MOD PP q b ^ (rho q b i + 1)] := Nat.ModEq.mul ih h1
      _ = 1 + PP q b ^ (rho q b i + 1 - cexp q b) * (ww q b + PP q b * z) := mul_one _

omit H in
/-- The arithmetic core: if `A ≡ 1 + L Y (mod L M)` with `Y` coprime to `M`, `0 < j < M` and
`2 M ≤ L`, then `F = A j mod (L M)` satisfies `L M ≤ 2 M F` and `2 M F + L M ≤ 2 M (L M)`. -/
theorem frac_core {A L M Y j : ℕ} (hM : 1 ≤ M) (hLM : 2 * M ≤ L) (hY : Nat.Coprime Y M)
    (hj0 : 0 < j) (hjM : j < M) (hA : A ≡ 1 + L * Y [MOD L * M]) :
    L * M ≤ 2 * M * (A * j % (L * M)) ∧
      2 * M * (A * j % (L * M)) + L * M ≤ 2 * M * (L * M) ∧ 0 < A * j % (L * M) := by
  set r := Y * j % M with hr
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exfalso
      have hdvd : M ∣ j * Y := by rw [mul_comm]; exact Nat.dvd_of_mod_eq_zero h
      have := Nat.le_of_dvd hj0 (Nat.Coprime.dvd_of_dvd_mul_right hY.symm hdvd)
      omega
    · exact h
  have hrM : r < M := Nat.mod_lt _ (by omega)
  have hF : A * j % (L * M) = j + L * r := by
    have h1 : A * j ≡ (1 + L * Y) * j [MOD L * M] := Nat.ModEq.mul_right j hA
    rw [h1]
    have hYj : Y * j = M * (Y * j / M) + r := (Nat.div_add_mod (Y * j) M).symm
    have : (1 + L * Y) * j = (j + L * r) + L * M * (Y * j / M) := by
      calc (1 + L * Y) * j = j + L * (Y * j) := by ring
        _ = j + L * (M * (Y * j / M) + r) := by rw [← hYj]
        _ = (j + L * r) + L * M * (Y * j / M) := by ring
    rw [this, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have h2 : L * (r + 1) ≤ L * M := Nat.mul_le_mul_left _ hrM
    have e2 : L * (r + 1) = L * r + L := by ring
    omega
  rw [hF]
  have h1 : L * 1 ≤ L * r := Nat.mul_le_mul_left _ hr0
  have h2 : L * (r + 1) ≤ L * M := Nat.mul_le_mul_left _ hrM
  have h3 : M * (2 * j) ≤ M * L := Nat.mul_le_mul_left _ (by omega)
  have h4 : M * (L * 1) ≤ M * (L * r) := Nat.mul_le_mul_left _ h1
  have h5 : 2 * M * (L * (r + 1)) ≤ 2 * M * (L * M) := Nat.mul_le_mul_left _ h2
  refine ⟨?_, ?_, by omega⟩
  · nlinarith
  · nlinarith

/-- **The carry fractions of the admissible shifts lie in `[1/(2M), 1 - 1/(2M)]`.** -/
theorem frac_bounds {i m : ℕ} (him : i ≤ m) {e : ℕ}
    (he : ∃ j, 0 < j ∧ j < q ∧ (e = j ∨ e = q ^ (rho q b i + 1) - j)) :
    q ^ (rho q b i + 1) ≤ 2 * Mq q b * (b ^ (apos q b m + 1) * e % q ^ (rho q b i + 1)) ∧
      2 * Mq q b * (b ^ (apos q b m + 1) * e % q ^ (rho q b i + 1)) + q ^ (rho q b i + 1) ≤
        2 * Mq q b * q ^ (rho q b i + 1) := by
  have hP2 := two_le_P H
  have hqM := q_le_M H
  have hM1 := one_le_M H
  have h9 := nine_le_rho (q := q) (b := b) i
  obtain ⟨z, hA⟩ := A_modEq H him
  obtain ⟨j, hj0, hjq, hje⟩ := he
  -- the moduli: `q^(β+1) = G (P^L M)` and `b^(apos m + 1) = G A`
  have hLc : rho q b i + 1 = (rho q b i + 1 - cexp q b) + cexp q b := by omega
  have hQ : PP q b ^ (rho q b i + 1) = PP q b ^ (rho q b i + 1 - cexp q b) * Mq q b := by
    rw [Mq, ← pow_add, ← hLc]
  have hN : q ^ (rho q b i + 1) = (b ^ kk q b) ^ (rho q b i + 1) *
      (PP q b ^ (rho q b i + 1 - cexp q b) * Mq q b) := by
    have e1 : q ^ (rho q b i + 1) = (PP q b * b ^ kk q b) ^ (rho q b i + 1) := by
      rw [← q_eq H]
    rw [e1, mul_pow, ← hQ, mul_comm]
  have hb : b ^ (apos q b m + 1) = (b ^ kk q b) ^ (rho q b i + 1) *
      (b ^ kk q b) ^ (rho q b (m + 1) - rho q b i) := by
    rw [b_pow_apos H, ← pow_add]
    congr 1
    have : rho q b i ≤ rho q b (m + 1) := (rho_strictMono H).monotone (by omega)
    omega
  have hLM : 2 * Mq q b ≤ PP q b ^ (rho q b i + 1 - cexp q b) := by
    have h1 : PP q b ^ (cexp q b + 1) ≤ PP q b ^ (rho q b i + 1 - cexp q b) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : PP q b ^ (cexp q b + 1) = Mq q b * PP q b := pow_succ _ _
    have h3 : Mq q b * 2 ≤ Mq q b * PP q b := Nat.mul_le_mul_left _ hP2
    omega
  have hYc : Nat.Coprime (ww q b + PP q b * z) (Mq q b) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_add_mul_left_left _ _ _).mpr (ww_coprime H))
  rw [hQ] at hA
  obtain ⟨hlow, hhigh, hpos⟩ := frac_core hM1 hLM hYc hj0 (lt_of_lt_of_le hjq hqM) hA
  -- back to the full modulus
  set G := (b ^ kk q b) ^ (rho q b i + 1) with hG
  set Q := PP q b ^ (rho q b i + 1 - cexp q b) * Mq q b with hQdef
  set A := (b ^ kk q b) ^ (rho q b (m + 1) - rho q b i) with hAdef
  set M := Mq q b with hMdef
  set F := A * j % Q with hFdef
  have hG1 : 0 < G := pow_pos (pow_pos (by have := H.hb; omega) _) _
  have hFj : b ^ (apos q b m + 1) * j % q ^ (rho q b i + 1) = G * F := by
    rw [hN, hb, mul_assoc, Nat.mul_mod_mul_left]
  have hlowN : G * Q ≤ 2 * M * (G * F) := by
    calc G * Q ≤ G * (2 * M * F) := Nat.mul_le_mul_left _ hlow
      _ = 2 * M * (G * F) := by ring
  have hhighN : 2 * M * (G * F) + G * Q ≤ 2 * M * (G * Q) := by
    calc 2 * M * (G * F) + G * Q = G * (2 * M * F + Q) := by ring
      _ ≤ G * (2 * M * Q) := Nat.mul_le_mul_left _ hhigh
      _ = 2 * M * (G * Q) := by ring
  have hjN : j < G * Q := by
    have h1 : q ≤ q ^ (rho q b i + 1) := Nat.le_self_pow (by omega) q
    rw [hN] at h1
    omega
  rw [hN] at hFj
  rcases hje with rfl | rfl
  · rw [hN, hFj]
    exact ⟨hlowN, hhighN⟩
  · rw [hN]
    have hFpos : 0 < b ^ (apos q b m + 1) * j % (G * Q) := by
      rw [hFj]; exact Nat.mul_pos hG1 hpos
    rw [Gen2.mul_sub_mod' hjN hFpos, hFj]
    have hQpos : 0 < Q := Nat.mul_pos (pow_pos (by omega) _) (by omega)
    have hle : G * F ≤ G * Q := Nat.mul_le_mul_left _ (Nat.mod_lt _ hQpos).le
    have e1 : 2 * M * (G * Q - G * F) = 2 * M * (G * Q) - 2 * M * (G * F) := Nat.mul_sub _ _ _
    rw [e1]
    have hNq : G * Q ≤ 2 * M * (G * Q) := Nat.le_mul_of_pos_left _ (by omega)
    constructor <;> omega

end Arithmetic

/-! ### Computability -/

theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_rho (q b : ℕ) : Primrec (rho q b) := by
  have h := Primrec.nat_rec₁ (2 * tt q b + 2 * cexp q b + 9)
    (f := fun (_ : ℕ) (r : ℕ) => r + nn q b * PP q b ^ (r + 1 - cexp q b - tt q b))
    (Primrec.nat_add.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const (nn q b))
      (primrec_pow.comp (Primrec.const (PP q b)) (Primrec.nat_sub.comp
        (Primrec.nat_sub.comp (Primrec.succ.comp Primrec.snd) (Primrec.const (cexp q b)))
        (Primrec.const (tt q b)))))).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [rho, ← ih]

theorem primrec_apos (q b : ℕ) : Primrec (apos q b) :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const (kk q b))
    (Primrec.succ.comp ((primrec_rho q b).comp Primrec.succ))) (Primrec.const 1)

theorem computable_apos (q b : ℕ) : Computable (apos q b) := (primrec_apos q b).to_comp

end KLIndep.Gen3
