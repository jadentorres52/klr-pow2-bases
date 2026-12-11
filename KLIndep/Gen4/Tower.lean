module

public import KLIndep.Gen4.DLog

/-!
# The blind-spot tower for an attacker base `q = P R`, `P` coprime to `b`, `R ∣ b^e`

Data (`Spec`): `q = P R` with `P, R ≥ 2`, `gcd(P, b) = 1`, `R ∣ b^e`, base cases
`u = b^nb = 1 + P^t Wb` and `ρ = R^nR = 1 + P^t WR` with the same `t ≥ 2` and `Wb, WR` coprime to
`P`, and `c` with `q ≤ M = P^c`.

* Blind spots: `rho i + 1 = nR · gam i` with `gam (i + 1) = gam i + P^(L i - t)`,
  `L i = nR · gam i - c`, so `R^(rho i + 1) = ρ^(gam i)` and, for `i ≤ m`,
  `gam (m + 1) - gam i = P^(L i - t) (1 + P w)`, hence `ρ^(gam (m+1) - gam i) = 1 + P^(L i) Y` with
  `Y` coprime to `P` (`rr_pow_gam_sub`).
* Block positions: `apos m + 1 = nb · alpha m`, where `alpha m` is found by a bounded search with
  `u^(alpha m) ≡ ρ^(gam (m + 1)) (mod P^(rho m + 1))` (a discrete logarithm, `Gen4.dlog_exists`)
  above a lower bound that makes the positions sparse and `R^(rho m + 1) ∣ b^(apos m + 1)`.
* For `i ≤ m`, `D = b^(apos m + 1) / R^(rho i + 1)` satisfies `R^(rho i + 1) D = u^(alpha m)`, so
  `D ≡ ρ^(gam (m+1) - gam i) ≡ 1 + P^(L i) Y (mod P^(rho i + 1))` (`D_modEq`), and since
  `q^(rho i + 1) = R^(rho i + 1) P^(rho i + 1)` the shifts of the blind spot `rho i` have carry
  fractions in `[1/(2M), 1 - 1/(2M)]` at every `apos m`, `m ≥ i` (`frac_bounds`).
-/

@[expose] public section

namespace KLIndep.Gen4

/-- The data of the general mixed case. -/
structure Data4 where
  P : ℕ
  R : ℕ
  eR : ℕ
  nb : ℕ
  nR : ℕ
  t : ℕ
  Wb : ℕ
  WR : ℕ
  c : ℕ

/-- The specification of the general mixed case. -/
def Spec (q b : ℕ) (d : Data4) : Prop :=
  q = d.P * d.R ∧ 2 ≤ d.P ∧ 2 ≤ d.R ∧ Nat.Coprime d.P b ∧ d.R ∣ b ^ d.eR ∧ 1 ≤ d.nb ∧
    1 ≤ d.nR ∧ 2 ≤ d.t ∧ b ^ d.nb = 1 + d.P ^ d.t * d.Wb ∧ d.R ^ d.nR = 1 + d.P ^ d.t * d.WR ∧
    Nat.Coprime d.Wb d.P ∧ Nat.Coprime d.WR d.P ∧ q ≤ d.P ^ d.c

/-- Admissible bases for the general mixed case. -/
structure Good (q b : ℕ) : Prop where
  hq : 2 ≤ q
  hb : 2 ≤ b
  spec : ∃ d, Spec q b d

open Classical in
/-- Chosen data. -/
noncomputable def dat (q b : ℕ) : Data4 :=
  if h : ∃ d, Spec q b d then Classical.choose h else ⟨2, 2, 1, 1, 1, 2, 0, 0, 1⟩

/-- `P`. -/
noncomputable def PP (q b : ℕ) : ℕ := (dat q b).P
/-- `R`. -/
noncomputable def RR (q b : ℕ) : ℕ := (dat q b).R
/-- `e` with `R ∣ b^e`. -/
noncomputable def ee (q b : ℕ) : ℕ := (dat q b).eR
/-- `nb`. -/
noncomputable def nb (q b : ℕ) : ℕ := (dat q b).nb
/-- `nR`. -/
noncomputable def nR (q b : ℕ) : ℕ := (dat q b).nR
/-- `t`. -/
noncomputable def tt (q b : ℕ) : ℕ := (dat q b).t
/-- `Wb`. -/
noncomputable def wb (q b : ℕ) : ℕ := (dat q b).Wb
/-- `WR`. -/
noncomputable def wr (q b : ℕ) : ℕ := (dat q b).WR
/-- `c`. -/
noncomputable def cexp (q b : ℕ) : ℕ := (dat q b).c

/-- The carry constant `M = P^c ≥ q`. -/
noncomputable def Mq (q b : ℕ) : ℕ := PP q b ^ cexp q b

/-- `u = b^nb`. -/
noncomputable def uu (q b : ℕ) : ℕ := b ^ nb q b

/-- `ρ = R^nR`. -/
noncomputable def rr (q b : ℕ) : ℕ := RR q b ^ nR q b

/-- The exponents of the blind spots. -/
noncomputable def gam (q b : ℕ) : ℕ → ℕ
  | 0 => tt q b + 2 * cexp q b + 10
  | i + 1 => gam q b i + PP q b ^ (nR q b * gam q b i - cexp q b - tt q b)

/-- The blind spots: `rho i + 1 = nR · gam i`. -/
noncomputable def rho (q b : ℕ) (i : ℕ) : ℕ := nR q b * gam q b i - 1

/-- The target of block `m`: `ρ^(gam (m + 1))`. -/
noncomputable def target (q b : ℕ) (m : ℕ) : ℕ := rr q b ^ gam q b (m + 1)

/-- The modulus of block `m`: `P^(nR · gam m)`. -/
noncomputable def modH (q b : ℕ) (m : ℕ) : ℕ := PP q b ^ (nR q b * gam q b m)

/-- The period of `u` modulo `modH m`. -/
noncomputable def period (q b : ℕ) (m : ℕ) : ℕ := PP q b ^ (nR q b * gam q b m - tt q b)

/-- The search for block `m` above `lb`. -/
noncomputable def blockSearch (q b : ℕ) (m lb : ℕ) : ℕ :=
  Nat.findGreatest (fun d => lb ≤ d ∧ uu q b ^ d % modH q b m = target q b m % modH q b m)
    (lb + 2 * period q b m)

/-- The exponents of the block positions. -/
noncomputable def alpha (q b : ℕ) : ℕ → ℕ
  | 0 => blockSearch q b 0 (ee q b * (rho q b 0 + 1) + Mq q b)
  | m + 1 => blockSearch q b (m + 1) (2 * alpha q b m + 8 + ee q b * (rho q b (m + 1) + 1) + Mq q b)

/-- The block positions: `apos m + 1 = nb · alpha m`. -/
noncomputable def apos (q b : ℕ) (m : ℕ) : ℕ := nb q b * alpha q b m - 1

section Arithmetic

variable {q b : ℕ} (H : Good q b)
include H

theorem spec : Spec q b (dat q b) := by
  unfold dat
  rw [dite_eq_left H.spec]
  exact Classical.choose_spec H.spec

theorem two_le_q : 2 ≤ q := H.hq
theorem q_eq : q = PP q b * RR q b := (spec H).1
theorem two_le_P : 2 ≤ PP q b := (spec H).2.1
theorem two_le_R : 2 ≤ RR q b := (spec H).2.2.1
theorem P_coprime : Nat.Coprime (PP q b) b := (spec H).2.2.2.1
theorem R_dvd : RR q b ∣ b ^ ee q b := (spec H).2.2.2.2.1
theorem one_le_nb : 1 ≤ nb q b := (spec H).2.2.2.2.2.1
theorem one_le_nR : 1 ≤ nR q b := (spec H).2.2.2.2.2.2.1
theorem two_le_t : 2 ≤ tt q b := (spec H).2.2.2.2.2.2.2.1
theorem u_eq : uu q b = 1 + PP q b ^ tt q b * wb q b := (spec H).2.2.2.2.2.2.2.2.1
theorem rr_eq : rr q b = 1 + PP q b ^ tt q b * wr q b := (spec H).2.2.2.2.2.2.2.2.2.1
theorem wb_coprime : Nat.Coprime (wb q b) (PP q b) := (spec H).2.2.2.2.2.2.2.2.2.2.1
theorem wr_coprime : Nat.Coprime (wr q b) (PP q b) := (spec H).2.2.2.2.2.2.2.2.2.2.2.1
theorem q_le_M : q ≤ Mq q b := (spec H).2.2.2.2.2.2.2.2.2.2.2.2

theorem one_le_M : 1 ≤ Mq q b := le_trans (by have := H.hq; omega) (q_le_M H)

theorem R_coprime : Nat.Coprime (RR q b) (PP q b) :=
  (Nat.Coprime.coprime_dvd_right (R_dvd H) (Nat.Coprime.pow_right _ (P_coprime H))).symm

omit H in
theorem gam_succ (i : ℕ) :
    gam q b (i + 1) = gam q b i + PP q b ^ (nR q b * gam q b i - cexp q b - tt q b) := rfl

omit H in
theorem gam_ge (i : ℕ) : tt q b + 2 * cexp q b + 10 ≤ gam q b i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [gam_succ]; omega

theorem gam_le_nR (i : ℕ) : gam q b i ≤ nR q b * gam q b i :=
  Nat.le_mul_of_pos_left _ (one_le_nR H)

/-- The level `L i = nR · gam i - c` exceeds `t + c + 10`. -/
theorem lev_ge (i : ℕ) : tt q b + cexp q b + 10 ≤ nR q b * gam q b i - cexp q b := by
  have := gam_ge (q := q) (b := b) i
  have := gam_le_nR H i
  omega

theorem gam_lt_succ (i : ℕ) : gam q b i < gam q b (i + 1) := by
  rw [gam_succ]
  have : 0 < PP q b ^ (nR q b * gam q b i - cexp q b - tt q b) :=
    pow_pos (by have := two_le_P H; omega) _
  omega

theorem gam_strictMono : StrictMono (gam q b) := strictMono_nat_of_lt_succ (gam_lt_succ H)

theorem rho_add_one (i : ℕ) : rho q b i + 1 = nR q b * gam q b i := by
  have := gam_ge (q := q) (b := b) i
  have := gam_le_nR H i
  simp only [rho]
  omega

theorem nine_le_rho (i : ℕ) : 9 ≤ rho q b i := by
  have := gam_ge (q := q) (b := b) i
  have := gam_le_nR H i
  have := rho_add_one H i
  omega

theorem rho_strictMono : StrictMono (rho q b) := by
  intro i j h
  have h1 := rho_add_one H i
  have h2 := rho_add_one H j
  have h3 := gam_strictMono H h
  have h4 : nR q b * gam q b i < nR q b * gam q b j :=
    Nat.mul_lt_mul_of_pos_left h3 (one_le_nR H)
  omega

theorem le_rho (i : ℕ) : i ≤ rho q b i := (rho_strictMono H).id_le i

theorem lev_strictMono {i j : ℕ} (h : i < j) :
    nR q b * gam q b i - cexp q b < nR q b * gam q b j - cexp q b := by
  have h1 := lev_ge H i
  have h3 := gam_strictMono H h
  have h4 : nR q b * gam q b i < nR q b * gam q b j :=
    Nat.mul_lt_mul_of_pos_left h3 (one_le_nR H)
  omega

/-- `gam (m + 1) - gam i = P^(L i - t) (1 + P w)` for `i ≤ m`. -/
theorem gam_sub {i m : ℕ} (him : i ≤ m) : ∃ w, gam q b (m + 1) - gam q b i =
    PP q b ^ (nR q b * gam q b i - cexp q b - tt q b) * (1 + PP q b * w) := by
  induction m, him using Nat.le_induction with
  | base => exact ⟨0, by rw [gam_succ]; simp⟩
  | succ m him ih =>
    obtain ⟨w, hw⟩ := ih
    set x := nR q b * gam q b i - cexp q b - tt q b with hx
    set y := nR q b * gam q b (m + 1) - cexp q b - tt q b with hy
    have hxy : x + 1 ≤ y := by
      have h1 := lev_strictMono H (show i < m + 1 by omega)
      have h2 := lev_ge H i
      omega
    have hmono : gam q b i ≤ gam q b (m + 1) := (gam_strictMono H).monotone (by omega)
    refine ⟨w + PP q b ^ (y - x - 1), ?_⟩
    have e1 : gam q b (m + 1 + 1) - gam q b i = (gam q b (m + 1) - gam q b i) + PP q b ^ y := by
      rw [gam_succ, ← hy]
      omega
    have e2 : PP q b ^ y = PP q b ^ x * (PP q b * PP q b ^ (y - x - 1)) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [e1, hw, e2]
    ring

/-- `ρ^(gam (m + 1) - gam i) = 1 + P^(L i) Y` with `Y` coprime to `P`, for `i ≤ m`. -/
theorem rr_pow_gam_sub {i m : ℕ} (him : i ≤ m) : ∃ Y, Nat.Coprime Y (PP q b) ∧
    rr q b ^ (gam q b (m + 1) - gam q b i) = 1 + PP q b ^ (nR q b * gam q b i - cexp q b) * Y := by
  obtain ⟨w, hw⟩ := gam_sub H him
  obtain ⟨z, hz⟩ := Gen3.lte_gen (PP q b) (tt q b) (wr q b) (two_le_t H)
    (nR q b * gam q b i - cexp q b - tt q b)
  have hL : tt q b + (nR q b * gam q b i - cexp q b - tt q b) = nR q b * gam q b i - cexp q b := by
    have := lev_ge H i
    omega
  rw [hL] at hz
  obtain ⟨Z, hZ⟩ := Gen2.lift_pow_any (PP q b) (nR q b * gam q b i - cexp q b)
    (wr q b + PP q b * z) (1 + PP q b * w) (by have := lev_ge H i; omega)
  refine ⟨(1 + PP q b * w) * (wr q b + PP q b * z) + PP q b * Z, ?_, ?_⟩
  · have e : (1 + PP q b * w) * (wr q b + PP q b * z) + PP q b * Z =
        wr q b + PP q b * (w * (wr q b + PP q b * z) + z + Z) := by ring
    rw [e, Nat.coprime_add_mul_left_left]
    exact wr_coprime H
  · rw [hw, pow_mul, rr_eq H, hz, hZ]

/-! ### The block positions -/

theorem modH_eq (m : ℕ) : modH q b m = PP q b ^ (rho q b m + 1) := by
  rw [modH, rho_add_one H]

theorem target_modEq_one (m : ℕ) : target q b m ≡ 1 [MOD PP q b ^ tt q b] := by
  have h : rr q b ≡ 1 [MOD PP q b ^ tt q b] := by
    rw [rr_eq H]
    exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨wr q b, by omega⟩).symm
  simpa [target] using h.pow (gam q b (m + 1))

theorem t_le_H (m : ℕ) : tt q b ≤ nR q b * gam q b m := by
  have := lev_ge H m
  omega

/-- The period: `u^(period m) ≡ 1 (mod modH m)`. -/
theorem uu_pow_period (m : ℕ) : uu q b ^ period q b m ≡ 1 [MOD modH q b m] := by
  obtain ⟨z, hz⟩ := Gen3.lte_gen (PP q b) (tt q b) (wb q b) (two_le_t H)
    (nR q b * gam q b m - tt q b)
  rw [show tt q b + (nR q b * gam q b m - tt q b) = nR q b * gam q b m by
    have := t_le_H H m; omega] at hz
  rw [period, u_eq H, hz, modH]
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨wb q b + PP q b * z, by omega⟩).symm

/-- The search succeeds. -/
theorem blockSearch_spec (m lb : ℕ) : lb ≤ blockSearch q b m lb ∧
    uu q b ^ blockSearch q b m lb % modH q b m = target q b m % modH q b m := by
  have hP := two_le_P H
  obtain ⟨d0, hd0, hpow⟩ := dlog_exists hP (two_le_t H) (wb_coprime H) (t_le_H H m)
    (target_modEq_one H m)
  rw [← u_eq H] at hpow
  set K := period q b m with hK
  have hK0 : 0 < K := pow_pos (by omega) _
  set d1 := d0 + K * (lb / K + 1) with hd1
  have hlb : lb ≤ d1 := by
    have := Nat.lt_div_mul_add (a := lb) hK0
    rw [hd1, Nat.mul_add, mul_one, mul_comm K]
    omega
  have hub : d1 ≤ lb + 2 * K := by
    have : lb / K * K ≤ lb := Nat.div_mul_le_self lb K
    have hd0' : d0 < K := by rw [hK]; unfold period; exact hd0
    rw [hd1, Nat.mul_add, mul_one, mul_comm K]
    omega
  have hd1pow : uu q b ^ d1 % modH q b m = target q b m % modH q b m := by
    have h1 : uu q b ^ d1 = uu q b ^ d0 * (uu q b ^ K) ^ (lb / K + 1) := by
      rw [hd1, pow_add, pow_mul]
    have h2 : (uu q b ^ K) ^ (lb / K + 1) ≡ 1 [MOD modH q b m] := by
      simpa using (uu_pow_period H m).pow (lb / K + 1)
    have h3 : uu q b ^ d0 ≡ target q b m [MOD modH q b m] := by rw [modH]; exact hpow
    rw [h1]
    exact (Nat.ModEq.mul h3 h2).trans (by rw [mul_one])
  have hex : lb ≤ d1 ∧ uu q b ^ d1 % modH q b m = target q b m % modH q b m := ⟨hlb, hd1pow⟩
  exact Nat.findGreatest_spec (P := fun d =>
    lb ≤ d ∧ uu q b ^ d % modH q b m = target q b m % modH q b m) hub hex

theorem alpha_spec (m : ℕ) : uu q b ^ alpha q b m % modH q b m = target q b m % modH q b m := by
  cases m with
  | zero => exact (blockSearch_spec H 0 _).2
  | succ m => exact (blockSearch_spec H (m + 1) _).2

theorem alpha_ge (m : ℕ) : ee q b * (rho q b m + 1) + Mq q b ≤ alpha q b m := by
  cases m with
  | zero => exact (blockSearch_spec H 0 _).1
  | succ m =>
    have := (blockSearch_spec H (m + 1) (2 * alpha q b m + 8 + ee q b * (rho q b (m + 1) + 1) +
      Mq q b)).1
    change _ ≤ blockSearch q b (m + 1) _
    omega

theorem alpha_gap (m : ℕ) : 2 * alpha q b m + 8 ≤ alpha q b (m + 1) := by
  have := (blockSearch_spec H (m + 1) (2 * alpha q b m + 8 + ee q b * (rho q b (m + 1) + 1) +
    Mq q b)).1
  change _ ≤ blockSearch q b (m + 1) _
  omega

theorem one_le_alpha (m : ℕ) : 1 ≤ alpha q b m := by
  have := alpha_ge H m
  have := one_le_M H
  omega

theorem apos_add_one (m : ℕ) : apos q b m + 1 = nb q b * alpha q b m := by
  have h1 := one_le_nb H
  have h2 := one_le_alpha H m
  have : 1 ≤ nb q b * alpha q b m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simp only [apos]
  omega

theorem alpha_le_apos (m : ℕ) : alpha q b m ≤ apos q b m + 1 := by
  rw [apos_add_one H]
  exact Nat.le_mul_of_pos_left _ (one_le_nb H)

theorem apos_gap (m : ℕ) : 2 * apos q b m + 7 < apos q b (m + 1) := by
  have h1 := apos_add_one H m
  have h2 := apos_add_one H (m + 1)
  have hg := alpha_gap H m
  have hn := one_le_nb H
  have h3 : nb q b * (2 * alpha q b m + 8) ≤ nb q b * alpha q b (m + 1) :=
    Nat.mul_le_mul_left _ hg
  have e : nb q b * (2 * alpha q b m + 8) = 2 * (nb q b * alpha q b m) + 8 * nb q b := by ring
  omega

theorem apos_strictMono : StrictMono (apos q b) :=
  strictMono_nat_of_lt_succ fun m => by have := apos_gap H m; omega

theorem le_apos (m : ℕ) : m ≤ apos q b m := (apos_strictMono H).id_le m

theorem M_le_apos (m : ℕ) : Mq q b ≤ apos q b m + 1 := by
  have h1 := alpha_ge H m
  have h2 := alpha_le_apos H m
  omega

/-- `R^(rho i + 1) ∣ b^(apos m + 1)` for `i ≤ m`. -/
theorem R_pow_dvd {i m : ℕ} (him : i ≤ m) : RR q b ^ (rho q b i + 1) ∣ b ^ (apos q b m + 1) := by
  have h1 : RR q b ^ (rho q b i + 1) ∣ RR q b ^ (rho q b m + 1) :=
    Nat.pow_dvd_pow _ (by have := (rho_strictMono H).monotone him; omega)
  have h2 : RR q b ^ (rho q b m + 1) ∣ (b ^ ee q b) ^ (rho q b m + 1) :=
    pow_dvd_pow_of_dvd (R_dvd H) _
  have h3 : (b ^ ee q b) ^ (rho q b m + 1) ∣ b ^ (apos q b m + 1) := by
    rw [← pow_mul]
    apply Nat.pow_dvd_pow
    have := alpha_ge H m
    have := alpha_le_apos H m
    have : ee q b * (rho q b m + 1) = ee q b * (rho q b m + 1) := rfl
    omega
  exact h1.trans (h2.trans h3)

/-- **The residue**: `b^(apos m + 1) / R^(rho i + 1) ≡ 1 + P^(L i) Y (mod P^(rho i + 1))`. -/
theorem D_modEq {i m : ℕ} (him : i ≤ m) : ∃ Y, Nat.Coprime Y (PP q b) ∧
    b ^ (apos q b m + 1) / RR q b ^ (rho q b i + 1) ≡
      1 + PP q b ^ (nR q b * gam q b i - cexp q b) * Y [MOD PP q b ^ (rho q b i + 1)] := by
  obtain ⟨Y, hY, hrr⟩ := rr_pow_gam_sub H him
  refine ⟨Y, hY, ?_⟩
  set G := RR q b ^ (rho q b i + 1) with hG
  set D := b ^ (apos q b m + 1) / G with hD
  have hGD : G * D = b ^ (apos q b m + 1) := Nat.mul_div_cancel' (R_pow_dvd H him)
  have hGrr : G = rr q b ^ gam q b i := by rw [hG, rho_add_one H, pow_mul]; rfl
  -- `u^(alpha m) ≡ ρ^(gam (m+1)) (mod P^(rho i + 1))`
  have h1 : uu q b ^ alpha q b m ≡ target q b m [MOD PP q b ^ (rho q b i + 1)] := by
    have h := alpha_spec H m
    rw [modH_eq H] at h
    exact Nat.ModEq.of_dvd (Nat.pow_dvd_pow _ (by
      have := (rho_strictMono H).monotone him; omega)) h
  have h2 : b ^ (apos q b m + 1) = uu q b ^ alpha q b m := by
    rw [apos_add_one H, pow_mul]; rfl
  have hsplit : target q b m = G * rr q b ^ (gam q b (m + 1) - gam q b i) := by
    rw [hGrr, target, ← pow_add]
    congr 1
    have := (gam_strictMono H).monotone (show i ≤ m + 1 by omega)
    omega
  rw [← h2, ← hGD, hsplit, hrr] at h1
  have hcop : Nat.Coprime (PP q b ^ (rho q b i + 1)) G :=
    Nat.Coprime.pow _ _ (R_coprime H).symm
  exact Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one h1

/-- **The carry fractions of the admissible shifts lie in `[1/(2M), 1 - 1/(2M)]`.** -/
theorem frac_bounds {i m : ℕ} (him : i ≤ m) {e : ℕ}
    (he : ∃ j, 0 < j ∧ j < q ∧ (e = j ∨ e = q ^ (rho q b i + 1) - j)) :
    q ^ (rho q b i + 1) ≤ 2 * Mq q b * (b ^ (apos q b m + 1) * e % q ^ (rho q b i + 1)) ∧
      2 * Mq q b * (b ^ (apos q b m + 1) * e % q ^ (rho q b i + 1)) + q ^ (rho q b i + 1) ≤
        2 * Mq q b * q ^ (rho q b i + 1) := by
  have hP2 := two_le_P H
  have hqM := q_le_M H
  have hM1 := one_le_M H
  obtain ⟨Y, hY, hD⟩ := D_modEq H him
  obtain ⟨j, hj0, hjq, hje⟩ := he
  have hL := lev_ge H i
  have hLc : rho q b i + 1 = (nR q b * gam q b i - cexp q b) + cexp q b := by
    rw [rho_add_one H]; omega
  have hQ : PP q b ^ (rho q b i + 1) = PP q b ^ (nR q b * gam q b i - cexp q b) * Mq q b := by
    rw [Mq, ← pow_add, ← hLc]
  have hN : q ^ (rho q b i + 1) = RR q b ^ (rho q b i + 1) *
      (PP q b ^ (nR q b * gam q b i - cexp q b) * Mq q b) := by
    have e1 : q ^ (rho q b i + 1) = (PP q b * RR q b) ^ (rho q b i + 1) := by rw [← q_eq H]
    rw [e1, mul_pow, ← hQ, mul_comm]
  have hb : b ^ (apos q b m + 1) = RR q b ^ (rho q b i + 1) *
      (b ^ (apos q b m + 1) / RR q b ^ (rho q b i + 1)) :=
    (Nat.mul_div_cancel' (R_pow_dvd H him)).symm
  have hLM : 2 * Mq q b ≤ PP q b ^ (nR q b * gam q b i - cexp q b) := by
    have h1 : PP q b ^ (cexp q b + 1) ≤ PP q b ^ (nR q b * gam q b i - cexp q b) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : PP q b ^ (cexp q b + 1) = Mq q b * PP q b := pow_succ _ _
    have h3 : Mq q b * 2 ≤ Mq q b * PP q b := Nat.mul_le_mul_left _ hP2
    omega
  have hYc : Nat.Coprime Y (Mq q b) := Nat.Coprime.pow_right _ hY
  rw [hQ] at hD
  obtain ⟨hlow, hhigh, hpos⟩ := Gen3.frac_core hM1 hLM hYc hj0 (lt_of_lt_of_le hjq hqM) hD
  -- back to the full modulus
  set G := RR q b ^ (rho q b i + 1) with hG
  set Q := PP q b ^ (nR q b * gam q b i - cexp q b) * Mq q b with hQdef
  set A := b ^ (apos q b m + 1) / G with hAdef
  set M := Mq q b with hMdef
  set F := A * j % Q with hFdef
  have hG1 : 0 < G := pow_pos (by have := two_le_R H; omega) _
  have hFj : b ^ (apos q b m + 1) * j % (G * Q) = G * F := by
    rw [hb, mul_assoc, Nat.mul_mod_mul_left]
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

theorem primrec_gam (q b : ℕ) : Primrec (gam q b) := by
  have h := Primrec.nat_rec₁ (tt q b + 2 * cexp q b + 10)
    (f := fun (_ : ℕ) (g : ℕ) => g + PP q b ^ (nR q b * g - cexp q b - tt q b))
    (Primrec.nat_add.comp Primrec.snd (primrec_pow.comp (Primrec.const (PP q b))
      (Primrec.nat_sub.comp (Primrec.nat_sub.comp
        (Primrec.nat_mul.comp (Primrec.const (nR q b)) Primrec.snd) (Primrec.const (cexp q b)))
        (Primrec.const (tt q b))))).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [gam, ← ih]

theorem primrec_rho (q b : ℕ) : Primrec (rho q b) :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const (nR q b)) (primrec_gam q b))
    (Primrec.const 1)

theorem primrec_blockSearch (q b : ℕ) : Primrec (fun x : ℕ × ℕ => blockSearch q b x.1 x.2) := by
  have hmod : Primrec (fun m : ℕ => modH q b m) :=
    primrec_pow.comp (Primrec.const (PP q b))
      (Primrec.nat_mul.comp (Primrec.const (nR q b)) (primrec_gam q b))
  have htar : Primrec (fun m : ℕ => target q b m) :=
    primrec_pow.comp (Primrec.const (rr q b)) ((primrec_gam q b).comp Primrec.succ)
  have hper : Primrec (fun m : ℕ => period q b m) :=
    primrec_pow.comp (Primrec.const (PP q b)) (Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.const (nR q b)) (primrec_gam q b)) (Primrec.const (tt q b)))
  have hf : Primrec (fun x : ℕ × ℕ => x.2 + 2 * period q b x.1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2)
      (hper.comp Primrec.fst))
  have h1 : PrimrecPred (fun a : (ℕ × ℕ) × ℕ => a.1.2 ≤ a.2) :=
    Primrec.nat_le.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have h2 : PrimrecPred (fun a : (ℕ × ℕ) × ℕ =>
      uu q b ^ a.2 % modH q b a.1.1 = target q b a.1.1 % modH q b a.1.1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (primrec_pow.comp (Primrec.const (uu q b)) Primrec.snd)
      (hmod.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.nat_mod.comp (htar.comp (Primrec.fst.comp Primrec.fst))
        (hmod.comp (Primrec.fst.comp Primrec.fst)))
  have hp : PrimrecRel (fun (x : ℕ × ℕ) (d : ℕ) =>
      x.2 ≤ d ∧ uu q b ^ d % modH q b x.1 = target q b x.1 % modH q b x.1) :=
    PrimrecPred.and h1 h2
  exact Primrec.nat_findGreatest hf hp

theorem primrec_alpha (q b : ℕ) : Primrec (alpha q b) := by
  have hs := primrec_blockSearch q b
  have hr := primrec_rho q b
  have h := Primrec.nat_rec₁ (alpha q b 0)
    (f := fun (m : ℕ) (a : ℕ) =>
      blockSearch q b (m + 1) (2 * a + 8 + ee q b * (rho q b (m + 1) + 1) + Mq q b))
    (hs.comp (Primrec.pair (Primrec.succ.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 8))
        (Primrec.nat_mul.comp (Primrec.const (ee q b))
          (Primrec.succ.comp (hr.comp (Primrec.succ.comp Primrec.fst)))))
        (Primrec.const (Mq q b))))).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [alpha, ← ih]

theorem primrec_apos (q b : ℕ) : Primrec (apos q b) :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const (nb q b)) (primrec_alpha q b))
    (Primrec.const 1)

theorem computable_apos (q b : ℕ) : Computable (apos q b) := (primrec_apos q b).to_comp

end KLIndep.Gen4
