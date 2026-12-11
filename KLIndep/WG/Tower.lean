module

public import KLIndep.W62.Tower
public import KLIndep.Gen2.Base

/-!
# Blind spots and windows for a general pair `(b, q)` with `rad q ⊆ rad b`

Data (`SpecG`): `b^α = U q^γ` with `U ≥ 2`; `b = b* b'` with `b* ≥ 2` coprime to `U` and
`b' ∣ U^b`; a base case `U^n0 = 1 + b*^tt W` (`W` coprime to `b*`); `m ≥ 1` with `2 q ≤ b^m`; and
`q ∣ b^c0`. (For multiplicatively independent `b, q` with every prime of `q` dividing `b`, such data
exist: take `α/γ` the largest ratio `v_p(q)/v_p(b)`.)

Write `B = b^m`. For the blind spot `be k` (`be k + 1 = γ Bm`) and the base-`b` position
`s + 1 = α Bm - τ`, `b^(s+1) / q^(be k + 1) = U^Bm / b^τ`; modulo `1` this is
`b^u · T / b*^t0` (`τ = t0 - u`), where `T ≡ U^Bm / b'^t0 (mod b*^t0)` is a target chosen by a
discrete logarithm of `U^n0` modulo powers of `b*`. The target makes the first `Lp k` base-`B`
digits of `T / b*^t0` equal to `1`; then at the window points (offsets `u` that are multiples of
`m`) every multiple `j / q^(be k + 1)`, `0 < j < q`, has carry fraction in `[1/B, 3/4]`
(`fracG_bounds`).
-/

@[expose] public section

namespace KLIndep.WG

/-- The data of a pair. -/
structure DataG where
  al : ℕ
  ga : ℕ
  U : ℕ
  bst : ℕ
  bpr : ℕ
  n0 : ℕ
  tt : ℕ
  W : ℕ
  m : ℕ
  c0 : ℕ

/-- The specification of the data. -/
def SpecG (q b : ℕ) (d : DataG) : Prop :=
  2 ≤ q ∧ 2 ≤ b ∧ 1 ≤ d.al ∧ 1 ≤ d.ga ∧ b ^ d.al = d.U * q ^ d.ga ∧ 2 ≤ d.U ∧
    2 ≤ d.bst ∧ b = d.bst * d.bpr ∧ Nat.Coprime d.bst d.U ∧ d.bpr ∣ d.U ^ b ∧
    1 ≤ d.n0 ∧ 2 ≤ d.tt ∧ d.U ^ d.n0 = 1 + d.bst ^ d.tt * d.W ∧ Nat.Coprime d.W d.bst ∧
    1 ≤ d.m ∧ 2 * q ≤ b ^ d.m ∧ q ∣ b ^ d.c0

/-- Admissible pairs. -/
structure GoodG (q b : ℕ) : Prop where
  spec : ∃ d, SpecG q b d

open Classical in
/-- The chosen data. -/
noncomputable def dat (q b : ℕ) : DataG :=
  if h : ∃ d, SpecG q b d then Classical.choose h else ⟨1, 1, 2, 2, 1, 1, 2, 0, 1, 0⟩

variable (q b : ℕ)

noncomputable def al : ℕ := (dat q b).al
noncomputable def ga : ℕ := (dat q b).ga
noncomputable def UU : ℕ := (dat q b).U
noncomputable def bst : ℕ := (dat q b).bst
noncomputable def bpr : ℕ := (dat q b).bpr
noncomputable def n0 : ℕ := (dat q b).n0
noncomputable def tt : ℕ := (dat q b).tt
noncomputable def WW : ℕ := (dat q b).W
noncomputable def mm : ℕ := (dat q b).m
noncomputable def c0 : ℕ := (dat q b).c0

/-- The base `B = b^m`. -/
noncomputable def BB : ℕ := b ^ mm q b

/-- The number of points of window `k`. -/
def Pn (k : ℕ) : ℕ := k + 1

/-- The gap length after each point of window `k`. -/
noncomputable def Gp (k : ℕ) : ℕ := 2 * k + q + mm q b + 8

/-- The number of controlled base-`B` digits of window `k`. -/
noncomputable def Lp (k : ℕ) : ℕ := Pn k * (Gp q b k + 1) + 2

/-- `R = b*^tt`. -/
noncomputable def RR : ℕ := bst q b ^ tt q b

/-- The depth of window `k` in base-`b` digits. -/
noncomputable def t0 (k : ℕ) : ℕ :=
  Nat.totient (RR q b) * (tt q b + 1 + mm q b * Lp q b k * b)

/-- The modulus `Z = b*^t0`. -/
noncomputable def Zk (k : ℕ) : ℕ := bst q b ^ t0 q b k

/-- `AB n = (B^n - 1)/(B - 1)`, `n` base-`B` digits `1`. -/
noncomputable def AB : ℕ → ℕ
  | 0 => 0
  | n + 1 => BB q b * AB n + 1

/-- The ceiling of `AB L · Z / B^L`. -/
noncomputable def ceilT (k : ℕ) : ℕ :=
  (AB q b (Lp q b k) * Zk q b k + BB q b ^ Lp q b k - 1) / BB q b ^ Lp q b k

/-- The target: the least value `≡ 1 (mod R)` above `ceilT`. -/
noncomputable def tgt (k : ℕ) : ℕ :=
  ceilT q b k + (RR q b + 1 - ceilT q b k % RR q b) % RR q b

/-- `u = U^n0`. -/
noncomputable def uu : ℕ := UU q b ^ n0 q b

/-- The discrete logarithm of `tgt · b'^t0` to base `u` modulo `Z`. -/
noncomputable irreducible_def dl (k : ℕ) : ℕ :=
  Nat.findGreatest (fun d => uu q b ^ d % Zk q b k = (tgt q b k * bpr q b ^ t0 q b k) % Zk q b k)
    (Zk q b k)

/-- A period of `u` modulo `Z`, times `n0`. -/
noncomputable def per (k : ℕ) : ℕ := n0 q b * bst q b ^ (t0 q b k - tt q b)

/-- The growth factor. -/
noncomputable def gr (k x : ℕ) : ℕ :=
  b * (c0 q b + 1) * (al q b + ga q b + 1) * (x + Gp q b k + t0 q b (k + 1) + 10)

/-- The scaled indices of the blind spots. -/
noncomputable def Bm : ℕ → ℕ
  | 0 => n0 q b * dl q b 0 + per q b 0 * (b * (t0 q b 0 + 10))
  | k + 1 => n0 q b * dl q b (k + 1) + per q b (k + 1) * gr q b k (Bm k)

/-- The blind spots: `be k + 1 = γ Bm k`. -/
noncomputable def be (k : ℕ) : ℕ := ga q b * Bm q b k - 1

/-- The `t`-th point of window `k`: `pt + 1 = α Bm - t0 + m (Gp + 1) t`. -/
noncomputable def pt (k t : ℕ) : ℕ := al q b * Bm q b k - t0 q b k + mm q b * (Gp q b k + 1) * t - 1

/-! ### The specification -/

section Spec

variable {q b} (H : GoodG q b)
include H

theorem spec : SpecG q b (dat q b) := by
  unfold dat
  rw [dif_pos H.spec]
  exact Classical.choose_spec H.spec

theorem two_le_q : 2 ≤ q := (spec H).1
theorem two_le_b : 2 ≤ b := (spec H).2.1
theorem one_le_al : 1 ≤ al q b := (spec H).2.2.1
theorem one_le_ga : 1 ≤ ga q b := (spec H).2.2.2.1
theorem b_pow_al : b ^ al q b = UU q b * q ^ ga q b := (spec H).2.2.2.2.1
theorem two_le_U : 2 ≤ UU q b := (spec H).2.2.2.2.2.1
theorem two_le_bst : 2 ≤ bst q b := (spec H).2.2.2.2.2.2.1
theorem b_eq : b = bst q b * bpr q b := (spec H).2.2.2.2.2.2.2.1
theorem bst_coprime_U : Nat.Coprime (bst q b) (UU q b) := (spec H).2.2.2.2.2.2.2.2.1
theorem bpr_dvd : bpr q b ∣ UU q b ^ b := (spec H).2.2.2.2.2.2.2.2.2.1
theorem one_le_n0 : 1 ≤ n0 q b := (spec H).2.2.2.2.2.2.2.2.2.2.1
theorem two_le_tt : 2 ≤ tt q b := (spec H).2.2.2.2.2.2.2.2.2.2.2.1
theorem uu_eq : uu q b = 1 + bst q b ^ tt q b * WW q b := (spec H).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem W_coprime : Nat.Coprime (WW q b) (bst q b) := (spec H).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem one_le_m : 1 ≤ mm q b := (spec H).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem two_q_le_BB : 2 * q ≤ BB q b := (spec H).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem q_dvd : q ∣ b ^ c0 q b := (spec H).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem bst_coprime_bpr : Nat.Coprime (bst q b) (bpr q b) :=
  Nat.Coprime.coprime_dvd_right (bpr_dvd H) (Nat.Coprime.pow_right _ (bst_coprime_U H))

theorem bpr_pos : 0 < bpr q b := by
  have h := b_eq H
  have := two_le_b H
  rcases Nat.eq_zero_or_pos (bpr q b) with h0 | h0
  · rw [h0, mul_zero] at h; omega
  · exact h0

theorem four_le_BB : 4 ≤ BB q b := by have := two_q_le_BB H; have := two_le_q H; omega

end Spec

/-! ### The repunits `AB` -/

section Repunit

variable {q b}

theorem AB_mul (hB : 1 ≤ BB q b) (n : ℕ) : (BB q b - 1) * AB q b n + 1 = BB q b ^ n := by
  induction n with
  | zero => simp [AB]
  | succ n ih =>
    simp only [AB, pow_succ]
    rw [← ih]
    obtain ⟨c, hc⟩ : ∃ c, BB q b = c + 1 := ⟨BB q b - 1, by omega⟩
    rw [hc, Nat.add_sub_cancel]
    ring

theorem AB_add (a n : ℕ) : AB q b (a + n) = AB q b a * BB q b ^ n + AB q b n := by
  induction n with
  | zero => simp [AB]
  | succ n ih => rw [← add_assoc, AB, ih, AB, pow_succ]; ring

theorem AB_succ_le (H : GoodG q b) (n : ℕ) : AB q b n + 1 ≤ BB q b ^ n := by
  have h4 := four_le_BB H
  have h := AB_mul (q := q) (b := b) (by omega) n
  have : AB q b n ≤ (BB q b - 1) * AB q b n := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem BB_pow_le_AB (H : GoodG q b) (n : ℕ) : BB q b ^ n ≤ BB q b * AB q b n + 1 := by
  induction n with
  | zero => simp [AB]
  | succ n ih =>
    rw [pow_succ, AB]
    have h4 := four_le_BB H
    calc BB q b ^ n * BB q b ≤ (BB q b * AB q b n + 1) * BB q b := Nat.mul_le_mul_right _ ih
      _ = BB q b * (BB q b * AB q b n + 1) := by ring
      _ ≤ BB q b * (BB q b * AB q b n + 1) + 1 := by omega

/-- `4 (q - 1) (AB n + 1) ≤ 3 B^n` for `n ≥ 2`. -/
theorem four_q_AB_le (H : GoodG q b) {n : ℕ} (hn : 2 ≤ n) :
    4 * (q - 1) * (AB q b n + 1) ≤ 3 * BB q b ^ n := by
  have h1 := AB_mul (q := q) (b := b) (by have := four_le_BB H; omega) n
  have h2 := two_q_le_BB H
  have hq := two_le_q H
  set Bv := BB q b
  set A := AB q b n
  have hBn : Bv * Bv ≤ Bv ^ n := by
    calc Bv * Bv = Bv ^ 2 := by ring
      _ ≤ Bv ^ n := Nat.pow_le_pow_right (by omega) hn
  -- `4 (q-1) (A+1) ≤ 2 (B-2) (A+1) = 2 (B-1) A - 2 A + 2 B - 4`
  have h3 : 4 * (q - 1) * (A + 1) ≤ 2 * (Bv - 2) * (A + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : 2 * (Bv - 2) * (A + 1) + 2 * A + 2 ≤ 2 * ((Bv - 1) * A + 1) + 2 * Bv := by
    obtain ⟨c, hc⟩ : ∃ c, Bv = c + 2 := ⟨Bv - 2, by omega⟩
    rw [hc]
    simp only [Nat.add_sub_cancel, show c + 2 - 1 = c + 1 by omega]
    nlinarith
  have h5 : 2 * Bv ≤ Bv ^ n := by nlinarith
  rw [h1] at h4
  omega

end Repunit

/-! ### Targets and discrete logarithms -/

section Targets

variable {q b} (H : GoodG q b)
include H

theorem RR_ge : 4 ≤ RR q b := by
  unfold RR
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ bst q b ^ 2 := Nat.pow_le_pow_left (two_le_bst H) 2
    _ ≤ bst q b ^ tt q b := Nat.pow_le_pow_right (by have := two_le_bst H; omega) (two_le_tt H)

theorem tgt_mod : tgt q b k % RR q b = 1 := by
  have hR := RR_ge H
  unfold tgt
  set c := ceilT q b k
  set R := RR q b
  set r := c % R
  have hr : r < R := Nat.mod_lt _ (by omega)
  have hc := Nat.div_add_mod c R
  have hw : (R + 1 - r) % R = if r ≤ 1 then 1 - r else R + 1 - r := by
    split_ifs with h
    · rw [show R + 1 - r = (1 - r) + R * 1 by omega, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hw]
  split_ifs with h
  · rw [show c + (1 - r) = 1 + R * (c / R) by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  · rw [show c + (R + 1 - r) = 1 + R * (c / R + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem tgt_le : tgt q b k < ceilT q b k + RR q b := by
  have hR := RR_ge H
  unfold tgt
  have := Nat.mod_lt (RR q b + 1 - ceilT q b k % RR q b) (show 0 < RR q b by omega)
  omega

theorem t0_ge (k : ℕ) : tt q b + 1 + mm q b * Lp q b k * b ≤ t0 q b k := by
  unfold t0
  have : 0 < Nat.totient (RR q b) := Nat.totient_pos.mpr (by have := RR_ge H; omega)
  exact Nat.le_mul_of_pos_left _ this

theorem Z_big (k : ℕ) : 2 * RR q b * BB q b ^ Lp q b k ≤ Zk q b k := by
  have hb := two_le_b H
  have hs := two_le_bst H
  have ht := t0_ge H k
  unfold Zk RR BB
  set L := Lp q b k
  set m := mm q b
  have h1 : b ^ (m * L) ≤ 2 ^ (m * L * b) := by
    calc b ^ (m * L) ≤ (2 ^ b) ^ (m * L) :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
      _ = 2 ^ (m * L * b) := by rw [← pow_mul]; ring_nf
  have h2 : 2 ^ (1 + m * L * b) ≤ bst q b ^ (1 + m * L * b) := Nat.pow_le_pow_left hs _
  calc 2 * bst q b ^ tt q b * (b ^ m) ^ L = bst q b ^ tt q b * (2 * b ^ (m * L)) := by
        rw [← pow_mul]; ring
    _ ≤ bst q b ^ tt q b * 2 ^ (1 + m * L * b) := by
        apply Nat.mul_le_mul_left
        rw [pow_add, pow_one]
        omega
    _ ≤ bst q b ^ tt q b * bst q b ^ (1 + m * L * b) := Nat.mul_le_mul_left _ h2
    _ = bst q b ^ (tt q b + 1 + m * L * b) := by rw [← pow_add]; ring_nf
    _ ≤ bst q b ^ t0 q b k := Nat.pow_le_pow_right (by omega) ht

theorem tgt_lower (k : ℕ) : AB q b (Lp q b k) * Zk q b k ≤ BB q b ^ Lp q b k * tgt q b k := by
  have h6 : 0 < BB q b ^ Lp q b k := by have := four_le_BB H; positivity
  have hc : AB q b (Lp q b k) * Zk q b k ≤ BB q b ^ Lp q b k * ceilT q b k := by
    unfold ceilT
    have h1 := Nat.lt_div_mul_add (a := AB q b (Lp q b k) * Zk q b k + BB q b ^ Lp q b k - 1) h6
    rw [mul_comm (BB q b ^ Lp q b k)]
    generalize (AB q b (Lp q b k) * Zk q b k + BB q b ^ Lp q b k - 1) / BB q b ^ Lp q b k *
      BB q b ^ Lp q b k = Wv at *
    generalize AB q b (Lp q b k) * Zk q b k = A at *
    omega
  calc AB q b (Lp q b k) * Zk q b k ≤ BB q b ^ Lp q b k * ceilT q b k := hc
    _ ≤ BB q b ^ Lp q b k * tgt q b k := Nat.mul_le_mul_left _ (by unfold tgt; omega)

theorem tgt_upper (k : ℕ) :
    BB q b ^ Lp q b k * tgt q b k < (AB q b (Lp q b k) + 1) * Zk q b k := by
  have h6 : 0 < BB q b ^ Lp q b k := by have := four_le_BB H; positivity
  have hc : BB q b ^ Lp q b k * ceilT q b k ≤
      AB q b (Lp q b k) * Zk q b k + BB q b ^ Lp q b k - 1 := by
    unfold ceilT
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have ht := tgt_le H (k := k)
  have hZ := Z_big H k
  have h7 : BB q b ^ Lp q b k * tgt q b k ≤ BB q b ^ Lp q b k * ceilT q b k +
      BB q b ^ Lp q b k * RR q b := by
    calc BB q b ^ Lp q b k * tgt q b k ≤ BB q b ^ Lp q b k * (ceilT q b k + RR q b) :=
          Nat.mul_le_mul_left _ ht.le
      _ = _ := by ring
  have h8 : BB q b ^ Lp q b k + BB q b ^ Lp q b k * RR q b ≤ Zk q b k := by
    have := RR_ge H
    have h9 : BB q b ^ Lp q b k ≤ BB q b ^ Lp q b k * RR q b := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  rw [add_mul, one_mul]
  generalize BB q b ^ Lp q b k * tgt q b k = A1 at *
  generalize BB q b ^ Lp q b k * ceilT q b k = A2 at *
  generalize AB q b (Lp q b k) * Zk q b k = A3 at *
  generalize BB q b ^ Lp q b k * RR q b = A4 at *
  omega

theorem bpr_pow_t0_mod (k : ℕ) : bpr q b ^ t0 q b k ≡ 1 [MOD RR q b] := by
  have hc : Nat.Coprime (bpr q b) (RR q b) :=
    Nat.Coprime.pow_right _ (bst_coprime_bpr H).symm
  have h := Nat.ModEq.pow_totient hc
  unfold t0
  rw [pow_mul]
  simpa using h.pow (tt q b + 1 + mm q b * Lp q b k * b)

theorem dl_spec (k : ℕ) :
    uu q b ^ dl q b k % Zk q b k = (tgt q b k * bpr q b ^ t0 q b k) % Zk q b k := by
  have htt := two_le_tt H
  have hTt : tgt q b k * bpr q b ^ t0 q b k ≡ 1 [MOD bst q b ^ tt q b] := by
    have h1 : tgt q b k ≡ 1 [MOD RR q b] := by
      change tgt q b k % RR q b = 1 % RR q b
      rw [tgt_mod H, Nat.mod_eq_of_lt (by have := RR_ge H; omega)]
    have := h1.mul (bpr_pow_t0_mod H k)
    simpa [RR] using this
  have hH : tt q b ≤ t0 q b k := by have := t0_ge H k; omega
  obtain ⟨d, hd, hdT⟩ := Gen4.dlog_exists (P := bst q b) (t := tt q b) (W := WW q b)
    (H := t0 q b k) (two_le_bst H) htt (W_coprime H) hH hTt
  have hdle : d ≤ Zk q b k := by
    unfold Zk
    exact hd.le.trans (Nat.pow_le_pow_right (by have := two_le_bst H; omega) (Nat.sub_le _ _))
  rw [← uu_eq H] at hdT
  rw [dl_def]
  exact Nat.findGreatest_spec (P := fun d => uu q b ^ d % Zk q b k =
    (tgt q b k * bpr q b ^ t0 q b k) % Zk q b k) hdle hdT

theorem uu_pow_per (k : ℕ) : uu q b ^ bst q b ^ (t0 q b k - tt q b) ≡ 1 [MOD Zk q b k] := by
  obtain ⟨z, hz⟩ := Gen3.lte_gen (bst q b) (tt q b) (WW q b) (two_le_tt H) (t0 q b k - tt q b)
  rw [show tt q b + (t0 q b k - tt q b) = t0 q b k by have := t0_ge H k; omega] at hz
  rw [uu_eq H, hz]
  unfold Zk
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨WW q b + bst q b * z, by omega⟩).symm

end Targets

/-! ### Growth -/

section Growth

variable {q b} (H : GoodG q b)
include H

theorem Bm_eq (k : ℕ) : ∃ g, Bm q b k = n0 q b * dl q b k + per q b k * g ∧
    (k = 0 → g = b * (t0 q b 0 + 10)) ∧ (∀ k', k = k' + 1 → g = gr q b k' (Bm q b k')) := by
  cases k with
  | zero => exact ⟨_, rfl, fun _ => rfl, fun k' h => by omega⟩
  | succ k => exact ⟨_, rfl, fun h => by omega, fun k' h => by
      have : k = k' := by omega
      subst this; rfl⟩

theorem per_pos (k : ℕ) : 1 ≤ per q b k := by
  unfold per
  have := one_le_n0 H
  have : 1 ≤ bst q b ^ (t0 q b k - tt q b) := Nat.one_le_pow _ _ (by have := two_le_bst H; omega)
  nlinarith

theorem Bm_zero_ge : b * (t0 q b 0 + 10) ≤ Bm q b 0 := by
  simp only [Bm]
  have := per_pos H 0
  exact le_trans (Nat.le_mul_of_pos_left _ this) (Nat.le_add_left _ _)

theorem Bm_succ_ge (k : ℕ) : gr q b k (Bm q b k) ≤ Bm q b (k + 1) := by
  simp only [Bm]
  have := per_pos H (k + 1)
  exact le_trans (Nat.le_mul_of_pos_left _ this) (Nat.le_add_left _ _)

theorem gr_ge (k x : ℕ) : x + Gp q b k + t0 q b (k + 1) + 10 ≤ gr q b k x := by
  unfold gr
  have hb := two_le_b H
  have : 0 < b * (c0 q b + 1) * (al q b + ga q b + 1) := by positivity
  exact Nat.le_mul_of_pos_left _ this

theorem Bm_lt_succ (k : ℕ) : Bm q b k < Bm q b (k + 1) := by
  have h1 := Bm_succ_ge H k
  have h2 := gr_ge H k (Bm q b k)
  omega

theorem Bm_strictMono : StrictMono (Bm q b) := strictMono_nat_of_lt_succ (Bm_lt_succ H)

/-- `b t0 ≤ Bm` (the factor `b'^t0` divides `U^Bm`). -/
theorem b_t0_le_Bm (k : ℕ) : b * t0 q b k ≤ Bm q b k := by
  cases k with
  | zero => have := Bm_zero_ge H; nlinarith
  | succ k =>
    refine le_trans ?_ (Bm_succ_ge H k)
    unfold gr
    have hb := two_le_b H
    have : 0 < (c0 q b + 1) * (al q b + ga q b + 1) := by positivity
    calc b * t0 q b (k + 1) ≤ b * (Bm q b k + Gp q b k + t0 q b (k + 1) + 10) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ b * ((c0 q b + 1) * (al q b + ga q b + 1) * (Bm q b k + Gp q b k + t0 q b (k + 1) + 10)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
      _ = _ := by ring

theorem t0_le_Bm (k : ℕ) : t0 q b k + 1 ≤ Bm q b k := by
  have h := b_t0_le_Bm H k
  have hb := two_le_b H
  cases k with
  | zero => have := Bm_zero_ge H; nlinarith
  | succ k =>
    have h1 := Bm_succ_ge H k
    have h2 := gr_ge H k (Bm q b k)
    omega

theorem be_add_one (k : ℕ) : be q b k + 1 = ga q b * Bm q b k := by
  unfold be
  have := one_le_ga H
  have := t0_le_Bm H k
  have : 1 * 1 ≤ ga q b * Bm q b k :=
    Nat.mul_le_mul (one_le_ga H) (by have := t0_le_Bm H k; omega : 1 ≤ Bm q b k)
  omega

theorem pt_add_one (k t : ℕ) :
    pt q b k t + 1 = al q b * Bm q b k - t0 q b k + mm q b * (Gp q b k + 1) * t := by
  unfold pt
  have := one_le_al H
  have h := t0_le_Bm H k
  have : t0 q b k + 1 ≤ al q b * Bm q b k := le_trans h (Nat.le_mul_of_pos_left _ (by omega))
  omega

end Growth

end KLIndep.WG
