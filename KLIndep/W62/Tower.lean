module

public import KLIndep.Gen4.DLog
public import KLIndep.Windows.Coverage
public import KLIndep.Gen4.Tower

/-!
# Blind spots and windows of good positions for the binary attacker against base `6`

Window `k` has `Pn k = k + 1` points, spaced `Gp k + 1 = k + 5` apart, inside the first
`Lc k = Pn k (Gp k + 1)` base-`6` positions below `bs k - Nb k + Lc k`, where `Nb k = 3 Lc k + 4`
and `bs k` is the binary blind spot of the window.

For a blind spot `β` and a base-`6` position `s = β - n + u` (`n = Nb k`, `u < Lc k`), shifting the
real by `2^-(β+1)` moves `6^(s+1) x` by `6^(s+1) / 2^(β+1)`, whose fractional part is
`frac(6^u T / 2^n)` with `T = 3^(β+1-n) mod 2^n`. The blind spot is chosen by a discrete logarithm
(`3` generates the residues `≡ 1 (mod 8)` through `9 = 1 + 2^3`) so that `T / 2^n` lies in
`[θ, θ + 6^-L)` with `θ = 0.22…2` (`L` base-`6` digits `2`); then every one of these fractional
parts lies in `[1/3, 1/2]` (`frac_bounds`).

* `bs (k + 1) ≥ 4 bs k + 4 k + 64` (sparse blind spots, `6^(bs k + Gp k) ≤ 2^(bs (k + 1))`);
* the points of window `k + 1` lie above `bs k`, the points of window `k` below `bs k`;
* `win : WinSys` is the window system of the points.
-/

@[expose] public section

namespace KLIndep.W62

/-- The number of points of window `k`. -/
def Pn (k : ℕ) : ℕ := k + 1

/-- The gap length after each point of window `k`. -/
def Gp (k : ℕ) : ℕ := k + 4

/-- The number of controlled base-`6` positions of window `k`. -/
def Lc (k : ℕ) : ℕ := Pn k * (Gp k + 1)

/-- The number of controlled bits of window `k`. -/
def Nb (k : ℕ) : ℕ := 3 * Lc k + 4

/-- `AA m = 2 (6^m - 1) / 5`, the integer with `m` base-`6` digits `2`. -/
def AA : ℕ → ℕ
  | 0 => 0
  | m + 1 => 6 * AA m + 2

theorem two_mul_six_pow (m : ℕ) : 2 * 6 ^ m = 5 * AA m + 2 := by
  induction m with
  | zero => simp [AA]
  | succ m ih => rw [pow_succ, AA]; omega

theorem AA_add (a c : ℕ) : AA (a + c) = AA a * 6 ^ c + AA c := by
  induction c with
  | zero => simp [AA]
  | succ c ih => rw [← add_assoc, AA, ih, AA, pow_succ]; ring

theorem two_le_AA {m : ℕ} (hm : 1 ≤ m) : 2 ≤ AA m := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp [AA]

theorem one_le_Lc (k : ℕ) : 1 ≤ Lc k := by
  unfold Lc Pn Gp; nlinarith

theorem three_le_Nb (k : ℕ) : 3 ≤ Nb k := by unfold Nb; omega

/-- The ceiling of `AA L 2^n / 6^L`. -/
def ceilT (k : ℕ) : ℕ := (AA (Lc k) * 2 ^ Nb k + 6 ^ Lc k - 1) / 6 ^ Lc k

/-- The target residue: the least value `≡ 1 (mod 8)` above `ceilT k`. -/
def tgt (k : ℕ) : ℕ := ceilT k + (9 - ceilT k % 8) % 8

theorem tgt_mod8 (k : ℕ) : tgt k % 8 = 1 := by
  unfold tgt
  omega

theorem tgt_lower (k : ℕ) : AA (Lc k) * 2 ^ Nb k ≤ 6 ^ Lc k * tgt k := by
  have h6 : 0 < 6 ^ Lc k := by positivity
  have hc : AA (Lc k) * 2 ^ Nb k ≤ 6 ^ Lc k * ceilT k := by
    unfold ceilT
    have h1 := Nat.lt_div_mul_add (a := AA (Lc k) * 2 ^ Nb k + 6 ^ Lc k - 1) h6
    rw [mul_comm (6 ^ Lc k)]
    generalize (AA (Lc k) * 2 ^ Nb k + 6 ^ Lc k - 1) / 6 ^ Lc k * 6 ^ Lc k = W at *
    generalize AA (Lc k) * 2 ^ Nb k = A at *
    omega
  calc AA (Lc k) * 2 ^ Nb k ≤ 6 ^ Lc k * ceilT k := hc
    _ ≤ 6 ^ Lc k * tgt k := Nat.mul_le_mul_left _ (by unfold tgt; omega)

theorem tgt_upper (k : ℕ) : 6 ^ Lc k * tgt k < (AA (Lc k) + 1) * 2 ^ Nb k := by
  have h6 : 0 < 6 ^ Lc k := by positivity
  have hc : 6 ^ Lc k * ceilT k ≤ AA (Lc k) * 2 ^ Nb k + 6 ^ Lc k - 1 := by
    unfold ceilT
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have ht : tgt k ≤ ceilT k + 7 := by unfold tgt; omega
  have h8 : 8 * 6 ^ Lc k ≤ 2 ^ Nb k := by
    have : 6 ^ Lc k ≤ 8 ^ Lc k := Nat.pow_le_pow_left (by norm_num) _
    have e : 2 ^ Nb k = 16 * 8 ^ Lc k := by
      rw [show Nb k = 4 + 3 * Lc k by unfold Nb; ring, pow_add, pow_mul]; norm_num
    omega
  have h7 : 6 ^ Lc k * tgt k ≤ 6 ^ Lc k * ceilT k + 7 * 6 ^ Lc k := by
    calc 6 ^ Lc k * tgt k ≤ 6 ^ Lc k * (ceilT k + 7) := Nat.mul_le_mul_left _ ht
      _ = 6 ^ Lc k * ceilT k + 7 * 6 ^ Lc k := by ring
  rw [add_mul, one_mul]
  generalize 6 ^ Lc k * tgt k = A1 at *
  generalize 6 ^ Lc k * ceilT k = A2 at *
  generalize AA (Lc k) * 2 ^ Nb k = A3 at *
  generalize 6 ^ Lc k = Z at *
  omega

/-- The discrete logarithm of `tgt k` to base `9` modulo `2^(Nb k)`. -/
irreducible_def dl (k : ℕ) : ℕ :=
  Nat.findGreatest (fun d => 9 ^ d % 2 ^ Nb k = tgt k % 2 ^ Nb k) (2 ^ Nb k)

theorem dl_spec (k : ℕ) : 9 ^ dl k % 2 ^ Nb k = tgt k % 2 ^ Nb k := by
  have hT : tgt k ≡ 1 [MOD 2 ^ 3] := by
    change tgt k % 8 = 1 % 8
    rw [tgt_mod8]
  obtain ⟨d, hd, hdT⟩ := Gen4.dlog_exists (P := 2) (t := 3) (W := 1) (H := Nb k) le_rfl
    (by norm_num) (by norm_num) (three_le_Nb k) hT
  have hdle : d ≤ 2 ^ Nb k := hd.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have h9 : (1 + 2 ^ 3 * 1 : ℕ) = 9 := by norm_num
  rw [h9] at hdT
  rw [dl_def]
  exact Nat.findGreatest_spec (P := fun d => 9 ^ d % 2 ^ Nb k = tgt k % 2 ^ Nb k) hdle hdT

/-- The blind spots. -/
def bs : ℕ → ℕ
  | 0 => Nb 0 - 1 + 2 * dl 0 + 2 ^ (Nb 0 - 2) * 64
  | k + 1 => Nb (k + 1) - 1 + 2 * dl (k + 1) + 2 ^ (Nb (k + 1) - 2) * (4 * bs k + 4 * k + 64)

/-- The multiplier of `2^(Nb k - 2)` in `bs k`. -/
def Mb : ℕ → ℕ
  | 0 => 64
  | k + 1 => 4 * bs k + 4 * k + 64

theorem bs_eq (k : ℕ) : bs k = Nb k - 1 + 2 * dl k + 2 ^ (Nb k - 2) * Mb k := by
  cases k with
  | zero => simp only [bs, Mb]
  | succ k => simp only [bs, Mb]

theorem Mb_le_bs (k : ℕ) : Mb k ≤ bs k := by
  rw [bs_eq]
  have : 1 ≤ 2 ^ (Nb k - 2) := Nat.one_le_two_pow
  nlinarith

theorem bs_ge (k : ℕ) : Nb k - 1 + Mb k ≤ bs k := by
  rw [bs_eq]
  have : 1 ≤ 2 ^ (Nb k - 2) := Nat.one_le_two_pow
  nlinarith

theorem bs_succ_ge (k : ℕ) : 4 * bs k + 4 * k + 64 ≤ bs (k + 1) :=
  Mb_le_bs (k + 1)

theorem bs_succ_ge' (k : ℕ) : Nb (k + 1) + 4 * bs k + 4 * k + 63 ≤ bs (k + 1) := by
  have := bs_ge (k + 1)
  have := three_le_Nb (k + 1)
  simp only [Mb] at *
  omega

theorem Nb_le_bs (k : ℕ) : Nb k + 63 ≤ bs k := by
  have h := bs_ge k
  have h3 := three_le_Nb k
  cases k with
  | zero => simp only [Mb] at h; omega
  | succ k => simp only [Mb] at h; omega

theorem bs_lt_succ (k : ℕ) : bs k < bs (k + 1) := by
  have := bs_succ_ge k; omega

theorem bs_strictMono : StrictMono bs := strictMono_nat_of_lt_succ bs_lt_succ

theorem le_bs (k : ℕ) : k ≤ bs k := bs_strictMono.id_le k

/-- `3^(bs k + 1 - Nb k) ≡ tgt k (mod 2^(Nb k))`. -/
theorem three_pow_bs (k : ℕ) :
    3 ^ (bs k + 1 - Nb k) % 2 ^ Nb k = tgt k % 2 ^ Nb k := by
  have hn := three_le_Nb k
  have h2 : 2 ^ (Nb k - 2) = 2 * 2 ^ (Nb k - 3) := by
    rw [show Nb k - 2 = Nb k - 3 + 1 by omega, pow_succ']
  have he : bs k + 1 - Nb k = 2 * dl k + 2 * (2 ^ (Nb k - 3) * Mb k) := by
    rw [bs_eq, h2, mul_assoc]
    generalize 2 * (2 ^ (Nb k - 3) * Mb k) = A
    omega
  obtain ⟨z, hz⟩ := Gen3.lte_gen 2 3 1 (by norm_num) (Nb k - 3)
  rw [show 3 + (Nb k - 3) = Nb k by omega, show (1 : ℕ) + 2 ^ 3 * 1 = 9 by norm_num] at hz
  have h1 : (9 ^ 2 ^ (Nb k - 3)) ^ Mb k % 2 ^ Nb k = 1 % 2 ^ Nb k := by
    have hm : 9 ^ 2 ^ (Nb k - 3) ≡ 1 [MOD 2 ^ Nb k] := by
      rw [hz]
      exact ((Nat.modEq_iff_dvd' (by omega)).mpr ⟨1 + 2 * z, by omega⟩).symm
    have := hm.pow (Mb k)
    rw [one_pow] at this
    exact this
  rw [he, pow_add, pow_mul, pow_mul, show (3 : ℕ) ^ 2 = 9 by norm_num, pow_mul, Nat.mul_mod,
    dl_spec, h1, ← Nat.mul_mod, mul_one]

/-! ### The fractional parts -/

/-- The `t`-th point of window `k`. -/
def pt (k t : ℕ) : ℕ := bs k - Nb k + t * (Gp k + 1)

theorem pt_add_one_le {k t : ℕ} (ht : t < Pn k) : pt k t + 1 + Gp k ≤ bs k - Nb k + Lc k := by
  unfold pt Lc
  have : (t + 1) * (Gp k + 1) ≤ Pn k * (Gp k + 1) := Nat.mul_le_mul_right _ ht
  nlinarith

theorem Lc_lt_Nb (k : ℕ) : Lc k < Nb k := by unfold Nb; omega

theorem pt_lt_bs {k t : ℕ} (ht : t < Pn k) : pt k t + 1 + Gp k ≤ bs k := by
  have h1 := pt_add_one_le ht
  have h2 := Lc_lt_Nb k
  have h3 := Nb_le_bs k
  omega

theorem bs_lt_pt (k t : ℕ) : bs k < pt (k + 1) t := by
  unfold pt
  have := bs_succ_ge' k
  omega

/-- The arithmetic core of the fractional-part bound. -/
theorem frac_scaled (X P ρ Q Au Am : ℕ) (hX : Am + 1 ≤ X) (hρ : ρ < P)
    (hlow : (Au * X + Am) * P ≤ X * (Q * P + ρ))
    (hupp : X * (Q * P + ρ) < (Au * X + Am + 1) * P) :
    Am * P ≤ X * ρ ∧ X * ρ < (Am + 1) * P := by
  have hQ : Q = Au := by
    rcases lt_trichotomy Q Au with h | h | h
    · exfalso
      have h1 : X * (Q * P + ρ) ≤ X * (Au * P) := by
        apply Nat.mul_le_mul_left
        calc Q * P + ρ ≤ Q * P + P := by omega
          _ = (Q + 1) * P := by ring
          _ ≤ Au * P := Nat.mul_le_mul_right _ h
      have h2 : X * (Au * P) < (Au * X + Am) * P + 1 := by
        have : X * (Au * P) = Au * X * P := by ring
        rw [this, add_mul]
        omega
      have h3 : ρ < P := hρ
      by_cases hAm : Am * P = 0
      · have hP : 0 < P := by omega
        have hm : Am = 0 := by
          rcases Nat.mul_eq_zero.mp hAm with h | h
          · exact h
          · omega
        subst hm
        have h4 : X * (Q * P + ρ) < X * (Au * P) := by
          apply Nat.mul_lt_mul_of_pos_left _ (by omega)
          calc Q * P + ρ < Q * P + P := by omega
            _ = (Q + 1) * P := by ring
            _ ≤ Au * P := Nat.mul_le_mul_right _ h
        have : X * (Au * P) = (Au * X + 0) * P := by ring
        omega
      · have : X * (Au * P) < (Au * X + Am) * P := by
          have e : (Au * X + Am) * P = X * (Au * P) + Am * P := by ring
          omega
        omega
    · exact h
    · exfalso
      have h1 : X * (Au * P) + X * P ≤ X * (Q * P + ρ) := by
        calc X * (Au * P) + X * P = X * ((Au + 1) * P) := by ring
          _ ≤ X * (Q * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
          _ ≤ X * (Q * P + ρ) := Nat.mul_le_mul_left _ (by omega)
      have h2 : (Au * X + Am + 1) * P = X * (Au * P) + (Am + 1) * P := by ring
      have h3 : (Am + 1) * P ≤ X * P := Nat.mul_le_mul_right _ hX
      omega
  subst hQ
  have e1 : X * (Q * P + ρ) = X * (Q * P) + X * ρ := by ring
  have e2 : (Q * X + Am) * P = X * (Q * P) + Am * P := by ring
  have e3 : (Q * X + Am + 1) * P = X * (Q * P) + (Am + 1) * P := by ring
  omega

/-- The fractional-part bound in plain arithmetic. -/
theorem frac_core {β n L u T : ℕ} (hnβ : n ≤ β) (huL : u < L) (hLn : L < n)
    (h3 : 3 ^ (β + 1 - n) % 2 ^ n = T % 2 ^ n)
    (hlow : AA L * 2 ^ n ≤ 6 ^ L * T) (hupp : 6 ^ L * T < (AA L + 1) * 2 ^ n) :
    2 ^ (β + 1) ≤ 3 * (6 ^ (β - n + u + 1) % 2 ^ (β + 1)) ∧
      2 * (6 ^ (β - n + u + 1) % 2 ^ (β + 1)) ≤ 2 ^ (β + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = u + (m + 1) := ⟨L - u - 1, by omega⟩
  obtain ⟨v, rfl⟩ : ∃ v, n = u + v := ⟨n - u, by omega⟩
  obtain ⟨w, rfl⟩ : ∃ w, β = u + v + w := ⟨β - (u + v), by omega⟩
  have hs : u + v + w - (u + v) + u + 1 = w + u + 1 := by omega
  rw [hs]
  have hsplit : 6 ^ (w + u + 1) % 2 ^ (u + v + w + 1) =
      2 ^ (w + u + 1) * (3 ^ (w + u + 1) % 2 ^ v) := by
    rw [show (6 : ℕ) ^ (w + u + 1) = 2 ^ (w + u + 1) * 3 ^ (w + u + 1) by
        rw [← mul_pow]; norm_num,
      show 2 ^ (u + v + w + 1) = 2 ^ (w + u + 1) * 2 ^ v by rw [← pow_add]; congr 1; omega,
      Nat.mul_mod_mul_left]
  have hcong : 3 ^ (w + u + 1) % 2 ^ v = T * 3 ^ u % 2 ^ v := by
    have e1 : 3 ^ (w + u + 1) = 3 ^ (u + v + w + 1 - (u + v)) * 3 ^ u := by
      rw [← pow_add]; congr 1; omega
    have h2 : 3 ^ (u + v + w + 1 - (u + v)) ≡ T [MOD 2 ^ v] :=
      (show 3 ^ (u + v + w + 1 - (u + v)) ≡ T [MOD 2 ^ (u + v)] from h3).of_dvd
        (Nat.pow_dvd_pow 2 (by omega))
    rw [e1]
    exact h2.mul_right _
  rw [hsplit, hcong]
  have hdiv : T * 3 ^ u = T * 3 ^ u / 2 ^ v * 2 ^ v + T * 3 ^ u % 2 ^ v :=
    (Nat.div_add_mod' _ _).symm
  generalize T * 3 ^ u / 2 ^ v = Q at hdiv
  generalize hr : T * 3 ^ u % 2 ^ v = r at hdiv
  have hrv : r < 2 ^ v := by rw [← hr]; exact Nat.mod_lt _ (by positivity)
  have hP : 2 ^ (u + v) = 2 ^ u * 2 ^ v := pow_add _ _ _
  have h6u : 6 ^ u * T = Q * 2 ^ (u + v) + 2 ^ u * r := by
    rw [show (6 : ℕ) ^ u = 2 ^ u * 3 ^ u by rw [← mul_pow]; norm_num, hP]
    calc 2 ^ u * 3 ^ u * T = 2 ^ u * (T * 3 ^ u) := by ring
      _ = _ := by rw [hdiv]; ring
  have hAL : AA (u + (m + 1)) = AA u * 6 ^ (m + 1) + AA (m + 1) := AA_add _ _
  have h6L : 6 ^ (u + (m + 1)) * T = 6 ^ (m + 1) * (Q * 2 ^ (u + v) + 2 ^ u * r) := by
    rw [← h6u, pow_add]; ring
  rw [h6L, hAL] at hlow hupp
  have hX : AA (m + 1) + 1 ≤ 6 ^ (m + 1) := by have := two_mul_six_pow (m + 1); omega
  have hρ : 2 ^ u * r < 2 ^ (u + v) := by
    rw [hP]; exact Nat.mul_lt_mul_of_pos_left hrv (by positivity)
  obtain ⟨hl, hu⟩ := frac_scaled (6 ^ (m + 1)) (2 ^ (u + v)) (2 ^ u * r) Q (AA u) (AA (m + 1))
    hX hρ (by rw [mul_comm (AA u)]; linarith) (by rw [mul_comm (AA u)]; linarith)
  have hA2 : 2 ≤ AA (m + 1) := two_le_AA (by omega)
  have h2X := two_mul_six_pow (m + 1)
  generalize 6 ^ (m + 1) = X at *
  generalize AA (m + 1) = A at *
  rw [hP] at hl hu
  have hpos : 0 < 2 ^ u := by positivity
  have k1 : 2 ^ v ≤ 3 * r := by
    by_contra hcon
    push Not at hcon
    have h1 : X * (2 ^ u * (3 * r)) < X * (2 ^ u * 2 ^ v) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hcon hpos) (by omega)
    have h2 : X * (2 ^ u * 2 ^ v) ≤ 3 * (A * (2 ^ u * 2 ^ v)) := by
      have : X ≤ 3 * A := by omega
      calc X * (2 ^ u * 2 ^ v) ≤ (3 * A) * (2 ^ u * 2 ^ v) := Nat.mul_le_mul_right _ this
        _ = 3 * (A * (2 ^ u * 2 ^ v)) := by ring
    have h3 : 3 * (A * (2 ^ u * 2 ^ v)) ≤ 3 * (X * (2 ^ u * r)) := by omega
    have h4 : X * (2 ^ u * (3 * r)) = 3 * (X * (2 ^ u * r)) := by ring
    omega
  have k2 : 2 * r ≤ 2 ^ v := by
    by_contra hcon
    push Not at hcon
    have h1 : X * (2 ^ u * 2 ^ v) < X * (2 ^ u * (2 * r)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hcon hpos) (by omega)
    have h2 : 2 * ((A + 1) * (2 ^ u * 2 ^ v)) ≤ X * (2 ^ u * 2 ^ v) := by
      have : 2 * (A + 1) ≤ X := by omega
      calc 2 * ((A + 1) * (2 ^ u * 2 ^ v)) = (2 * (A + 1)) * (2 ^ u * 2 ^ v) := by ring
        _ ≤ X * (2 ^ u * 2 ^ v) := Nat.mul_le_mul_right _ this
    have h4 : X * (2 ^ u * (2 * r)) = 2 * (X * (2 ^ u * r)) := by ring
    omega
  rw [show 2 ^ (u + v + w + 1) = 2 ^ (w + u + 1) * 2 ^ v by rw [← pow_add]; congr 1; omega]
  constructor
  · calc 2 ^ (w + u + 1) * 2 ^ v ≤ 2 ^ (w + u + 1) * (3 * r) := Nat.mul_le_mul_left _ k1
      _ = 3 * (2 ^ (w + u + 1) * r) := by ring
  · calc 2 * (2 ^ (w + u + 1) * r) = 2 ^ (w + u + 1) * (2 * r) := by ring
      _ ≤ 2 ^ (w + u + 1) * 2 ^ v := Nat.mul_le_mul_left _ k2

/-- **Fractional parts.** For a point `s` of window `k` and `N = 2^(bs k + 1)`,
`N ≤ 3 (6^(s+1) mod N)` and `2 (6^(s+1) mod N) ≤ N`. -/
theorem frac_bounds {k t : ℕ} (ht : t < Pn k) :
    2 ^ (bs k + 1) ≤ 3 * (6 ^ (pt k t + 1) % 2 ^ (bs k + 1)) ∧
      2 * (6 ^ (pt k t + 1) % 2 ^ (bs k + 1)) ≤ 2 ^ (bs k + 1) := by
  have hnβ : Nb k ≤ bs k := by have := Nb_le_bs k; omega
  have huL : t * (Gp k + 1) < Lc k := by
    have := pt_add_one_le ht
    unfold pt at this
    omega
  exact frac_core hnβ huL (Lc_lt_Nb k) (three_pow_bs k) (tgt_lower k) (tgt_upper k)

/-- `a (N - 1) mod N = N - a mod N` when `a mod N ≠ 0`. -/
theorem mul_pred_mod {a N : ℕ} (h : 0 < a % N) : a * (N - 1) % N = N - a % N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have h1 : (a * (N - 1) + a) % N = 0 := by
    rw [show a * (N - 1) + a = a * N by
      rw [show N = (N - 1) + 1 from by omega, Nat.mul_succ]; simp]
    exact Nat.mul_mod_left a N
  rw [Nat.add_mod] at h1
  have hx := Nat.mod_lt (a * (N - 1)) hN
  have hy := Nat.mod_lt a hN
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
  rcases c with _ | _ | c
  · omega
  · omega
  · have : N * (c + 1 + 1) = N * c + 2 * N := by ring
    omega

/-- The fractional part of the opposite shift. -/
theorem frac_bounds_neg {k t : ℕ} (ht : t < Pn k) :
    6 ^ (pt k t + 1) * (2 ^ (bs k + 1) - 1) % 2 ^ (bs k + 1) =
      2 ^ (bs k + 1) - 6 ^ (pt k t + 1) % 2 ^ (bs k + 1) := by
  have h := frac_bounds ht
  apply mul_pred_mod
  have : 0 < 2 ^ (bs k + 1) := by positivity
  omega

/-! ### Sparsity -/

theorem six_pow_le_two_pow (k : ℕ) : 6 ^ (bs k + Gp k) ≤ 2 ^ bs (k + 1) := by
  calc 6 ^ (bs k + Gp k) ≤ 8 ^ (bs k + Gp k) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (3 * (bs k + Gp k)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ bs (k + 1) := Nat.pow_le_pow_right (by norm_num) (by
        have := bs_succ_ge k; unfold Gp; omega)

theorem bs_add_two_le (k : ℕ) : bs k + 2 ≤ bs (k + 1) := by
  have := bs_succ_ge k; omega

theorem bs_lt_pt_of_lt {k k' : ℕ} (h : k < k') (t : ℕ) : bs k < pt k' t := by
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
  have : bs k ≤ bs j := bs_strictMono.monotone (by omega)
  have := bs_lt_pt j t
  omega

theorem le_pt (k t : ℕ) : k ≤ pt k t := by
  cases k with
  | zero => omega
  | succ k => have := bs_lt_pt k t; have := le_bs k; omega

/-! ### Computability -/

theorem primrec_AA : Primrec AA := by
  have h := Primrec.nat_rec₁ 0 (f := fun (_ : ℕ) (a : ℕ) => 6 * a + 2)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6) Primrec.snd)
      (Primrec.const 2)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [AA, ← ih]

theorem primrec_Nb : Primrec Nb := by
  unfold Nb Lc Pn Gp
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3)
    (Primrec.nat_mul.comp (Primrec.succ) (Primrec.succ.comp (Primrec.nat_add.comp Primrec.id
      (Primrec.const 4))))) (Primrec.const 4)

theorem primrec_Lc : Primrec Lc := by
  unfold Lc Pn Gp
  exact Primrec.nat_mul.comp Primrec.succ (Primrec.succ.comp (Primrec.nat_add.comp Primrec.id
    (Primrec.const 4)))

theorem primrec_tgt : Primrec tgt := by
  have hc : Primrec ceilT := by
    unfold ceilT
    have h6 : Primrec (fun k => 6 ^ Lc k) := Gen4.primrec_pow.comp (Primrec.const 6) primrec_Lc
    exact Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_AA.comp primrec_Lc)
        (Gen4.primrec_pow.comp (Primrec.const 2) primrec_Nb)) h6) (Primrec.const 1)) h6
  unfold tgt
  exact Primrec.nat_add.comp hc (Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.const 9)
    (Primrec.nat_mod.comp hc (Primrec.const 8))) (Primrec.const 8))

theorem primrec_dl : Primrec dl := by
  rw [show dl = fun k => Nat.findGreatest (fun d => 9 ^ d % 2 ^ Nb k = tgt k % 2 ^ Nb k)
    (2 ^ Nb k) from funext dl_def]
  have hN : Primrec (fun k => 2 ^ Nb k) := Gen4.primrec_pow.comp (Primrec.const 2) primrec_Nb
  have hp : PrimrecRel (fun (k d : ℕ) => 9 ^ d % 2 ^ Nb k = tgt k % 2 ^ Nb k) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Gen4.primrec_pow.comp (Primrec.const 9) Primrec.snd)
      (hN.comp Primrec.fst)) (Primrec.nat_mod.comp (primrec_tgt.comp Primrec.fst)
        (hN.comp Primrec.fst))
  exact Primrec.nat_findGreatest hN hp

theorem primrec_bs : Primrec bs := by
  have hstep : Primrec (fun x : ℕ × ℕ => Nb (x.1 + 1) - 1 + 2 * dl (x.1 + 1) +
      2 ^ (Nb (x.1 + 1) - 2) * (4 * x.2 + 4 * x.1 + 64)) := by
    have hk : Primrec (fun x : ℕ × ℕ => x.1 + 1) := Primrec.succ.comp Primrec.fst
    exact Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_sub.comp (primrec_Nb.comp hk) (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const 2) (primrec_dl.comp hk)))
      (Primrec.nat_mul.comp (Gen4.primrec_pow.comp (Primrec.const 2)
        (Primrec.nat_sub.comp (primrec_Nb.comp hk) (Primrec.const 2)))
        (Primrec.nat_add.comp (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
          (Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst)) (Primrec.const 64)))
  have h := Primrec.nat_rec₁ (bs 0) (f := fun (k : ℕ) (a : ℕ) => Nb (k + 1) - 1 + 2 * dl (k + 1) +
      2 ^ (Nb (k + 1) - 2) * (4 * a + 4 * k + 64)) hstep.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [bs, ← ih]

theorem primrec_pt : Primrec₂ pt := by
  unfold pt Gp
  exact Primrec.nat_add.comp (Primrec.nat_sub.comp (primrec_bs.comp Primrec.fst)
    (primrec_Nb.comp Primrec.fst)) (Primrec.nat_mul.comp Primrec.snd
      (Primrec.succ.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 4))))

/-! ### The window system -/

/-- The points of window `k`. -/
def pts (k : ℕ) : List ℕ := (List.range (Pn k)).map (pt k)

theorem mem_pts {k s : ℕ} : s ∈ pts k ↔ ∃ t < Pn k, pt k t = s := by
  simp [pts]

theorem pt_strictMono (k : ℕ) : StrictMono (pt k) := by
  intro a c h
  unfold pt
  have : a * (Gp k + 1) < c * (Gp k + 1) := Nat.mul_lt_mul_of_pos_right h (by omega)
  omega

theorem computable_pts : Computable pts := by
  unfold pts Pn
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.succ) primrec_pt).to_comp

/-- The window system of the attack. -/
def win : Windows.WinSys where
  pts := pts
  computable_pts := computable_pts
  sorted k := by
    unfold pts
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun h => pt_strictMono k h
  sep k k' h a ha c hc := by
    obtain ⟨t, ht, rfl⟩ := mem_pts.mp ha
    obtain ⟨t', _, rfl⟩ := mem_pts.mp hc
    have h1 := pt_lt_bs ht
    have h2 := bs_lt_pt_of_lt h t'
    omega
  large L m₀ := ⟨max L m₀, le_max_right _ _, by simp [pts, Pn]; omega⟩

end KLIndep.W62
