module

public import KLIndep.Gen2.Tower
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The base case of the tower for coprime bases

For coprime `q, b ≥ 2` there are `n ≥ 1`, `t ≥ 2` and `W` coprime to `q` with
`b^n = 1 + q^t W` (`base_of_coprime`), so `KLIndep.Gen2.Good q b` holds (`good_of_coprime`).

Proof: `u = b^φ(q²) ≡ 1 (mod q²)` (Euler). For each prime `p ∣ q` write `u = 1 + p^(s_p) Y_p` with
`p ∤ Y_p`, `s_p ≥ 2`. Lifting the exponent at `p` (`lte_prime`): `u^(p^a m) = 1 + p^(s_p + a) Y'`
with `p ∤ Y'` whenever `p ∤ m`. With `t = u - 1` and `n = ∏_{p ∣ q} p^(t e_p - s_p)`
(`e_p` the exponent of `p` in `q`), every prime `p ∣ q` divides `u^n - 1` exactly `t e_p` times,
so `u^n - 1 = q^t W` with `W` coprime to `q`.
-/

@[expose] public section

namespace KLIndep.Gen2

/-- `(1 + p^s Y)^p = 1 + p^(s+1) (Y + p Z)` for `s ≥ 2` (any `p`). -/
theorem lift_pow_self (p s Y : ℕ) (hs : 2 ≤ s) :
    ∃ Z, (1 + p ^ s * Y) ^ p = 1 + p ^ (s + 1) * (Y + p * Z) := by
  obtain ⟨Q, hQ⟩ := one_add_pow_eq (p ^ s * Y) p
  obtain ⟨j, hj⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
  refine ⟨p ^ j * Y ^ 2 * Q, ?_⟩
  rw [hQ, hj]
  ring

/-- `(1 + p^s Y)^m = 1 + p^s (m Y + p Z)` for `s ≥ 1` (any `p`). -/
theorem lift_pow_any (p s Y m : ℕ) (hs : 1 ≤ s) :
    ∃ Z, (1 + p ^ s * Y) ^ m = 1 + p ^ s * (m * Y + p * Z) := by
  obtain ⟨Q, hQ⟩ := one_add_pow_eq (p ^ s * Y) m
  obtain ⟨j, hj⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
  refine ⟨p ^ j * Y ^ 2 * Q, ?_⟩
  rw [hQ, hj]
  ring

/-- **Lifting the exponent at a prime.** -/
theorem lte_prime {p s Y : ℕ} (hp : p.Prime) (hs : 2 ≤ s) (hY : ¬p ∣ Y) (a m : ℕ)
    (hm : ¬p ∣ m) : ∃ Y', ¬p ∣ Y' ∧ (1 + p ^ s * Y) ^ (p ^ a * m) = 1 + p ^ (s + a) * Y' := by
  have hpow : ∀ a : ℕ, ∃ Y', ¬p ∣ Y' ∧ (1 + p ^ s * Y) ^ (p ^ a) = 1 + p ^ (s + a) * Y' := by
    intro a
    induction a with
    | zero => exact ⟨Y, hY, by simp⟩
    | succ a ih =>
      obtain ⟨Y', hY', he⟩ := ih
      obtain ⟨Z, hZ⟩ := lift_pow_self p (s + a) Y' (by omega)
      refine ⟨Y' + p * Z, ?_, ?_⟩
      · intro hd
        exact hY' ((Nat.dvd_add_left (dvd_mul_right p Z)).mp hd)
      · rw [pow_succ, pow_mul, he, hZ, Nat.add_assoc]
  obtain ⟨Y', hY', he⟩ := hpow a
  obtain ⟨Z, hZ⟩ := lift_pow_any p (s + a) Y' m (by omega)
  refine ⟨m * Y' + p * Z, ?_, ?_⟩
  · intro hd
    have h1 : p ∣ m * Y' := (Nat.dvd_add_left (dvd_mul_right p Z)).mp hd
    rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
    · exact hm h
    · exact hY' h
  · rw [pow_mul, he, hZ]

/-- **The base case for coprime bases.** -/
theorem base_of_coprime {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) (hcop : Nat.Coprime q b) :
    ∃ t, BaseSpec q b t := by
  classical
  set e := Nat.totient (q ^ 2) with he
  have he1 : 1 ≤ e := Nat.totient_pos.mpr (by positivity)
  set u := b ^ e with hu
  have hu2 : 2 ≤ u := (Nat.pow_le_pow_left hb e).trans' (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1)
  set D := u - 1 with hD
  have huD : u = 1 + D := by omega
  have hD0 : D ≠ 0 := by omega
  have hq2D : q ^ 2 ∣ D := by
    have hmod : u ≡ 1 [MOD q ^ 2] := Nat.ModEq.pow_totient (Nat.Coprime.pow_right 2 hcop.symm)
    have := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    rwa [← hD] at this
  -- the exponents (`t = D`)
  set ep : ℕ → ℕ := fun p => q.factorization p
  set sp : ℕ → ℕ := fun p => D.factorization p
  set n := ∏ p ∈ q.primeFactors, p ^ (D * ep p - sp p) with hn
  have hq0 : q ≠ 0 := by omega
  have hsp_ge : ∀ p ∈ q.primeFactors, 2 * ep p ≤ sp p ∧ 1 ≤ ep p := by
    intro p hpq
    have hp := Nat.prime_of_mem_primeFactors hpq
    have hpdq := Nat.dvd_of_mem_primeFactors hpq
    have h1 : 1 ≤ ep p := (hp.factorization_pos_of_dvd hq0 hpdq)
    refine ⟨?_, h1⟩
    have h2 : p ^ (2 * ep p) ∣ D := by
      have h3 : p ^ ep p ∣ q := Nat.ordProj_dvd q p
      have h4 : p ^ (2 * ep p) ∣ q ^ 2 := by
        rw [mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd h3 2
      exact h4.trans hq2D
    exact (hp.pow_dvd_iff_le_factorization hD0).mp h2
  have hsp_le : ∀ p, sp p ≤ D := fun p => (Nat.factorization_lt p hD0).le
  -- the valuation of `u^n - 1` at every prime of `q`
  have hval : ∀ p ∈ q.primeFactors, ∃ Y', ¬p ∣ Y' ∧ u ^ n = 1 + p ^ (D * ep p) * Y' := by
    intro p hpq
    have hp := Nat.prime_of_mem_primeFactors hpq
    obtain ⟨h2, h1⟩ := hsp_ge p hpq
    set Yp := D / p ^ sp p
    have hYp : ¬p ∣ Yp := Nat.not_dvd_ordCompl hp hD0
    have hDY : D = p ^ sp p * Yp := (Nat.ordProj_mul_ordCompl_eq_self D p).symm
    set m := ∏ x ∈ q.primeFactors.erase p, x ^ (D * ep x - sp x)
    have hnm : n = p ^ (D * ep p - sp p) * m := by
      rw [hn, ← Finset.mul_prod_erase _ _ hpq]
    have hm : ¬p ∣ m := by
      intro hd
      obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
      have hx' := Finset.mem_erase.mp hx
      have hxp := Nat.prime_of_mem_primeFactors hx'.2
      have := (Nat.prime_dvd_prime_iff_eq hp hxp).mp (hp.dvd_of_dvd_pow hpx)
      exact hx'.1 this.symm
    obtain ⟨Y', hY', hE⟩ := lte_prime hp (by omega : 2 ≤ sp p) hYp (D * ep p - sp p) m hm
    refine ⟨Y', hY', ?_⟩
    have hle : sp p ≤ D * ep p := (hsp_le p).trans (Nat.le_mul_of_pos_right _ h1)
    have hu' : u = 1 + p ^ sp p * Yp := by rw [← hDY]; exact huD
    rw [hnm, hu', hE, Nat.add_sub_cancel' hle]
  -- `u^n - 1 = q^D W` with `W` coprime to `q`
  set X := u ^ n - 1 with hX
  have hun : u ^ n = 1 + X := by
    have : 1 ≤ u ^ n := Nat.one_le_pow _ _ (by omega)
    omega
  have hX0 : X ≠ 0 := by
    have hp := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
    obtain ⟨p, hp, hpq⟩ := hp
    obtain ⟨Y', hY', hE⟩ := hval p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq0⟩)
    have hY0 : Y' ≠ 0 := fun h => hY' (h ▸ dvd_zero p)
    have hpos : 0 < p ^ (D * ep p) * Y' := Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hY0)
    omega
  have hdvd : q ^ D ∣ X := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hq0) hX0, Nat.factorization_pow]
    intro p
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hpq : p ∈ q.primeFactors
    · have hp := Nat.prime_of_mem_primeFactors hpq
      obtain ⟨Y', _, hE⟩ := hval p hpq
      have : p ^ (D * ep p) ∣ X := ⟨Y', by omega⟩
      exact (hp.pow_dvd_iff_le_factorization hX0).mp this
    · have : q.factorization p = 0 := by
        rw [← Nat.support_factorization] at hpq
        exact Finsupp.notMem_support_iff.mp hpq
      simp [this]
  obtain ⟨W, hW⟩ := hdvd
  have hWc : Nat.Coprime W q := by
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp hpq hpW
    have hpq' : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq0⟩
    obtain ⟨Y', hY', hE⟩ := hval p hpq'
    have h1 : p ^ (D * ep p) ∣ q ^ D := by
      rw [mul_comm, pow_mul]
      exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd q p) D
    have h2 : p ^ (D * ep p + 1) ∣ X := by
      rw [hW, pow_succ]
      exact Nat.mul_dvd_mul h1 hpW
    have h3 : X = p ^ (D * ep p) * Y' := by omega
    rw [h3, pow_succ] at h2
    exact hY' (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h2)
  refine ⟨(e * n, D, W), ?_, ?_, ?_, hWc⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  · have h4 : q ^ 2 ≤ D := Nat.le_of_dvd (by omega) hq2D
    have h5 : 4 ≤ q ^ 2 := by nlinarith
    change 2 ≤ D
    omega
  · change b ^ (e * n) = 1 + q ^ D * W
    rw [pow_mul, ← hu, hun, hW]

/-- Coprime bases are admissible. -/
theorem good_of_coprime {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b) (hcop : Nat.Coprime q b) :
    Good q b :=
  ⟨hq, hb, base_of_coprime hq hb hcop⟩

end KLIndep.Gen2
