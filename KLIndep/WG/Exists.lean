module

public import KLIndep.WG.Tower

/-!
# Existence of the data for a general pair

If every prime of `q` divides `b` and no positive powers of `b` and `q` coincide, then `GoodG q b`:
take the prime `p` of `q` with the largest ratio `v_p(q) / v_p(b)`, `α = v_p(q)`, `γ = v_p(b)`.
Then `q^γ ∣ b^α`, `U = b^α / q^γ ≥ 2` (independence) and `p ∤ U`. With `b' = gcd(b, U^b)` and
`b* = b / b'`, `b*` is coprime to `U` and `b* ≥ 2` (otherwise `p ∣ b ∣ U^b`). The base case
`U^n0 = 1 + b*^t W` comes from `KLIndep.Gen2.base_of_coprime`; `m = 2q` and `q ∣ b^q`.
-/

@[expose] public section

namespace KLIndep.WG

/-- `v_r(q) ≤ q v_r(b)` for all primes when every prime of `q` divides `b`. -/
theorem dvd_pow_self_of_rad {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b)
    (hrad : ∀ p, p.Prime → p ∣ q → p ∣ b) : q ∣ b ^ q := by
  have hq0 : q ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hq0 (pow_ne_zero _ hb0), Finsupp.le_def]
  intro r
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hr : r.Prime ∧ r ∣ q
  · have h1 : 1 ≤ b.factorization r :=
      (hr.1.dvd_iff_one_le_factorization hb0).mp (hrad r hr.1 hr.2)
    have h2 : q.factorization r < q := Nat.factorization_lt r hq0
    nlinarith
  · have : q.factorization r = 0 := by
      by_cases hrp : r.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hr ⟨hrp, h⟩)
      · exact Nat.factorization_eq_zero_of_not_prime q hrp
    rw [this]; exact Nat.zero_le _

/-- **Existence of the data.** -/
theorem goodG_of {q b : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ b)
    (hrad : ∀ p, p.Prime → p ∣ q → p ∣ b)
    (hind : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → b ^ x ≠ q ^ y) : GoodG q b := by
  classical
  have hq0 : q ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have hne : q.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp, hmax⟩ := q.primeFactors.exists_max_image
    (fun p => (q.factorization p : ℚ) / (b.factorization p : ℚ)) hne
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  have hpb : p ∣ b := hrad p hpp hpq
  obtain ⟨α, hαdef⟩ : ∃ α, α = q.factorization p := ⟨_, rfl⟩
  obtain ⟨γ, hγdef⟩ : ∃ γ, γ = b.factorization p := ⟨_, rfl⟩
  have hα : 1 ≤ α := hαdef ▸ (hpp.dvd_iff_one_le_factorization hq0).mp hpq
  have hγ : 1 ≤ γ := hγdef ▸ (hpp.dvd_iff_one_le_factorization hb0).mp hpb
  have hratio : ∀ r, γ * q.factorization r ≤ α * b.factorization r := by
    intro r
    by_cases hr : r ∈ q.primeFactors
    · have hrp := Nat.prime_of_mem_primeFactors hr
      have hrb : 1 ≤ b.factorization r :=
        (hrp.dvd_iff_one_le_factorization hb0).mp (hrad r hrp (Nat.dvd_of_mem_primeFactors hr))
      have h := hmax r hr
      rw [← hαdef, ← hγdef] at h
      have hrb' : (0 : ℚ) < b.factorization r := by exact_mod_cast hrb
      have hγ' : (0 : ℚ) < γ := by exact_mod_cast hγ
      rw [div_le_div_iff₀ hrb' hγ'] at h
      have : (γ : ℚ) * q.factorization r ≤ α * b.factorization r := by linarith
      exact_mod_cast this
    · have : q.factorization r = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [this, mul_zero]; exact Nat.zero_le _
  have hdvd : q ^ γ ∣ b ^ α := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hq0) (pow_ne_zero _ hb0), Finsupp.le_def]
    intro r
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact hratio r
  obtain ⟨U, hU⟩ := hdvd
  have hU0 : U ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hU
    exact pow_ne_zero _ hb0 hU
  have hU1 : U ≠ 1 := by
    rintro rfl
    rw [mul_one] at hU
    exact hind α γ hα hγ hU
  have hpU : ¬ p ∣ U := by
    intro h
    have h1 := (hpp.dvd_iff_one_le_factorization hU0).mp h
    have h2 := congrArg (fun n => n.factorization p) hU
    simp only [Nat.factorization_mul (pow_ne_zero _ hq0) hU0, Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2
    rw [← hαdef, ← hγdef] at h2
    have : α * γ = γ * α := mul_comm _ _
    omega
  -- the splitting `b = b* b'`
  obtain ⟨bpr, hbpr⟩ : ∃ x, x = Nat.gcd b (U ^ b) := ⟨_, rfl⟩
  obtain ⟨bst, hbst⟩ : ∃ x, x = b / bpr := ⟨_, rfl⟩
  have hbpr_dvd : bpr ∣ b := hbpr ▸ Nat.gcd_dvd_left _ _
  have hb_eq : b = bst * bpr := by rw [hbst]; exact (Nat.div_mul_cancel hbpr_dvd).symm
  have hbst0 : bst ≠ 0 := by
    intro h; rw [h, zero_mul] at hb_eq; exact hb0 hb_eq
  have hbst2 : 2 ≤ bst := by
    by_contra hlt
    have h1 : bst = 1 := by omega
    rw [h1, one_mul] at hb_eq
    have : p ∣ U ^ b := (hb_eq ▸ hpb).trans (hbpr ▸ Nat.gcd_dvd_right _ _)
    exact hpU (hpp.dvd_of_dvd_pow this)
  have hcop : Nat.Coprime bst U := by
    apply Nat.coprime_of_dvd
    intro r hr hrst hrU
    have hrb : r ∣ b := hrst.trans (hbst ▸ Nat.div_dvd_of_dvd hbpr_dvd)
    have hUb0 : U ^ b ≠ 0 := pow_ne_zero _ hU0
    have hg := Nat.factorization_gcd hb0 hUb0
    have hgr : bpr.factorization r = b.factorization r := by
      rw [hbpr, hg, Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have h1 : 1 ≤ U.factorization r := (hr.dvd_iff_one_le_factorization hU0).mp hrU
      have h2 : b.factorization r < b := Nat.factorization_lt r hb0
      apply min_eq_left
      nlinarith
    have hst := Nat.factorization_div hbpr_dvd
    have h3 : bst.factorization r = 0 := by
      rw [hbst, hst, Finsupp.tsub_apply, hgr, Nat.sub_self]
    have h4 := (hr.dvd_iff_one_le_factorization hbst0).mp hrst
    omega
  have hU2 : 2 ≤ U := by omega
  obtain ⟨⟨n0, tt, W⟩, hn0, htt, hbase, hW⟩ := Gen2.base_of_coprime hbst2 hU2 hcop
  refine ⟨⟨α, γ, U, bst, bpr, n0, tt, W, 2 * q, q⟩, hq, hb, hα, hγ, ?_, hU2, hbst2, hb_eq,
    hcop, hbpr ▸ Nat.gcd_dvd_right _ _, hn0, htt, hbase, hW, (show 1 ≤ 2 * q by omega), ?_,
    dvd_pow_self_of_rad hq hb hrad⟩
  · rw [hU, mul_comm]
  · calc 2 * q ≤ 2 ^ (2 * q) := (Nat.lt_two_pow_self).le
      _ ≤ b ^ (2 * q) := Nat.pow_le_pow_left hb _

end KLIndep.WG
