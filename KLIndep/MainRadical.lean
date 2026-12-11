module

public import KLBase.StatementIndependentRadical
public import KLIndep.MainCoprime
public import KLIndep.Gen4.Separation

/-!
# Proofs of the statements of `KLBase/StatementIndependentRadical.lean`

Write `q = P R` with `R = gcd(q, b^q)` (the part of `q` made of primes of `b`) and `P = q / R`;
`P` is coprime to `b`, and `P ≥ 2` when some prime factor of `q` does not divide `b`. For `R = 1`
this is the coprime theorem; for `R ≥ 2`, `KLIndep.Gen4.exists_real_klb_not_klq` (discrete
logarithms modulo `P`-powers place the blocks so that `b^(apos m + 1) / R^(rho i + 1)` has the right
residue), with base cases from `KLIndep.Gen2.base_of_coprime`.
-/

@[expose] public section

namespace KLBase.Independent

open KLIndep

/-- Raising a base case: `x^n = 1 + P^s W` gives `x^(n P^k) = 1 + P^(s+k) (W + P z)`. -/
theorem base_raise {x n P s W : ℕ} (hs : 2 ≤ s) (h : x ^ n = 1 + P ^ s * W) (k : ℕ) :
    ∃ z, x ^ (n * P ^ k) = 1 + P ^ (s + k) * (W + P * z) := by
  obtain ⟨z, hz⟩ := Gen3.lte_gen P s W hs k
  exact ⟨z, by rw [pow_mul, h, hz]⟩

/-- The general mixed case is admissible for the attack of `KLIndep.Gen4`. -/
theorem gen4_good {q b P R : ℕ} (hq : q = P * R) (hP : 2 ≤ P) (hR : 2 ≤ R) (hb : 2 ≤ b)
    (hcop : Nat.Coprime P b) (hRb : R ∣ b ^ q) : Gen4.Good q b := by
  have hcR : Nat.Coprime P R :=
    Nat.Coprime.coprime_dvd_right hRb (Nat.Coprime.pow_right _ hcop)
  obtain ⟨⟨nb, tb, Wb⟩, hnb, htb, heqb, hWb⟩ := Gen2.base_of_coprime hP hb hcop
  obtain ⟨⟨nR, tR, WR⟩, hnR, htR, heqR, hWR⟩ := Gen2.base_of_coprime hP hR hcR
  dsimp only at hnb htb heqb hWb hnR htR heqR hWR
  obtain ⟨zb, hzb⟩ := base_raise htb heqb tR
  obtain ⟨zR, hzR⟩ := base_raise htR heqR tb
  have hq2 : 2 ≤ q := by rw [hq]; nlinarith
  refine ⟨hq2, hb, ⟨⟨P, R, q, nb * P ^ tR, nR * P ^ tb, tb + tR, Wb + P * zb, WR + P * zR, q⟩,
    hq, hP, hR, hcop, hRb, ?_, ?_, (show 2 ≤ tb + tR by omega), hzb, ?_, ?_, ?_, ?_⟩⟩
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega)))
  · rw [show tb + tR = tR + tb by ring]
    exact hzR
  · exact (Nat.coprime_add_mul_left_left _ _ _).mpr hWb
  · exact (Nat.coprime_add_mul_left_left _ _ _).mpr hWR
  · exact (show q ≤ P ^ q from (Nat.lt_pow_self (by omega)).le)

/-- **Radical criterion**: a prime factor of `q` not dividing `b` makes KL randomness in base `b`
fail to imply KL randomness in base `q`. -/
theorem independentRadicalStatement : IndependentRadicalStatement := by
  intro q b _ _ hq hb ⟨p, hp, hpq, hpb⟩
  have hq0 : q ≠ 0 := by omega
  obtain ⟨R, hRdef⟩ : ∃ R, R = Nat.gcd q (b ^ q) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = q / R := ⟨_, rfl⟩
  have hRq : R ∣ q := hRdef ▸ Nat.gcd_dvd_left _ _
  have hRb : R ∣ b ^ q := hRdef ▸ Nat.gcd_dvd_right _ _
  have hqPR : q = P * R := by rw [hPdef]; exact (Nat.div_mul_cancel hRq).symm
  have hcop : Nat.Coprime P b := by
    apply Nat.coprime_of_dvd
    intro r hr hrP hrb
    set v := q.factorization r
    have h1 : r ^ v ∣ q := Nat.ordProj_dvd q r
    have hv : v < q := Nat.factorization_lt r hq0
    have h2 : r ^ v ∣ b ^ q := (pow_dvd_pow_of_dvd hrb v).trans (Nat.pow_dvd_pow b hv.le)
    have h3 : r ^ v ∣ R := hRdef ▸ Nat.dvd_gcd h1 h2
    have h4 : r ^ (v + 1) ∣ q := by
      rw [hqPR, pow_succ, mul_comm (r ^ v)]
      exact Nat.mul_dvd_mul hrP h3
    exact Nat.pow_succ_factorization_not_dvd hq0 hr h4
  have hP2 : 2 ≤ P := by
    have hP0 : P ≠ 0 := by
      intro h
      rw [h, zero_mul] at hqPR
      omega
    have hP1 : P ≠ 1 := by
      intro h
      rw [h, one_mul] at hqPR
      have hpR : p ∣ R := hqPR ▸ hpq
      exact hpb (hp.dvd_of_dvd_pow (hpR.trans hRb))
    exact (Nat.two_le_iff P).mpr ⟨hP0, hP1⟩
  rcases Nat.lt_or_ge R 2 with hR1 | hR2
  · have hR : R = 1 := by
      have : 0 < R := Nat.pos_of_dvd_of_pos hRq (by omega)
      omega
    rw [hR, mul_one] at hqPR
    have hcq : Nat.Coprime q b := by rw [hqPR]; exact hcop
    exact independentCoprimeStatement q b hq hb hcq
  · obtain ⟨x, hx0, hx1, hxb, hxq⟩ :=
      Gen4.exists_real_klb_not_klq (gen4_good hqPR hP2 hR2 hb hcop hRb)
    exact ⟨x, hx0, hx1, (indep_klReal_iff b x).mpr hxb,
      fun h => hxq ((indep_klReal_iff q x).mp h)⟩

/-- The radical criterion for partial computable strategies. -/
theorem independentRadicalStatementPartial : IndependentRadicalStatementPartial := by
  intro q b _ _ hq hb hp
  obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentRadicalStatement q b hq hb hp
  exact ⟨x, hx0, hx1, (partialTotalRealStatement b hb x).mpr hxb,
    fun h => hxq ((partialTotalRealStatement q hq x).mp h)⟩

/-- **An implication between bases needs every prime of `q` to divide `b`.** -/
theorem inclusionRadicalStatement : InclusionRadicalStatement := by
  intro q b _ _ hq hb himp p hp hpq
  by_contra hpb
  obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentRadicalStatement q b hq hb ⟨p, hp, hpq, hpb⟩
  exact hxq (himp x hx0 hx1 hxb)

/-- **Incomparability** when each base has a prime factor not dividing the other. -/
theorem incomparableRadicalStatement : IncomparableRadicalStatement := by
  intro q b _ _ hq hb hqb hbq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentRadicalStatement q b hq hb hqb
    exact hxq (h x hx0 hx1 hxb)
  · obtain ⟨x, hx0, hx1, hxq, hxb⟩ := independentRadicalStatement b q hb hq hbq
    exact hxb (h x hx0 hx1 hxq)

/-- The radical criterion contains the coprime theorem. -/
theorem independentCoprimeStatement_of_radical (h : IndependentRadicalStatement) :
    IndependentCoprimeStatement := by
  intro q b _ _ hq hb hcop
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  refine h q b hq hb ⟨p, hp, hpq, fun hpb => ?_⟩
  have := Nat.Coprime.eq_one_of_dvd (hcop.coprime_dvd_left hpq) hpb
  exact hp.one_lt.ne' this

/-- **Bases 6 and 10 are incomparable.** -/
theorem kl6_kl10_incomparable :
    ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 6 x → KLReal 10 x) ∧
      ¬(∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 10 x → KLReal 6 x) :=
  incomparableRadicalStatement 10 6 (by norm_num) (by norm_num)
    ⟨5, by norm_num, by norm_num, by norm_num⟩ ⟨3, by norm_num, by norm_num, by norm_num⟩

end KLBase.Independent
