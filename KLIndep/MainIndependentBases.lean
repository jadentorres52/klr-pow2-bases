module

public import KLBase.StatementIndependentBases
public import KLIndep.Main
public import KLIndep.Corollaries
public import KLIndep.MainRadical
public import KLIndep.WG.Separation
public import KLIndep.WG.Exists

/-!
# Proofs of the statements of `KLBase/StatementIndependentBases.lean`

For multiplicatively independent `b, q ≥ 2`: if some prime of `q` does not divide `b`, this is the
radical criterion (`independentRadicalStatement`); otherwise `KLIndep.WG.goodG_of` gives the data
of `KLIndep.WG` (`b^α = U q^γ` with `U ≥ 2`, …) and `KLIndep.WG.exists_real_klb_not_klq` the real.
For dependent bases, `b = r^a` and `q = r^c` (`Nat.exists_eq_pow_of_pow_eq_pow`); the implication
holds when `a ∣ c` (`klReal_pow_of_klReal`) and fails otherwise (`freeCorollaryStatement`).
-/

@[expose] public section

namespace KLIndep.WG

/-- **KL randomness in base `b` does not imply KL randomness in base `q`** (reals), for every pair
with data `GoodG q b`. -/
theorem exists_real_klb_not_klq {q b : ℕ} (H : GoodG q b) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b (by have := two_le_b H; omega) x ∧
      ¬ KLReal q (by have := two_le_q H; omega) x := by
  have hq := two_le_q H
  have hb := two_le_b H
  haveI : Fact (GoodG q b) := ⟨H⟩
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  haveI : Fact b.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  haveI : Fact (b.minFac ∣ b) := ⟨Nat.minFac_dvd b⟩
  obtain ⟨X, hX, hnY⟩ := exists_klb_not_klq (q := q) (b := b) b.minFac
  have hnot := Gen4.notEventuallyTop_of_klRandom hb hX
  obtain ⟨hx0, hx1⟩ := realOf_memB hb hnot
  refine ⟨realOf b X, hx0, hx1, ?_, hnY⟩
  unfold KLReal
  rw [expansion_realOf (b := b) hb X hnot]
  exact hX

end KLIndep.WG

namespace KLBase.Independent

open KLIndep

/-- Multiplicatively dependent bases are powers of a common root. -/
theorem common_root {b q m n : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (hn : 1 ≤ n) (h : b ^ m = q ^ n) :
    ∃ r a c, 2 ≤ r ∧ 1 ≤ a ∧ 1 ≤ c ∧ b = r ^ a ∧ q = r ^ c := by
  obtain ⟨r, hr1, hr2⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega)) h
  have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ (by omega)
  have ha : 1 ≤ n / Nat.gcd m n :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right m n)) hg
  have hc : 1 ≤ m / Nat.gcd m n :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left m n)) hg
  refine ⟨r, n / Nat.gcd m n, m / Nat.gcd m n, ?_, ha, hc, hr1, hr2⟩
  by_contra hlt
  have : r = 0 ∨ r = 1 := by omega
  rcases this with rfl | rfl
  · rw [zero_pow (by omega)] at hr1; omega
  · rw [one_pow] at hr1; omega

/-- **Multiplicatively independent bases.** -/
theorem independentBasesStatement : IndependentBasesStatement := by
  intro q b _ _ hq hb hind
  by_cases hrad : ∃ p, p.Prime ∧ p ∣ q ∧ ¬p ∣ b
  · exact independentRadicalStatement q b hq hb hrad
  · push Not at hrad
    obtain ⟨x, hx0, hx1, hxb, hxq⟩ := WG.exists_real_klb_not_klq (WG.goodG_of hq hb hrad hind)
    exact ⟨x, hx0, hx1, (indep_klReal_iff b x).mpr hxb,
      fun h => hxq ((indep_klReal_iff q x).mp h)⟩

/-- Multiplicatively independent bases, for partial computable strategies. -/
theorem independentBasesStatementPartial : IndependentBasesStatementPartial := by
  intro q b _ _ hq hb hind
  obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentBasesStatement q b hq hb hind
  exact ⟨x, hx0, hx1, (partialTotalRealStatement b hb x).mpr hxb,
    fun h => hxq ((partialTotalRealStatement q hq x).mp h)⟩

/-- **Incomparability of multiplicatively independent bases.** -/
theorem incomparableIndependentStatement : IncomparableIndependentStatement := by
  intro q b _ _ hq hb hind
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentBasesStatement q b hq hb hind
    exact hxq (h x hx0 hx1 hxb)
  · obtain ⟨x, hx0, hx1, hxq, hxb⟩ := independentBasesStatement b q hb hq
      (fun m n hm hn hmn => hind n m hn hm hmn.symm)
    exact hxb (h x hx0 hx1 hxq)

/-- **Characterization of the implications between bases.** -/
theorem inclusionCharacterizationStatement : InclusionCharacterizationStatement := by
  intro q b _ _ hq hb
  constructor
  · intro hinc
    by_cases hdep : ∃ m n, 1 ≤ m ∧ 1 ≤ n ∧ b ^ m = q ^ n
    · obtain ⟨m, n, hm, hn, hmn⟩ := hdep
      obtain ⟨r, a, c, hr, ha, hc, rfl, rfl⟩ := common_root hb hm hn hmn
      by_cases hac : a ∣ c
      · obtain ⟨k, rfl⟩ := hac
        refine ⟨k, ?_, by rw [pow_mul]⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hc
        · exact hk
      · exfalso
        haveI : NeZero r := ⟨by omega⟩
        exact freeCorollaryStatement r a c hr ha hc hac (r ^ c) ⟨hinc, fun x _ _ h => h⟩
    · push Not at hdep
      obtain ⟨x, hx0, hx1, hxb, hxq⟩ := independentBasesStatement q b hq hb hdep
      exact absurd (hinc x hx0 hx1 hxb) hxq
  · rintro ⟨k, hk, rfl⟩ x _ _ hx
    exact klReal_pow_of_klReal b k hk x hx

/-- The characterization for partial computable strategies. -/
theorem inclusionCharacterizationStatementPartial : InclusionCharacterizationStatementPartial := by
  intro q b _ _ hq hb
  rw [← inclusionCharacterizationStatement q b hq hb]
  constructor
  · intro h x hx0 hx1 hx
    exact (partialTotalRealStatement q hq x).mp (h x hx0 hx1 ((partialTotalRealStatement b hb x).mpr hx))
  · intro h x hx0 hx1 hx
    exact (partialTotalRealStatement q hq x).mpr (h x hx0 hx1 ((partialTotalRealStatement b hb x).mp hx))

end KLBase.Independent
