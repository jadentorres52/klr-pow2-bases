module

public import KLIndep.FreeCorollary
public import KLIndep.Agreement
public import KLBase.Audit
public import Mathlib.Data.Rat.Floor

/-!
# Computable reals are KL random in no base (audit)

The base-`b` expansion of a computable real is a computable sequence:

* for `x < 0` all digits are `0`;
* if `b^(n+1) x` is a natural number for some `n` (a `b`-adic rational), the digits are
  eventually `0`;
* otherwise digit `n` is found by searching for a precision `k` at which the rational
  approximations `b^(n+1) (r_k ∓ 2⁻ᵏ)` have the same integer part; the search halts because
  `b^(n+1) x` is not an integer.

A computable sequence is not KL random over an alphabet with at least two letters
(`KLGen.general_not_klRandom_of_computable`).
-/

@[expose] public section

namespace KLIndep.ComputableReals

open KLBase Klr.RationalComputability

/-- `⌊q⌋₊` for a rational, computed from its numerator and denominator. -/
def natFloorQ (q : ℚ) : ℕ := q.num.toNat / q.den

theorem natFloorQ_eq (q : ℚ) : natFloorQ q = ⌊(q : ℝ)⌋₊ := by
  rw [← Int.floor_toNat, Rat.floor_cast, Rat.floor_def']
  unfold natFloorQ
  have hd : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  rcases le_or_gt 0 q.num with h | h
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h
    rw [hm, Int.toNat_natCast, ← Int.natCast_ediv, Int.toNat_natCast]
  · rw [Int.toNat_of_nonpos h.le, Nat.zero_div]
    exact (Int.toNat_of_nonpos (Int.ediv_neg_of_neg_of_pos h hd).le).symm

theorem primrec_natFloorQ : Primrec natFloorQ := by
  have h1 : Primrec (fun q : ℚ => q.num.toNat) :=
    (primrec_positivePart.comp primrec_rat_num).of_eq fun q => by
      generalize q.num = z
      cases z <;> rfl
  exact Primrec.nat_div.comp h1 primrec_rat_den

/-- The lower estimate of `b^(n+1) x` from the approximation at precision `k`. -/
def lo (b : ℕ) (r : ℕ → ℚ) (n k : ℕ) : ℚ := (b : ℚ) ^ (n + 1) * (r k - ((2 : ℚ) ^ k)⁻¹)

/-- The upper estimate of `b^(n+1) x` from the approximation at precision `k`. -/
def hi (b : ℕ) (r : ℕ → ℚ) (n k : ℕ) : ℚ := (b : ℚ) ^ (n + 1) * (r k + ((2 : ℚ) ^ k)⁻¹)

/-- Precision `k` decides digit `n`: both estimates have the same integer part. -/
def Good (b : ℕ) (r : ℕ → ℚ) (n k : ℕ) : Prop := natFloorQ (lo b r n k) = natFloorQ (hi b r n k)

instance (b : ℕ) (r : ℕ → ℚ) : DecidableRel (Good b r) := fun n k =>
  inferInstanceAs (Decidable (natFloorQ (lo b r n k) = natFloorQ (hi b r n k)))

theorem computable_lo_hi (b : ℕ) {r : ℕ → ℚ} (hr : Computable r) :
    Computable (fun p : ℕ × ℕ => lo b r p.1 p.2) ∧
      Computable (fun p : ℕ × ℕ => hi b r p.1 p.2) := by
  have hB : Computable (fun p : ℕ × ℕ => (b : ℚ) ^ (p.1 + 1)) :=
    (computable_natPow_rat b).comp (Computable.succ.comp Computable.fst)
  have hR : Computable (fun p : ℕ × ℕ => r p.2) := hr.comp Computable.snd
  have hE : Computable (fun p : ℕ × ℕ => ((2 : ℚ) ^ p.2)⁻¹) :=
    primrec_rat_inv.to_comp.comp ((computable_natPow_rat 2).comp Computable.snd)
  constructor
  · exact primrec_rat_mul.to_comp.comp hB (primrec_rat_sub.to_comp.comp hR hE)
  · exact primrec_rat_mul.to_comp.comp hB (primrec_rat_add.to_comp.comp hR hE)

theorem computablePred_good (b : ℕ) {r : ℕ → ℚ} (hr : Computable r) :
    ComputablePred (fun p : ℕ × ℕ => Good b r p.1 p.2) := by
  obtain ⟨hlo, hhi⟩ := computable_lo_hi b hr
  refine ⟨inferInstance, ?_⟩
  have h := Primrec.eq.decide.to_comp.comp (primrec_natFloorQ.to_comp.comp hlo)
    (primrec_natFloorQ.to_comp.comp hhi)
  exact h.of_eq fun p => rfl

section

variable {b : ℕ} {r : ℕ → ℚ} {x : ℝ}

theorem lo_le (hb : 0 < b) (hrx : ∀ n, |(r n : ℝ) - x| ≤ (1 / 2 : ℝ) ^ n) (n k : ℕ) :
    ((lo b r n k : ℚ) : ℝ) ≤ (b : ℝ) ^ (n + 1) * x := by
  have hk := hrx k
  have hB : (0 : ℝ) < (b : ℝ) ^ (n + 1) := by positivity
  simp only [lo]
  push_cast
  rw [show ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k by rw [one_div, inv_pow]]
  apply mul_le_mul_of_nonneg_left _ hB.le
  have := (abs_le.mp hk).2
  linarith

theorem le_hi (hb : 0 < b) (hrx : ∀ n, |(r n : ℝ) - x| ≤ (1 / 2 : ℝ) ^ n) (n k : ℕ) :
    (b : ℝ) ^ (n + 1) * x ≤ ((hi b r n k : ℚ) : ℝ) := by
  have hk := hrx k
  have hB : (0 : ℝ) < (b : ℝ) ^ (n + 1) := by positivity
  simp only [hi]
  push_cast
  rw [show ((2 : ℝ) ^ k)⁻¹ = (1 / 2 : ℝ) ^ k by rw [one_div, inv_pow]]
  apply mul_le_mul_of_nonneg_left _ hB.le
  have := (abs_le.mp hk).1
  linarith

/-- At a deciding precision, the lower estimate gives the integer part of `b^(n+1) x`. -/
theorem good_val (hb : 0 < b) (hrx : ∀ n, |(r n : ℝ) - x| ≤ (1 / 2 : ℝ) ^ n) {n k : ℕ}
    (h : Good b r n k) : natFloorQ (lo b r n k) = ⌊(b : ℝ) ^ (n + 1) * x⌋₊ := by
  have h1 := Nat.floor_le_floor (lo_le hb hrx n k)
  have h2 := Nat.floor_le_floor (le_hi hb hrx n k)
  unfold Good at h
  rw [natFloorQ_eq, natFloorQ_eq] at h
  rw [natFloorQ_eq]
  omega

/-- If `b^(n+1) x` is not a natural number, some precision decides digit `n`. -/
theorem exists_good (hb : 0 < b) (hrx : ∀ n, |(r n : ℝ) - x| ≤ (1 / 2 : ℝ) ^ n) (hx : 0 ≤ x)
    (n : ℕ) (hnat : ∀ N : ℕ, (b : ℝ) ^ (n + 1) * x ≠ N) : ∃ k, Good b r n k := by
  set B : ℝ := (b : ℝ) ^ (n + 1) with hBdef
  have hB : 0 < B := by positivity
  set y := B * x with hy
  have hy0 : 0 ≤ y := by positivity
  set F := ⌊y⌋₊ with hF
  have hFle : (F : ℝ) ≤ y := Nat.floor_le hy0
  have hFlt : (F : ℝ) < y := lt_of_le_of_ne hFle (fun h => hnat F h.symm)
  have hlt1 : y < F + 1 := Nat.lt_floor_add_one y
  set δ := min (y - F) (F + 1 - y) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * B) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  have hk' : 2 * B * (1 / 2 : ℝ) ^ k < δ := by
    rw [lt_div_iff₀ (by positivity)] at hk
    linarith
  have hrk := abs_le.mp (hrx k)
  have hlo : ((lo b r n k : ℚ) : ℝ) = B * ((r k : ℝ) - (1 / 2 : ℝ) ^ k) := by
    simp only [lo, hBdef]
    push_cast
    rw [one_div, inv_pow]
  have hhi : ((hi b r n k : ℚ) : ℝ) = B * ((r k : ℝ) + (1 / 2 : ℝ) ^ k) := by
    simp only [hi, hBdef]
    push_cast
    rw [one_div, inv_pow]
  have hδ1 : δ ≤ y - F := min_le_left _ _
  have hδ2 : δ ≤ F + 1 - y := min_le_right _ _
  have hlo1 : (F : ℝ) ≤ ((lo b r n k : ℚ) : ℝ) := by
    rw [hlo]
    nlinarith
  have hhi1 : ((hi b r n k : ℚ) : ℝ) < F + 1 := by
    rw [hhi]
    nlinarith
  have hl : ⌊((lo b r n k : ℚ) : ℝ)⌋₊ = F := by
    rw [Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg F : (0 : ℝ) ≤ F)])]
    constructor
    · exact hlo1
    · have := le_hi (b := b) (r := r) hb hrx n k
      have := lo_le (b := b) (r := r) hb hrx n k
      linarith
  have hh : ⌊((hi b r n k : ℚ) : ℝ)⌋₊ = F := by
    rw [Nat.floor_eq_iff (by linarith [le_hi (b := b) (r := r) hb hrx n k])]
    constructor
    · have := le_hi (b := b) (r := r) hb hrx n k
      linarith
    · exact hhi1
  exact ⟨k, by unfold Good; rw [natFloorQ_eq, natFloorQ_eq, hl, hh]⟩

end

/-- The digit map `m ↦ m mod b`. -/
theorem primrec_modFin (b : ℕ) (hb : 0 < b) :
    Primrec (fun m : ℕ => (⟨m % b, Nat.mod_lt _ hb⟩ : Fin b)) :=
  Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const b))

/-- **The base-`b` expansion of a computable real is computable.** -/
theorem computable_expansion (b : ℕ) (hb : 0 < b) {x : ℝ} (hx : Independent.ComputableReal x) :
    Computable (expansion b hb x) := by
  obtain ⟨r, hrc, hrx⟩ := hx
  have hr : Computable r := computable_rat_of_numDen hrc
  rcases lt_or_ge x 0 with hneg | hnonneg
  · apply computable_of_eventually_const _ 0 ⟨0, hb⟩
    intro n _
    apply Fin.ext
    simp only [expansion, digitNat]
    have : (b : ℝ) ^ (n + 1) * x < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    rw [Nat.floor_eq_zero.mpr (by linarith)]
    simp
  by_cases hadic : ∃ n N : ℕ, (b : ℝ) ^ (n + 1) * x = N
  · obtain ⟨n, N, hN⟩ := hadic
    apply computable_of_eventually_const _ (n + 1) ⟨0, hb⟩
    intro m hm
    apply Fin.ext
    simp only [expansion, digitNat]
    obtain ⟨j, hj⟩ : ∃ j, m - n = j + 1 := ⟨m - n - 1, by omega⟩
    have hval : (b : ℝ) ^ (m + 1) * x = ((b ^ j * N * b : ℕ) : ℝ) := by
      rw [show m + 1 = (j + 1) + (n + 1) by omega, pow_add, mul_assoc, hN]
      push_cast
      ring
    rw [hval, Nat.floor_natCast, Nat.mul_mod_left]
  · push Not at hadic
    have hex : ∀ n, ∃ k, Good b r n k := fun n =>
      exists_good hb hrx hnonneg n (hadic n)
    have hfind := Computable.find (computablePred_good b hr) hex
    obtain ⟨hlo, _⟩ := computable_lo_hi b hr
    have hval := primrec_natFloorQ.to_comp.comp (hlo.comp (Computable.id.pair hfind))
    have h := (primrec_modFin b hb).to_comp.comp hval
    refine h.of_eq fun n => ?_
    apply Fin.ext
    simp only [expansion, digitNat, id]
    rw [good_val hb hrx (Nat.find_spec (hex n))]

/-- **Audit: computable reals are KL random in no base.** -/
theorem not_klReal_of_computableReal (b : ℕ) (hb : 2 ≤ b) {x : ℝ}
    (hx : Independent.ComputableReal x) : ¬KLReal b (by omega) x :=
  KLGen.general_not_klRandom_of_computable hb (computable_expansion b (by omega) hx)

end KLIndep.ComputableReals
