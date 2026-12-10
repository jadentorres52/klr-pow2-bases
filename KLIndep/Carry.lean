module

public import KLIndep.Real

/-!
# Digits of a shifted real: carries and their coupling with a finite window

For a digit sequence `X` (base `b`, not ending in top digits), the real `x = realOf b X` and a
shift `δ = e / N` with `e < N`, the real `y = fract (x + δ)` has base-`b` digits
`digit_s y = (X s + ⌊b^(s+1) e / N⌋ + κ_s) mod b`, where the carry `κ_s ∈ {0, 1}` is
`[N - F_s ≤ N · tail_s]`, with `F_s = b^(s+1) e mod N` and `tail_s` the real written by the digits
after `s` (`shifted_digit`).

The carry is compared with the computable carry `κ′_s` of the first `g` digits after `s`, whose
value is `D = prefixVal (tail) g` (`carry_coupling`): the two can only differ when
`D · N < (N - F_s) · b^g < (D + 1) · N`, which pins `D` to a single value.
-/

@[expose] public section

namespace KLIndep

variable {b : ℕ} (hb : 2 ≤ b)

include hb

/-- The tail of a digit sequence after the first `n` digits. -/
def tailSeq (X : ℕ → Fin b) (n : ℕ) : ℕ → Fin b := fun k => X (k + n)

omit hb in
theorem notEventuallyTop_tail {X : ℕ → Fin b} (hX : NotEventuallyTop b X) (n : ℕ) :
    NotEventuallyTop b (tailSeq X n) := by
  intro m
  obtain ⟨k, hk, hk'⟩ := hX (m + n)
  exact ⟨k - n, by omega, by simp only [tailSeq]; rwa [Nat.sub_add_cancel (by omega)]⟩

theorem realOf_tail_lt_one {X : ℕ → Fin b} (hX : NotEventuallyTop b X) (n : ℕ) :
    realOf b (tailSeq X n) < 1 := by
  apply realOf_lt_one hb
  obtain ⟨m, _, hm⟩ := notEventuallyTop_tail hX n 0
  exact ⟨m, hm⟩

/-- `b^n x = prefixVal X n + tail`. -/
theorem pow_mul_realOf_tail (X : ℕ → Fin b) (n : ℕ) :
    (b : ℝ) ^ n * realOf b X = (prefixVal b X n : ℝ) + realOf b (tailSeq X n) :=
  pow_mul_realOf hb X n

theorem floor_pow_mul_realOf {X : ℕ → Fin b} (hX : NotEventuallyTop b X) (n : ℕ) :
    ⌊(b : ℝ) ^ n * realOf b X⌋₊ = prefixVal b X n := by
  rw [pow_mul_realOf_tail hb, Nat.floor_eq_iff
    (by have := realOf_nonneg hb (tailSeq X n); positivity)]
  have h0 := realOf_nonneg hb (tailSeq X n)
  have h1 := realOf_tail_lt_one hb hX n
  constructor <;> linarith

omit hb in
theorem tailSeq_tailSeq (X : ℕ → Fin b) (m n : ℕ) :
    tailSeq (tailSeq X m) n = tailSeq X (n + m) := by
  funext k
  simp only [tailSeq, add_assoc]

/-- The carry into position `s` when adding `e / N`. -/
def CarryReal (X : ℕ → Fin b) (N e s : ℕ) : Prop :=
  ((N : ℝ) - ((b ^ (s + 1) * e % N : ℕ) : ℝ)) ≤ realOf b (tailSeq X (s + 1)) * N

/-- The computable carry from the first `g` digits after `s`. -/
def carryWindow (X : ℕ → Fin b) (N e s g : ℕ) : Prop :=
  (b ^ g * N ≤ prefixVal b (tailSeq X (s + 1)) g * N + (b ^ (s + 1) * e % N) * b ^ g)

instance (X : ℕ → Fin b) (N e s g : ℕ) : Decidable (carryWindow X N e s g) :=
  inferInstanceAs (Decidable (_ ≤ _))

open Classical in
/-- The digit of the shifted real. -/
theorem shifted_digit {X : ℕ → Fin b} (hX : NotEventuallyTop b X) {N e : ℕ} (hN : 0 < N)
    (he : e < N) (s : ℕ) :
    (expansion b (by omega) (Int.fract (realOf b X + (e : ℝ) / N)) s : ℕ) =
      ((X s : ℕ) + b ^ (s + 1) * e / N + (if CarryReal X N e s then 1 else 0)) % b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set x := realOf b X with hxdef
  set M := s + 1 with hM
  set P := prefixVal b X M with hP
  set u := realOf b (tailSeq X M) with hu
  set Q := b ^ M * e / N with hQ
  set F := b ^ M * e % N with hF
  have hu0 : 0 ≤ u := realOf_nonneg hb _
  have hu1 : u < 1 := realOf_tail_lt_one hb hX M
  have hFN : F < N := Nat.mod_lt _ hN
  have hsplit : (b : ℝ) ^ M * x = P + u := pow_mul_realOf_tail hb X M
  have hdelta : (b : ℝ) ^ M * ((e : ℝ) / N) = Q + (F : ℝ) / N := by
    have h := Nat.div_add_mod (b ^ M * e) N
    have h' : ((b ^ M * e : ℕ) : ℝ) = N * Q + F := by exact_mod_cast h.symm
    have h'' : (b : ℝ) ^ M * ((e : ℝ) / N) = ((b ^ M * e : ℕ) : ℝ) / N := by push_cast; ring
    rw [h'', h', add_div, mul_div_cancel_left₀ _ hN0.ne']
  have hx0 : 0 ≤ x := realOf_nonneg hb X
  have hx1 : x < 1 := by
    apply realOf_lt_one hb
    obtain ⟨m, _, hm⟩ := hX 0
    exact ⟨m, hm⟩
  have hd0 : 0 ≤ (e : ℝ) / N := by positivity
  have hd1 : (e : ℝ) / N < 1 := by
    rw [div_lt_one hN0]
    exact_mod_cast he
  -- the integer part of `x + δ` is `0` or `1`
  obtain ⟨k, hk, hfract⟩ : ∃ k : ℕ, k ≤ 1 ∧ Int.fract (x + (e : ℝ) / N) = x + (e : ℝ) / N - k := by
    by_cases h1 : x + (e : ℝ) / N < 1
    · refine ⟨0, by omega, ?_⟩
      rw [Int.fract_eq_self.mpr ⟨by positivity, h1⟩]
      simp
    · refine ⟨1, le_rfl, ?_⟩
      rw [Int.fract_eq_iff]
      refine ⟨by push Not at h1; push_cast; linarith, by push_cast; linarith, 1, by push_cast; ring⟩
  set κ : ℕ := if CarryReal X N e s then 1 else 0 with hκ
  have hscaled : (b : ℝ) ^ M * Int.fract (x + (e : ℝ) / N) =
      ((P + Q + κ : ℕ) : ℝ) - (k * b ^ M : ℕ) + ((u + F / N) - κ) := by
    rw [hfract, mul_sub, mul_add, hsplit, hdelta]
    push_cast
    ring
  have hrange : 0 ≤ (u + F / N) - κ ∧ (u + F / N) - κ < 1 := by
    have hF0 : (0 : ℝ) ≤ F / N := by positivity
    have hF1 : (F : ℝ) / N < 1 := by
      rw [div_lt_one hN0]
      exact_mod_cast hFN
    by_cases hc : CarryReal X N e s
    · have hc' : ((N : ℝ) - F) ≤ u * N := hc
      have : (1 : ℝ) ≤ u + F / N := by
        rw [← sub_nonneg]
        have : u + F / N - 1 = (u * N - (N - F)) / N := by field_simp; ring
        rw [this]
        apply div_nonneg _ hN0.le
        linarith
      simp only [hκ, hc, ite_true, Nat.cast_one]
      constructor <;> linarith
    · have hc' : ¬ ((N : ℝ) - F) ≤ u * N := hc
      push Not at hc'
      have : u + F / N < 1 := by
        have : u + F / N - 1 = (u * N - (N - F)) / N := by field_simp; ring
        have h2 : (u * N - (N - F)) / N < 0 := div_neg_of_neg_of_pos (by linarith) hN0
        linarith
      simp only [hκ, hc, ite_false, Nat.cast_zero, sub_zero]
      constructor <;> linarith
  have hle : k * b ^ M ≤ P + Q + κ := by
    have hy0 : 0 ≤ (b : ℝ) ^ M * Int.fract (x + (e : ℝ) / N) :=
      mul_nonneg (by positivity) (Int.fract_nonneg _)
    rw [hscaled] at hy0
    have : ((k * b ^ M : ℕ) : ℝ) < ((P + Q + κ : ℕ) : ℝ) + 1 := by linarith [hrange.2]
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hfloor : ⌊(b : ℝ) ^ M * Int.fract (x + (e : ℝ) / N)⌋₊ = P + Q + κ - k * b ^ M := by
    rw [hscaled, Nat.floor_eq_iff (by
      have : ((k * b ^ M : ℕ) : ℝ) ≤ ((P + Q + κ : ℕ) : ℝ) := by exact_mod_cast hle
      linarith [hrange.1])]
    push_cast [hle]
    constructor <;> linarith [hrange.1, hrange.2]
  simp only [expansion, digitNat]
  rw [← hM, hfloor]
  have hPs : P = b * prefixVal b X s + X s := rfl
  have hmod : (P + Q + κ - k * b ^ M) % b = (X s + Q + κ) % b := by
    have hbM : k * b ^ M = b * (k * b ^ s) := by rw [hM, pow_succ]; ring
    rw [hbM] at hle ⊢
    rw [Nat.sub_mul_mod hle,
      show P + Q + κ = ((X s : ℕ) + Q + κ) + b * prefixVal b X s by rw [hPs]; ring,
      Nat.add_mul_mod_self_left]
  rw [hmod]

/-- **Coupling.** The real carry and the window carry agree unless the window value is the single
value `D` with `D · N < (N - F) · b^g < (D + 1) · N`. -/
theorem carry_coupling {X : ℕ → Fin b} (hX : NotEventuallyTop b X) {N e : ℕ} (hN : 0 < N)
    (s g : ℕ) :
    (CarryReal X N e s ↔ carryWindow X N e s g) ∨
      (prefixVal b (tailSeq X (s + 1)) g * N < (N - b ^ (s + 1) * e % N) * b ^ g ∧
        (N - b ^ (s + 1) * e % N) * b ^ g < (prefixVal b (tailSeq X (s + 1)) g + 1) * N) := by
  set F := b ^ (s + 1) * e % N with hF
  set D := prefixVal b (tailSeq X (s + 1)) g with hD
  set u := realOf b (tailSeq X (s + 1)) with hu
  have hFN : F < N := Nat.mod_lt _ hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hg0 : (0 : ℝ) < (b : ℝ) ^ g := by positivity
  have hsplit : (b : ℝ) ^ g * u = D + realOf b (tailSeq X (g + (s + 1))) := by
    rw [hu, pow_mul_realOf_tail hb, tailSeq_tailSeq]
  have ht0 := realOf_nonneg hb (tailSeq X (g + (s + 1)))
  have ht1 := realOf_tail_lt_one hb hX (g + (s + 1))
  have hwin : carryWindow X N e s g ↔ (N - F) * b ^ g ≤ D * N := by
    unfold carryWindow
    rw [← hF, ← hD]
    constructor
    · intro h
      have : (N - F) * b ^ g + F * b ^ g = N * b ^ g := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hFN.le]
      nlinarith
    · intro h
      have : (N - F) * b ^ g + F * b ^ g = N * b ^ g := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hFN.le]
      nlinarith
  have hcar : CarryReal X N e s ↔ ((N : ℝ) - F) ≤ u * N := Iff.rfl
  have hcast : ((N - F : ℕ) : ℝ) = (N : ℝ) - F := by rw [Nat.cast_sub hFN.le]
  by_cases hw : carryWindow X N e s g
  · left
    refine ⟨fun _ => hw, fun _ => ?_⟩
    rw [hcar]
    have h := (hwin.mp hw)
    have h' : ((N - F : ℕ) : ℝ) * (b : ℝ) ^ g ≤ (D : ℝ) * N := by exact_mod_cast h
    rw [hcast] at h'
    have : (D : ℝ) ≤ (b : ℝ) ^ g * u := by rw [hsplit]; linarith
    have h3 : ((N : ℝ) - F) * (b : ℝ) ^ g ≤ u * N * (b : ℝ) ^ g := by nlinarith
    exact le_of_mul_le_mul_right h3 hg0
  · by_cases hc : CarryReal X N e s
    · right
      have hlt : D * N < (N - F) * b ^ g := by
        by_contra h
        exact hw (hwin.mpr (not_lt.mp h))
      refine ⟨hlt, ?_⟩
      have hc' : ((N : ℝ) - F) ≤ u * N := hc
      have h2 : ((N : ℝ) - F) * (b : ℝ) ^ g ≤ (b : ℝ) ^ g * u * N := by nlinarith
      rw [hsplit] at h2
      have h3 : ((N : ℝ) - F) * (b : ℝ) ^ g < ((D : ℝ) + 1) * N := by nlinarith
      rw [← hcast] at h3
      exact_mod_cast h3
    · left
      exact ⟨fun h => absurd h hc, fun h => absurd h hw⟩

end KLIndep
