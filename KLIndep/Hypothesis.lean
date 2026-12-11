module

public import KLIndep.Carry
public import KLIndep.AttackStrategy

/-!
# The attacker's hypotheses as real numbers

For `x ∈ [0, 1)` with ternary expansion `Y`, the hypothesis `h` for the blind spot `β` is the real
`realOf 3 (update Y β h)`. It is the shift `fract (x + e / 3^(β+1))` of `x` with
`e ∈ {1, 2, N - 1, N - 2}` when `h ≠ Y β` (`hyp_eq_fract`). When the attacker's finite test
`decided` succeeds, the bits it computes are the binary digits of the hypothesis
(`bitsOf_lowBin_eq`), so its satisfaction test is membership of the binary expansion in the code's
event (`sat_iff`). A hypothesis whose doubling by `2^w` is not an integer is eventually decided
(`eventually_decided`).
-/

@[expose] public section

namespace KLIndep

open KLBase KLGen KLGen.AffineCode KLIndep.Attack

variable {b : ℕ}

/-! ### Floor expansions -/

theorem prefixVal_expansion (hb : 0 < b) {x : ℝ} (hx1 : x < 1) (n : ℕ) :
    prefixVal b (expansion b hb x) n = ⌊(b : ℝ) ^ n * x⌋₊ := by
  induction n with
  | zero =>
    simp only [prefixVal, pow_zero, one_mul]
    exact (Nat.floor_eq_zero.mpr hx1).symm
  | succ n ih =>
    rw [prefixVal, ih, floor_pow_succ b hb x n]
    rfl

/-- Floor expansions do not end in top digits. -/
theorem notEventuallyTop_expansion (hb : 2 ≤ b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    NotEventuallyTop b (expansion b (by omega) x) := by
  intro n
  by_contra hcon
  push Not at hcon
  have htop : ∀ m, n ≤ m → (expansion b (by omega) x m : ℕ) = b - 1 := by
    intro m hm
    have h1 := hcon m hm
    have h2 := (expansion b (by omega) x m).isLt
    omega
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  -- the prefixes grow by top digits
  have hgrow : ∀ k, prefixVal b (expansion b (by omega) x) (n + k) + 1 =
      b ^ k * (prefixVal b (expansion b (by omega) x) n + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, prefixVal, htop (n + k) (by omega), pow_succ]
      have : 1 ≤ b := by omega
      zify [this] at ih ⊢
      nlinarith
  set P := prefixVal b (expansion b (by omega) x) n
  have hP : (P : ℝ) = ⌊(b : ℝ) ^ n * x⌋₊ := by
    exact_mod_cast prefixVal_expansion (b := b) (by omega) hx1 n
  -- `b^n x ≥ P + 1 - b^(-k)` for every `k`
  have hk : ∀ k : ℕ, (b : ℝ) ^ k * ((P : ℝ) + 1) - 1 ≤ (b : ℝ) ^ (n + k) * x := by
    intro k
    have h1 := hgrow k
    rw [prefixVal_expansion (b := b) (by omega) hx1] at h1
    have h2 := Nat.floor_le (show 0 ≤ (b : ℝ) ^ (n + k) * x by positivity)
    have h3 : ((⌊(b : ℝ) ^ (n + k) * x⌋₊ : ℕ) : ℝ) + 1 = (b : ℝ) ^ k * ((P : ℝ) + 1) := by
      exact_mod_cast h1
    linarith
  have hlt : (b : ℝ) ^ n * x < P + 1 := by
    rw [hP]
    exact Nat.lt_floor_add_one _
  obtain ⟨k, hk'⟩ := pow_unbounded_of_one_lt (1 / ((P : ℝ) + 1 - (b : ℝ) ^ n * x))
    (show (1 : ℝ) < b by exact_mod_cast hb)
  have hpos : 0 < (P : ℝ) + 1 - (b : ℝ) ^ n * x := by linarith
  have h1 := hk k
  rw [pow_add, mul_assoc] at h1
  have h2 : (b : ℝ) ^ k * ((P : ℝ) + 1 - (b : ℝ) ^ n * x) ≤ 1 := by nlinarith
  rw [div_lt_iff₀ hpos] at hk'
  linarith

/-- The real written by a floor expansion is the real itself. -/
theorem realOf_expansion (hb : 2 ≤ b) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    realOf b (expansion b (by omega) x) = x := by
  set Y := expansion b (by omega) x
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hnot := notEventuallyTop_expansion hb hx0 hx1
  have key : ∀ n : ℕ, |realOf b Y - x| ≤ 1 / (b : ℝ) ^ n := by
    intro n
    have h1 := pow_mul_realOf_tail hb Y n
    have ht0 := realOf_nonneg hb (tailSeq Y n)
    have ht1 := realOf_tail_lt_one hb hnot n
    have hP := prefixVal_expansion (b := b) (by omega) hx1 n
    have hf1 := Nat.floor_le (show 0 ≤ (b : ℝ) ^ n * x by positivity)
    have hf2 := Nat.lt_floor_add_one ((b : ℝ) ^ n * x)
    have hpos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
    have hP' : (prefixVal b Y n : ℝ) = (⌊(b : ℝ) ^ n * x⌋₊ : ℝ) := by exact_mod_cast hP
    have h2 : |(b : ℝ) ^ n * (realOf b Y - x)| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith
    have h3 : |realOf b Y - x| = |(b : ℝ) ^ n * (realOf b Y - x)| / (b : ℝ) ^ n := by
      rw [abs_mul, abs_of_pos hpos]
      field_simp
    rw [h3]
    exact div_le_div_of_nonneg_right h2 hpos.le
  by_contra hne
  have hd : 0 < |realOf b Y - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |realOf b Y - x|) hb1
  have := key n
  rw [div_lt_iff₀ hd] at hn
  rw [le_div_iff₀ (by positivity)] at this
  linarith

/-! ### Updating one digit -/

theorem realOf_update (hb : 2 ≤ b) (Y : ℕ → Fin b) (β : ℕ) (h : Fin b) :
    realOf b (Function.update Y β h) = realOf b Y + ((h : ℝ) - (Y β : ℝ)) / (b : ℝ) ^ (β + 1) := by
  have hs1 := summable_digits hb (Function.update Y β h)
  have hs2 := summable_digits hb Y
  have hdiff : realOf b (Function.update Y β h) - realOf b Y =
      ∑' n, (((Function.update Y β h n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) -
        ((Y n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) := by
    unfold realOf
    rw [hs1.tsum_sub hs2]
  have hterm : (fun n => ((Function.update Y β h n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1) -
      ((Y n : ℕ) : ℝ) / (b : ℝ) ^ (n + 1)) =
      fun n => if n = β then ((h : ℝ) - (Y β : ℝ)) / (b : ℝ) ^ (β + 1) else 0 := by
    funext n
    by_cases hn : n = β
    · subst hn; simp [sub_div]
    · simp [hn]
  rw [hterm, tsum_ite_eq] at hdiff
  linarith

/-- The four admissible shift numerators for a wrong ternary hypothesis. -/
def shiftNum (N : ℕ) (h y : ℕ) : ℕ := if y < h then h - y else N - (y - h)

theorem shiftNum_mem (N : ℕ) {h y : ℕ} (hh : h < 3) (hy : y < 3) (hne : h ≠ y) :
    shiftNum N h y = 1 ∨ shiftNum N h y = 2 ∨ shiftNum N h y = N - 1 ∨ shiftNum N h y = N - 2 := by
  unfold shiftNum
  split_ifs <;> omega

/-- **Hypotheses are shifts.** -/
theorem hyp_eq_fract {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (β : ℕ) (h : Fin 3)
    (_hne : (h : ℕ) ≠ (expansion 3 (by norm_num) x β : ℕ)) :
    realOf 3 (Function.update (expansion 3 (by norm_num) x) β h) =
      Int.fract (x + (shiftNum (3 ^ (β + 1)) h (expansion 3 (by norm_num) x β) : ℝ) /
        (3 ^ (β + 1) : ℕ)) := by
  set Y := expansion 3 (by norm_num) x
  have hnot := notEventuallyTop_expansion (b := 3) (by norm_num) hx0 hx1
  have hupd := realOf_update (b := 3) (by norm_num) Y β h
  rw [realOf_expansion (b := 3) (by norm_num) hx0 hx1] at hupd
  have hnotU : NotEventuallyTop 3 (Function.update Y β h) := by
    intro n
    obtain ⟨m, hm, hm'⟩ := hnot (n + β + 1)
    refine ⟨m, by omega, ?_⟩
    rw [Function.update_of_ne (by omega)]
    exact hm'
  have hy0 := realOf_nonneg (b := 3) (by norm_num) (Function.update Y β h)
  have hy1 : realOf 3 (Function.update Y β h) < 1 := by
    apply realOf_lt_one (by norm_num)
    obtain ⟨m, _, hm⟩ := hnotU 0
    exact ⟨m, hm⟩
  have hN : (0 : ℝ) < (3 : ℝ) ^ (β + 1) := by positivity
  have hYβ := (Y β).isLt
  have hh3 := h.isLt
  have h3le : 3 ≤ 3 ^ (β + 1) := Nat.le_self_pow (by omega) 3
  unfold shiftNum
  split_ifs with hlt
  · -- `h > Y β`: no wrap
    have key : realOf 3 (Function.update Y β h) =
        x + (((h : ℕ) - (Y β : ℕ) : ℕ) : ℝ) / ((3 ^ (β + 1) : ℕ) : ℝ) := by
      rw [hupd, Nat.cast_sub hlt.le]
      push_cast
      ring
    rw [← key, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]
  · -- `h < Y β`: wrap around once
    have hle : (h : ℕ) ≤ (Y β : ℕ) := by omega
    have key : realOf 3 (Function.update Y β h) + 1 =
        x + ((3 ^ (β + 1) - ((Y β : ℕ) - (h : ℕ)) : ℕ) : ℝ) / ((3 ^ (β + 1) : ℕ) : ℝ) := by
      rw [hupd, Nat.cast_sub (by omega), Nat.cast_sub hle]
      push_cast
      field_simp
      ring
    rw [← key, Int.fract_add_one, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]

/-! ### Decided prefixes -/

/-- The list of the first `f` digits. -/
def prefixList (Z : ℕ → Fin 3) (f : ℕ) : List ℕ := (List.range f).map (fun n => (Z n : ℕ))

theorem val3_prefixList (Z : ℕ → Fin 3) (f : ℕ) : val3 (prefixList Z f) = prefixVal 3 Z f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    simp only [prefixList, List.range_succ, List.map_append, List.map_singleton, val3,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, prefixVal]

theorem floor_pow_mul_div (hb : 0 < b) (m : ℕ) {z : ℝ} :
    ⌊(b : ℝ) ^ m * z⌋₊ / b ^ m = ⌊z⌋₊ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (b : ℝ) ^ (m + 1) * z = (b : ℝ) * ((b : ℝ) ^ m * z) := by ring
    rw [h1, show b ^ (m + 1) = b * b ^ m by ring, ← Nat.div_div_eq_div_mul, floor_mul_div b hb, ih]

theorem floor_two_pow_succ_eq (y : ℝ) {w K : ℕ} (hK : ⌊(2 : ℝ) ^ w * y⌋₊ = K)
    {j : ℕ} (hj : j < w) : ⌊(2 : ℝ) ^ (j + 1) * y⌋₊ = K / 2 ^ (w - 1 - j) := by
  rw [← hK]
  have hw : (2 : ℝ) ^ w * y = (2 : ℝ) ^ (w - 1 - j) * ((2 : ℝ) ^ (j + 1) * y) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hw]
  exact (floor_pow_mul_div (b := 2) (by norm_num) (w - 1 - j)).symm

/-- **Decided bits are binary digits.** -/
theorem bitsOf_lowBin_eq {Z : ℕ → Fin 3} (hZ : NotEventuallyTop 3 Z) (f w : ℕ)
    (hdec : decided (prefixList Z f) f w = true) :
    Attack.bitsOf w (lowBin (prefixList Z f) f w) =
      (List.range w).map (fun j => (expansion 2 (by norm_num) (realOf 3 Z) j : ℕ)) := by
  set y := realOf 3 Z
  set V := prefixVal 3 Z f
  have hV : val3 (prefixList Z f) = V := val3_prefixList Z f
  have hsplit := pow_mul_realOf_tail (b := 3) (by norm_num) Z f
  have ht0 := realOf_nonneg (b := 3) (by norm_num) (tailSeq Z f)
  have ht1 := realOf_tail_lt_one (b := 3) (by norm_num) hZ f
  set K := lowBin (prefixList Z f) f w
  have hK : K = 2 ^ w * V / 3 ^ f := by simp only [K, lowBin, hV]
  have hdec' : 2 ^ w * (V + 1) ≤ (K + 1) * 3 ^ f := by
    simp only [decided, decide_eq_true_eq, hV] at hdec
    exact hdec
  have h3f : (0 : ℝ) < (3 : ℝ) ^ f := by positivity
  have hy0 : 0 ≤ y := realOf_nonneg (b := 3) (by norm_num) Z
  have hfloor : ⌊(2 : ℝ) ^ w * y⌋₊ = K := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hyV : (3 : ℝ) ^ f * y = V + realOf 3 (tailSeq Z f) := by exact_mod_cast hsplit
    have hlow : (K : ℝ) * 3 ^ f ≤ 2 ^ w * V := by
      have : K * 3 ^ f ≤ 2 ^ w * V := by rw [hK]; exact Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hhigh : (2 : ℝ) ^ w * (V + 1) ≤ (K + 1) * 3 ^ f := by exact_mod_cast hdec'
    constructor
    · rw [← mul_le_mul_iff_of_pos_right h3f]
      calc (K : ℝ) * 3 ^ f ≤ 2 ^ w * V := hlow
        _ ≤ 2 ^ w * (V + realOf 3 (tailSeq Z f)) := by gcongr; linarith
        _ = 2 ^ w * y * 3 ^ f := by rw [← hyV]; ring
    · rw [← mul_lt_mul_iff_of_pos_right h3f]
      calc 2 ^ w * y * 3 ^ f = 2 ^ w * (V + realOf 3 (tailSeq Z f)) := by rw [← hyV]; ring
        _ < 2 ^ w * (V + 1) := by gcongr
        _ ≤ (K + 1) * 3 ^ f := hhigh
  unfold Attack.bitsOf
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [expansion, digitNat, Nat.cast_ofNat]
  rw [floor_two_pow_succ_eq y hfloor hj]

/-- **The satisfaction test** is membership of the binary expansion in the code's event. -/
theorem sat_iff {Z : ℕ → Fin 3} (hZ : NotEventuallyTop 3 Z) (c : Data) (f : ℕ)
    (hdec : decided (prefixList Z f) f (width c) = true) :
    sat c (prefixList Z f) f = true ↔
      expansion 2 (by norm_num) (realOf 3 Z) ∈ AffineCode.event 2 2 c := by
  unfold sat
  rw [bitsOf_lowBin_eq hZ f (width c) hdec, SparseSearch.mapsTo_eq_true]
  change _ ↔ (matrix 2 c).mulVecLin (FiniteStage.coordinateValues 2 (fun i : Fin (width c) => i.val)
    (expansion 2 (by norm_num) (realOf 3 Z))) = syndromeVector 2 c
  have hw : SparseSearch.wordVector (width c)
      ((List.range (width c)).map (fun j => (expansion 2 (by norm_num) (realOf 3 Z) j : ℕ))) =
      FiniteStage.coordinateValues 2 (fun i : Fin (width c) => i.val)
        (expansion 2 (by norm_num) (realOf 3 Z)) := by
    funext i
    simp [SparseSearch.wordVector, FiniteStage.coordinateValues, res, List.getD_eq_getElem?_getD]
  rw [hw]
  rfl

/-- **Eventually decided.** -/
theorem eventually_decided {Z : ℕ → Fin 3} (hZ : NotEventuallyTop 3 Z) (w : ℕ)
    (hnd : ∀ k : ℤ, (2 : ℝ) ^ w * realOf 3 Z ≠ k) :
    ∃ F, ∀ f ≥ F, decided (prefixList Z f) f w = true := by
  set y := realOf 3 Z
  set u := (2 : ℝ) ^ w * y
  have hu0 : 0 ≤ u := by have := realOf_nonneg (b := 3) (by norm_num) Z; positivity
  set d := min (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u)
  have hfl := Nat.floor_le hu0
  have hfl2 := Nat.lt_floor_add_one u
  have hne : (⌊u⌋₊ : ℝ) ≠ u := fun h => hnd ⌊u⌋₊ (by rw [← h]; simp)
  have hd : 0 < d := lt_min (by
    rcases lt_or_eq_of_le hfl with h | h
    · linarith
    · exact absurd h hne) (by linarith)
  obtain ⟨F, hF⟩ := pow_unbounded_of_one_lt ((2 : ℝ) ^ w / d) (show (1 : ℝ) < 3 by norm_num)
  refine ⟨F, fun f hf => ?_⟩
  set V := prefixVal 3 Z f
  have hV : val3 (prefixList Z f) = V := val3_prefixList Z f
  have hsplit := pow_mul_realOf_tail (b := 3) (by norm_num) Z f
  have ht0 := realOf_nonneg (b := 3) (by norm_num) (tailSeq Z f)
  have ht1 := realOf_tail_lt_one (b := 3) (by norm_num) hZ f
  have h3f : (0 : ℝ) < (3 : ℝ) ^ f := by positivity
  have hsmall : (2 : ℝ) ^ w / (3 : ℝ) ^ f < d := by
    rw [div_lt_iff₀ h3f]
    have : (3 : ℝ) ^ F ≤ (3 : ℝ) ^ f := pow_le_pow_right₀ (by norm_num) hf
    rw [div_lt_iff₀ hd] at hF
    nlinarith
  -- the cylinder `[V / 3^f, (V + 1) / 3^f)` contains `y`
  have hyV : (3 : ℝ) ^ f * y = V + realOf 3 (tailSeq Z f) := by exact_mod_cast hsplit
  have hlo : (2 : ℝ) ^ w * V / 3 ^ f ≤ u := by
    rw [div_le_iff₀ h3f]
    calc (2 : ℝ) ^ w * V ≤ 2 ^ w * (V + realOf 3 (tailSeq Z f)) := by gcongr; linarith
      _ = u * 3 ^ f := by rw [← hyV]; ring
  have hhi : u < (2 : ℝ) ^ w * (V + 1) / 3 ^ f := by
    rw [lt_div_iff₀ h3f]
    calc u * 3 ^ f = 2 ^ w * (V + realOf 3 (tailSeq Z f)) := by rw [← hyV]; ring
      _ < 2 ^ w * (V + 1) := by gcongr
  have hlen : (2 : ℝ) ^ w * (V + 1) / 3 ^ f - (2 : ℝ) ^ w * V / 3 ^ f = (2 : ℝ) ^ w / 3 ^ f := by
    field_simp; ring
  -- both ends lie strictly between the integers around `u`
  have hlo' : (⌊u⌋₊ : ℝ) ≤ (2 : ℝ) ^ w * V / 3 ^ f := by
    have : u - d ≥ ⌊u⌋₊ := by have := min_le_left (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u); linarith
    linarith
  have hhi' : (2 : ℝ) ^ w * (V + 1) / 3 ^ f ≤ (⌊u⌋₊ : ℝ) + 1 := by
    have : u + d ≤ ⌊u⌋₊ + 1 := by
      have := min_le_right (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u); linarith
    linarith
  have hK : lowBin (prefixList Z f) f w = ⌊u⌋₊ := by
    simp only [lowBin, hV]
    set K := 2 ^ w * V / 3 ^ f
    have hK1 : K * 3 ^ f ≤ 2 ^ w * V := Nat.div_mul_le_self _ _
    have hK2 : 2 ^ w * V < (K + 1) * 3 ^ f := by
      have := Nat.lt_div_mul_add (a := 2 ^ w * V) (show 0 < 3 ^ f by positivity)
      rw [Nat.add_mul, one_mul]
      exact this
    have hK1' : (K : ℝ) ≤ (2 : ℝ) ^ w * V / 3 ^ f := by
      rw [le_div_iff₀ h3f]; exact_mod_cast hK1
    have hK2' : (2 : ℝ) ^ w * V / 3 ^ f < K + 1 := by
      rw [div_lt_iff₀ h3f]; exact_mod_cast hK2
    apply le_antisymm
    · apply Nat.le_floor
      linarith
    · have : (⌊u⌋₊ : ℝ) < K + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  simp only [decided, decide_eq_true_eq, hV, hK]
  have : ((2 ^ w * (V + 1) : ℕ) : ℝ) ≤ ((⌊u⌋₊ + 1) * 3 ^ f : ℕ) := by
    push_cast
    rw [div_le_iff₀ h3f] at hhi'
    linarith
  exact_mod_cast this

end KLIndep
