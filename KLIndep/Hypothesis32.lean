module

public import KLIndep.Hypothesis
public import KLIndep.AttackStrategy32

/-!
# The binary attacker's hypotheses as real numbers

The mirror image of `KLIndep.Hypothesis`: for `x ∈ [0, 1)` with binary expansion `Y`, the
hypothesis `h` for the blind spot `β` is `realOf 2 (update Y β h)`, the shift
`fract (x + e / 2^(β+1))` with `e ∈ {1, N - 1}` when `h ≠ Y β`. Decided binary prefixes give the
ternary digits of the hypothesis.
-/

@[expose] public section

namespace KLIndep

open KLBase KLGen KLGen.AffineCode

theorem shiftNum_mem2 (N : ℕ) {h y : ℕ} (hh : h < 2) (hy : y < 2) (hne : h ≠ y) :
    shiftNum N h y = 1 ∨ shiftNum N h y = N - 1 := by
  unfold shiftNum
  split_ifs <;> omega

/-- **Hypotheses are shifts.** -/
theorem hyp_eq_fract2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (β : ℕ) (h : Fin 2)
    (_hne : (h : ℕ) ≠ (expansion 2 (by norm_num) x β : ℕ)) :
    realOf 2 (Function.update (expansion 2 (by norm_num) x) β h) =
      Int.fract (x + (shiftNum (2 ^ (β + 1)) h (expansion 2 (by norm_num) x β) : ℝ) /
        (2 ^ (β + 1) : ℕ)) := by
  set Y := expansion 2 (by norm_num) x
  have hnot := notEventuallyTop_expansion (b := 2) (by norm_num) hx0 hx1
  have hupd := realOf_update (b := 2) (by norm_num) Y β h
  rw [realOf_expansion (b := 2) (by norm_num) hx0 hx1] at hupd
  have hnotU : NotEventuallyTop 2 (Function.update Y β h) := by
    intro n
    obtain ⟨m, hm, hm'⟩ := hnot (n + β + 1)
    refine ⟨m, by omega, ?_⟩
    rw [Function.update_of_ne (by omega)]
    exact hm'
  have hy0 := realOf_nonneg (b := 2) (by norm_num) (Function.update Y β h)
  have hy1 : realOf 2 (Function.update Y β h) < 1 := by
    apply realOf_lt_one (by norm_num)
    obtain ⟨m, _, hm⟩ := hnotU 0
    exact ⟨m, hm⟩
  have hN : (0 : ℝ) < (2 : ℝ) ^ (β + 1) := by positivity
  have hYβ := (Y β).isLt
  have hh3 := h.isLt
  have h3le : 2 ≤ 2 ^ (β + 1) := Nat.le_self_pow (by omega) 2
  unfold shiftNum
  split_ifs with hlt
  · -- `h > Y β`: no wrap
    have key : realOf 2 (Function.update Y β h) =
        x + (((h : ℕ) - (Y β : ℕ) : ℕ) : ℝ) / ((2 ^ (β + 1) : ℕ) : ℝ) := by
      rw [hupd, Nat.cast_sub hlt.le]
      push_cast
      ring
    rw [← key, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]
  · -- `h < Y β`: wrap around once
    have hle : (h : ℕ) ≤ (Y β : ℕ) := by omega
    have key : realOf 2 (Function.update Y β h) + 1 =
        x + ((2 ^ (β + 1) - ((Y β : ℕ) - (h : ℕ)) : ℕ) : ℝ) / ((2 ^ (β + 1) : ℕ) : ℝ) := by
      rw [hupd, Nat.cast_sub (by omega), Nat.cast_sub hle]
      push_cast
      field_simp
      ring
    rw [← key, Int.fract_add_one, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]

/-! ### Decided prefixes -/

/-- The list of the first `f` digits. -/
def prefixList2 (Z : ℕ → Fin 2) (f : ℕ) : List ℕ := (List.range f).map (fun n => (Z n : ℕ))

theorem val2_prefixList2 (Z : ℕ → Fin 2) (f : ℕ) :
    Attack32.val2 (prefixList2 Z f) = prefixVal 2 Z f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    simp only [prefixList2, List.range_succ, List.map_append, List.map_singleton, Attack32.val2,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, prefixVal]

theorem floor_three_pow_succ_eq (y : ℝ) {w K : ℕ} (hK : ⌊(3 : ℝ) ^ w * y⌋₊ = K)
    {j : ℕ} (hj : j < w) : ⌊(3 : ℝ) ^ (j + 1) * y⌋₊ = K / 3 ^ (w - 1 - j) := by
  rw [← hK]
  have hw : (3 : ℝ) ^ w * y = (3 : ℝ) ^ (w - 1 - j) * ((3 : ℝ) ^ (j + 1) * y) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hw]
  exact (floor_pow_mul_div (b := 3) (by norm_num) (w - 1 - j)).symm

/-- **Decided bits are binary digits.** -/
theorem tritsOf_lowTer_eq {Z : ℕ → Fin 2} (hZ : NotEventuallyTop 2 Z) (f w : ℕ)
    (hdec : Attack32.decided (prefixList2 Z f) f w = true) :
    Attack32.tritsOf w (Attack32.lowTer (prefixList2 Z f) f w) =
      (List.range w).map (fun j => (expansion 3 (by norm_num) (realOf 2 Z) j : ℕ)) := by
  set y := realOf 2 Z
  set V := prefixVal 2 Z f
  have hV : Attack32.val2 (prefixList2 Z f) = V := val2_prefixList2 Z f
  have hsplit := pow_mul_realOf_tail (b := 2) (by norm_num) Z f
  have ht0 := realOf_nonneg (b := 2) (by norm_num) (tailSeq Z f)
  have ht1 := realOf_tail_lt_one (b := 2) (by norm_num) hZ f
  set K := Attack32.lowTer (prefixList2 Z f) f w
  have hK : K = 3 ^ w * V / 2 ^ f := by simp only [K, Attack32.lowTer, hV]
  have hdec' : 3 ^ w * (V + 1) ≤ (K + 1) * 2 ^ f := by
    simp only [Attack32.decided, decide_eq_true_eq, hV] at hdec
    exact hdec
  have h3f : (0 : ℝ) < (2 : ℝ) ^ f := by positivity
  have hy0 : 0 ≤ y := realOf_nonneg (b := 2) (by norm_num) Z
  have hfloor : ⌊(3 : ℝ) ^ w * y⌋₊ = K := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hyV : (2 : ℝ) ^ f * y = V + realOf 2 (tailSeq Z f) := by exact_mod_cast hsplit
    have hlow : (K : ℝ) * 2 ^ f ≤ 3 ^ w * V := by
      have : K * 2 ^ f ≤ 3 ^ w * V := by rw [hK]; exact Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hhigh : (3 : ℝ) ^ w * (V + 1) ≤ (K + 1) * 2 ^ f := by exact_mod_cast hdec'
    constructor
    · rw [← mul_le_mul_iff_of_pos_right h3f]
      calc (K : ℝ) * 2 ^ f ≤ 3 ^ w * V := hlow
        _ ≤ 3 ^ w * (V + realOf 2 (tailSeq Z f)) := by gcongr; linarith
        _ = 3 ^ w * y * 2 ^ f := by rw [← hyV]; ring
    · rw [← mul_lt_mul_iff_of_pos_right h3f]
      calc 3 ^ w * y * 2 ^ f = 3 ^ w * (V + realOf 2 (tailSeq Z f)) := by rw [← hyV]; ring
        _ < 3 ^ w * (V + 1) := by gcongr
        _ ≤ (K + 1) * 2 ^ f := hhigh
  unfold Attack32.tritsOf
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [expansion, digitNat, Nat.cast_ofNat]
  rw [floor_three_pow_succ_eq y hfloor hj]

/-- **The satisfaction test** is membership of the binary expansion in the code's event. -/
theorem sat_iff2 {Z : ℕ → Fin 2} (hZ : NotEventuallyTop 2 Z) (c : Data) (f : ℕ)
    (hdec : Attack32.decided (prefixList2 Z f) f (width c) = true) :
    Attack32.sat c (prefixList2 Z f) f = true ↔
      expansion 3 (by norm_num) (realOf 2 Z) ∈ AffineCode.event 3 3 c := by
  unfold Attack32.sat
  rw [tritsOf_lowTer_eq hZ f (width c) hdec, SparseSearch.mapsTo_eq_true]
  change _ ↔ (matrix 3 c).mulVecLin (FiniteStage.coordinateValues 3 (fun i : Fin (width c) => i.val)
    (expansion 3 (by norm_num) (realOf 2 Z))) = syndromeVector 3 c
  have hw : SparseSearch.wordVector (width c)
      ((List.range (width c)).map (fun j => (expansion 3 (by norm_num) (realOf 2 Z) j : ℕ))) =
      FiniteStage.coordinateValues 3 (fun i : Fin (width c) => i.val)
        (expansion 3 (by norm_num) (realOf 2 Z)) := by
    funext i
    simp [SparseSearch.wordVector, FiniteStage.coordinateValues, res, List.getD_eq_getElem?_getD]
  rw [hw]
  rfl

/-- **Eventually decided.** -/
theorem eventually_decided2 {Z : ℕ → Fin 2} (hZ : NotEventuallyTop 2 Z) (w : ℕ)
    (hnd : ∀ k : ℤ, (3 : ℝ) ^ w * realOf 2 Z ≠ k) :
    ∃ F, ∀ f ≥ F, Attack32.decided (prefixList2 Z f) f w = true := by
  set y := realOf 2 Z
  set u := (3 : ℝ) ^ w * y
  have hu0 : 0 ≤ u := by have := realOf_nonneg (b := 2) (by norm_num) Z; positivity
  set d := min (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u)
  have hfl := Nat.floor_le hu0
  have hfl2 := Nat.lt_floor_add_one u
  have hne : (⌊u⌋₊ : ℝ) ≠ u := fun h => hnd ⌊u⌋₊ (by rw [← h]; simp)
  have hd : 0 < d := lt_min (by
    rcases lt_or_eq_of_le hfl with h | h
    · linarith
    · exact absurd h hne) (by linarith)
  obtain ⟨F, hF⟩ := pow_unbounded_of_one_lt ((3 : ℝ) ^ w / d) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨F, fun f hf => ?_⟩
  set V := prefixVal 2 Z f
  have hV : Attack32.val2 (prefixList2 Z f) = V := val2_prefixList2 Z f
  have hsplit := pow_mul_realOf_tail (b := 2) (by norm_num) Z f
  have ht0 := realOf_nonneg (b := 2) (by norm_num) (tailSeq Z f)
  have ht1 := realOf_tail_lt_one (b := 2) (by norm_num) hZ f
  have h3f : (0 : ℝ) < (2 : ℝ) ^ f := by positivity
  have hsmall : (3 : ℝ) ^ w / (2 : ℝ) ^ f < d := by
    rw [div_lt_iff₀ h3f]
    have : (2 : ℝ) ^ F ≤ (2 : ℝ) ^ f := pow_le_pow_right₀ (by norm_num) hf
    rw [div_lt_iff₀ hd] at hF
    nlinarith
  -- the cylinder `[V / 3^f, (V + 1) / 3^f)` contains `y`
  have hyV : (2 : ℝ) ^ f * y = V + realOf 2 (tailSeq Z f) := by exact_mod_cast hsplit
  have hlo : (3 : ℝ) ^ w * V / 2 ^ f ≤ u := by
    rw [div_le_iff₀ h3f]
    calc (3 : ℝ) ^ w * V ≤ 3 ^ w * (V + realOf 2 (tailSeq Z f)) := by gcongr; linarith
      _ = u * 2 ^ f := by rw [← hyV]; ring
  have hhi : u < (3 : ℝ) ^ w * (V + 1) / 2 ^ f := by
    rw [lt_div_iff₀ h3f]
    calc u * 2 ^ f = 3 ^ w * (V + realOf 2 (tailSeq Z f)) := by rw [← hyV]; ring
      _ < 3 ^ w * (V + 1) := by gcongr
  have hlen : (3 : ℝ) ^ w * (V + 1) / 2 ^ f - (3 : ℝ) ^ w * V / 2 ^ f = (3 : ℝ) ^ w / 2 ^ f := by
    field_simp; ring
  -- both ends lie strictly between the integers around `u`
  have hlo' : (⌊u⌋₊ : ℝ) ≤ (3 : ℝ) ^ w * V / 2 ^ f := by
    have : u - d ≥ ⌊u⌋₊ := by have := min_le_left (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u); linarith
    linarith
  have hhi' : (3 : ℝ) ^ w * (V + 1) / 2 ^ f ≤ (⌊u⌋₊ : ℝ) + 1 := by
    have : u + d ≤ ⌊u⌋₊ + 1 := by
      have := min_le_right (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u); linarith
    linarith
  have hK : Attack32.lowTer (prefixList2 Z f) f w = ⌊u⌋₊ := by
    simp only [Attack32.lowTer, hV]
    set K := 3 ^ w * V / 2 ^ f
    have hK1 : K * 2 ^ f ≤ 3 ^ w * V := Nat.div_mul_le_self _ _
    have hK2 : 3 ^ w * V < (K + 1) * 2 ^ f := by
      have := Nat.lt_div_mul_add (a := 3 ^ w * V) (show 0 < 2 ^ f by positivity)
      rw [Nat.add_mul, one_mul]
      exact this
    have hK1' : (K : ℝ) ≤ (3 : ℝ) ^ w * V / 2 ^ f := by
      rw [le_div_iff₀ h3f]; exact_mod_cast hK1
    have hK2' : (3 : ℝ) ^ w * V / 2 ^ f < K + 1 := by
      rw [div_lt_iff₀ h3f]; exact_mod_cast hK2
    apply le_antisymm
    · apply Nat.le_floor
      linarith
    · have : (⌊u⌋₊ : ℝ) < K + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  simp only [Attack32.decided, decide_eq_true_eq, hV, hK]
  have : ((3 ^ w * (V + 1) : ℕ) : ℝ) ≤ ((⌊u⌋₊ + 1) * 2 ^ f : ℕ) := by
    push_cast
    rw [div_le_iff₀ h3f] at hhi'
    linarith
  exact_mod_cast this

end KLIndep
