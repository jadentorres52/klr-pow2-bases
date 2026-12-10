module

public import KLIndep.Hypothesis
public import KLIndep.Gen2.AttackStrategy

/-!
# The attacker's hypotheses as real numbers (general bases)

For `x ∈ [0, 1)` with base-`q` expansion `Y`, the hypothesis `h` for the blind spot `β` is the real
`realOf q (update Y β h)`. It is the shift `fract (x + e / q^(β+1))` of `x` with `e = j` or
`e = q^(β+1) - j`, `0 < j < q`, when `h ≠ Y β` (`hyp_eq_fract`). When the attacker's finite test
`decided` succeeds, the base-`b` digits it computes are the base-`b` digits of the hypothesis
(`digitsOf_lowB_eq`), so its satisfaction test is membership of the base-`b` expansion in the
code's event (`sat_iff`). A hypothesis whose multiple by `b^w` is not an integer is eventually
decided (`eventually_decided`).
-/

@[expose] public section

noncomputable section

namespace KLIndep.Gen2

open KLBase KLGen KLGen.AffineCode

variable {q b : ℕ}

/-- The shift numerators for a wrong hypothesis. -/
def shiftNum (N : ℕ) (h y : ℕ) : ℕ := if y < h then h - y else N - (y - h)

theorem shiftNum_mem (N : ℕ) {h y : ℕ} (hh : h < q) (hy : y < q) (hne : h ≠ y) :
    ∃ j, 0 < j ∧ j < q ∧ (shiftNum N h y = j ∨ shiftNum N h y = N - j) := by
  unfold shiftNum
  split_ifs with hlt
  · exact ⟨h - y, by omega, by omega, Or.inl rfl⟩
  · exact ⟨y - h, by omega, by omega, Or.inr rfl⟩

/-- **Hypotheses are shifts.** -/
theorem hyp_eq_fract (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (β : ℕ) (h : Fin q)
    (_hne : (h : ℕ) ≠ (expansion q (by omega) x β : ℕ)) :
    realOf q (Function.update (expansion q (by omega) x) β h) =
      Int.fract (x + (shiftNum (q ^ (β + 1)) h (expansion q (by omega) x β) : ℝ) /
        (q ^ (β + 1) : ℕ)) := by
  set Y := expansion q (by omega) x
  have hnot := notEventuallyTop_expansion (b := q) hq hx0 hx1
  have hupd := realOf_update (b := q) hq Y β h
  rw [realOf_expansion (b := q) hq hx0 hx1] at hupd
  have hnotU : NotEventuallyTop q (Function.update Y β h) := by
    intro n
    obtain ⟨m, hm, hm'⟩ := hnot (n + β + 1)
    refine ⟨m, by omega, ?_⟩
    rw [Function.update_of_ne (by omega)]
    exact hm'
  have hy0 := realOf_nonneg (b := q) hq (Function.update Y β h)
  have hy1 : realOf q (Function.update Y β h) < 1 := by
    apply realOf_lt_one hq
    obtain ⟨m, _, hm⟩ := hnotU 0
    exact ⟨m, hm⟩
  have hYβ := (Y β).isLt
  have hhq := h.isLt
  have hqle : q ≤ q ^ (β + 1) := Nat.le_self_pow (by omega) q
  unfold shiftNum
  split_ifs with hlt
  · have key : realOf q (Function.update Y β h) =
        x + (((h : ℕ) - (Y β : ℕ) : ℕ) : ℝ) / ((q ^ (β + 1) : ℕ) : ℝ) := by
      rw [hupd, Nat.cast_sub hlt.le]
      push_cast
      ring
    rw [← key, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]
  · have hle : (h : ℕ) ≤ (Y β : ℕ) := by omega
    have key : realOf q (Function.update Y β h) + 1 =
        x + ((q ^ (β + 1) - ((Y β : ℕ) - (h : ℕ)) : ℕ) : ℝ) / ((q ^ (β + 1) : ℕ) : ℝ) := by
      have hqpos : (0 : ℝ) < (q : ℝ) ^ (β + 1) := by
        have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        positivity
      rw [hupd, Nat.cast_sub (by omega), Nat.cast_sub hle]
      push_cast
      field_simp
      ring
    rw [← key, Int.fract_add_one, Int.fract_eq_self.mpr ⟨hy0, hy1⟩]

/-! ### Decided prefixes -/

/-- The list of the first `f` digits. -/
def prefixList (Z : ℕ → Fin q) (f : ℕ) : List ℕ := (List.range f).map (fun n => (Z n : ℕ))

theorem valq_prefixList (Z : ℕ → Fin q) (f : ℕ) : valq q (prefixList Z f) = prefixVal q Z f := by
  induction f with
  | zero => rfl
  | succ f ih =>
    simp only [prefixList, List.range_succ, List.map_append, List.map_singleton, valq,
      List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih, prefixVal]

theorem floor_pow_succ_eq (hb : 0 < b) (y : ℝ) {w K : ℕ} (hK : ⌊(b : ℝ) ^ w * y⌋₊ = K)
    {j : ℕ} (hj : j < w) : ⌊(b : ℝ) ^ (j + 1) * y⌋₊ = K / b ^ (w - 1 - j) := by
  rw [← hK]
  have hw : (b : ℝ) ^ w * y = (b : ℝ) ^ (w - 1 - j) * ((b : ℝ) ^ (j + 1) * y) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hw]
  exact (floor_pow_mul_div (b := b) hb (w - 1 - j)).symm

/-- **Decided digits are base-`b` digits.** -/
theorem digitsOf_lowB_eq (hq : 2 ≤ q) (hb : 2 ≤ b) {Z : ℕ → Fin q} (hZ : NotEventuallyTop q Z)
    (f w : ℕ) (hdec : decided q b (prefixList Z f) f w = true) :
    digitsOf b w (lowB q b (prefixList Z f) f w) =
      (List.range w).map (fun j => (expansion b (by omega) (realOf q Z) j : ℕ)) := by
  set y := realOf q Z
  set V := prefixVal q Z f
  have hV : valq q (prefixList Z f) = V := valq_prefixList Z f
  have hsplit := pow_mul_realOf_tail (b := q) hq Z f
  have ht0 := realOf_nonneg (b := q) hq (tailSeq Z f)
  have ht1 := realOf_tail_lt_one (b := q) hq hZ f
  set K := lowB q b (prefixList Z f) f w
  have hK : K = b ^ w * V / q ^ f := by simp only [K, lowB, hV]
  have hdec' : b ^ w * (V + 1) ≤ (K + 1) * q ^ f := by
    simp only [decided, decide_eq_true_eq, hV] at hdec
    exact hdec
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqf : (0 : ℝ) < (q : ℝ) ^ f := by positivity
  have hy0 : 0 ≤ y := realOf_nonneg (b := q) hq Z
  have hfloor : ⌊(b : ℝ) ^ w * y⌋₊ = K := by
    rw [Nat.floor_eq_iff (by positivity)]
    have hyV : (q : ℝ) ^ f * y = V + realOf q (tailSeq Z f) := by exact_mod_cast hsplit
    have hlow : (K : ℝ) * q ^ f ≤ b ^ w * V := by
      have : K * q ^ f ≤ b ^ w * V := by rw [hK]; exact Nat.div_mul_le_self _ _
      exact_mod_cast this
    have hhigh : (b : ℝ) ^ w * (V + 1) ≤ (K + 1) * q ^ f := by exact_mod_cast hdec'
    constructor
    · rw [← mul_le_mul_iff_of_pos_right hqf]
      calc (K : ℝ) * q ^ f ≤ b ^ w * V := hlow
        _ ≤ b ^ w * (V + realOf q (tailSeq Z f)) := by gcongr; linarith
        _ = b ^ w * y * q ^ f := by rw [← hyV]; ring
    · rw [← mul_lt_mul_iff_of_pos_right hqf]
      calc b ^ w * y * q ^ f = b ^ w * (V + realOf q (tailSeq Z f)) := by rw [← hyV]; ring
        _ < b ^ w * (V + 1) := by gcongr
        _ ≤ (K + 1) * q ^ f := hhigh
  unfold digitsOf
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  simp only [expansion, digitNat]
  rw [floor_pow_succ_eq (by omega) y hfloor hj]

/-- **The satisfaction test** is membership of the base-`b` expansion in the code's event. -/
theorem sat_iff {𝔭 : ℕ} [Fact 𝔭.Prime] (hq : 2 ≤ q) (hb : 2 ≤ b) {Z : ℕ → Fin q}
    (hZ : NotEventuallyTop q Z) (c : Data) (f : ℕ)
    (hdec : decided q b (prefixList Z f) f (width c) = true) :
    sat q b 𝔭 c (prefixList Z f) f = true ↔
      expansion b (by omega) (realOf q Z) ∈ AffineCode.event b 𝔭 c := by
  unfold sat
  rw [digitsOf_lowB_eq hq hb hZ f (width c) hdec, SparseSearch.mapsTo_eq_true]
  change _ ↔ (matrix 𝔭 c).mulVecLin (FiniteStage.coordinateValues 𝔭
    (fun i : Fin (width c) => i.val) (expansion b (by omega) (realOf q Z))) = syndromeVector 𝔭 c
  have hw : SparseSearch.wordVector (width c)
      ((List.range (width c)).map (fun j => (expansion b (by omega) (realOf q Z) j : ℕ))) =
      FiniteStage.coordinateValues 𝔭 (fun i : Fin (width c) => i.val)
        (expansion b (by omega) (realOf q Z)) := by
    funext i
    simp [SparseSearch.wordVector, FiniteStage.coordinateValues, res, List.getD_eq_getElem?_getD]
  rw [hw]
  rfl

/-- **Eventually decided.** -/
theorem eventually_decided (hq : 2 ≤ q) (hb : 2 ≤ b) {Z : ℕ → Fin q} (hZ : NotEventuallyTop q Z)
    (w : ℕ) (hnd : ∀ k : ℤ, (b : ℝ) ^ w * realOf q Z ≠ k) :
    ∃ F, ∀ f ≥ F, decided q b (prefixList Z f) f w = true := by
  have hb0 : (0 : ℝ) < (b : ℝ) ^ w := by
    have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    positivity
  set y := realOf q Z
  set u := (b : ℝ) ^ w * y
  have hu0 : 0 ≤ u := by have := realOf_nonneg (b := q) hq Z; positivity
  set d := min (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u)
  have hfl := Nat.floor_le hu0
  have hfl2 := Nat.lt_floor_add_one u
  have hne : (⌊u⌋₊ : ℝ) ≠ u := fun h => hnd ⌊u⌋₊ (by rw [← h]; simp)
  have hd : 0 < d := lt_min (by
    rcases lt_or_eq_of_le hfl with h | h
    · linarith
    · exact absurd h hne) (by linarith)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  obtain ⟨F, hF⟩ := pow_unbounded_of_one_lt ((b : ℝ) ^ w / d) hq1
  refine ⟨F, fun f hf => ?_⟩
  set V := prefixVal q Z f
  have hV : valq q (prefixList Z f) = V := valq_prefixList Z f
  have hsplit := pow_mul_realOf_tail (b := q) hq Z f
  have ht0 := realOf_nonneg (b := q) hq (tailSeq Z f)
  have ht1 := realOf_tail_lt_one (b := q) hq hZ f
  have hqf : (0 : ℝ) < (q : ℝ) ^ f := by positivity
  have hsmall : (b : ℝ) ^ w / (q : ℝ) ^ f < d := by
    rw [div_lt_iff₀ hqf]
    have : (q : ℝ) ^ F ≤ (q : ℝ) ^ f := pow_le_pow_right₀ hq1.le hf
    rw [div_lt_iff₀ hd] at hF
    nlinarith
  have hyV : (q : ℝ) ^ f * y = V + realOf q (tailSeq Z f) := by exact_mod_cast hsplit
  have hlo : (b : ℝ) ^ w * V / q ^ f ≤ u := by
    rw [div_le_iff₀ hqf]
    calc (b : ℝ) ^ w * V ≤ b ^ w * (V + realOf q (tailSeq Z f)) := by gcongr; linarith
      _ = u * q ^ f := by rw [← hyV]; ring
  have hhi : u < (b : ℝ) ^ w * (V + 1) / q ^ f := by
    rw [lt_div_iff₀ hqf]
    calc u * q ^ f = b ^ w * (V + realOf q (tailSeq Z f)) := by rw [← hyV]; ring
      _ < b ^ w * (V + 1) := by gcongr
  have hlen : (b : ℝ) ^ w * (V + 1) / q ^ f - (b : ℝ) ^ w * V / q ^ f = (b : ℝ) ^ w / q ^ f := by
    field_simp; ring
  have hlo' : (⌊u⌋₊ : ℝ) ≤ (b : ℝ) ^ w * V / q ^ f := by
    have : u - d ≥ ⌊u⌋₊ := by have := min_le_left (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u); linarith
    linarith
  have hhi' : (b : ℝ) ^ w * (V + 1) / q ^ f ≤ (⌊u⌋₊ : ℝ) + 1 := by
    have : u + d ≤ ⌊u⌋₊ + 1 := by
      have := min_le_right (u - ⌊u⌋₊) ((⌊u⌋₊ : ℝ) + 1 - u); linarith
    linarith
  have hK : lowB q b (prefixList Z f) f w = ⌊u⌋₊ := by
    simp only [lowB, hV]
    set K := b ^ w * V / q ^ f
    have hK1 : K * q ^ f ≤ b ^ w * V := Nat.div_mul_le_self _ _
    have hK2 : b ^ w * V < (K + 1) * q ^ f := by
      have := Nat.lt_div_mul_add (a := b ^ w * V) (show 0 < q ^ f by positivity)
      rw [Nat.add_mul, one_mul]
      exact this
    have hK1' : (K : ℝ) ≤ (b : ℝ) ^ w * V / q ^ f := by
      rw [le_div_iff₀ hqf]; exact_mod_cast hK1
    have hK2' : (b : ℝ) ^ w * V / q ^ f < K + 1 := by
      rw [div_lt_iff₀ hqf]; exact_mod_cast hK2
    apply le_antisymm
    · apply Nat.le_floor
      linarith
    · have : (⌊u⌋₊ : ℝ) < K + 1 := by linarith
      exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  simp only [decided, decide_eq_true_eq, hV, hK]
  have : ((b ^ w * (V + 1) : ℕ) : ℝ) ≤ ((⌊u⌋₊ + 1) * q ^ f : ℕ) := by
    push_cast
    rw [div_le_iff₀ hqf] at hhi'
    linarith
  exact_mod_cast this

end KLIndep.Gen2
