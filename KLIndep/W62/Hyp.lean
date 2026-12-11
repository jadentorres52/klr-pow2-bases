module

public import KLIndep.W62.Attack
public import KLIndep.Gen4.Hypothesis

/-!
# The attacker's column evaluations as digits of hypotheses

Write `Y` for the binary digits of `x` and `zeroBlind Y` for `Y` with every blind spot set to `0`
(the digits the attacker holds). For a point `s` of window `k` and a value `a` of the blind spot
`bs k`:

* `hypPrefix_eq`: the prefix the attacker evaluates is the prefix of length `min f (bs (k+1))` of
  `zb k (update Y (bs k) a)` (the coarser blind spots zeroed);
* `colDigit_eq` (soundness): when the column is decided, its digit is digit `s` of the hypothesis
  `realOf 2 (update Y (bs k) a)`, because zeroing a binary digit at a position `p < s` changes
  `6^(s+1)` times the real by a multiple of `6` (`scaled_zb`);
* `colDecided_of` (completeness): once `f ≥ bs (k + 1)`, the column is decided unless the base-`6`
  digits of `x` in the gap after `s` come within two units of one of the three carry thresholds
  (`Bad62`), for the shifts `0`, `+2^-(bs k + 1)` and `-2^-(bs k + 1)`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.W62

open KLBase KLGen KLGen.AffineCode KLIndep.ShiftCode KLIndep.RankBound

/-! ### Zeroing coarse blind spots -/

/-- Zero the blind spots `bs 0, …, bs (k - 1)`. -/
def zb : ℕ → (ℕ → Fin 2) → (ℕ → Fin 2)
  | 0, W => W
  | k + 1, W => Function.update (zb k W) (bs k) 0

theorem zb_apply (k : ℕ) (W : ℕ → Fin 2) (p : ℕ) :
    zb k W p = if (∃ k' < k, bs k' = p) then 0 else W p := by
  induction k with
  | zero => simp [zb]
  | succ k ih =>
    simp only [zb]
    by_cases hp : p = bs k
    · subst hp
      rw [Function.update_self, if_pos ⟨k, by omega, rfl⟩]
    · rw [Function.update_of_ne hp, ih]
      congr 1
      apply propext
      constructor
      · rintro ⟨k', hk', h⟩; exact ⟨k', by omega, h⟩
      · rintro ⟨k', hk', h⟩
        refine ⟨k', ?_, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with h' | rfl
        · exact h'
        · exact absurd h.symm hp

theorem notEventuallyTop_update' {Z : ℕ → Fin 2} (hZ : NotEventuallyTop 2 Z) (β : ℕ)
    (h : Fin 2) : NotEventuallyTop 2 (Function.update Z β h) := by
  intro n
  obtain ⟨m, hm, hm'⟩ := hZ (n + β + 1)
  refine ⟨m, by omega, ?_⟩
  rw [Function.update_of_ne (by omega)]
  exact hm'

theorem notEventuallyTop_zb {W : ℕ → Fin 2} (hW : NotEventuallyTop 2 W) (k : ℕ) :
    NotEventuallyTop 2 (zb k W) := by
  induction k with
  | zero => exact hW
  | succ k ih => exact notEventuallyTop_update' ih (bs k) 0

/-- Zeroing coarse binary digits changes `6^(s+1)` times the real by a multiple of `6`. -/
theorem scaled_zb (W : ℕ → Fin 2) {k s : ℕ} (hks : ∀ k' < k, bs k' < s) :
    ∃ n : ℕ, (6 : ℝ) ^ (s + 1) * realOf 2 W =
      (6 : ℝ) ^ (s + 1) * realOf 2 (zb k W) + ((6 * n : ℕ) : ℝ) := by
  induction k with
  | zero => exact ⟨0, by simp [zb]⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih (fun k' hk' => hks k' (by omega))
    have hp : bs k < s := hks k (by omega)
    set V := zb k W
    have hupd := realOf_update (b := 2) le_rfl V (bs k) 0
    obtain ⟨d, hd⟩ : ∃ d, s = bs k + 1 + d := ⟨s - (bs k + 1), by omega⟩
    refine ⟨n + (V (bs k) : ℕ) * (3 ^ s * 2 ^ d), ?_⟩
    simp only [zb]
    rw [hupd, hn]
    have h2 : (2 : ℝ) ^ (bs k + 1) ≠ 0 := by positivity
    have key : (6 : ℝ) ^ (s + 1) / (2 : ℝ) ^ (bs k + 1) = 2 * (3 ^ (s + 1) * 2 ^ d) := by
      rw [div_eq_iff h2, show (6 : ℝ) = 2 * 3 by norm_num, mul_pow, hd]
      ring
    push_cast
    have : (6 : ℝ) ^ (s + 1) * (((0 : Fin 2) : ℝ) - ((V (bs k) : ℕ) : ℝ)) /
        (2 : ℝ) ^ (bs k + 1) = -(((V (bs k) : ℕ) : ℝ)) * ((6 : ℝ) ^ (s + 1) / 2 ^ (bs k + 1)) := by
      simp; ring
    rw [mul_add, mul_div_assoc', this, key, show s = (s - 1) + 1 from by omega]
    simp only [pow_succ]
    ring

/-- Digit `s` is unchanged by zeroing binary digits at positions below `s`. -/
theorem digit_zb (W : ℕ → Fin 2) {k s : ℕ} (hks : ∀ k' < k, bs k' < s) :
    expansion 6 (by norm_num) (realOf 2 W) s = expansion 6 (by norm_num) (realOf 2 (zb k W)) s := by
  obtain ⟨n, hn⟩ := scaled_zb W hks
  apply Fin.ext
  simp only [expansion, digitNat]
  push_cast
  rw [hn, Nat.floor_add_natCast (by have := realOf_nonneg (b := 2) le_rfl (zb k W); positivity)]
  push_cast
  omega

/-! ### Prefixes -/

/-- All blind spots set to `0`. -/
def zeroBlind (Y : ℕ → Fin 2) : ℕ → Fin 2 := fun p => if isBlind p then 0 else Y p

theorem prefixList_take (Z : ℕ → Fin 2) {f f' : ℕ} (h : f' ≤ f) :
    (Gen4.prefixList Z f).take f' = Gen4.prefixList Z f' := by
  simp [Gen4.prefixList, List.take_range, min_eq_left h, ← List.map_take]

theorem prefixList_set' (Z : ℕ → Fin 2) (f β : ℕ) {h : ℕ} (hh : h < 2) :
    (Gen4.prefixList Z f).set β h = Gen4.prefixList (Function.update Z β ⟨h, hh⟩) f := by
  apply List.ext_getElem
  · simp [Gen4.prefixList]
  · intro r h1 h2
    simp only [List.getElem_set, Gen4.prefixList, List.getElem_map, List.getElem_range]
    split_ifs with hr
    · subst hr; simp
    · rw [Function.update_of_ne (Ne.symm hr)]

theorem prefixList_congr {Z Z' : ℕ → Fin 2} {f : ℕ} (h : ∀ p < f, Z p = Z' p) :
    Gen4.prefixList Z f = Gen4.prefixList Z' f := by
  unfold Gen4.prefixList
  apply List.map_congr_left
  intro p hp
  rw [h p (List.mem_range.mp hp)]

theorem prec_le (f k : ℕ) : prec f k ≤ f := min_le_left _ _

theorem bs_lt_prec {f k : ℕ} (h : bs k < f) : bs k < prec f k :=
  lt_min h (bs_lt_succ k)

/-- **The attacker's prefix.** -/
theorem hypPrefix_eq (Y : ℕ → Fin 2) {f s k a : ℕ} (hs : s ∈ pts k) (ha : a < 2) (hf : bs k < f) :
    hypPrefix (Gen4.prefixList (zeroBlind Y) f) f s a =
      Gen4.prefixList (zb k (Function.update Y (bs k) ⟨a, ha⟩)) (prec f k) := by
  unfold hypPrefix
  rw [winOf_eq hs, prefixList_take _ (prec_le f k)]
  rw [prefixList_set' _ _ _ ha]
  apply prefixList_congr
  intro p hp
  have hpk : p < bs (k + 1) := lt_of_lt_of_le hp (min_le_right _ _)
  rw [zb_apply]
  by_cases hpb : p = bs k
  · subst hpb
    rw [Function.update_self, if_neg, Function.update_self]
    rintro ⟨k', hk', h⟩
    exact absurd (bs_strictMono hk') (by omega)
  · rw [Function.update_of_ne hpb, Function.update_of_ne hpb]
    unfold zeroBlind
    by_cases hb : isBlind p = true
    · obtain ⟨k'', rfl⟩ := isBlind_iff.mp hb
      rw [if_pos hb, if_pos]
      refine ⟨k'', ?_, rfl⟩
      have h1 : k'' < k + 1 := bs_strictMono.lt_iff_lt.mp hpk
      have h2 : k'' ≠ k := fun h => hpb (by rw [h])
      omega
    · rw [if_neg hb, if_neg]
      rintro ⟨k', _, h⟩
      exact hb (isBlind_iff.mpr ⟨k', h⟩)

theorem bs_lt_of_mem_pts {k k' s : ℕ} (hs : s ∈ pts k) (hk : k' < k) : bs k' < s := by
  obtain ⟨t, _, rfl⟩ := mem_pts.mp hs
  exact bs_lt_pt_of_lt hk t

/-- **Soundness of a decided column.** -/
theorem colDigit_eq (Y : ℕ → Fin 2) (hY : NotEventuallyTop 2 Y) {f s k a : ℕ} (hs : s ∈ pts k)
    (ha : a < 2) (hf : bs k < f)
    (hdec : colDecided (Gen4.prefixList (zeroBlind Y) f) f s a = true) :
    colDigit (Gen4.prefixList (zeroBlind Y) f) f s a =
      (expansion 6 (by norm_num) (realOf 2 (Function.update Y (bs k) ⟨a, ha⟩)) s : ℕ) := by
  set Z := zb k (Function.update Y (bs k) ⟨a, ha⟩)
  have hZ : NotEventuallyTop 2 Z := notEventuallyTop_zb (notEventuallyTop_update' hY _ _) k
  have hpre := hypPrefix_eq Y hs ha hf
  have hw := winOf_eq hs
  unfold colDecided at hdec
  unfold colDigit
  rw [hw, hpre] at hdec
  rw [hw, hpre]
  have hd := Gen4.digitsOf_lowB_eq (q := 2) (b := 6) le_rfl (by norm_num) hZ (prec f k) (s + 1) hdec
  have h1 := congrArg (fun l => l.getD s 0) hd
  simp only [Gen4.digitsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show s < s + 1 by omega), Option.map_some, Option.getD_some,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one] at h1
  rw [h1, digit_zb (Function.update Y (bs k) ⟨a, ha⟩) (fun k' hk' => bs_lt_of_mem_pts hs hk')]

/-! ### The bad gap values -/

/-- The gap value `V` puts `x + F / N` within two units (of `N / 6^G`) of an integer. -/
def NearBad (V N F G : ℕ) : Prop :=
  ∃ m ≤ 2, m * 6 ^ G * N < V * N + F * 6 ^ G + 2 * N ∧ V * N + F * 6 ^ G < m * 6 ^ G * N + 2 * N

/-- The three shift numerators for a blind spot. -/
def shiftE (k : ℕ) : Finset ℕ := {0, 1, 2 ^ (bs k + 1) - 1}

/-- The bad event after a point `s`. -/
def Bad62 (s : ℕ) : Set (ℕ → Fin 6) :=
  {X | ∃ e ∈ shiftE (winOf s), NearBad (winVal X s (Gp (winOf s))) (2 ^ (bs (winOf s) + 1))
    (6 ^ (s + 1) * e % 2 ^ (bs (winOf s) + 1)) (Gp (winOf s))}

/-- Closeness to an integer from an undecided prefix. -/
theorem close_of_not_decided {Z : ℕ → Fin 2} (hZ : NotEventuallyTop 2 Z) {L w : ℕ}
    (h : Gen4.decided 2 6 (Gen4.prefixList Z L) L w = false) :
    ∃ M : ℕ, |(6 : ℝ) ^ w * realOf 2 Z - M| < (6 : ℝ) ^ w / 2 ^ L := by
  set V := prefixVal 2 Z L
  have hV : Gen4.valq 2 (Gen4.prefixList Z L) = V := Gen4.valq_prefixList Z L
  set K := 6 ^ w * V / 2 ^ L
  have hnd : (K + 1) * 2 ^ L < 6 ^ w * (V + 1) := by
    simp only [Gen4.decided, Gen4.lowB, hV, decide_eq_false_iff_not, not_le] at h
    exact h
  have hlo : 6 ^ w * V < (K + 1) * 2 ^ L := by
    have := Nat.lt_div_mul_add (a := 6 ^ w * V) (show 0 < 2 ^ L by positivity)
    rw [Nat.add_mul, one_mul]
    exact this
  have hsplit := pow_mul_realOf_tail (b := 2) le_rfl Z L
  have ht0 := realOf_nonneg (b := 2) le_rfl (tailSeq Z L)
  have ht1 := realOf_tail_lt_one (b := 2) le_rfl hZ L
  refine ⟨K + 1, ?_⟩
  have hL : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hnd' : ((K : ℝ) + 1) * 2 ^ L < (6 : ℝ) ^ w * (V + 1) := by exact_mod_cast hnd
  have hlo' : (6 : ℝ) ^ w * V < ((K : ℝ) + 1) * 2 ^ L := by exact_mod_cast hlo
  have hz : (2 : ℝ) ^ L * realOf 2 Z = V + realOf 2 (tailSeq Z L) := by exact_mod_cast hsplit
  have h6 : (0 : ℝ) < (6 : ℝ) ^ w := by positivity
  set t := realOf 2 (tailSeq Z L)
  have hz' : realOf 2 Z = ((V : ℝ) + t) / 2 ^ L := by
    rw [eq_div_iff hL.ne', mul_comm]; exact hz
  have k1 : (6 : ℝ) ^ w * (V + t) - (K + 1) * 2 ^ L < (6 : ℝ) ^ w := by nlinarith
  have k2 : (K + 1) * 2 ^ L - (6 : ℝ) ^ w * (V + t) < (6 : ℝ) ^ w := by nlinarith
  have e1 : (6 : ℝ) ^ w * realOf 2 Z - ((K + 1 : ℕ) : ℝ) =
      ((6 : ℝ) ^ w * (V + t) - (K + 1) * 2 ^ L) / 2 ^ L := by
    rw [hz']; push_cast; field_simp
  have e2 : ((K + 1 : ℕ) : ℝ) - (6 : ℝ) ^ w * realOf 2 Z =
      ((K + 1) * 2 ^ L - (6 : ℝ) ^ w * (V + t)) / 2 ^ L := by
    rw [hz']; push_cast; field_simp
  rw [abs_lt]
  constructor
  · have : ((K + 1 : ℕ) : ℝ) - (6 : ℝ) ^ w * realOf 2 Z < (6 : ℝ) ^ w / 2 ^ L := by
      rw [e2]; exact div_lt_div_of_pos_right k2 hL
    linarith
  · rw [e1]; exact div_lt_div_of_pos_right k1 hL

/-- A gap value from closeness of the shifted tail to an integer. -/
theorem nearBad_of_close {u : ℝ} {W N F G : ℕ} (hN : 0 < N) (hF : F < N)
    (hu0 : (W : ℝ) ≤ (6 : ℝ) ^ G * u) (hu1 : (6 : ℝ) ^ G * u < W + 1) (hu : u < 1) (hu' : 0 ≤ u)
    {M : ℤ} {η : ℝ} (hη : (6 : ℝ) ^ G * η ≤ 1) (hclose : |u + (F : ℝ) / N - M| < η) :
    NearBad W N F G := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hFN : (F : ℝ) / N < 1 := by rw [div_lt_one hN']; exact_mod_cast hF
  have hF0 : (0 : ℝ) ≤ (F : ℝ) / N := by positivity
  have h6 : (0 : ℝ) < (6 : ℝ) ^ G := by positivity
  have hη1 : η ≤ 1 := by
    have : (1 : ℝ) ≤ (6 : ℝ) ^ G := one_le_pow₀ (by norm_num)
    nlinarith [abs_nonneg (u + (F : ℝ) / N - M)]
  rw [abs_lt] at hclose
  have hM0 : 0 ≤ M := by
    by_contra h
    push Not at h
    have : (M : ℝ) ≤ -1 := by exact_mod_cast (show M ≤ -1 by omega)
    linarith
  have hM2 : M ≤ 2 := by
    by_contra h
    push Not at h
    have : (3 : ℝ) ≤ M := by exact_mod_cast (show 3 ≤ M by omega)
    linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m := ⟨M.toNat, (Int.toNat_of_nonneg hM0).symm⟩
  refine ⟨m, by omega, ?_, ?_⟩
  · -- `m 6^G N < W N + F 6^G + 2 N`
    have key : (m : ℝ) * 6 ^ G * N < W * N + F * 6 ^ G + 2 * N := by
      have h1 : (m : ℝ) < u + F / N + η := by push_cast at hclose; linarith
      have h2 : (m : ℝ) * 6 ^ G * N < (u + F / N + η) * 6 ^ G * N := by
        have := mul_lt_mul_of_pos_right h1 h6
        exact mul_lt_mul_of_pos_right this hN'
      have h3 : (u + F / N + η) * 6 ^ G * N = 6 ^ G * u * N + F * 6 ^ G + 6 ^ G * η * N := by
        field_simp
      nlinarith
    exact_mod_cast key
  · have key : (W : ℝ) * N + F * 6 ^ G < m * 6 ^ G * N + 2 * N := by
      have h1 : u + F / N - η < (m : ℝ) := by push_cast at hclose; linarith
      have h2 : (u + F / N - η) * 6 ^ G * N < (m : ℝ) * 6 ^ G * N := by
        have := mul_lt_mul_of_pos_right h1 h6
        exact mul_lt_mul_of_pos_right this hN'
      have h3 : (u + F / N - η) * 6 ^ G * N = 6 ^ G * u * N + F * 6 ^ G - 6 ^ G * η * N := by
        field_simp
      nlinarith
    exact_mod_cast key

/-- The binary digits of the real written by `X`. -/
def Yof (X : ℕ → Fin 6) : ℕ → Fin 2 := expansion 2 (by norm_num) (realOf 6 X)

theorem realOf_mem6 {X : ℕ → Fin 6} (hX : NotEventuallyTop 6 X) :
    0 ≤ realOf 6 X ∧ realOf 6 X < 1 := by
  refine ⟨realOf_nonneg (b := 6) (by norm_num) X, realOf_lt_one (b := 6) (by norm_num) X ?_⟩
  obtain ⟨m, _, hm⟩ := hX 0
  exact ⟨m, hm⟩

/-- A hypothesis is a shift of `x` by `e / 2^(bs k + 1)` with `e ∈ shiftE k`. -/
theorem hyp_shift {X : ℕ → Fin 6} (hX : NotEventuallyTop 6 X) (k : ℕ) (h : Fin 2) :
    ∃ e ∈ shiftE k, e < 2 ^ (bs k + 1) ∧
      realOf 2 (Function.update (Yof X) (bs k) h) =
        Int.fract (realOf 6 X + (e : ℝ) / ((2 ^ (bs k + 1) : ℕ) : ℝ)) := by
  obtain ⟨hx0, hx1⟩ := realOf_mem6 hX
  have hN : 2 ≤ 2 ^ (bs k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (bs k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hh : (h : ℕ) = (Yof X (bs k) : ℕ)
  · refine ⟨0, by simp [shiftE], by omega, ?_⟩
    have : h = Yof X (bs k) := Fin.ext hh
    rw [this, Function.update_eq_self, Yof, realOf_expansion (b := 2) le_rfl hx0 hx1]
    simp [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  · have hs := Gen4.hyp_eq_fract (q := 2) le_rfl hx0 hx1 (bs k) h hh
    refine ⟨Gen4.shiftNum (2 ^ (bs k + 1)) h (Yof X (bs k)), ?_, ?_, hs⟩
    · have h1 := h.isLt
      have h2 := (Yof X (bs k)).isLt
      unfold Gen4.shiftNum shiftE
      split_ifs with hlt
      · simp; omega
      · simp; omega
    · have h1 := h.isLt
      have h2 := (Yof X (bs k)).isLt
      unfold Gen4.shiftNum
      split_ifs <;> omega

theorem tailVal_bounds (X : ℕ → Fin 6) (hX : NotEventuallyTop 6 X) (s G : ℕ) :
    ((winVal X s G : ℕ) : ℝ) ≤ (6 : ℝ) ^ G * realOf 6 (tailSeq X (s + 1)) ∧
      (6 : ℝ) ^ G * realOf 6 (tailSeq X (s + 1)) < (winVal X s G : ℝ) + 1 := by
  have hsplit := pow_mul_realOf_tail (b := 6) (by norm_num) (tailSeq X (s + 1)) G
  have ht0 := realOf_nonneg (b := 6) (by norm_num) (tailSeq (tailSeq X (s + 1)) G)
  have ht1 := realOf_tail_lt_one (b := 6) (by norm_num) (notEventuallyTop_tail (b := 6)
    hX (s + 1)) G
  have : (winVal X s G : ℝ) = (prefixVal 6 (tailSeq X (s + 1)) G : ℝ) := rfl
  rw [this]
  push_cast at hsplit ⊢
  constructor <;> linarith

/-- **Completeness of the column test.** Once the precision reaches `bs (k + 1)`, a column is
decided unless the gap after it is bad. -/
theorem colDecided_of {X : ℕ → Fin 6} (hX : NotEventuallyTop 6 X) {f s k a : ℕ}
    (hs : s ∈ pts k) (ha : a < 2) (hf : bs (k + 1) ≤ f) (hbad : X ∉ Bad62 s) :
    colDecided (Gen4.prefixList (zeroBlind (Yof X)) f) f s a = true := by
  obtain ⟨hx0, hx1⟩ := realOf_mem6 hX
  set Y := Yof X
  have hY : NotEventuallyTop 2 Y := notEventuallyTop_expansion (b := 2) le_rfl hx0 hx1
  have hkf : bs k < f := lt_of_lt_of_le (bs_lt_succ k) hf
  have hprec : prec f k = bs (k + 1) := min_eq_right hf
  by_contra hcon
  rw [Bool.not_eq_true] at hcon
  unfold colDecided at hcon
  rw [hypPrefix_eq Y hs ha hkf, winOf_eq hs, hprec] at hcon
  set Z := zb k (Function.update Y (bs k) ⟨a, ha⟩)
  have hZ : NotEventuallyTop 2 Z := notEventuallyTop_zb (notEventuallyTop_update' hY _ _) k
  obtain ⟨M, hM⟩ := close_of_not_decided hZ hcon
  -- the hypothesis as a shift of `x`
  obtain ⟨e, he, heN, hyp⟩ := hyp_shift hX k ⟨a, ha⟩
  obtain ⟨n, hn⟩ := scaled_zb (Function.update Y (bs k) ⟨a, ha⟩)
    (fun k' hk' => bs_lt_of_mem_pts hs hk')
  set N := 2 ^ (bs k + 1)
  have hN : 0 < N := by positivity
  set x := realOf 6 X
  -- `fract (x + e / N) = x + e / N - j`
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Int.fract (x + (e : ℝ) / (N : ℕ)) = x + (e : ℝ) / (N : ℕ) - j :=
    ⟨⌊x + (e : ℝ) / (N : ℕ)⌋, rfl⟩
  -- `6^(s+1) x = P + u`
  have hsplit := pow_mul_realOf_tail (b := 6) (by norm_num) X (s + 1)
  set u := realOf 6 (tailSeq X (s + 1))
  have hu0 := realOf_nonneg (b := 6) (by norm_num) (tailSeq X (s + 1))
  have hu1 := realOf_tail_lt_one (b := 6) (by norm_num) hX (s + 1)
  -- `6^(s+1) e / N = Q + F / N`
  set F := 6 ^ (s + 1) * e % N
  set Q := 6 ^ (s + 1) * e / N
  have hQF : ((6 ^ (s + 1) * e : ℕ) : ℝ) = N * Q + F := by
    exact_mod_cast (Nat.div_add_mod (6 ^ (s + 1) * e) N).symm
  have hNR : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hFN : F < N := Nat.mod_lt _ hN
  -- the integer
  set I : ℤ := (prefixVal 6 X (s + 1) : ℤ) + Q - 6 ^ (s + 1) * j - 6 * n with hI
  have hrel : (6 : ℝ) ^ (s + 1) * realOf 2 Z = I + u + (F : ℝ) / N := by
    have e1 : (6 : ℝ) ^ (s + 1) * realOf 2 Z =
        (6 : ℝ) ^ (s + 1) * realOf 2 (Function.update Y (bs k) ⟨a, ha⟩) - ((6 * n : ℕ) : ℝ) := by
      rw [hn]; ring
    rw [e1, hyp, hj]
    have e2 : (6 : ℝ) ^ (s + 1) * ((e : ℝ) / (N : ℕ)) = Q + F / N := by
      rw [mul_div_assoc', div_eq_iff hNR]
      have : ((6 : ℝ) ^ (s + 1) * e) = ((6 ^ (s + 1) * e : ℕ) : ℝ) := by push_cast; ring
      rw [this, hQF]
      field_simp
    have e3 : (6 : ℝ) ^ (s + 1) * x = prefixVal 6 X (s + 1) + u := by exact_mod_cast hsplit
    rw [hI]
    push_cast
    rw [mul_sub, mul_add, e2, e3]
    ring
  set M' : ℤ := (M : ℤ) - I with hM'
  have hclose : |u + (F : ℝ) / N - (M' : ℝ)| < (6 : ℝ) ^ (s + 1) / 2 ^ bs (k + 1) := by
    have : u + (F : ℝ) / N - (M' : ℝ) = (6 : ℝ) ^ (s + 1) * realOf 2 Z - M := by
      rw [hrel, hM']; push_cast; ring
    rw [this]
    exact hM
  -- the gap value
  have hG : (6 : ℝ) ^ Gp k * ((6 : ℝ) ^ (s + 1) / 2 ^ bs (k + 1)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one (by positivity), ← pow_add]
    have hsk : s + 1 + Gp k ≤ bs k + Gp k := by
      obtain ⟨t, ht, rfl⟩ := mem_pts.mp hs
      have := pt_lt_bs ht
      omega
    calc (6 : ℝ) ^ (Gp k + (s + 1)) ≤ (6 : ℝ) ^ (bs k + Gp k) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (2 : ℝ) ^ bs (k + 1) := by exact_mod_cast six_pow_le_two_pow k
  obtain ⟨hw0, hw1⟩ := tailVal_bounds X hX s (Gp k)
  apply hbad
  refine ⟨e, ?_, ?_⟩
  · rw [winOf_eq hs]; exact he
  · rw [winOf_eq hs]
    exact nearBad_of_close hN hFN hw0 hw1 hu1 hu0 hG hclose

end KLIndep.W62
