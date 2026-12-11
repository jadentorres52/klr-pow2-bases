module

public import KLIndep.WG.Attack
public import KLIndep.Gen4.Hypothesis

/-!
# The attacker's column evaluations as digits of hypotheses (general pair)

As `KLIndep.W62.Hyp`, for base-`q` digits `Y` of `x` and base-`b` columns: zeroing the coarser
blind spots moves `b^(s+1) x` by multiples of `b` (`scaled_zb`, via `q^(be k' + 1) ∣ b^s`), so a
decided column gives digit `s` of the hypothesis (`colDigit_eq`), and once `f ≥ be (k + 1)` a
column is decided unless the gap after it is bad for one of the shifts `0, ±j/q^(be k + 1)`
(`colDecided_of`).
-/

@[expose] public section

noncomputable section

namespace KLIndep.WG

open KLBase KLGen KLGen.AffineCode KLIndep.ShiftCode KLIndep.RankBound

/-! ### Zeroing coarse blind spots -/

/-- Zero the blind spots `be 0, …, be (k - 1)`. -/
def zb (q b : ℕ) [NeZero q] : ℕ → (ℕ → Fin q) → (ℕ → Fin q)
  | 0, W => W
  | k + 1, W => Function.update (zb q b k W) (be q b k) 0

/-- All blind spots set to `0`. -/
def zeroBlind (q b : ℕ) [NeZero q] (Y : ℕ → Fin q) : ℕ → Fin q :=
  fun p => if isBlind q b p then 0 else Y p

variable {q b : ℕ} [hG : Fact (GoodG q b)] [NeZero q] [NeZero b]

theorem qpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
theorem bpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)

theorem zb_apply (k : ℕ) (W : ℕ → Fin q) (p : ℕ) :
    zb q b k W p = if (∃ k' < k, be q b k' = p) then 0 else W p := by
  induction k with
  | zero => simp [zb]
  | succ k ih =>
    simp only [zb]
    by_cases hp : p = be q b k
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

theorem notEventuallyTop_updateQ {Z : ℕ → Fin q} (hZ : NotEventuallyTop q Z) (β : ℕ)
    (h : Fin q) : NotEventuallyTop q (Function.update Z β h) := by
  intro n
  obtain ⟨m, hm, hm'⟩ := hZ (n + β + 1)
  refine ⟨m, by omega, ?_⟩
  rw [Function.update_of_ne (by omega)]
  exact hm'

theorem notEventuallyTop_zb {W : ℕ → Fin q} (hW : NotEventuallyTop q W) (k : ℕ) :
    NotEventuallyTop q (zb q b k W) := by
  induction k with
  | zero => exact hW
  | succ k ih => exact notEventuallyTop_updateQ ih (be q b k) 0

/-- Zeroing coarse base-`q` digits changes `b^(s+1)` times the real by a multiple of `b`. -/
theorem scaled_zb (W : ℕ → Fin q) {k s : ℕ} (hks : ∀ k' < k, q ^ (be q b k' + 1) ∣ b ^ s) :
    ∃ n : ℕ, (b : ℝ) ^ (s + 1) * realOf q W =
      (b : ℝ) ^ (s + 1) * realOf q (zb q b k W) + ((b * n : ℕ) : ℝ) := by
  have hq := two_le_q (gd : GoodG q b)
  induction k with
  | zero => exact ⟨0, by simp [zb]⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih (fun k' hk' => hks k' (by omega))
    obtain ⟨c, hc⟩ := hks k (by omega)
    set V := zb q b k W
    have hupd := realOf_update (b := q) hq V (be q b k) 0
    refine ⟨n + (V (be q b k) : ℕ) * c, ?_⟩
    simp only [zb]
    rw [hupd, hn]
    have h2 : (q : ℝ) ^ (be q b k + 1) ≠ 0 := by
      have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      positivity
    have key : (b : ℝ) ^ (s + 1) / (q : ℝ) ^ (be q b k + 1) = b * c := by
      rw [div_eq_iff h2, pow_succ]
      have : ((b ^ s : ℕ) : ℝ) = ((q ^ (be q b k + 1) * c : ℕ) : ℝ) := by rw [hc]
      push_cast at this
      rw [this]
      ring
    push_cast
    have : (b : ℝ) ^ (s + 1) * (((0 : Fin q) : ℝ) - ((V (be q b k) : ℕ) : ℝ)) /
        (q : ℝ) ^ (be q b k + 1) =
          -(((V (be q b k) : ℕ) : ℝ)) * ((b : ℝ) ^ (s + 1) / q ^ (be q b k + 1)) := by
      simp; ring
    rw [mul_add, mul_div_assoc', this, key]
    ring

/-- Digit `s` is unchanged by zeroing coarse base-`q` digits. -/
theorem digit_zb (W : ℕ → Fin q) {k s : ℕ} (hks : ∀ k' < k, q ^ (be q b k' + 1) ∣ b ^ s) :
    expansion b bpos (realOf q W) s = expansion b bpos (realOf q (zb q b k W)) s := by
  have hq := two_le_q (gd : GoodG q b)
  obtain ⟨n, hn⟩ := scaled_zb W hks
  apply Fin.ext
  simp only [expansion, digitNat]
  push_cast
  rw [hn, Nat.floor_add_natCast (by have := realOf_nonneg (b := q) hq (zb q b k W); positivity)]
  push_cast
  rw [Nat.add_mul_mod_self_left]

/-! ### Prefixes -/

theorem prefixList_take (Z : ℕ → Fin q) {f f' : ℕ} (h : f' ≤ f) :
    (Gen4.prefixList Z f).take f' = Gen4.prefixList Z f' := by
  simp [Gen4.prefixList, List.take_range, min_eq_left h, ← List.map_take]

theorem prefixList_set' (Z : ℕ → Fin q) (f β : ℕ) {h : ℕ} (hh : h < q) :
    (Gen4.prefixList Z f).set β h = Gen4.prefixList (Function.update Z β ⟨h, hh⟩) f := by
  apply List.ext_getElem
  · simp [Gen4.prefixList]
  · intro r h1 h2
    simp only [List.getElem_set, Gen4.prefixList, List.getElem_map, List.getElem_range]
    split_ifs with hr
    · subst hr; simp
    · rw [Function.update_of_ne (Ne.symm hr)]

theorem prefixList_congr {Z Z' : ℕ → Fin q} {f : ℕ} (h : ∀ p < f, Z p = Z' p) :
    Gen4.prefixList Z f = Gen4.prefixList Z' f := by
  unfold Gen4.prefixList
  apply List.map_congr_left
  intro p hp
  rw [h p (List.mem_range.mp hp)]

omit hG [NeZero q] [NeZero b] in
theorem prec_le (f k : ℕ) : prec q b f k ≤ f := min_le_left _ _

/-- **The attacker's prefix.** -/
theorem hypPrefix_eq (Y : ℕ → Fin q) {f s k a : ℕ} (hs : s ∈ pts q b k) (ha : a < q)
    (hf : be q b k < f) :
    hypPrefix q b (Gen4.prefixList (zeroBlind q b Y) f) f s a =
      Gen4.prefixList (zb q b k (Function.update Y (be q b k) ⟨a, ha⟩)) (prec q b f k) := by
  have H : GoodG q b := gd
  unfold hypPrefix
  rw [winOf_eq hs, prefixList_take _ (prec_le f k)]
  rw [prefixList_set' _ _ _ ha]
  apply prefixList_congr
  intro p hp
  have hpk : p < be q b (k + 1) := lt_of_lt_of_le hp (min_le_right _ _)
  rw [zb_apply]
  by_cases hpb : p = be q b k
  · subst hpb
    rw [Function.update_self, if_neg, Function.update_self]
    rintro ⟨k', hk', h⟩
    exact absurd (be_strictMono H hk') (by omega)
  · rw [Function.update_of_ne hpb, Function.update_of_ne hpb]
    unfold zeroBlind
    by_cases hb : isBlind q b p = true
    · obtain ⟨k'', rfl⟩ := isBlind_iff.mp hb
      rw [if_pos hb, if_pos]
      refine ⟨k'', ?_, rfl⟩
      have h1 : k'' < k + 1 := (be_strictMono H).lt_iff_lt.mp hpk
      have h2 : k'' ≠ k := fun h => hpb (by rw [h])
      omega
    · rw [if_neg hb, if_neg]
      rintro ⟨k', _, h⟩
      exact hb (isBlind_iff.mpr ⟨k', h⟩)

theorem coarse_dvd {k s : ℕ} (hs : s ∈ pts q b k) : ∀ k' < k, q ^ (be q b k' + 1) ∣ b ^ s := by
  intro k' hk'
  obtain ⟨t, _, rfl⟩ := mem_pts.mp hs
  exact q_pow_dvd (gd : GoodG q b) (coarse_le (gd : GoodG q b) hk')

/-- **Soundness of a decided column.** -/
theorem colDigit_eq (Y : ℕ → Fin q) (hY : NotEventuallyTop q Y) {f s k a : ℕ}
    (hs : s ∈ pts q b k) (ha : a < q) (hf : be q b k < f)
    (hdec : colDecided q b (Gen4.prefixList (zeroBlind q b Y) f) f s a = true) :
    colDigit q b (Gen4.prefixList (zeroBlind q b Y) f) f s a =
      (expansion b bpos (realOf q (Function.update Y (be q b k) ⟨a, ha⟩)) s : ℕ) := by
  have hq := two_le_q (gd : GoodG q b)
  have hb := two_le_b (gd : GoodG q b)
  set Z := zb q b k (Function.update Y (be q b k) ⟨a, ha⟩)
  have hZ : NotEventuallyTop q Z := notEventuallyTop_zb (notEventuallyTop_updateQ hY _ _) k
  have hpre := hypPrefix_eq Y hs ha hf
  have hw := winOf_eq hs
  unfold colDecided at hdec
  unfold colDigit
  rw [hw, hpre] at hdec
  rw [hw, hpre]
  have hd := Gen4.digitsOf_lowB_eq (q := q) (b := b) hq hb hZ (prec q b f k) (s + 1) hdec
  have h1 := congrArg (fun l => l.getD s 0) hd
  simp only [Gen4.digitsOf, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show s < s + 1 by omega), Option.map_some, Option.getD_some,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one] at h1
  rw [h1, digit_zb (Function.update Y (be q b k) ⟨a, ha⟩) (coarse_dvd hs)]

/-! ### The bad gap values -/

/-- The gap value `V` puts `x + F / N` within two units (of `N / b^G`) of an integer. -/
def NearBad (b V N F G : ℕ) : Prop :=
  ∃ m ≤ 2, m * b ^ G * N < V * N + F * b ^ G + 2 * N ∧ V * N + F * b ^ G < m * b ^ G * N + 2 * N

/-- The shift numerators for the blind spot of window `k`. -/
def shiftE (q b k : ℕ) : Finset ℕ :=
  insert 0 (Finset.Ioo 0 q ∪ (Finset.Ioo 0 q).image (fun j => q ^ (be q b k + 1) - j))

/-- The bad event after a point `s`. -/
def BadG (q b s : ℕ) : Set (ℕ → Fin b) :=
  {X | ∃ e ∈ shiftE q b (winOf q b s), NearBad b (winVal X s (Gp q b (winOf q b s)))
    (q ^ (be q b (winOf q b s) + 1)) (b ^ (s + 1) * e % q ^ (be q b (winOf q b s) + 1))
    (Gp q b (winOf q b s))}

omit hG [NeZero q] [NeZero b] in
/-- Closeness to an integer from an undecided prefix. -/
theorem close_of_not_decided (hq : 2 ≤ q) {Z : ℕ → Fin q} (hZ : NotEventuallyTop q Z) {L w : ℕ}
    (h : Gen4.decided q b (Gen4.prefixList Z L) L w = false) :
    ∃ M : ℕ, |(b : ℝ) ^ w * realOf q Z - M| < (b : ℝ) ^ w / (q : ℝ) ^ L := by
  set V := prefixVal q Z L
  have hV : Gen4.valq q (Gen4.prefixList Z L) = V := Gen4.valq_prefixList Z L
  set K := b ^ w * V / q ^ L
  have hnd : (K + 1) * q ^ L < b ^ w * (V + 1) := by
    simp only [Gen4.decided, Gen4.lowB, hV, decide_eq_false_iff_not, not_le] at h
    exact h
  have hlo : b ^ w * V < (K + 1) * q ^ L := by
    have := Nat.lt_div_mul_add (a := b ^ w * V) (show 0 < q ^ L by
      exact pow_pos (by omega) _)
    rw [Nat.add_mul, one_mul]
    exact this
  have hsplit := pow_mul_realOf_tail (b := q) hq Z L
  have ht0 := realOf_nonneg (b := q) hq (tailSeq Z L)
  have ht1 := realOf_tail_lt_one (b := q) hq hZ L
  refine ⟨K + 1, ?_⟩
  have hL : (0 : ℝ) < (q : ℝ) ^ L := by
    have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hnd' : ((K : ℝ) + 1) * (q : ℝ) ^ L < (b : ℝ) ^ w * (V + 1) := by exact_mod_cast hnd
  have hlo' : (b : ℝ) ^ w * V < ((K : ℝ) + 1) * (q : ℝ) ^ L := by exact_mod_cast hlo
  have hz : (q : ℝ) ^ L * realOf q Z = V + realOf q (tailSeq Z L) := by exact_mod_cast hsplit
  have h6 : (0 : ℝ) ≤ (b : ℝ) ^ w := by positivity
  set t := realOf q (tailSeq Z L)
  have hz' : realOf q Z = ((V : ℝ) + t) / (q : ℝ) ^ L := by
    rw [eq_div_iff hL.ne', mul_comm]; exact hz
  have k1 : (b : ℝ) ^ w * (V + t) - (K + 1) * (q : ℝ) ^ L < (b : ℝ) ^ w := by nlinarith
  have k2 : (K + 1) * (q : ℝ) ^ L - (b : ℝ) ^ w * (V + t) < (b : ℝ) ^ w := by nlinarith
  have e1 : (b : ℝ) ^ w * realOf q Z - ((K + 1 : ℕ) : ℝ) =
      ((b : ℝ) ^ w * (V + t) - (K + 1) * (q : ℝ) ^ L) / (q : ℝ) ^ L := by
    rw [hz']; push_cast; field_simp
  have e2 : ((K + 1 : ℕ) : ℝ) - (b : ℝ) ^ w * realOf q Z =
      ((K + 1) * (q : ℝ) ^ L - (b : ℝ) ^ w * (V + t)) / (q : ℝ) ^ L := by
    rw [hz']; push_cast; field_simp
  rw [abs_lt]
  constructor
  · have : ((K + 1 : ℕ) : ℝ) - (b : ℝ) ^ w * realOf q Z < (b : ℝ) ^ w / (q : ℝ) ^ L := by
      rw [e2]; exact div_lt_div_of_pos_right k2 hL
    linarith
  · rw [e1]; exact div_lt_div_of_pos_right k1 hL

omit hG [NeZero q] [NeZero b] in
/-- A gap value from closeness of the shifted tail to an integer. -/
theorem nearBad_of_close (hb : 2 ≤ b) {u : ℝ} {W N F G : ℕ} (hN : 0 < N) (hF : F < N)
    (hu0 : (W : ℝ) ≤ (b : ℝ) ^ G * u) (hu1 : (b : ℝ) ^ G * u < W + 1) (hu : u < 1) (hu' : 0 ≤ u)
    {M : ℤ} {η : ℝ} (hη : (b : ℝ) ^ G * η ≤ 1) (hclose : |u + (F : ℝ) / N - M| < η) :
    NearBad b W N F G := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hFN : (F : ℝ) / N < 1 := by rw [div_lt_one hN']; exact_mod_cast hF
  have hF0 : (0 : ℝ) ≤ (F : ℝ) / N := by positivity
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have h6 : (0 : ℝ) < (b : ℝ) ^ G := by positivity
  have hη1 : η ≤ 1 := by
    have : (1 : ℝ) ≤ (b : ℝ) ^ G := one_le_pow₀ hb1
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
  · have key : (m : ℝ) * (b : ℝ) ^ G * N < W * N + F * (b : ℝ) ^ G + 2 * N := by
      have h1 : (m : ℝ) < u + F / N + η := by push_cast at hclose; linarith
      have h2 : (m : ℝ) * (b : ℝ) ^ G * N < (u + F / N + η) * (b : ℝ) ^ G * N := by
        have := mul_lt_mul_of_pos_right h1 h6
        exact mul_lt_mul_of_pos_right this hN'
      have h3 : (u + F / N + η) * (b : ℝ) ^ G * N =
          (b : ℝ) ^ G * u * N + F * (b : ℝ) ^ G + (b : ℝ) ^ G * η * N := by
        field_simp
      nlinarith
    exact_mod_cast key
  · have key : (W : ℝ) * N + F * (b : ℝ) ^ G < m * (b : ℝ) ^ G * N + 2 * N := by
      have h1 : u + F / N - η < (m : ℝ) := by push_cast at hclose; linarith
      have h2 : (u + F / N - η) * (b : ℝ) ^ G * N < (m : ℝ) * (b : ℝ) ^ G * N := by
        have := mul_lt_mul_of_pos_right h1 h6
        exact mul_lt_mul_of_pos_right this hN'
      have h3 : (u + F / N - η) * (b : ℝ) ^ G * N =
          (b : ℝ) ^ G * u * N + F * (b : ℝ) ^ G - (b : ℝ) ^ G * η * N := by
        field_simp
      nlinarith
    exact_mod_cast key

/-- The base-`q` digits of the real written by `X`. -/
def Yof (q b : ℕ) [NeZero q] (X : ℕ → Fin b) : ℕ → Fin q :=
  expansion q (Nat.pos_of_ne_zero (NeZero.ne q)) (realOf b X)

omit hG [NeZero q] [NeZero b] in
theorem realOf_memB (hb : 2 ≤ b) {X : ℕ → Fin b} (hX : NotEventuallyTop b X) :
    0 ≤ realOf b X ∧ realOf b X < 1 := by
  refine ⟨realOf_nonneg (b := b) hb X, realOf_lt_one (b := b) hb X ?_⟩
  obtain ⟨m, _, hm⟩ := hX 0
  exact ⟨m, hm⟩

/-- A hypothesis is a shift of `x` by `e / q^(be k + 1)` with `e ∈ shiftE k`. -/
theorem hyp_shift {X : ℕ → Fin b} (hX : NotEventuallyTop b X) (k : ℕ) (h : Fin q) :
    ∃ e ∈ shiftE q b k, e < q ^ (be q b k + 1) ∧
      realOf q (Function.update (Yof q b X) (be q b k) h) =
        Int.fract (realOf b X + (e : ℝ) / ((q ^ (be q b k + 1) : ℕ) : ℝ)) := by
  obtain ⟨hx0, hx1⟩ := realOf_memB (two_le_b (gd : GoodG q b)) hX
  have hq := two_le_q (gd : GoodG q b)
  have hN : q ≤ q ^ (be q b k + 1) := Nat.le_self_pow (by omega) q
  by_cases hh : (h : ℕ) = (Yof q b X (be q b k) : ℕ)
  · refine ⟨0, by simp [shiftE], by have := h.isLt; omega, ?_⟩
    have : h = Yof q b X (be q b k) := Fin.ext hh
    rw [this, Function.update_eq_self, Yof, realOf_expansion (b := q) hq hx0 hx1]
    simp [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  · have hs := Gen4.hyp_eq_fract (q := q) hq hx0 hx1 (be q b k) h hh
    refine ⟨Gen4.shiftNum (q ^ (be q b k + 1)) h (Yof q b X (be q b k)), ?_, ?_, hs⟩
    · obtain ⟨j, hj0, hjq, hj⟩ := Gen4.shiftNum_mem (q ^ (be q b k + 1)) h.isLt
        (Yof q b X (be q b k)).isLt hh
      simp only [shiftE, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image]
      rcases hj with hj | hj
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨j, ⟨hj0, hjq⟩, hj.symm⟩)
    · have h1 := h.isLt
      have h2 := (Yof q b X (be q b k)).isLt
      unfold Gen4.shiftNum
      split_ifs <;> omega

omit hG [NeZero q] [NeZero b] in
theorem tailVal_bounds (hb : 2 ≤ b) (X : ℕ → Fin b) (hX : NotEventuallyTop b X) (s G : ℕ) :
    ((winVal X s G : ℕ) : ℝ) ≤ (b : ℝ) ^ G * realOf b (tailSeq X (s + 1)) ∧
      (b : ℝ) ^ G * realOf b (tailSeq X (s + 1)) < (winVal X s G : ℝ) + 1 := by
  have hsplit := pow_mul_realOf_tail (b := b) hb (tailSeq X (s + 1)) G
  have ht0 := realOf_nonneg (b := b) hb (tailSeq (tailSeq X (s + 1)) G)
  have ht1 := realOf_tail_lt_one (b := b) hb (notEventuallyTop_tail (b := b)
    hX (s + 1)) G
  have : (winVal X s G : ℝ) = (prefixVal b (tailSeq X (s + 1)) G : ℝ) := rfl
  rw [this]
  push_cast at hsplit ⊢
  constructor <;> linarith

/-- **Completeness of the column test.** -/
theorem colDecided_of {X : ℕ → Fin b} (hX : NotEventuallyTop b X) {f s k a : ℕ}
    (hs : s ∈ pts q b k) (ha : a < q) (hf : be q b (k + 1) ≤ f) (hbad : X ∉ BadG q b s) :
    colDecided q b (Gen4.prefixList (zeroBlind q b (Yof q b X)) f) f s a = true := by
  have H : GoodG q b := gd
  have hq := two_le_q H
  have hb := two_le_b H
  obtain ⟨hx0, hx1⟩ := realOf_memB (two_le_b (gd : GoodG q b)) hX
  have hY : NotEventuallyTop q (Yof q b X) := notEventuallyTop_expansion (b := q) hq hx0 hx1
  have hkf : be q b k < f := lt_of_lt_of_le (by have := be_lt_succ H k; omega) hf
  have hprec : prec q b f k = be q b (k + 1) := min_eq_right hf
  by_contra hcon
  rw [Bool.not_eq_true] at hcon
  unfold colDecided at hcon
  rw [hypPrefix_eq (Yof q b X) hs ha hkf, winOf_eq hs, hprec] at hcon
  set Z := zb q b k (Function.update (Yof q b X) (be q b k) ⟨a, ha⟩)
  have hZ : NotEventuallyTop q Z := notEventuallyTop_zb (notEventuallyTop_updateQ hY _ _) k
  obtain ⟨M, hM⟩ := close_of_not_decided hq hZ hcon
  obtain ⟨e, he, heN, hyp⟩ := hyp_shift hX k ⟨a, ha⟩
  obtain ⟨n, hn⟩ := scaled_zb (Function.update (Yof q b X) (be q b k) ⟨a, ha⟩) (coarse_dvd hs)
  set N := q ^ (be q b k + 1)
  have hN : 0 < N := pow_pos (by omega) _
  set x := realOf b X
  obtain ⟨j, hj⟩ : ∃ j : ℤ, Int.fract (x + (e : ℝ) / (N : ℕ)) = x + (e : ℝ) / (N : ℕ) - j :=
    ⟨⌊x + (e : ℝ) / (N : ℕ)⌋, rfl⟩
  have hsplit := pow_mul_realOf_tail (b := b) hb X (s + 1)
  set u := realOf b (tailSeq X (s + 1))
  have hu0 := realOf_nonneg (b := b) hb (tailSeq X (s + 1))
  have hu1 := realOf_tail_lt_one (b := b) hb hX (s + 1)
  set F := b ^ (s + 1) * e % N
  set Q := b ^ (s + 1) * e / N
  have hQF : ((b ^ (s + 1) * e : ℕ) : ℝ) = N * Q + F := by
    exact_mod_cast (Nat.div_add_mod (b ^ (s + 1) * e) N).symm
  have hNR : ((N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hFN : F < N := Nat.mod_lt _ hN
  set I : ℤ := (prefixVal b X (s + 1) : ℤ) + Q - b ^ (s + 1) * j - b * n with hI
  have hrel : (b : ℝ) ^ (s + 1) * realOf q Z = I + u + (F : ℝ) / N := by
    have e1 : (b : ℝ) ^ (s + 1) * realOf q Z =
        (b : ℝ) ^ (s + 1) * realOf q (Function.update (Yof q b X) (be q b k) ⟨a, ha⟩) -
          ((b * n : ℕ) : ℝ) := by
      rw [hn]; ring
    rw [e1, hyp, hj]
    have e2 : (b : ℝ) ^ (s + 1) * ((e : ℝ) / (N : ℕ)) = Q + F / N := by
      rw [mul_div_assoc', div_eq_iff hNR]
      have : ((b : ℝ) ^ (s + 1) * e) = ((b ^ (s + 1) * e : ℕ) : ℝ) := by push_cast; ring
      rw [this, hQF]
      field_simp
    have e3 : (b : ℝ) ^ (s + 1) * x = prefixVal b X (s + 1) + u := by exact_mod_cast hsplit
    rw [hI]
    push_cast
    rw [mul_sub, mul_add, e2, e3]
    ring
  set M' : ℤ := (M : ℤ) - I with hM'
  have hclose : |u + (F : ℝ) / N - (M' : ℝ)| < (b : ℝ) ^ (s + 1) / (q : ℝ) ^ be q b (k + 1) := by
    have : u + (F : ℝ) / N - (M' : ℝ) = (b : ℝ) ^ (s + 1) * realOf q Z - M := by
      rw [hrel, hM']; push_cast; ring
    rw [this]
    exact hM
  have hG : (b : ℝ) ^ Gp q b k * ((b : ℝ) ^ (s + 1) / (q : ℝ) ^ be q b (k + 1)) ≤ 1 := by
    have hqp : (0 : ℝ) < (q : ℝ) ^ be q b (k + 1) := by
      have : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      positivity
    rw [mul_div_assoc', div_le_one hqp, ← pow_add]
    obtain ⟨t, ht, rfl⟩ := mem_pts.mp hs
    have := tiny H ht
    rw [show Gp q b k + (pt q b k t + 1) = pt q b k t + 1 + Gp q b k by ring]
    exact_mod_cast this
  obtain ⟨hw0, hw1⟩ := tailVal_bounds hb X hX s (Gp q b k)
  apply hbad
  refine ⟨e, ?_, ?_⟩
  · rw [winOf_eq hs]; exact he
  · rw [winOf_eq hs]
    exact nearBad_of_close hb hN hFN hw0 hw1 hu1 hu0 hG hclose

end KLIndep.WG
