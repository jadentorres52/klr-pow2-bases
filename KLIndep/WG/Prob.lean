module

public import KLIndep.WG.Coupled
public import KLIndep.Gen4.Prob

/-!
# Misleading codes are rare (general pair)

As `KLIndep.W62.Prob`, with `2q - 1` shift numerators per window (`0`, `j` and `N - j` for
`0 < j < q`) and the carry bound `λ = lamQ B`, `B = b^m`:

* `law_badG_le`: the bad gap event after a point of window `k` has probability at most
  `12 (2q - 1) b^-(Gp k)`; `law_badAll_le`: over all windows `≥ i`, at most `2 · 2^-i`;
* `law_misled_le`: misleading codes for the index `i` have probability at most
  `2 · 2^-i + λ^(i+10) / (1 - 2 λ^(8B))`, since `(2q - 1) λ^K ≤ 1` for `K = 8Bq`;
* `ae_eventually_not_misled`: almost surely only finitely many indices are misleading.
-/

@[expose] public section

noncomputable section

namespace KLIndep.WG

open MeasureTheory ProbabilityTheory KLBase KLGen KLIndep.Slice KLIndep.RankBound
open KLIndep.ShiftCode KLGen.AffineCode Filter
open scoped ENNReal BigOperators

/-! ### Bad gap values -/

theorem card_le_four {S : Finset ℕ} (h : ∀ a ∈ S, ∀ b ∈ S, a < b + 4) : S.card ≤ 4 := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  · have hsub : S ⊆ Finset.Ico (S.min' hS) (S.min' hS + 4) := by
      intro a ha
      simp only [Finset.mem_Ico]
      exact ⟨S.min'_le a ha, h a ha _ (S.min'_mem hS)⟩
    calc S.card ≤ (Finset.Ico (S.min' hS) (S.min' hS + 4)).card := Finset.card_le_card hsub
      _ = 4 := by simp

theorem card_nearBad_m (b B N F G m : ℕ) (hN : 0 < N) :
    ((Finset.range B).filter (fun W => m * b ^ G * N < W * N + F * b ^ G + 2 * N ∧
      W * N + F * b ^ G < m * b ^ G * N + 2 * N)).card ≤ 4 := by
  apply card_le_four
  intro a ha c hc
  simp only [Finset.mem_filter] at ha hc
  have h1 : a * N < (c + 4) * N := by nlinarith [ha.2.2, hc.2.1]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem card_shiftE (q b k : ℕ) (hq : 1 ≤ q) : (shiftE q b k).card ≤ 2 * q - 1 := by
  unfold shiftE
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 := Finset.card_union_le (Finset.Ioo 0 q)
    ((Finset.Ioo 0 q).image (fun j => q ^ (be q b k + 1) - j))
  have h2 := Finset.card_image_le (s := Finset.Ioo 0 q) (f := fun j => q ^ (be q b k + 1) - j)
  have h3 : (Finset.Ioo 0 q).card = q - 1 := by simp
  omega

open Classical in
theorem card_badG (q b s k : ℕ) (hq : 1 ≤ q) :
    ((Finset.range (b ^ Gp q b k)).filter (fun W => ∃ e ∈ shiftE q b k,
      NearBad b W (q ^ (be q b k + 1)) (b ^ (s + 1) * e % q ^ (be q b k + 1)) (Gp q b k))).card ≤
        12 * (2 * q - 1) := by
  classical
  set N := q ^ (be q b k + 1)
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · have hempty : (Finset.range (b ^ Gp q b k)).filter (fun W => ∃ e ∈ shiftE q b k,
        NearBad b W N (b ^ (s + 1) * e % N) (Gp q b k)) = ∅ := by
      ext W
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro - ⟨e, -, m, -, h1, h2⟩
      rw [hN0] at h1 h2
      simp at h1 h2 <;> omega
    rw [hempty]; simp
  have hsub : (Finset.range (b ^ Gp q b k)).filter (fun W => ∃ e ∈ shiftE q b k, NearBad b W N
      (b ^ (s + 1) * e % N) (Gp q b k)) ⊆ (shiftE q b k).biUnion (fun e =>
        (Finset.range 3).biUnion (fun m => (Finset.range (b ^ Gp q b k)).filter (fun W =>
          m * b ^ Gp q b k * N < W * N + (b ^ (s + 1) * e % N) * b ^ Gp q b k + 2 * N ∧
            W * N + (b ^ (s + 1) * e % N) * b ^ Gp q b k < m * b ^ Gp q b k * N + 2 * N))) := by
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_range] at hW
    obtain ⟨hWB, e, he, m, hm, h1, h2⟩ := hW
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨e, he, m, by omega, hWB, h1, h2⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ e ∈ shiftE q b k, ((Finset.range 3).biUnion _).card ≤ ∑ _e ∈ shiftE q b k, 12 := by
        apply Finset.sum_le_sum
        intro e _
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ m ∈ Finset.range 3, _ ≤ ∑ _m ∈ Finset.range 3, 4 :=
              Finset.sum_le_sum fun m _ => card_nearBad_m _ _ _ _ _ m hN
          _ = 12 := by simp
    _ = (shiftE q b k).card * 12 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 12 * (2 * q - 1) := by have := card_shiftE q b k hq; nlinarith

variable {q b : ℕ} [hG : Fact (GoodG q b)] [NeZero q] [NeZero b]
variable {𝔭 : ℕ} [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)]
  (B : ℕ → AffineBlock b 𝔭)
  (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
  (hconf : ∀ n, ∀ p ∈ (B n).support, ∃ k, p ∈ pts q b k)

include hconf in
theorem law_badG_le {s k : ℕ} (hs : s ∈ pts q b k) :
    BlockProduct.law B hdis (BadG q b s) ≤
      ((12 * (2 * q - 1) : ℕ) : ℝ≥0∞) * ((b : ℝ≥0∞)⁻¹) ^ Gp q b k := by
  classical
  set N := q ^ (be q b k + 1)
  set P : ℕ → Prop := fun W => ∃ e ∈ shiftE q b k, NearBad b W N (b ^ (s + 1) * e % N)
    (Gp q b k)
  have hB : BadG q b s = {X | P (winVal X s (Gp q b k))} := by
    ext X
    simp only [BadG, winOf_eq hs, Set.mem_ofPred_eq, P, N]
  have hdep : DependsOn (fun X : ℕ → Fin b => X ∈ BadG q b s)
      (((∅ : Finset ℕ) ∪ windowCoords s (Gp q b k) : Finset ℕ) : Set ℕ) := by
    rw [Finset.empty_union, hB]
    intro X Y h
    exact window_dependsOn (b := b) s (Gp q b k) P h
  have hfree : ∀ n, Disjoint (windowCoords s (Gp q b k)) (B n).support := by
    intro n
    rw [Finset.disjoint_left]
    intro r hr hrB
    obtain ⟨k', hk'⟩ := hconf n r hrB
    exact gap_free hs hr hk'
  apply Slice.law_le_of_slice B hdis (Finset.disjoint_empty_left _) hfree _ hdep
  intro X
  have hsec : sec (BadG q b s) (windowCoords s (Gp q b k)) X =
      {X | P (winVal X s (Gp q b k))} := by
    rw [hB]
    ext Y
    have := window_dependsOn (b := b) s (Gp q b k) P
      (x := merge (windowCoords s (Gp q b k)) X Y) (y := Y)
      (fun n hn => by
        have hn' : n ∈ windowCoords s (Gp q b k) := hn
        simp [merge, hn'])
    exact iff_of_eq this
  rw [hsec, uniform_window (b := b) s (Gp q b k) P]
  gcongr
  have := card_badG q b s k (by have := two_le_q (gd : GoodG q b); omega)
  exact_mod_cast this

variable (q b) in
/-- The bad gap events after the points of the windows `≥ i`. -/
def badAll (i : ℕ) : Set (ℕ → Fin b) :=
  ⋃ (k : ℕ), ⋃ (t : Fin (Pn (i + k))), BadG q b (pt q b (i + k) t)

omit [NeZero q] [NeZero b] in
theorem window_bound (n : ℕ) :
    ((Pn n : ℕ) : ℝ≥0∞) * (((12 * (2 * q - 1) : ℕ) : ℝ≥0∞) * ((b : ℝ≥0∞)⁻¹) ^ Gp q b n) ≤
      ((2 : ℝ≥0∞)⁻¹) ^ n := by
  have H : GoodG q b := gd
  have hb := two_le_b H
  have hnat : (n + 1) * (12 * (2 * q - 1)) * 2 ^ n ≤ b ^ Gp q b n := by
    have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h2 : q < 2 ^ q := Nat.lt_two_pow_self
    have h12 : 12 * (2 * q - 1) ≤ 2 ^ 5 * 2 ^ q := by norm_num; omega
    calc (n + 1) * (12 * (2 * q - 1)) * 2 ^ n ≤ 2 ^ n * (2 ^ 5 * 2 ^ q) * 2 ^ n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h12) le_rfl
      _ = 2 ^ (2 * n + q + 5) := by ring
      _ ≤ 2 ^ Gp q b n := Nat.pow_le_pow_right (by norm_num) (by unfold Gp; omega)
      _ ≤ b ^ Gp q b n := Nat.pow_le_pow_left hb _
  unfold Pn
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le]
  rw [show ((n + 1 : ℕ) : ℝ≥0∞) * (((12 * (2 * q - 1) : ℕ) : ℝ≥0∞) *
      ((b : ℝ≥0∞) ^ Gp q b n)⁻¹) * 2 ^ n =
      (((n + 1) * (12 * (2 * q - 1)) * 2 ^ n : ℕ) : ℝ≥0∞) / ((b ^ Gp q b n : ℕ) : ℝ≥0∞) by
    push_cast; rw [div_eq_mul_inv]; ring]
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  exact_mod_cast hnat

include hconf in
theorem law_badAll_le (i : ℕ) :
    BlockProduct.law B hdis (badAll q b i) ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ i := by
  calc BlockProduct.law B hdis (badAll q b i)
      ≤ ∑' k : ℕ, BlockProduct.law B hdis
          (⋃ (t : Fin (Pn (i + k))), BadG q b (pt q b (i + k) t)) :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ i * ((2 : ℝ≥0∞)⁻¹) ^ k := by
        gcongr with k
        refine (measure_iUnion_fintype_le _ _).trans ?_
        calc ∑ t : Fin (Pn (i + k)), BlockProduct.law B hdis (BadG q b (pt q b (i + k) t))
            ≤ ∑ _t : Fin (Pn (i + k)), ((12 * (2 * q - 1) : ℕ) : ℝ≥0∞) *
                ((b : ℝ≥0∞)⁻¹) ^ Gp q b (i + k) :=
              Finset.sum_le_sum fun t _ =>
                law_badG_le B hdis hconf (mem_pts.mpr ⟨t.val, t.isLt, rfl⟩)
          _ = ((Pn (i + k) : ℕ) : ℝ≥0∞) * (((12 * (2 * q - 1) : ℕ) : ℝ≥0∞) *
                ((b : ℝ≥0∞)⁻¹) ^ Gp q b (i + k)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ (i + k) := window_bound (q := q) (b := b) (i + k)
          _ = ((2 : ℝ≥0∞)⁻¹) ^ i * ((2 : ℝ≥0∞)⁻¹) ^ k := pow_add _ _ _
    _ = 2 * ((2 : ℝ≥0∞)⁻¹) ^ i := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

omit hG [NeZero q] [NeZero b] in
theorem mem_badAll {i k s : ℕ} (hik : i ≤ k) (hs : s ∈ pts q b k) {X : ℕ → Fin b}
    (hX : X ∈ BadG q b s) : X ∈ badAll q b i := by
  obtain ⟨t, ht, rfl⟩ := mem_pts.mp hs
  simp only [badAll, Set.mem_iUnion]
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  exact ⟨d, ⟨t, ht⟩, hX⟩

omit [NeZero q] [NeZero b] in
/-- A bad window for a shift of `shiftE` is a bad gap value. -/
theorem badG_of_badWindow {X : ℕ → Fin b} {s k e : ℕ} (hs : s ∈ pts q b k)
    (he : e ∈ shiftE q b k) (hb : BadWindow X (q ^ (be q b k + 1)) e s (Gp q b k)) :
    X ∈ BadG q b s := by
  have H : GoodG q b := gd
  refine ⟨e, by rw [winOf_eq hs]; exact he, ?_⟩
  rw [winOf_eq hs]
  obtain ⟨h1, h2⟩ := hb
  have hN : 0 < q ^ (be q b k + 1) := pow_pos (by have := two_le_q H; omega) _
  have hF : b ^ (s + 1) * e % q ^ (be q b k + 1) < q ^ (be q b k + 1) := Nat.mod_lt _ hN
  refine ⟨1, by norm_num, ?_, ?_⟩ <;>
  · generalize b ^ (s + 1) * e % q ^ (be q b k + 1) = F at *
    generalize q ^ (be q b k + 1) = N at *
    generalize winVal X s (Gp q b k) = W at *
    generalize b ^ Gp q b k = G at *
    have e1 : (N - F) * G + F * G = N * G := by rw [← Nat.add_mul, Nat.sub_add_cancel hF.le]
    rw [add_mul, one_mul] at h2
    rw [one_mul, mul_comm G N]
    generalize (N - F) * G = A at *
    generalize F * G = C at *
    generalize W * N = D at *
    generalize N * G = E at *
    omega

/-! ### Misleading codes -/

variable (q b 𝔭) in
/-- The digits of the per-window hypotheses `σ` satisfy the code. -/
def HypSat (c : Data) (Y : ℕ → Fin q) (σ : ℕ → Fin q) : Prop :=
  (matrix 𝔭 c).mulVec (fun j => if j.val ∈ cols 𝔭 c then
    ((expansion b (Nat.pos_of_ne_zero (NeZero.ne b)) (realOf q (Function.update Y
      (be q b (winOf q b j.val)) (σ (winOf q b j.val)))) j.val : ℕ) : ZMod 𝔭) else 0) =
        syndromeVector 𝔭 c

variable (q b 𝔭) in
/-- An eligible code for the index `i` is satisfied by the digits of a joint hypothesis that is
wrong at the resolved window. -/
def Misled (Y : ℕ → Fin q) (i : ℕ) : Prop :=
  ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
    eligible q b 𝔭 c p.length i = true ∧
    ∃ σ : ℕ → Fin q, σ (jOf q b 𝔭 c p.length i) ≠ Y (be q b (jOf q b 𝔭 c p.length i)) ∧
      HypSat q b 𝔭 c Y σ

variable (q b 𝔭) in
/-- `X` admits a misleading eligible code at index `i`. -/
def misledSet (i : ℕ) : Set (ℕ → Fin b) :=
  {X | NotEventuallyTop b X ∧ Misled q b 𝔭 (Yof q b X) i}

variable (q b) in
/-- The shift numerators: `0`, `d` for `0 < d < q`, and `N - (d + 1 - q)` for `q ≤ d < 2q - 1`. -/
def codeG (k : ℕ) (d : Fin (2 * q - 1)) : ℕ :=
  if d.val < q then d.val else q ^ (be q b k + 1) - (d.val + 1 - q)

omit hG [NeZero q] [NeZero b] in
theorem codeG_mem (k : ℕ) (d : Fin (2 * q - 1)) : codeG q b k d ∈ shiftE q b k := by
  have hd := d.isLt
  unfold codeG shiftE
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image]
  split_ifs with h
  · rcases Nat.eq_zero_or_pos d.val with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨h0, h⟩)
  · exact Or.inr (Or.inr ⟨d.val + 1 - q, ⟨by omega, by omega⟩, rfl⟩)

omit [NeZero q] [NeZero b] in
theorem codeG_lt (k : ℕ) (d : Fin (2 * q - 1)) : codeG q b k d < q ^ (be q b k + 1) := by
  have H : GoodG q b := gd
  have hq := two_le_q H
  have hN : q ≤ q ^ (be q b k + 1) := Nat.le_self_pow (by omega) q
  have hd := d.isLt
  unfold codeG
  split_ifs with h <;> omega

variable (q b 𝔭) in
/-- The numerators of a shift pattern on the windows of a code. -/
def epsOf (c : Data) (ε' : winSet q b 𝔭 c → Fin (2 * q - 1)) (k : ℕ) : ℕ :=
  if hk : k ∈ winSet q b 𝔭 c then codeG q b k (ε' ⟨k, hk⟩) else 0

omit hG [NeZero q] [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] in
theorem epsOf_mem (c : Data) (ε' : winSet q b 𝔭 c → Fin (2 * q - 1)) (k : ℕ) :
    epsOf q b 𝔭 c ε' k ∈ shiftE q b k := by
  unfold epsOf
  split_ifs
  · exact codeG_mem _ _
  · simp [shiftE]

omit [NeZero q] [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] in
theorem epsOf_lt (c : Data) (ε' : winSet q b 𝔭 c → Fin (2 * q - 1)) (k : ℕ) :
    epsOf q b 𝔭 c ε' k < q ^ (be q b k + 1) := by
  unfold epsOf
  split_ifs
  · exact codeG_lt _ _
  · exact pow_pos (by have := two_le_q (gd : GoodG q b); omega) _

variable (q) in
/-- The pattern index of a hypothesis value `h` against the true digit `y`. -/
def dOf (h y : Fin q) : Fin (2 * q - 1) :=
  ⟨if (h : ℕ) = y then 0 else if (y : ℕ) < h then (h : ℕ) - y else q - 1 + (y - h), by
    have := h.isLt; have := y.isLt
    split_ifs <;> omega⟩

omit hG [NeZero q] [NeZero b] in
theorem codeG_dOf (k : ℕ) {h y : Fin q} (hne : (h : ℕ) ≠ y) :
    codeG q b k (dOf q h y) = Gen4.shiftNum (q ^ (be q b k + 1)) h y := by
  have h1 := h.isLt
  have h2 := y.isLt
  unfold codeG dOf Gen4.shiftNum
  simp only [if_neg hne]
  by_cases hy : (y : ℕ) < h
  · simp only [if_pos hy]
    rw [if_pos (by omega)]
  · simp only [if_neg hy]
    rw [if_neg (by omega)]
    congr 1
    omega

omit hG [NeZero q] [NeZero b] in
theorem codeG_dOf_self (k : ℕ) (h : Fin q) : codeG q b k (dOf q h h) = 0 := by
  have := h.isLt
  unfold codeG dOf
  simp only [if_true]
  rw [if_pos (by omega)]

/-- **The digits of a joint hypothesis are digits of shifted reals.** -/
theorem shiftSat_of_hypSat {X : ℕ → Fin b} (hX : NotEventuallyTop b X) (c : Data)
    (hcols : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts q b k) (σ : ℕ → Fin q)
    (hσ : HypSat q b 𝔭 c (Yof q b X) σ) :
    ShiftSat q b 𝔭 c X (epsOf q b 𝔭 c (fun k => dOf q (σ k.val) (Yof q b X (be q b k.val)))) := by
  have H : GoodG q b := gd
  have hq := two_le_q H
  obtain ⟨hx0, hx1⟩ := realOf_memB (two_le_b H) hX
  have hYdef : Yof q b X = expansion q (Nat.pos_of_ne_zero (NeZero.ne q)) (realOf b X) := rfl
  unfold ShiftSat
  rw [← hσ]
  congr 1
  funext j
  split_ifs with hj
  swap
  · rfl
  congr 3
  obtain ⟨k, hk⟩ := hcols j.val hj
  have hwk : winOf q b j.val = k := winOf_eq hk
  have hkw : k ∈ winSet q b 𝔭 c := mem_winSet 𝔭 hj hk
  unfold Nc
  rw [hwk]
  unfold epsOf
  rw [dif_pos hkw]
  simp only
  symm
  by_cases hs : (σ k : ℕ) = (Yof q b X (be q b k) : ℕ)
  · have hs' : σ k = Yof q b X (be q b k) := Fin.ext hs
    rw [hs', codeG_dOf_self, Function.update_eq_self, hYdef,
      realOf_expansion (b := q) hq hx0 hx1]
    simp [Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  · rw [codeG_dOf k hs, hYdef]
    rw [hYdef] at hs
    exact Gen4.hyp_eq_fract (q := q) hq hx0 hx1 (be q b k) (σ k) hs

/-- The coupled events of the shift patterns of an eligible code. -/
def patternEvents (c : Data) (len i : ℕ) : Set (ℕ → Fin b) :=
  ⋃ (ε' : winSet q b 𝔭 c → Fin (2 * q - 1)), ⋃ (_ : epsOf q b 𝔭 c ε' (jOf q b 𝔭 c len i) ≠ 0),
    coupledEventM q b 𝔭 c (epsOf q b 𝔭 c ε')

theorem misled_subset (i : ℕ) :
    misledSet q b 𝔭 i ⊆ badAll q b i ∪ ⋃ (p : List Bool), ⋃ (c : Data),
      ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
        patternEvents (q := q) (b := b) (𝔭 := 𝔭) c p.length i := by
  rintro X ⟨hX, p, c, hc, helig, σ, hσj, hσ⟩
  have H : GoodG q b := gd
  have hq := two_le_q H
  obtain ⟨_, hcols, hr⟩ := eligible_spec 𝔭 helig
  have hcols' : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts q b k := fun s hs => by
    obtain ⟨k, _, hk⟩ := hcols s hs; exact ⟨k, hk⟩
  set ε' : winSet q b 𝔭 c → Fin (2 * q - 1) :=
    fun k => dOf q (σ k.val) (Yof q b X (be q b k.val))
  have hsat := shiftSat_of_hypSat hX c hcols' σ hσ
  have hε : ∀ s ∈ cols 𝔭 c, epsOf q b 𝔭 c ε' (winOf q b s) < Nc q b s := fun s _ =>
    epsOf_lt c ε' _
  rcases shifted_mem_eventM (Fact.out : 𝔭 ∣ b) hX c _ hε hsat with hcoup | ⟨s, hs, hbad⟩
  · right
    simp only [Set.mem_iUnion, patternEvents]
    refine ⟨p, c, ⟨hc, helig⟩, ε', ?_, hcoup⟩
    obtain ⟨T, hT, hTj, hcard, _⟩ := rankCheck_spec 𝔭 hr
    have hpos : 0 < T.card := by unfold thr at hcard; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hj : jOf q b 𝔭 c p.length i ∈ winSet q b 𝔭 c := mem_winSet 𝔭 (hT hx) (hTj x hx)
    unfold epsOf
    rw [dif_pos hj]
    simp only [ε']
    have hne : (σ (jOf q b 𝔭 c p.length i) : ℕ) ≠
        (Yof q b X (be q b (jOf q b 𝔭 c p.length i)) : ℕ) := fun h => hσj (Fin.ext h)
    rw [codeG_dOf _ hne]
    have h1 := (σ (jOf q b 𝔭 c p.length i)).isLt
    have h2 := (Yof q b X (be q b (jOf q b 𝔭 c p.length i))).isLt
    have hN : q ≤ q ^ (be q b (jOf q b 𝔭 c p.length i) + 1) := Nat.le_self_pow (by omega) q
    unfold Gen4.shiftNum
    split_ifs <;> omega
  · left
    obtain ⟨k, hik, hk⟩ := hcols s hs
    apply mem_badAll hik hk
    have hb : BadWindow X (q ^ (be q b k + 1)) (epsOf q b 𝔭 c ε' k) s (Gp q b k) := by
      have := hbad
      unfold Nc gc at this
      rwa [winOf_eq hk] at this
    exact badG_of_badWindow hk (epsOf_mem c ε' k) hb

omit [NeZero q] [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] in
/-- The frequency bounds for the window of a shifted pattern. -/
theorem pattern_frac {c : Data} {ε' : winSet q b 𝔭 c → Fin (2 * q - 1)} {j s : ℕ}
    (hs : s ∈ pts q b j) (hne : epsOf q b 𝔭 c ε' j ≠ 0) :
    Nc q b s ≤ 2 * BB q b * (b ^ (s + 1) * epsOf q b 𝔭 c ε' (winOf q b s) % Nc q b s) ∧
      2 * BB q b * (b ^ (s + 1) * epsOf q b 𝔭 c ε' (winOf q b s) % Nc q b s) + Nc q b s ≤
        2 * BB q b * Nc q b s := by
  have H : GoodG q b := gd
  obtain ⟨t, ht, rfl⟩ := mem_pts.mp hs
  unfold Nc
  rw [winOf_eq hs]
  unfold epsOf at hne ⊢
  split_ifs at hne ⊢ with hk
  · set d := ε' ⟨j, hk⟩
    have hd := d.isLt
    unfold codeG at hne ⊢
    split_ifs at hne ⊢ with h
    · exact frac_pos H ht (by omega) h
    · exact frac_neg H ht (j := d.val + 1 - q) (by omega) (by omega)
  · exact absurd rfl hne

theorem two_mul_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_succ]; omega

omit hG [NeZero q] [NeZero b] in
theorem lam_bound (H : GoodG q b) : ((2 * q - 1 : ℕ) : ℝ≥0∞) * lamQ (BB q b) ^ KK q b ≤ 1 := by
  have hB := one_le_BB H
  have hq := two_le_q H
  have h1 : lamQ (BB q b) ^ (8 * BB q b) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, mul_comm]
    exact (Gen4.two_lamQ_pow_lt (BB q b) hB).le
  have h2 : lamQ (BB q b) ^ KK q b ≤ ((2 : ℝ≥0∞)⁻¹) ^ q := by
    unfold KK
    rw [pow_mul]
    exact pow_le_pow_left₀ bot_le h1 q
  have h3 : 2 * q - 1 ≤ 2 ^ q := by have := two_mul_le_two_pow (n := q) (by omega); omega
  calc ((2 * q - 1 : ℕ) : ℝ≥0∞) * lamQ (BB q b) ^ KK q b
      ≤ ((2 ^ q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ q := by gcongr
    _ = 1 := by
        push_cast
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

include hconf in
theorem law_patternEvents_le {c : Data} {len i : ℕ} (he : eligible q b 𝔭 c len i = true) :
    BlockProduct.law B hdis (patternEvents (q := q) (b := b) (𝔭 := 𝔭) c len i) ≤
      lamQ (BB q b) ^ (KK q b * len + i + 10) := by
  classical
  have H : GoodG q b := gd
  obtain ⟨_, hcols, hr⟩ := eligible_spec 𝔭 he
  have hcols' : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts q b k := fun s hs => by
    obtain ⟨k, _, hk⟩ := hcols s hs; exact ⟨k, hk⟩
  obtain ⟨T, hT, hTj, hcard, hind⟩ := rankCheck_spec 𝔭 hr
  have hone : ∀ ε' : winSet q b 𝔭 c → Fin (2 * q - 1),
      BlockProduct.law B hdis (⋃ (_ : epsOf q b 𝔭 c ε' (jOf q b 𝔭 c len i) ≠ 0),
        coupledEventM q b 𝔭 c (epsOf q b 𝔭 c ε')) ≤
          lamQ (BB q b) ^ thr q b len (nWin q b 𝔭 c) i := by
    intro ε'
    by_cases hne : epsOf q b 𝔭 c ε' (jOf q b 𝔭 c len i) ≠ 0
    · refine (measure_mono (Set.iUnion_subset fun _ => subset_rfl)).trans ?_
      refine (law_coupledEventM_le B hdis hconf c hcols' _ hT hind
        (fun s hs => (pattern_frac (hTj s hs) hne).1)
        (fun s hs => (pattern_frac (hTj s hs) hne).2)).trans ?_
      exact pow_le_pow_of_le_one bot_le (lamQ_le_one _) hcard
    · rw [Set.iUnion_eq_empty.mpr fun h => absurd h hne, measure_empty]
      exact bot_le
  calc BlockProduct.law B hdis (patternEvents (q := q) (b := b) (𝔭 := 𝔭) c len i)
      ≤ ∑ ε' : winSet q b 𝔭 c → Fin (2 * q - 1), BlockProduct.law B hdis
          (⋃ (_ : epsOf q b 𝔭 c ε' (jOf q b 𝔭 c len i) ≠ 0),
            coupledEventM q b 𝔭 c (epsOf q b 𝔭 c ε')) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ε' : winSet q b 𝔭 c → Fin (2 * q - 1),
          lamQ (BB q b) ^ thr q b len (nWin q b 𝔭 c) i :=
        Finset.sum_le_sum fun ε' _ => hone ε'
    _ = ((2 * q - 1 : ℕ) : ℝ≥0∞) ^ nWin q b 𝔭 c *
          lamQ (BB q b) ^ thr q b len (nWin q b 𝔭 c) i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul, nWin_eq]
        push_cast
        ring
    _ = (((2 * q - 1 : ℕ) : ℝ≥0∞) * lamQ (BB q b) ^ KK q b) ^ nWin q b 𝔭 c *
          lamQ (BB q b) ^ (KK q b * len + i + 10) := by
        unfold thr
        rw [mul_pow, ← pow_mul, show KK q b * len + KK q b * nWin q b 𝔭 c + i + 10 =
          KK q b * nWin q b 𝔭 c + (KK q b * len + i + 10) by ring, pow_add]
        ring
    _ ≤ 1 ^ nWin q b 𝔭 c * lamQ (BB q b) ^ (KK q b * len + i + 10) := by
        gcongr
        exact lam_bound H
    _ = lamQ (BB q b) ^ (KK q b * len + i + 10) := by rw [one_pow, one_mul]

include hconf in
theorem law_codes_le (i : ℕ) (p : List Bool) :
    BlockProduct.law B hdis (⋃ (c : Data),
      ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
        patternEvents (q := q) (b := b) (𝔭 := 𝔭) c p.length i) ≤
          lamQ (BB q b) ^ (8 * BB q b * p.length + i + 10) := by
  have H : GoodG q b := gd
  by_cases hex : ∃ c, c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true
  · obtain ⟨c₀, hc₀, he₀⟩ := hex
    have hsub : (⋃ (c : Data),
        ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
          patternEvents (q := q) (b := b) (𝔭 := 𝔭) c p.length i) ⊆
            patternEvents (q := q) (b := b) (𝔭 := 𝔭) c₀ p.length i := by
      intro X hX
      simp only [Set.mem_iUnion] at hX
      obtain ⟨c, ⟨hc, _⟩, hXc⟩ := hX
      rwa [Part.mem_unique hc hc₀] at hXc
    refine (measure_mono hsub).trans ((law_patternEvents_le B hdis hconf he₀).trans ?_)
    apply pow_le_pow_of_le_one bot_le (lamQ_le_one _)
    have hq := two_le_q H
    unfold KK
    have : 8 * BB q b * p.length ≤ 8 * BB q b * q * p.length := by
      apply Nat.mul_le_mul_right
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  · push Not at hex
    have hempty : (⋃ (c : Data),
        ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
          patternEvents (q := q) (b := b) (𝔭 := 𝔭) c p.length i) = ∅ := by
      ext X
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro c ⟨hc, hel⟩
      exact absurd hel (hex c hc)
    rw [hempty, measure_empty]
    exact bot_le

include hconf in
/-- **Misleading indices are rare.** -/
theorem law_misled_le (i : ℕ) :
    BlockProduct.law B hdis (misledSet q b 𝔭 i) ≤
      2 * ((2 : ℝ≥0∞)⁻¹) ^ i +
        lamQ (BB q b) ^ (i + 10) * (1 - 2 * lamQ (BB q b) ^ (8 * BB q b))⁻¹ := by
  refine (measure_mono (misled_subset i)).trans ((measure_union_le _ _).trans
    (add_le_add (law_badAll_le B hdis hconf i) ?_))
  rw [← Gen4.tsum_programs (BB q b) i]
  refine (measure_iUnion_le _).trans ?_
  exact ENNReal.tsum_le_tsum fun p => law_codes_le B hdis hconf i p

omit [NeZero q] [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] in
theorem tsum_misled_ne_top :
    ∑' i : ℕ, (2 * ((2 : ℝ≥0∞)⁻¹) ^ i +
      lamQ (BB q b) ^ (i + 10) * (1 - 2 * lamQ (BB q b) ^ (8 * BB q b))⁻¹) ≠ ⊤ := by
  have hB := one_le_BB (gd : GoodG q b)
  have hK : (1 - 2 * lamQ (BB q b) ^ (8 * BB q b))⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (Gen4.two_lamQ_pow_lt (BB q b) hB)).ne'
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  simp_rw [pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.tsum_geometric]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · refine ENNReal.mul_ne_top (by norm_num) ?_
    rw [ENNReal.one_sub_inv_two, inv_inv]; norm_num
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_
      (ENNReal.pow_ne_top (Gen4.lamQ_ne_top _))) hK
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (Gen4.lamQ_lt_one (BB q b) hB)).ne'

include hconf in
/-- **Borel–Cantelli**: almost surely only finitely many indices are misleading. -/
theorem ae_eventually_not_misled :
    ∀ᵐ X ∂BlockProduct.law B hdis, ∀ᶠ i in atTop, X ∉ misledSet q b 𝔭 i := by
  apply ae_eventually_notMem
  exact ne_top_of_le_ne_top (tsum_misled_ne_top (q := q) (b := b))
    (ENNReal.tsum_le_tsum fun i => law_misled_le B hdis hconf i)

end KLIndep.WG
