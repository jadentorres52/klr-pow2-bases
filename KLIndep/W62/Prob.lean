module

public import KLIndep.W62.Coupled
public import KLIndep.Gen4.Prob

/-!
# Misleading codes are rare

* `law_bad62_le`: the bad gap event after a point of window `k` has probability at most
  `36 · 6^-(Gp k)` (three shifts, three integers, at most four gap values each);
* `law_badAll_le`: the bad gap events after all points of the windows `≥ i` have probability at
  most `2 · 2^-i`;
* `Misled Y i`: some eligible code for the index `i` is satisfied by the digits of a joint
  hypothesis that is wrong at the resolved window; `law_misled_le` bounds its probability by
  `2 · 2^-i + λ^(i+10) / (1 - 2 λ^16)` (`λ = 7/8`): each misleading hypothesis puts `x` in a
  multi-shift coupled event of probability at most `λ^thr`, there are `3^(nWin c)` shift patterns,
  and `3 λ^16 ≤ 1`;
* `ae_eventually_not_misled`: almost surely only finitely many indices are misleading.
-/

@[expose] public section

noncomputable section

namespace KLIndep.W62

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

theorem card_nearBad_m (B N F G m : ℕ) (hN : 0 < N) :
    ((Finset.range B).filter (fun W => m * 6 ^ G * N < W * N + F * 6 ^ G + 2 * N ∧
      W * N + F * 6 ^ G < m * 6 ^ G * N + 2 * N)).card ≤ 4 := by
  apply card_le_four
  intro a ha c hc
  simp only [Finset.mem_filter] at ha hc
  have h1 : a * N < (c + 4) * N := by nlinarith [ha.2.2, hc.2.1]
  exact Nat.lt_of_mul_lt_mul_right h1

theorem card_shiftE (k : ℕ) : (shiftE k).card ≤ 3 := by
  unfold shiftE
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_insert_le (1 : ℕ) {2 ^ (bs k + 1) - 1}
  simp only [Finset.card_singleton] at this
  omega

open Classical in
theorem card_bad62 (s k : ℕ) :
    ((Finset.range (6 ^ Gp k)).filter (fun W => ∃ e ∈ shiftE k, NearBad W (2 ^ (bs k + 1))
      (6 ^ (s + 1) * e % 2 ^ (bs k + 1)) (Gp k))).card ≤ 36 := by
  classical
  set N := 2 ^ (bs k + 1)
  have hN : 0 < N := by positivity
  have hsub : (Finset.range (6 ^ Gp k)).filter (fun W => ∃ e ∈ shiftE k, NearBad W N
      (6 ^ (s + 1) * e % N) (Gp k)) ⊆ (shiftE k).biUnion (fun e => (Finset.range 3).biUnion
        (fun m => (Finset.range (6 ^ Gp k)).filter (fun W =>
          m * 6 ^ Gp k * N < W * N + (6 ^ (s + 1) * e % N) * 6 ^ Gp k + 2 * N ∧
            W * N + (6 ^ (s + 1) * e % N) * 6 ^ Gp k < m * 6 ^ Gp k * N + 2 * N))) := by
    intro W hW
    simp only [Finset.mem_filter, Finset.mem_range] at hW
    obtain ⟨hWB, e, he, m, hm, h1, h2⟩ := hW
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨e, he, m, by omega, hWB, h1, h2⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ e ∈ shiftE k, ((Finset.range 3).biUnion _).card ≤ ∑ _e ∈ shiftE k, 12 := by
        apply Finset.sum_le_sum
        intro e _
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ m ∈ Finset.range 3, _ ≤ ∑ _m ∈ Finset.range 3, 4 :=
              Finset.sum_le_sum fun m _ => card_nearBad_m _ _ _ _ m hN
          _ = 12 := by simp
    _ = (shiftE k).card * 12 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 36 := by have := card_shiftE k; omega

variable {𝔭 : ℕ} [Fact 𝔭.Prime] [Fact (𝔭 ∣ 6)]
  (B : ℕ → AffineBlock 6 𝔭)
  (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
  (hconf : ∀ n, ∀ p ∈ (B n).support, ∃ k, p ∈ pts k)

include hconf in
theorem law_bad62_le {s k : ℕ} (hs : s ∈ pts k) :
    BlockProduct.law B hdis (Bad62 s) ≤ 36 * ((6 : ℝ≥0∞)⁻¹) ^ Gp k := by
  classical
  set N := 2 ^ (bs k + 1)
  set P : ℕ → Prop := fun W => ∃ e ∈ shiftE k, NearBad W N (6 ^ (s + 1) * e % N) (Gp k)
  have hB : Bad62 s = {X | P (winVal X s (Gp k))} := by
    ext X
    simp only [Bad62, winOf_eq hs, Set.mem_ofPred_eq, P, N]
  have hdep : DependsOn (fun X : ℕ → Fin 6 => X ∈ Bad62 s)
      (((∅ : Finset ℕ) ∪ windowCoords s (Gp k) : Finset ℕ) : Set ℕ) := by
    rw [Finset.empty_union, hB]
    intro X Y h
    exact window_dependsOn (b := 6) s (Gp k) P h
  have hfree : ∀ n, Disjoint (windowCoords s (Gp k)) (B n).support := by
    intro n
    rw [Finset.disjoint_left]
    intro r hr hrB
    obtain ⟨k', hk'⟩ := hconf n r hrB
    exact gap_free hs hr hk'
  apply Slice.law_le_of_slice B hdis (Finset.disjoint_empty_left _) hfree _ hdep
  intro X
  have hsec : sec (Bad62 s) (windowCoords s (Gp k)) X = {X | P (winVal X s (Gp k))} := by
    rw [hB]
    ext Y
    have := window_dependsOn (b := 6) s (Gp k) P
      (x := merge (windowCoords s (Gp k)) X Y) (y := Y)
      (fun n hn => by
        have hn' : n ∈ windowCoords s (Gp k) := hn
        simp [merge, hn'])
    exact iff_of_eq this
  rw [hsec, uniform_window (b := 6) s (Gp k) P]
  push_cast
  gcongr
  have := card_bad62 s k
  exact_mod_cast this

/-- The bad gap events after the points of the windows `≥ i`. -/
def badAll (i : ℕ) : Set (ℕ → Fin 6) := ⋃ (k : ℕ), ⋃ (t : Fin (Pn (i + k))), Bad62 (pt (i + k) t)

theorem window_bound (n : ℕ) :
    ((Pn n : ℕ) : ℝ≥0∞) * (36 * ((6 : ℝ≥0∞)⁻¹) ^ Gp n) ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := by
  have hnat : (n + 1) * 36 * 2 ^ n ≤ 6 ^ (n + 4) := by
    have h1 : n + 1 ≤ 3 ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; omega
    calc (n + 1) * 36 * 2 ^ n ≤ 3 ^ n * 36 * 2 ^ n := by gcongr
      _ = 36 * 6 ^ n := by rw [show (6 : ℕ) = 3 * 2 by norm_num, mul_pow]; ring
      _ ≤ 6 ^ (n + 4) := by rw [pow_add]; norm_num; omega
  unfold Pn Gp
  rw [← ENNReal.inv_pow, ← ENNReal.inv_pow, ENNReal.le_inv_iff_mul_le]
  rw [show ((n + 1 : ℕ) : ℝ≥0∞) * (36 * ((6 : ℝ≥0∞) ^ (n + 4))⁻¹) * 2 ^ n =
      (((n + 1) * 36 * 2 ^ n : ℕ) : ℝ≥0∞) / ((6 ^ (n + 4) : ℕ) : ℝ≥0∞) by
    push_cast; rw [div_eq_mul_inv]; ring]
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  exact_mod_cast hnat

include hconf in
theorem law_badAll_le (i : ℕ) :
    BlockProduct.law B hdis (badAll i) ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ i := by
  calc BlockProduct.law B hdis (badAll i)
      ≤ ∑' k : ℕ, BlockProduct.law B hdis (⋃ (t : Fin (Pn (i + k))), Bad62 (pt (i + k) t)) :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ i * ((2 : ℝ≥0∞)⁻¹) ^ k := by
        gcongr with k
        refine (measure_iUnion_fintype_le _ _).trans ?_
        calc ∑ t : Fin (Pn (i + k)), BlockProduct.law B hdis (Bad62 (pt (i + k) t))
            ≤ ∑ _t : Fin (Pn (i + k)), 36 * ((6 : ℝ≥0∞)⁻¹) ^ Gp (i + k) :=
              Finset.sum_le_sum fun t _ =>
                law_bad62_le B hdis hconf (mem_pts.mpr ⟨t.val, t.isLt, rfl⟩)
          _ = ((Pn (i + k) : ℕ) : ℝ≥0∞) * (36 * ((6 : ℝ≥0∞)⁻¹) ^ Gp (i + k)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ (i + k) := window_bound (i + k)
          _ = ((2 : ℝ≥0∞)⁻¹) ^ i * ((2 : ℝ≥0∞)⁻¹) ^ k := pow_add _ _ _
    _ = 2 * ((2 : ℝ≥0∞)⁻¹) ^ i := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

theorem mem_badAll {i k s : ℕ} (hik : i ≤ k) (hs : s ∈ pts k) {X : ℕ → Fin 6}
    (hX : X ∈ Bad62 s) : X ∈ badAll i := by
  obtain ⟨t, ht, rfl⟩ := mem_pts.mp hs
  simp only [badAll, Set.mem_iUnion]
  obtain ⟨d, rfl⟩ : ∃ d, k = i + d := ⟨k - i, by omega⟩
  exact ⟨d, ⟨t, ht⟩, hX⟩

/-- A bad window for a shift of `shiftE` is a bad gap value. -/
theorem bad62_of_badWindow {X : ℕ → Fin 6} {s k e : ℕ} (hs : s ∈ pts k) (he : e ∈ shiftE k)
    (hb : BadWindow X (2 ^ (bs k + 1)) e s (Gp k)) : X ∈ Bad62 s := by
  refine ⟨e, by rw [winOf_eq hs]; exact he, ?_⟩
  rw [winOf_eq hs]
  obtain ⟨h1, h2⟩ := hb
  have hN : 0 < 2 ^ (bs k + 1) := by positivity
  have hF : 6 ^ (s + 1) * e % 2 ^ (bs k + 1) < 2 ^ (bs k + 1) := Nat.mod_lt _ hN
  refine ⟨1, by norm_num, ?_, ?_⟩ <;>
  · generalize 6 ^ (s + 1) * e % 2 ^ (bs k + 1) = F at *
    generalize 2 ^ (bs k + 1) = N at *
    generalize winVal X s (Gp k) = W at *
    generalize 6 ^ Gp k = G at *
    have e1 : (N - F) * G + F * G = N * G := by rw [← Nat.add_mul, Nat.sub_add_cancel hF.le]
    rw [add_mul, one_mul] at h2
    rw [one_mul, mul_comm G N]
    generalize (N - F) * G = A at *
    generalize F * G = C at *
    generalize W * N = D at *
    generalize N * G = E at *
    omega

/-! ### Misleading codes -/

variable (𝔭) in
/-- The digits of the per-window hypotheses `σ` satisfy the code. -/
def HypSat (c : Data) (Y : ℕ → Fin 2) (σ : ℕ → Fin 2) : Prop :=
  (matrix 𝔭 c).mulVec (fun j => if j.val ∈ cols 𝔭 c then
    ((expansion 6 (by norm_num) (realOf 2 (Function.update Y (bs (winOf j.val))
      (σ (winOf j.val)))) j.val : ℕ) : ZMod 𝔭) else 0) = syndromeVector 𝔭 c

variable (𝔭) in
/-- An eligible code for the index `i` is satisfied by a joint hypothesis that is wrong at the
resolved window. -/
def Misled (Y : ℕ → Fin 2) (i : ℕ) : Prop :=
  ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧ eligible 𝔭 c p.length i = true ∧
    ∃ σ : ℕ → Fin 2, σ (jOf 𝔭 c p.length i) ≠ Y (bs (jOf 𝔭 c p.length i)) ∧ HypSat 𝔭 c Y σ

variable (𝔭) in
/-- `X` admits a misleading eligible code at index `i`. -/
def misledSet (i : ℕ) : Set (ℕ → Fin 6) := {X | NotEventuallyTop 6 X ∧ Misled 𝔭 (Yof X) i}

/-- The shift numerators. -/
def code3 (k : ℕ) (d : Fin 3) : ℕ := if d.val = 0 then 0 else if d.val = 1 then 1 else
  2 ^ (bs k + 1) - 1

theorem code3_mem (k : ℕ) (d : Fin 3) : code3 k d ∈ shiftE k := by
  unfold code3 shiftE
  split_ifs <;> simp

theorem code3_lt (k : ℕ) (d : Fin 3) : code3 k d < 2 ^ (bs k + 1) := by
  have : 2 ≤ 2 ^ (bs k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (bs k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold code3
  split_ifs <;> omega

variable (𝔭) in
/-- The numerators of a shift pattern on the windows of a code. -/
def epsOf (c : Data) (ε' : winSet 𝔭 c → Fin 3) (k : ℕ) : ℕ :=
  if hk : k ∈ winSet 𝔭 c then code3 k (ε' ⟨k, hk⟩) else 0

omit [Fact 𝔭.Prime] [Fact (𝔭 ∣ 6)] in
theorem epsOf_mem (c : Data) (ε' : winSet 𝔭 c → Fin 3) (k : ℕ) : epsOf 𝔭 c ε' k ∈ shiftE k := by
  unfold epsOf
  split_ifs
  · exact code3_mem _ _
  · simp [shiftE]

omit [Fact 𝔭.Prime] [Fact (𝔭 ∣ 6)] in
theorem epsOf_lt (c : Data) (ε' : winSet 𝔭 c → Fin 3) (k : ℕ) :
    epsOf 𝔭 c ε' k < 2 ^ (bs k + 1) := by
  unfold epsOf
  split_ifs
  · exact code3_lt _ _
  · positivity

/-- **The digits of a joint hypothesis are digits of shifted reals.** -/
theorem shiftSat_of_hypSat {X : ℕ → Fin 6} (hX : NotEventuallyTop 6 X) (c : Data)
    (hcols : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts k) (σ : ℕ → Fin 2) (hσ : HypSat 𝔭 c (Yof X) σ) :
    ShiftSat 𝔭 c X (epsOf 𝔭 c (fun k => if σ k.val = Yof X (bs k.val) then 0 else
      if (Yof X (bs k.val) : ℕ) = 0 then 1 else 2)) := by
  obtain ⟨hx0, hx1⟩ := realOf_mem6 hX
  have hYdef : Yof X = expansion 2 (by norm_num) (realOf 6 X) := rfl
  rw [hYdef] at hσ ⊢
  unfold ShiftSat
  rw [← hσ]
  congr 1
  funext j
  split_ifs with hj
  swap
  · rfl
  congr 3
  obtain ⟨k, hk⟩ := hcols j.val hj
  have hwk : winOf j.val = k := winOf_eq hk
  have hkw : k ∈ winSet 𝔭 c := mem_winSet 𝔭 hj hk
  unfold Nc
  rw [hwk]
  unfold epsOf
  rw [dif_pos hkw]
  simp only
  symm
  have hN : 2 ≤ 2 ^ (bs k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (bs k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hs : σ k = expansion 2 (by norm_num) (realOf 6 X) (bs k)
  · rw [if_pos hs, hs, Function.update_eq_self, realOf_expansion (b := 2) le_rfl hx0 hx1]
    simp [code3, Int.fract_eq_self.mpr ⟨hx0, hx1⟩]
  · rw [if_neg hs]
    have hne : ((σ k : ℕ)) ≠ (expansion 2 (by norm_num) (realOf 6 X) (bs k) : ℕ) :=
      fun h => hs (Fin.ext h)
    have h1 := (σ k).isLt
    have h2 := (expansion 2 (by norm_num) (realOf 6 X) (bs k)).isLt
    have heq : Gen4.shiftNum (2 ^ (bs k + 1)) (σ k) (expansion 2 (by norm_num) (realOf 6 X) (bs k))
        = code3 k (if (expansion 2 (by norm_num) (realOf 6 X) (bs k) : ℕ) = 0 then 1 else 2) := by
      unfold Gen4.shiftNum code3
      by_cases hy : (expansion 2 (by norm_num) (realOf 6 X) (bs k) : ℕ) = 0
      · have hσ1 : (σ k : ℕ) = 1 := by omega
        rw [if_pos hy, hy, hσ1]
        rfl
      · have hy1 : (expansion 2 (by norm_num) (realOf 6 X) (bs k) : ℕ) = 1 := by omega
        have hσ0 : (σ k : ℕ) = 0 := by omega
        rw [if_neg hy, hy1, hσ0]
        rfl
    rw [Gen4.hyp_eq_fract (q := 2) le_rfl hx0 hx1 (bs k) (σ k) hne, heq]

/-- The coupled events of the shift patterns of an eligible code. -/
def patternEvents (c : Data) (len i : ℕ) : Set (ℕ → Fin 6) :=
  ⋃ (ε' : winSet 𝔭 c → Fin 3), ⋃ (_ : epsOf 𝔭 c ε' (jOf 𝔭 c len i) ≠ 0),
    coupledEventM 𝔭 c (epsOf 𝔭 c ε')

theorem misled_subset (i : ℕ) :
    misledSet 𝔭 i ⊆ badAll i ∪ ⋃ (p : List Bool), ⋃ (c : Data),
      ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible 𝔭 c p.length i = true),
        patternEvents (𝔭 := 𝔭) c p.length i := by
  rintro X ⟨hX, p, c, hc, helig, σ, hσj, hσ⟩
  obtain ⟨_, hcols, hr⟩ := eligible_spec 𝔭 helig
  have hcols' : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts k := fun s hs => by
    obtain ⟨k, _, hk⟩ := hcols s hs; exact ⟨k, hk⟩
  set ε' : winSet 𝔭 c → Fin 3 := fun k => if σ k.val = Yof X (bs k.val) then 0 else
      if (Yof X (bs k.val) : ℕ) = 0 then 1 else 2
  have hsat := shiftSat_of_hypSat hX c hcols' σ hσ
  have hε : ∀ s ∈ cols 𝔭 c, epsOf 𝔭 c ε' (winOf s) < Nc s := fun s _ => epsOf_lt c ε' _
  rcases shifted_mem_eventM (Fact.out : 𝔭 ∣ 6) hX c _ hε hsat with hcoup | ⟨s, hs, hbad⟩
  · right
    simp only [Set.mem_iUnion, patternEvents]
    refine ⟨p, c, ⟨hc, helig⟩, ε', ?_, hcoup⟩
    -- the resolved window is shifted
    obtain ⟨T, hT, hTj, hcard, _⟩ := rankCheck_spec 𝔭 hr
    have hpos : 0 < T.card := by unfold thr at hcard; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hj : jOf 𝔭 c p.length i ∈ winSet 𝔭 c := mem_winSet 𝔭 (hT hx) (hTj x hx)
    unfold epsOf
    rw [dif_pos hj]
    simp only [ε']
    rw [if_neg hσj]
    unfold code3
    have h2 : 2 ≤ 2 ^ (bs (jOf 𝔭 c p.length i) + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    split_ifs <;> simp_all <;> omega
  · left
    obtain ⟨k, hik, hk⟩ := hcols s hs
    apply mem_badAll hik hk
    have hb : BadWindow X (2 ^ (bs k + 1)) (epsOf 𝔭 c ε' k) s (Gp k) := by
      have := hbad
      unfold Nc gc at this
      rwa [winOf_eq hk] at this
    exact bad62_of_badWindow hk (epsOf_mem c ε' k) hb

omit [Fact 𝔭.Prime] [Fact (𝔭 ∣ 6)] in
/-- The frequency bounds for the window of a shifted pattern. -/
theorem pattern_frac {c : Data} {ε' : winSet 𝔭 c → Fin 3} {j s : ℕ} (hs : s ∈ pts j)
    (hne : epsOf 𝔭 c ε' j ≠ 0) :
    Nc s ≤ 2 * 2 * (6 ^ (s + 1) * epsOf 𝔭 c ε' (winOf s) % Nc s) ∧
      2 * 2 * (6 ^ (s + 1) * epsOf 𝔭 c ε' (winOf s) % Nc s) + Nc s ≤ 2 * 2 * Nc s := by
  obtain ⟨t, ht, rfl⟩ := mem_pts.mp hs
  unfold Nc
  rw [winOf_eq hs]
  have hfb := frac_bounds ht
  have hfn := frac_bounds_neg ht
  have hmem := epsOf_mem c ε' j
  simp only [shiftE, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h0 | h1 | h2
  · exact absurd h0 hne
  · rw [h1, mul_one]; omega
  · rw [h2, hfn]
    have : 6 ^ (pt j t + 1) % 2 ^ (bs j + 1) ≤ 2 ^ (bs j + 1) := (Nat.mod_lt _ (by positivity)).le
    omega

theorem three_lamQ_pow_le : 3 * lamQ 2 ^ 16 ≤ 1 := by
  unfold lamQ
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← mul_assoc, ← div_eq_mul_inv]
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  have : ((3 * 7 ^ 16 : ℕ) : ℝ≥0∞) ≤ ((8 ^ 16 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by norm_num : 3 * 7 ^ 16 ≤ 8 ^ 16)
  push_cast at this ⊢
  norm_num at this ⊢

include hconf in
theorem law_patternEvents_le {c : Data} {len i : ℕ} (he : eligible 𝔭 c len i = true) :
    BlockProduct.law B hdis (patternEvents (𝔭 := 𝔭) c len i) ≤ lamQ 2 ^ (16 * len + i + 10) := by
  classical
  obtain ⟨_, hcols, hr⟩ := eligible_spec 𝔭 he
  have hcols' : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts k := fun s hs => by
    obtain ⟨k, _, hk⟩ := hcols s hs; exact ⟨k, hk⟩
  obtain ⟨T, hT, hTj, hcard, hind⟩ := rankCheck_spec 𝔭 hr
  have hone : ∀ ε' : winSet 𝔭 c → Fin 3,
      BlockProduct.law B hdis (⋃ (_ : epsOf 𝔭 c ε' (jOf 𝔭 c len i) ≠ 0),
        coupledEventM 𝔭 c (epsOf 𝔭 c ε')) ≤ lamQ 2 ^ thr len (nWin 𝔭 c) i := by
    intro ε'
    by_cases hne : epsOf 𝔭 c ε' (jOf 𝔭 c len i) ≠ 0
    · refine (measure_mono (Set.iUnion_subset fun _ => subset_rfl)).trans ?_
      refine (law_coupledEventM_le B hdis hconf c hcols' _ hT hind
        (fun s hs => (pattern_frac (hTj s hs) hne).1)
        (fun s hs => (pattern_frac (hTj s hs) hne).2)).trans ?_
      exact pow_le_pow_of_le_one bot_le (lamQ_le_one 2) hcard
    · rw [Set.iUnion_eq_empty.mpr fun h => absurd h hne, measure_empty]
      exact bot_le
  calc BlockProduct.law B hdis (patternEvents (𝔭 := 𝔭) c len i)
      ≤ ∑ ε' : winSet 𝔭 c → Fin 3, BlockProduct.law B hdis
          (⋃ (_ : epsOf 𝔭 c ε' (jOf 𝔭 c len i) ≠ 0), coupledEventM 𝔭 c (epsOf 𝔭 c ε')) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ε' : winSet 𝔭 c → Fin 3, lamQ 2 ^ thr len (nWin 𝔭 c) i :=
        Finset.sum_le_sum fun ε' _ => hone ε'
    _ = (3 : ℝ≥0∞) ^ nWin 𝔭 c * lamQ 2 ^ thr len (nWin 𝔭 c) i := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul, nWin_eq]
        push_cast
        ring
    _ = (3 * lamQ 2 ^ 16) ^ nWin 𝔭 c * lamQ 2 ^ (16 * len + i + 10) := by
        unfold thr
        rw [mul_pow, ← pow_mul, show 16 * len + 16 * nWin 𝔭 c + i + 10 =
          16 * nWin 𝔭 c + (16 * len + i + 10) by ring, pow_add]
        ring
    _ ≤ 1 ^ nWin 𝔭 c * lamQ 2 ^ (16 * len + i + 10) := by
        gcongr
        exact three_lamQ_pow_le
    _ = lamQ 2 ^ (16 * len + i + 10) := by rw [one_pow, one_mul]

include hconf in
theorem law_codes_le (i : ℕ) (p : List Bool) :
    BlockProduct.law B hdis (⋃ (c : Data),
      ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible 𝔭 c p.length i = true),
        patternEvents (𝔭 := 𝔭) c p.length i) ≤ lamQ 2 ^ (8 * 2 * p.length + i + 10) := by
  by_cases hex : ∃ c, c ∈ AffineDescription.run p ∧ eligible 𝔭 c p.length i = true
  · obtain ⟨c₀, hc₀, he₀⟩ := hex
    have hsub : (⋃ (c : Data),
        ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible 𝔭 c p.length i = true),
          patternEvents (𝔭 := 𝔭) c p.length i) ⊆ patternEvents (𝔭 := 𝔭) c₀ p.length i := by
      intro X hX
      simp only [Set.mem_iUnion] at hX
      obtain ⟨c, ⟨hc, _⟩, hXc⟩ := hX
      rwa [Part.mem_unique hc hc₀] at hXc
    refine (measure_mono hsub).trans ?_
    rw [show 8 * 2 * p.length = 16 * p.length by ring]
    exact law_patternEvents_le B hdis hconf he₀
  · push Not at hex
    have hempty : (⋃ (c : Data),
        ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible 𝔭 c p.length i = true),
          patternEvents (𝔭 := 𝔭) c p.length i) = ∅ := by
      ext X
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro c ⟨hc, hel⟩
      exact absurd hel (hex c hc)
    rw [hempty, measure_empty]
    exact bot_le

include hconf in
/-- **Misleading indices are rare.** -/
theorem law_misled_le (i : ℕ) :
    BlockProduct.law B hdis (misledSet 𝔭 i) ≤
      2 * ((2 : ℝ≥0∞)⁻¹) ^ i + lamQ 2 ^ (i + 10) * (1 - 2 * lamQ 2 ^ (8 * 2))⁻¹ := by
  refine (measure_mono (misled_subset i)).trans ((measure_union_le _ _).trans
    (add_le_add (law_badAll_le B hdis hconf i) ?_))
  rw [← Gen4.tsum_programs 2 i]
  refine (measure_iUnion_le _).trans ?_
  exact ENNReal.tsum_le_tsum fun p => law_codes_le B hdis hconf i p

theorem tsum_misled_ne_top :
    ∑' i : ℕ, (2 * ((2 : ℝ≥0∞)⁻¹) ^ i + lamQ 2 ^ (i + 10) * (1 - 2 * lamQ 2 ^ (8 * 2))⁻¹) ≠ ⊤ := by
  have hK : (1 - 2 * lamQ 2 ^ (8 * 2))⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (Gen4.two_lamQ_pow_lt 2 (by norm_num))).ne'
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  simp_rw [pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.tsum_geometric]
  refine ENNReal.add_ne_top.mpr ⟨?_, ?_⟩
  · refine ENNReal.mul_ne_top (by norm_num) ?_
    rw [ENNReal.one_sub_inv_two, inv_inv]; norm_num
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ (ENNReal.pow_ne_top (Gen4.lamQ_ne_top 2))) hK
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (Gen4.lamQ_lt_one 2 (by norm_num))).ne'

include hconf in
/-- **Borel–Cantelli**: almost surely only finitely many indices are misleading. -/
theorem ae_eventually_not_misled :
    ∀ᵐ X ∂BlockProduct.law B hdis, ∀ᶠ i in atTop, X ∉ misledSet 𝔭 i := by
  apply ae_eventually_notMem
  exact ne_top_of_le_ne_top tsum_misled_ne_top
    (ENNReal.tsum_le_tsum fun i => law_misled_le B hdis hconf i)

end KLIndep.W62
