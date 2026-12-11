module

public import KLIndep.WG.Hyp
public import KLIndep.Gen2.Coupled

/-!
# Coupled events with a shift per window (general pair)

As `KLIndep.W62.Coupled`: a wrong joint hypothesis shifts the real by `e_k / q^(be k + 1)` as
seen from the columns of window `k`; the multi-shift coupled event replaces the digit of the
shifted real at every column by `X s + ⌊b^(s+1) e / N⌋` plus the carry read from the `Gp k` free
digits after `s`. If the columns `T` of a window are independent and that window is shifted,
the event has probability at most `lamQ (BB) ^ |T|`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.WG

open MeasureTheory ProbabilityTheory KLBase KLGen KLIndep.Slice KLIndep.RankBound
open KLIndep.ShiftCode KLGen.AffineCode
open scoped ENNReal BigOperators

/-! ### Gaps after window points -/

section Gaps

variable {q b : ℕ} [hG : Fact (GoodG q b)]

theorem gap_free {k s r k' : ℕ} (hs : s ∈ pts q b k) (hr : r ∈ windowCoords s (Gp q b k)) :
    r ∉ pts q b k' := by
  have H : GoodG q b := gd
  intro hr'
  simp only [windowCoords, Finset.mem_Ico] at hr
  obtain ⟨t, ht, rfl⟩ := mem_pts.mp hs
  obtain ⟨t', ht', rfl⟩ := mem_pts.mp hr'
  have hg := pt_gap H ht
  rcases lt_trichotomy k' k with hlt | rfl | hgt
  · have := wEnd_lt_of_lt H hlt t
    have := pt_gap H ht'
    omega
  · rcases lt_trichotomy t' t with h1 | rfl | h2
    · have := pt_strictMono H k' h1; omega
    · omega
    · have h3 : pt q b k' (t + 1) ≤ pt q b k' t' := (pt_strictMono H k').monotone (by omega)
      have := pt_next H k' t
      omega
  · have := wEnd_lt_of_lt H hgt t'
    omega

theorem gaps_disjoint {k k' s s' : ℕ} (hs : s ∈ pts q b k) (hs' : s' ∈ pts q b k')
    (hne : s ≠ s') : Disjoint (windowCoords s (Gp q b k)) (windowCoords s' (Gp q b k')) := by
  rw [Finset.disjoint_left]
  intro r hr hr'
  simp only [windowCoords, Finset.mem_Ico] at hr hr'
  rcases lt_or_gt_of_ne hne with h | h
  · exact gap_free hs (by simp only [windowCoords, Finset.mem_Ico]; omega) hs'
  · exact gap_free hs' (by simp only [windowCoords, Finset.mem_Ico]; omega) hs

end Gaps

section Consts

variable {q b : ℕ}

theorem one_le_BB (H : GoodG q b) : 1 ≤ BB q b := by have := four_le_BB H; omega

theorem four_BB_le_Gp (H : GoodG q b) (k : ℕ) : 4 * BB q b ≤ b ^ Gp q b k := by
  have hb := two_le_b H
  unfold BB Gp
  calc 4 * b ^ mm q b ≤ b ^ 2 * b ^ mm q b := Nat.mul_le_mul_right _ (by nlinarith)
    _ = b ^ (mm q b + 2) := by ring
    _ ≤ b ^ (2 * k + q + mm q b + 8) := Nat.pow_le_pow_right (by omega) (by omega)

end Consts

/-! ### The rank bound for a given independent set -/

section Inj

variable {𝔯 : ℕ} [NeZero 𝔯] {𝔭 : ℕ} [Fact 𝔭.Prime]

/-- **Rank bound for a given set of independent coordinates.** -/
theorem inj_bound {S : Finset ℕ} {r : ℕ}
    (L : (S → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin r → ZMod 𝔭)) {T : Finset ℕ} (hTS : T ⊆ S)
    (hinj : ∀ u v : S → ZMod 𝔭, (∀ s : S, s.val ∉ T → u s = v s) → L u = L v → u = v)
    (G : ℕ → Finset ℕ) (hG : (S : Set ℕ).PairwiseDisjoint G)
    (κ : ℕ → (ℕ → Fin 𝔯) → ZMod 𝔭)
    (hκ : ∀ s ∈ S, ∀ z, DependsOn (fun X : ℕ → Fin 𝔯 => κ s X = z) (G s : Set ℕ))
    (lam : ℝ≥0∞)
    (hlam : ∀ s ∈ T, ∀ z, uniformMeasure 𝔯 {X | κ s X = z} ≤ lam) (w : Fin r → ZMod 𝔭) :
    uniformMeasure 𝔯 {X | L (fun s => κ s.val X) = w} ≤ lam ^ T.card := by
  classical
  set H := (S \ T).biUnion G
  set I := T.biUnion G
  have hHI : Disjoint H I := by
    rw [Finset.disjoint_biUnion_left]
    intro s hs
    rw [Finset.disjoint_biUnion_right]
    intro t ht
    have hsS := (Finset.mem_sdiff.mp hs).1
    have hst : s ≠ t := fun h => (Finset.mem_sdiff.mp hs).2 (h ▸ ht)
    exact hG hsS (hTS ht) hst
  have hdep_eq : ∀ s ∈ S, ∀ X Y : ℕ → Fin 𝔯, (∀ n ∈ G s, X n = Y n) → κ s X = κ s Y := by
    intro s hs X Y h
    have := hκ s hs (κ s X) (fun n hn => h n hn)
    simp only [eq_iff_iff, true_iff] at this
    exact this.symm
  have hE : DependsOn (fun X : ℕ → Fin 𝔯 => X ∈ {X | L (fun s => κ s.val X) = w})
      ((H ∪ I : Finset ℕ) : Set ℕ) := by
    intro X Y h
    have hκXY : (fun s : S => κ s.val X) = (fun s : S => κ s.val Y) := by
      funext s
      apply hdep_eq s.val s.property
      intro n hn
      apply h n
      by_cases hsT : s.val ∈ T
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, hsT, hn⟩)
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨s, Finset.mem_sdiff.mpr ⟨s.property, hsT⟩, hn⟩)
    simp only [Set.mem_ofPred_eq, hκXY]
  have hsec : ∀ X, uniformMeasure 𝔯 (sec {X | L (fun s => κ s.val X) = w} I X) ≤
      lam ^ T.card := by
    intro X
    by_cases hne : (sec {X | L (fun s => κ s.val X) = w} I X).Nonempty
    · obtain ⟨Y₀, hY₀⟩ := hne
      have hsub : sec {X | L (fun s => κ s.val X) = w} I X ⊆
          ⋂ t ∈ T, {Y | κ t Y = κ t (merge I X Y₀)} := by
        intro Y hY
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro t ht
        have hagree : (fun s : S => κ s.val (merge I X Y)) =
            (fun s : S => κ s.val (merge I X Y₀)) := by
          apply hinj
          · intro s hs
            apply hdep_eq s.val s.property
            intro n hn
            have hnI : n ∉ I := by
              intro hnI
              obtain ⟨t', ht', hnt'⟩ := Finset.mem_biUnion.mp hnI
              have hst : s.val ≠ t' := fun h => hs (h ▸ ht')
              exact Finset.disjoint_left.mp (hG s.property (hTS ht') hst) hn hnt'
            simp [merge, hnI]
          · exact hY.trans hY₀.symm
        have h1 := congrFun hagree ⟨t, hTS ht⟩
        simp only at h1
        have hmY : κ t (merge I X Y) = κ t Y := by
          apply hdep_eq t (hTS ht)
          intro n hn
          have : n ∈ I := Finset.mem_biUnion.mpr ⟨t, ht, hn⟩
          simp [merge, this]
        rw [← hmY, h1]
      calc uniformMeasure 𝔯 (sec {X | L (fun s => κ s.val X) = w} I X)
          ≤ uniformMeasure 𝔯 (⋂ t ∈ T, {Y | κ t Y = κ t (merge I X Y₀)}) := measure_mono hsub
        _ = ∏ t ∈ T, uniformMeasure 𝔯 {Y | κ t Y = κ t (merge I X Y₀)} := by
            apply uniform_iInter T G (hG.subset (by exact_mod_cast hTS))
            intro t ht
            exact hκ t (hTS ht) _
        _ ≤ ∏ _t ∈ T, lam := Finset.prod_le_prod (fun t ht => hlam t ht _)
        _ = lam ^ T.card := Finset.prod_const _
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact bot_le
  have hb := slice_bound (K := ∅) hHI (Finset.disjoint_empty_left _) _ Set.univ hE
    (fun _ _ _ => rfl) MeasurableSet.univ _ hsec
  rw [Set.inter_univ, measure_univ, mul_one] at hb
  exact hb

end Inj

/-! ### The multi-shift coupled event -/

/-- The modulus of the shift at a column. -/
def Nc (q b s : ℕ) : ℕ := q ^ (be q b (winOf q b s) + 1)

/-- The gap length after a column. -/
def gc (q b s : ℕ) : ℕ := Gp q b (winOf q b s)

variable {q b : ℕ} [hG : Fact (GoodG q b)] [NeZero b] {𝔭 : ℕ} [Fact 𝔭.Prime]

omit [NeZero b] [Fact 𝔭.Prime] in
theorem Nc_pos (s : ℕ) : 0 < Nc q b s := by
  unfold Nc; exact pow_pos (by have := two_le_q (gd : GoodG q b); omega) _

variable (q b 𝔭) in
/-- The coupled digit at a column, for numerators `ε` per window. -/
def coupledValueM (X : ℕ → Fin b) (ε : ℕ → ℕ) (s : ℕ) : ZMod 𝔭 :=
  (((X s : ℕ) + b ^ (s + 1) * ε (winOf q b s) / Nc q b s : ℕ) : ZMod 𝔭) +
    (if carryWindow X (Nc q b s) (ε (winOf q b s)) s (gc q b s) then 1 else 0)

variable (q b 𝔭) in
/-- The multi-shift coupled event of a code. -/
def coupledEventM (c : Data) (ε : ℕ → ℕ) : Set (ℕ → Fin b) :=
  {X | (matrix 𝔭 c).mulVec
      (fun j => if j.val ∈ cols 𝔭 c then coupledValueM q b 𝔭 X ε j.val else 0) =
        syndromeVector 𝔭 c}

variable (q b 𝔭) in
/-- The digits of the per-window shifted reals satisfy the code. -/
def ShiftSat (c : Data) (X : ℕ → Fin b) (ε : ℕ → ℕ) : Prop :=
  (matrix 𝔭 c).mulVec (fun j => if j.val ∈ cols 𝔭 c then
    ((expansion b (Nat.pos_of_ne_zero (NeZero.ne b)) (Int.fract (realOf b X +
      (ε (winOf q b j.val) : ℝ) / (Nc q b j.val : ℕ))) j.val : ℕ) : ZMod 𝔭) else 0) =
        syndromeVector 𝔭 c

/-- **Deterministic inclusion** with a shift per window. -/
theorem shifted_mem_eventM (h𝔭 : 𝔭 ∣ b) {X : ℕ → Fin b} (hX : NotEventuallyTop b X)
    (c : Data) (ε : ℕ → ℕ) (hε : ∀ s ∈ cols 𝔭 c, ε (winOf q b s) < Nc q b s)
    (hmem : ShiftSat q b 𝔭 c X ε) :
    X ∈ coupledEventM q b 𝔭 c ε ∨
      ∃ s ∈ cols 𝔭 c, BadWindow X (Nc q b s) (ε (winOf q b s)) s (gc q b s) := by
  classical
  have hb := two_le_b (gd : GoodG q b)
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  by_cases hbad : ∃ s ∈ cols 𝔭 c, BadWindow X (Nc q b s) (ε (winOf q b s)) s (gc q b s)
  · exact Or.inr hbad
  · left
    push Not at hbad
    have hval : ∀ s ∈ cols 𝔭 c, (((expansion b (Nat.pos_of_ne_zero (NeZero.ne b))
        (Int.fract (realOf b X + (ε (winOf q b s) : ℝ) / (Nc q b s : ℕ))) s : ℕ)) : ZMod 𝔭) =
          coupledValueM q b 𝔭 X ε s := by
      intro s hs
      have hd := shifted_digit (b := b) hb hX (Nc_pos s) (hε s hs) s
      have hcarry : (CarryReal X (Nc q b s) (ε (winOf q b s)) s ↔
          carryWindow X (Nc q b s) (ε (winOf q b s)) s (gc q b s)) := by
        rcases carry_coupling (b := b) hb hX (Nc_pos (q := q) (b := b) s) s (gc q b s) with hiff | hb'
        · exact hiff
        · exact absurd hb' (hbad s hs)
      rw [show (expansion b (Nat.pos_of_ne_zero (NeZero.ne b)) (Int.fract (realOf b X +
        (ε (winOf q b s) : ℝ) / (Nc q b s : ℕ))) s : ℕ) = _ from hd, natCast_mod_of_dvd h𝔭]
      simp only [coupledValueM]
      by_cases hc : CarryReal X (Nc q b s) (ε (winOf q b s)) s
      · have hw := hcarry.mp hc
        simp [hc, hw]
      · have hw : ¬ carryWindow X (Nc q b s) (ε (winOf q b s)) s (gc q b s) :=
          fun h => hc (hcarry.mpr h)
        simp [hc, hw]
    change (matrix 𝔭 c).mulVec _ = syndromeVector 𝔭 c
    rw [← hmem]
    apply mulVec_congr_cols
    intro j hj
    simp only [hj, ite_true]
    exact (hval j.val hj).symm

variable (q b) in
/-- The gap coordinates after the columns of a code. -/
def gapSetM (c : Data) : Finset ℕ := (cols 𝔭 c).biUnion (fun s => windowCoords s (gc q b s))

omit [NeZero b] [Fact 𝔭.Prime] in
theorem gc_of_mem {s k : ℕ} (hs : s ∈ pts q b k) : gc q b s = Gp q b k := by
  unfold gc; rw [winOf_eq hs]

-- The slice argument elaborates large `mulVec` terms.
set_option maxHeartbeats 1600000 in
/-- **The multi-shift coupled event is rare.** -/
theorem law_coupledEventM_le [Fact (𝔭 ∣ b)] (B : ℕ → AffineBlock b 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (hconf : ∀ n, ∀ p ∈ (B n).support, ∃ k, p ∈ pts q b k)
    (c : Data) (hcols : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts q b k) (ε : ℕ → ℕ)
    {T : Finset ℕ} (hT : T ⊆ cols 𝔭 c) (hind : IndepOn 𝔭 c T)
    (hlow : ∀ s ∈ T, Nc q b s ≤ 2 * BB q b * (b ^ (s + 1) * ε (winOf q b s) % Nc q b s))
    (hhigh : ∀ s ∈ T, 2 * BB q b * (b ^ (s + 1) * ε (winOf q b s) % Nc q b s) + Nc q b s ≤
      2 * BB q b * Nc q b s) :
    BlockProduct.law B hdis (coupledEventM q b 𝔭 c ε) ≤ lamQ (BB q b) ^ T.card := by
  classical
  have H : GoodG q b := gd
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  set S := cols 𝔭 c
  set I := gapSetM q b (𝔭 := 𝔭) c
  have hwin_sub : ∀ s ∈ S, windowCoords s (gc q b s) ⊆ I := fun s hs =>
    Finset.subset_biUnion_of_mem (fun s => windowCoords s (gc q b s)) hs
  have hpair : ((S : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun s => windowCoords s (gc q b s)) := by
    intro s hs s' hs' hne
    obtain ⟨k, hk⟩ := hcols s hs
    obtain ⟨k', hk'⟩ := hcols s' hs'
    simp only [Function.onFun]
    rw [gc_of_mem hk, gc_of_mem hk']
    exact gaps_disjoint hk hk' hne
  have hsep : Disjoint S I := by
    rw [Finset.disjoint_left]
    intro s hs hsI
    obtain ⟨s', hs', hr⟩ := Finset.mem_biUnion.mp hsI
    obtain ⟨k', hk'⟩ := hcols s' hs'
    obtain ⟨k, hk⟩ := hcols s hs
    rw [gc_of_mem hk'] at hr
    exact gap_free hk' hr hk
  have hfree : ∀ n, Disjoint I (B n).support := by
    intro n
    rw [Finset.disjoint_left]
    intro r hrI hrB
    obtain ⟨s', hs', hr⟩ := Finset.mem_biUnion.mp hrI
    obtain ⟨k', hk'⟩ := hcols s' hs'
    obtain ⟨k, hk⟩ := hconf n r hrB
    rw [gc_of_mem hk'] at hr
    exact gap_free hk' hr hk
  have hdep : DependsOn (fun X : ℕ → Fin b => X ∈ coupledEventM q b 𝔭 c ε)
      ((S ∪ I : Finset ℕ) : Set ℕ) := by
    intro X Y h
    have hv : (fun j : Fin (width c) =>
          if j.val ∈ S then coupledValueM q b 𝔭 X ε j.val else 0) =
        (fun j : Fin (width c) => if j.val ∈ S then coupledValueM q b 𝔭 Y ε j.val else 0) := by
      funext j
      split_ifs with hj
      · simp only [coupledValueM]
        have hw : winVal X j.val (gc q b j.val) = winVal Y j.val (gc q b j.val) := by
          have := window_dependsOn (b := b) j.val (gc q b j.val)
            (fun v => v = winVal Y j.val (gc q b j.val))
            (fun n hn => h n (Finset.mem_union_right _ (hwin_sub j.val hj hn)))
          simp only [eq_iff_iff, iff_true] at this
          exact this
        rw [h j.val (Finset.mem_union_left _ hj)]
        simp only [carryWindow_congr (N := Nc q b j.val) (e := ε (winOf q b j.val)) hw]
      · rfl
    change ((matrix 𝔭 c).mulVec
        (fun j : Fin (width c) => if j.val ∈ S then coupledValueM q b 𝔭 X ε j.val else 0) =
          syndromeVector 𝔭 c) =
      ((matrix 𝔭 c).mulVec
        (fun j : Fin (width c) => if j.val ∈ S then coupledValueM q b 𝔭 Y ε j.val else 0) =
          syndromeVector 𝔭 c)
    rw [hv]
  let L : (S → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin (rank c) → ZMod 𝔭) :=
    (matrix 𝔭 c).mulVecLin ∘ₗ
      (LinearMap.pi fun j : Fin (width c) =>
        if hj : j.val ∈ S then LinearMap.proj (⟨j.val, hj⟩ : S) else 0)
  have hLapp : ∀ z : S → ZMod 𝔭, L z = (matrix 𝔭 c).mulVec
      (fun j : Fin (width c) => if hj : j.val ∈ S then z ⟨j.val, hj⟩ else 0) := by
    intro z
    simp only [L, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
    congr 1
    funext j
    simp only [LinearMap.pi_apply]
    split_ifs <;> rfl
  have hinj : ∀ u v : S → ZMod 𝔭, (∀ s : S, s.val ∉ T → u s = v s) → L u = L v → u = v := by
    intro u v hoff huv
    have hz := hind (fun j : Fin (width c) => if hj : j.val ∈ S then (u - v) ⟨j.val, hj⟩ else 0)
      (fun j hj => by
        split_ifs with hjS
        · simp [hoff ⟨j.val, hjS⟩ hj]
        · rfl)
      (by
        have h1 : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
        rw [hLapp] at h1
        exact h1)
    funext s
    have := congrFun hz ⟨s.val, ((mem_cols_iff 𝔭).mp s.property).1⟩
    simp only [s.property, dite_true, Pi.sub_apply, Pi.zero_apply] at this
    exact sub_eq_zero.mp this
  apply Slice.law_le_of_slice B hdis hsep hfree _ hdep
  intro X
  let κ : ℕ → (ℕ → Fin b) → ZMod 𝔭 := fun s Y =>
    if carryWindow Y (Nc q b s) (ε (winOf q b s)) s (gc q b s) then 1 else 0
  let w : Fin (rank c) → ZMod 𝔭 := syndromeVector 𝔭 c - (matrix 𝔭 c).mulVec
    (fun j : Fin (width c) => if j.val ∈ S then
      (((X j.val : ℕ) + b ^ (j.val + 1) * ε (winOf q b j.val) / Nc q b j.val : ℕ) : ZMod 𝔭)
        else 0)
  have hsec : sec (coupledEventM q b 𝔭 c ε) I X ⊆ {Y | L (fun s => κ s.val Y) = w} := by
    intro Y hY
    simp only [sec, coupledEventM, Set.mem_ofPred_eq] at hY ⊢
    rw [hLapp]
    have hsplit : (fun j : Fin (width c) =>
          if j.val ∈ S then coupledValueM q b 𝔭 (merge I X Y) ε j.val else 0) =
        (fun j : Fin (width c) => if j.val ∈ S then
            (((X j.val : ℕ) + b ^ (j.val + 1) * ε (winOf q b j.val) / Nc q b j.val : ℕ) :
              ZMod 𝔭) else 0) +
          (fun j : Fin (width c) => if hj : j.val ∈ S then κ j.val Y else 0) := by
      funext j
      simp only [Pi.add_apply]
      split_ifs with hj
      · simp only [coupledValueM, κ]
        have hjI : j.val ∉ I := Finset.disjoint_left.mp hsep hj
        have hm : merge I X Y j.val = X j.val := by simp [merge, hjI]
        have hw : winVal (merge I X Y) j.val (gc q b j.val) = winVal Y j.val (gc q b j.val) := by
          have := window_dependsOn (b := b) j.val (gc q b j.val)
            (fun v => v = winVal Y j.val (gc q b j.val))
            (x := merge I X Y) (y := Y) (fun n hn => by
              have : n ∈ I := hwin_sub j.val hj hn
              simp [merge, this])
          simp only [eq_iff_iff, iff_true] at this
          exact this
        rw [hm]
        simp only [carryWindow_congr (N := Nc q b j.val) (e := ε (winOf q b j.val)) hw]
      · simp
    rw [hsplit, Matrix.mulVec_add] at hY
    simp only [w]
    rw [← hY]
    abel
  refine (measure_mono hsec).trans ?_
  apply inj_bound L hT hinj (fun s => windowCoords s (gc q b s)) hpair κ
  · intro s hs z Y Y' h
    have := window_dependsOn (b := b) s (gc q b s) (fun v => v = winVal Y' s (gc q b s))
      (x := Y) (y := Y') h
    simp only [eq_iff_iff, iff_true] at this
    simp only [κ, carryWindow_congr (N := Nc q b s) (e := ε (winOf q b s)) this]
  · intro s hs z
    obtain ⟨k, hk⟩ := hcols s (hT hs)
    have hg : 4 * BB q b ≤ b ^ gc q b s := by
      rw [gc_of_mem hk]
      exact four_BB_le_Gp H k
    exact uniform_carry_leQ (b := b) (BB q b) (one_le_BB H) (Nc_pos s) hg (hlow s hs)
      (hhigh s hs) z

end KLIndep.WG
