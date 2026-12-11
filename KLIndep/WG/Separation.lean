module

public import KLIndep.WG.Run
public import KLIndep.WinBuild.Supply
public import KLIndep.Gen4.Separation
public import Mathlib.Combinatorics.Pigeonhole

/-!
# KL randomness in base `b` does not imply KL randomness in base `q` (general pair)

For data `GoodG q b` (`b^α = U q^γ`, `q ∣ b^c0`, …), the window-confined Liu–Meng construction
over the window system `winG`, with the description budget `K w |p| + w (K w + n + 10) + 1 ≤ rank`
(`K = 8 B q`) for a block inside `w` windows, gives almost surely a sequence `X` that is KL random
in base `b`. As in `KLIndep.W62.Separation`, the code of a far-out true block is eligible for the
index `i` (pigeonhole over its windows), resolves it unless a bad gap or a shift pattern occurs,
and these failures have vanishing probability; the `q`-ary attacker succeeds on the base-`q`
expansion of the real written by `X`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.WG

open MeasureTheory ProbabilityTheory Filter KLBase KLGen KLGen.AffineCode
open KLIndep.Slice KLIndep.RankBound KLIndep.ShiftCode
open scoped ENNReal BigOperators Topology

variable {q b 𝔭 : ℕ} [hG : Fact (GoodG q b)] [NeZero q] [NeZero b] [Fact 𝔭.Prime]

/-! ### Satisfied hypothesis words -/

/-- A hypothesis word satisfying the code gives a joint hypothesis satisfying it. -/
theorem hypSat_of_satAt (Y : ℕ → Fin q) (hY : NotEventuallyTop q Y) {c : Data} {f j a : ℕ}
    (hcols : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts q b k) (hbelow : allBelow q b 𝔭 c f = true)
    (hdec : allDecided q b 𝔭 c (Gen4.prefixList (zeroBlind q b Y) f) f = true)
    (hsat : satAt q b 𝔭 c (Gen4.prefixList (zeroBlind q b Y) f) f j a = true) :
    ∃ σ : ℕ → Fin q, (σ j : ℕ) = a ∧ HypSat q b 𝔭 c Y σ := by
  classical
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  obtain ⟨h, hh, hsat'⟩ := List.any_eq_true.mp hsat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsat'
  obtain ⟨hhj, hmaps⟩ := hsat'
  set D := Gen4.prefixList (zeroBlind q b Y) f
  set σ : ℕ → Fin q := fun k => ⟨h.getD k 0, getD_lt_of_words hh k⟩
  refine ⟨σ, hhj, ?_⟩
  have hmv := (SparseSearch.mapsTo_eq_true (𝔭 := 𝔭) c _ _).mp hmaps
  unfold HypSat
  rw [Matrix.mulVecLin_apply] at hmv
  have hsyn : SparseSearch.wordVector (𝔭 := 𝔭) (rank c) (syndrome c) = syndromeVector 𝔭 c := by
    funext r; simp [SparseSearch.wordVector, syndromeVector]
  rw [← hsyn, ← hmv]
  apply mulVec_congr_cols
  intro col hcol
  obtain ⟨k, hk⟩ := hcols col.val hcol
  have hwk : winOf q b col.val = k := winOf_eq hk
  have hcn : Gen4.colNonzero 𝔭 c col.val = true := ((mem_cols_iff 𝔭).mp hcol).2
  simp only [hcol, ite_true, SparseSearch.wordVector, digitWord]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range col.isLt]
  simp only [Option.map_some, Option.getD_some, hcn, ite_true]
  have hbk : be q b k < f := by
    have := allBelow_spec 𝔭 hbelow hcol
    rwa [hwk] at this
  have hval : h.getD (winOf q b col.val) 0 < q := getD_lt_of_words hh _
  have hdk : colDecided q b D f col.val (h.getD (winOf q b col.val) 0) = true := by
    have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hdec col.val col.isLt
    simp only [hcn, Bool.not_true, Bool.false_or] at this
    exact (Klr.EffectiveScan.boundedAll_eq_true _ _).mp this _ hval
  rw [colDigit_eq Y hY hk hval hbk (by rw [← hwk] at hbk; exact hdk)]
  congr 3
  simp only [σ, hwk]

/-- The true hypothesis satisfies a code describing a block that `X` lies in. -/
theorem satAt_true {X : ℕ → Fin b} (hX : NotEventuallyTop b X) {c : Data} {f j : ℕ}
    (hj : j < width c) (hmem : X ∈ AffineCode.event b 𝔭 c)
    (hcols : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts q b k) (hbelow : allBelow q b 𝔭 c f = true)
    (hdec : allDecided q b 𝔭 c (Gen4.prefixList (zeroBlind q b (Yof q b X)) f) f = true) :
    satAt q b 𝔭 c (Gen4.prefixList (zeroBlind q b (Yof q b X)) f) f j
      (Yof q b X (be q b j) : ℕ) = true := by
  classical
  have H : GoodG q b := gd
  have hq := two_le_q H
  have hb := two_le_b H
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  obtain ⟨hx0, hx1⟩ := realOf_memB hb hX
  set Y := Yof q b X
  have hY : NotEventuallyTop q Y := notEventuallyTop_expansion (b := q) hq hx0 hx1
  set D := Gen4.prefixList (zeroBlind q b Y) f
  set hw : List ℕ := List.ofFn (fun k : Fin (width c) => (Y (be q b k.val) : ℕ))
  have hmemw : hw ∈ SparseSearch.words q (width c) := by
    rw [SparseSearch.mem_words_iff]
    refine ⟨List.length_ofFn, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact (Y (be q b k.val)).isLt
  have hget : ∀ k < width c, hw.getD k 0 = (Y (be q b k) : ℕ) := by
    intro k hk
    rw [show k = (⟨k, hk⟩ : Fin (width c)).val from rfl, AffineCode.getD_ofFn]
  apply List.any_eq_true.mpr
  refine ⟨hw, hmemw, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hget j hj, ?_⟩
  rw [SparseSearch.mapsTo_eq_true]
  have hev : (matrix 𝔭 c).mulVecLin (FiniteStage.coordinateValues 𝔭
      (fun i : Fin (width c) => i.val) X) = syndromeVector 𝔭 c := hmem
  have hsyn : SparseSearch.wordVector (𝔭 := 𝔭) (rank c) (syndrome c) = syndromeVector 𝔭 c := by
    funext r; simp [SparseSearch.wordVector, syndromeVector]
  rw [hsyn, ← hev, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  apply mulVec_congr_cols
  intro col hcol
  obtain ⟨k, hk⟩ := hcols col.val hcol
  have hwk : winOf q b col.val = k := winOf_eq hk
  have hcn : Gen4.colNonzero 𝔭 c col.val = true := ((mem_cols_iff 𝔭).mp hcol).2
  simp only [SparseSearch.wordVector, digitWord]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range col.isLt]
  simp only [Option.map_some, Option.getD_some, hcn, ite_true]
  have hkw : k < width c := by
    have := le_of_mem_pts hk
    omega
  rw [hwk, hget k hkw]
  have hbk : be q b k < f := by
    have := allBelow_spec 𝔭 hbelow hcol
    rwa [hwk] at this
  have hdk : colDecided q b D f col.val (Y (be q b k) : ℕ) = true := by
    have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hdec col.val col.isLt
    simp only [hcn, Bool.not_true, Bool.false_or] at this
    exact (Klr.EffectiveScan.boundedAll_eq_true _ _).mp this _ (Y (be q b k)).isLt
  rw [colDigit_eq Y hY hk (Y (be q b k)).isLt hbk hdk]
  simp only [Fin.eta, Function.update_eq_self]
  rw [show realOf q Y = realOf b X from realOf_expansion (b := q) hq hx0 hx1,
    expansion_realOf (b := b) hb X hX]
  simp [FiniteStage.coordinateValues, res]

variable [Fact (𝔭 ∣ b)]

/-- A wrong hypothesis satisfying an eligible code puts `X` in a pattern event or a bad gap. -/
theorem pattern_or_bad {X : ℕ → Fin b} (hX : NotEventuallyTop b X) {c : Data} {len i : ℕ}
    (he : eligible q b 𝔭 c len i = true) {σ : ℕ → Fin q}
    (hσj : σ (jOf q b 𝔭 c len i) ≠ Yof q b X (be q b (jOf q b 𝔭 c len i)))
    (hσ : HypSat q b 𝔭 c (Yof q b X) σ) :
    X ∈ patternEvents (q := q) (b := b) (𝔭 := 𝔭) c len i ∨
      ∃ s ∈ cols 𝔭 c, X ∈ BadG q b s := by
  have H : GoodG q b := gd
  have hq := two_le_q H
  obtain ⟨_, hcols, hr⟩ := eligible_spec 𝔭 he
  have hcols' : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts q b k := fun s hs => by
    obtain ⟨k, _, hk⟩ := hcols s hs; exact ⟨k, hk⟩
  set ε' : winSet q b 𝔭 c → Fin (2 * q - 1) :=
    fun k => dOf q (σ k.val) (Yof q b X (be q b k.val))
  have hsat := shiftSat_of_hypSat hX c hcols' σ hσ
  have hε : ∀ s ∈ cols 𝔭 c, epsOf q b 𝔭 c ε' (winOf q b s) < Nc q b s := fun s _ =>
    epsOf_lt c ε' _
  rcases shifted_mem_eventM (Fact.out : 𝔭 ∣ b) hX c _ hε hsat with hcoup | ⟨s, hs, hbad⟩
  · left
    simp only [patternEvents, Set.mem_iUnion]
    refine ⟨ε', ?_, hcoup⟩
    obtain ⟨T, hT, hTj, hcard, _⟩ := rankCheck_spec 𝔭 hr
    have hpos : 0 < T.card := by unfold thr at hcard; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hj : jOf q b 𝔭 c len i ∈ winSet q b 𝔭 c := mem_winSet 𝔭 (hT hx) (hTj x hx)
    unfold epsOf
    rw [dif_pos hj]
    simp only [ε']
    have hne : (σ (jOf q b 𝔭 c len i) : ℕ) ≠
        (Yof q b X (be q b (jOf q b 𝔭 c len i)) : ℕ) := fun h => hσj (Fin.ext h)
    rw [codeG_dOf _ hne]
    have h1 := (σ (jOf q b 𝔭 c len i)).isLt
    have h2 := (Yof q b X (be q b (jOf q b 𝔭 c len i))).isLt
    have hN : q ≤ q ^ (be q b (jOf q b 𝔭 c len i) + 1) := Nat.le_self_pow (by omega) q
    unfold Gen4.shiftNum
    split_ifs <;> omega
  · right
    obtain ⟨k, _, hk⟩ := hcols s hs
    refine ⟨s, hs, ?_⟩
    have hb : BadWindow X (q ^ (be q b k + 1)) (epsOf q b 𝔭 c ε' k) s (Gp q b k) := by
      have := hbad
      unfold Nc gc at this
      rwa [winOf_eq hk] at this
    exact badG_of_badWindow hk (epsOf_mem c ε' k) hb

/-! ### Eligibility of the true codes -/

omit [NeZero q] [NeZero b] [Fact (𝔭 ∣ b)] in
theorem true_eligible {c : Data} (hv : valid 𝔭 c = true) {i n len w : ℕ}
    (hcols : ∀ s ∈ cols 𝔭 c, ∃ k, i ≤ k ∧ s ∈ pts q b k) (hnw : nWin q b 𝔭 c ≤ w)
    (hrank : KK q b * w * len + w * (KK q b * w + n + 10) + 1 ≤ rank c) (hin : i ≤ n) :
    eligible q b 𝔭 c len i = true := by
  classical
  set S := cols 𝔭 c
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
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨z, hz⟩ := surjective_of_valid c hv y
    refine ⟨fun s => z ⟨s.val, ((mem_cols_iff 𝔭).mp s.property).1⟩, ?_⟩
    rw [hLapp, ← hz, Matrix.mulVecLin_apply]
    apply mulVec_congr_cols
    intro j hj
    have hj' : j.val ∈ S := hj
    simp [hj']
  obtain ⟨T0, hT0S, hrT0, hinj⟩ := exists_injective_coords L hL
  have hind : ∀ T ⊆ T0, IndepOn 𝔭 c T := by
    intro T hT z hz hker
    have h := hinj (fun s => z ⟨s.val, ((mem_cols_iff 𝔭).mp s.property).1⟩) 0
      (fun s hs => hz _ (fun h => hs (hT h)))
      (by
        rw [map_zero, hLapp, ← hker]
        congr 1
        funext j
        split_ifs with hjS
        · rfl
        · exact (hz j (fun hjT => hjS (hT0S (hT hjT)))).symm)
    funext j
    by_cases hjS : j.val ∈ S
    · have := congrFun h ⟨j.val, hjS⟩
      simpa using this
    · exact hz j (fun hjT => hjS (hT0S (hT hjT)))
  have hmaps : ∀ s ∈ T0, winOf q b s ∈ winSet q b 𝔭 c := by
    intro s hs
    obtain ⟨k, _, hk⟩ := hcols s (hT0S hs)
    rw [winOf_eq hk]
    exact mem_winSet 𝔭 (hT0S hs) hk
  have hpos : 0 < T0.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hne : (winSet q b 𝔭 c).Nonempty := ⟨_, hmaps x hx⟩
  have hcount : (winSet q b 𝔭 c).card * thr q b len (nWin q b 𝔭 c) i ≤ T0.card := by
    rw [← nWin_eq]
    unfold thr
    have hKw : KK q b * nWin q b 𝔭 c ≤ KK q b * w := Nat.mul_le_mul_left _ hnw
    calc nWin q b 𝔭 c * (KK q b * len + KK q b * nWin q b 𝔭 c + i + 10)
        ≤ w * (KK q b * len + KK q b * w + n + 10) := Nat.mul_le_mul hnw (by omega)
      _ = KK q b * w * len + w * (KK q b * w + n + 10) := by ring
      _ ≤ rank c := by omega
      _ ≤ T0.card := hrT0
  obtain ⟨k, hk, hkcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps hne hcount
  set T := T0.filter (fun s => winOf q b s = k)
  have hTS : T ⊆ S := fun s hs => hT0S (Finset.mem_filter.mp hs).1
  have hTk : ∀ s ∈ T, s ∈ pts q b k := by
    intro s hs
    obtain ⟨hs0, hsk⟩ := Finset.mem_filter.mp hs
    obtain ⟨k', _, hk'⟩ := hcols s (hT0S hs0)
    rw [winOf_eq hk'] at hsk
    rwa [← hsk]
  have hkw : k < width c := by
    simp only [winSet, Finset.mem_filter, Finset.mem_range] at hk
    exact hk.1
  exact eligible_of 𝔭 hv hcols hkw
    (rankCheck_of 𝔭 hTS hTk hkcard (hind T (Finset.filter_subset _ _)))

/-! ### Resolution by a true block -/

variable (q b) in
/-- The failure event of block `n` for the index `i`. -/
def Wset (c : Data) (len i : ℕ) : Set (ℕ → Fin b) :=
  (⋃ s ∈ cols 𝔭 c, BadG q b s) ∪ patternEvents (q := q) (b := b) (𝔭 := 𝔭) c len i

/-- **A true block resolves the index.** -/
theorem resolves_of {X : ℕ → Fin b} (hX : NotEventuallyTop b X) {p : List Bool} {c : Data}
    {i : ℕ} (hc : c ∈ AffineDescription.run p) (he : eligible q b 𝔭 c p.length i = true)
    (hmem : X ∈ AffineCode.event b 𝔭 c) (hW : X ∉ Wset q b (𝔭 := 𝔭) c p.length i) :
    Resolves q b 𝔭 (Yof q b X) i := by
  have H : GoodG q b := gd
  have hq := two_le_q H
  obtain ⟨hx0, hx1⟩ := realOf_memB (two_le_b H) hX
  have hY : NotEventuallyTop q (Yof q b X) := notEventuallyTop_expansion (b := q) hq hx0 hx1
  obtain ⟨_, hcols, hr⟩ := eligible_spec 𝔭 he
  have hcols' : ∀ s ∈ cols 𝔭 c, ∃ k, s ∈ pts q b k := fun s hs => by
    obtain ⟨k, _, hk⟩ := hcols s hs; exact ⟨k, hk⟩
  simp only [Wset, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hW
  obtain ⟨hbad, hpat⟩ := hW
  have hjw : (jOf q b 𝔭 c p.length i) < width c := by
    obtain ⟨T, hT, hTj, hcard, _⟩ := rankCheck_spec 𝔭 hr
    have hpos : 0 < T.card := by unfold thr at hcard; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have := le_of_mem_pts (hTj x hx)
    have := ((mem_cols_iff 𝔭).mp (hT hx)).1
    omega
  refine ⟨p, c, hc, he, be q b (width c) + 1, fun f hf => ?_⟩
  have hwin : ∀ s ∈ cols 𝔭 c, be q b (winOf q b s + 1) ≤ be q b (width c) := by
    intro s hs
    obtain ⟨k, hk⟩ := hcols' s hs
    rw [winOf_eq hk]
    apply (be_strictMono H).monotone
    have := le_of_mem_pts hk
    have := ((mem_cols_iff 𝔭).mp hs).1
    omega
  have hbelow : allBelow q b 𝔭 c f = true := by
    rw [allBelow, Klr.EffectiveScan.boundedAll_eq_true]
    intro s hs
    cases hcn : Gen4.colNonzero 𝔭 c s with
    | false => rfl
    | true =>
      have hsc : s ∈ cols 𝔭 c := (mem_cols_iff 𝔭).mpr ⟨hs, hcn⟩
      have := hwin s hsc
      have := be_lt_succ H (winOf q b s)
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      omega
  have hdec : allDecided q b 𝔭 c (Gen4.prefixList (zeroBlind q b (Yof q b X)) f) f = true := by
    rw [allDecided, Klr.EffectiveScan.boundedAll_eq_true]
    intro s hs
    cases hcn : Gen4.colNonzero 𝔭 c s with
    | false => rfl
    | true =>
      have hsc : s ∈ cols 𝔭 c := (mem_cols_iff 𝔭).mpr ⟨hs, hcn⟩
      obtain ⟨k, hk⟩ := hcols' s hsc
      have hfk : be q b (k + 1) ≤ f := by
        have := hwin s hsc
        rw [winOf_eq hk] at this
        omega
      have hb : X ∉ BadG q b s := fun h => hbad s hsc h
      simp only [Bool.not_true, Bool.false_or]
      rw [Klr.EffectiveScan.boundedAll_eq_true]
      intro a ha
      exact colDecided_of hX hk ha hfk hb
  have htrue := satAt_true hX hjw hmem hcols' hbelow hdec
  have hwrong : ∀ a < q, satAt q b 𝔭 c (Gen4.prefixList (zeroBlind q b (Yof q b X)) f) f
      (jOf q b 𝔭 c p.length i) a = true →
        a = (Yof q b X (be q b (jOf q b 𝔭 c p.length i)) : ℕ) := by
    intro a ha hcon
    by_contra hne
    obtain ⟨σ, hσj, hσ⟩ := hypSat_of_satAt (Yof q b X) hY hcols' hbelow hdec hcon
    have hne' : σ (jOf q b 𝔭 c p.length i) ≠ Yof q b X (be q b (jOf q b 𝔭 c p.length i)) := by
      intro h
      rw [h] at hσj
      exact hne hσj.symm
    rcases pattern_or_bad hX he hne' hσ with h | ⟨s, hs, h⟩
    · exact hpat h
    · exact hbad s hs h
  refine ⟨hbelow, ?_⟩
  unfold verdict
  rw [if_pos hdec]
  exact Gen4.unique_eq_of (Yof q b X (be q b (jOf q b 𝔭 c p.length i))).isLt
    (fun a ha => ⟨hwrong a ha, fun h => h ▸ htrue⟩)

/-! ### Distinct blocks have distinct programs -/

omit hG [NeZero q] [NeZero b] [Fact (𝔭 ∣ b)] in
theorem cols_nonempty {c : Data} (hv : valid 𝔭 c = true) (hr : 1 ≤ rank c) :
    (cols 𝔭 c).Nonempty := by
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  obtain ⟨z, hz⟩ := surjective_of_valid c hv (fun _ => 1)
  have h0 : (matrix 𝔭 c).mulVecLin z = 0 := by
    rw [Matrix.mulVecLin_apply]
    funext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [matrix_eq_zero_of_not_mem_cols r j (by rw [hne]; simp), zero_mul]
  rw [h0] at hz
  have := congrFun hz ⟨0, hr⟩
  simp at this

/-! ### The separation -/

omit [NeZero q] [NeZero b] in
theorem two_lam_pow_KK_lt : 2 * lamQ (BB q b) ^ KK q b < 1 := by
  have H : GoodG q b := gd
  have hB := one_le_BB H
  have hq := two_le_q H
  refine lt_of_le_of_lt ?_ (Gen4.two_lamQ_pow_lt (BB q b) hB)
  have hK : 8 * BB q b ≤ KK q b := by
    unfold KK
    exact Nat.le_mul_of_pos_right _ (by omega)
  gcongr 2 * ?_
  exact pow_le_pow_of_le_one bot_le (lamQ_le_one _) hK

variable (𝔭) in
include 𝔭 in
/-- **KL randomness in base `b` does not imply KL randomness in base `q`** (digit sequences). -/
theorem exists_klb_not_klq :
    ∃ X : ℕ → Fin b, General.KLRandom b X ∧ ¬ General.KLRandom q (Yof q b X) := by
  classical
  have H : GoodG q b := gd
  have hq := two_le_q H
  have hbb := two_le_b H
  have : Fact (1 < b) := ⟨by omega⟩
  obtain ⟨s, hs⟩ := StageEnumeration.exists_surjective (𝔯 := b)
  obtain ⟨Hp, B, V, hdis, hest, -, hQ⟩ := Windows.exists_window_sequence (𝔭 := 𝔭) (winG H)
    (fun w => KK q b * w) (fun n w => w * (KK q b * w + n + 10)) s
  choose w S hS hsupp pp cc hcc hvalid _ hrank hev using hQ
  have hconf : ∀ n, ∀ x ∈ (B n).support, ∃ k, x ∈ pts q b k := by
    intro n x hx
    obtain ⟨m, _, hm⟩ := hsupp n x hx
    exact ⟨m, hm⟩
  have hkl : ∀ᵐ X ∂BlockProduct.law B hdis, KLBase.KLRandom b X :=
    ae_klRandom_of_stage_estimates B hdis V (fun t => by
      obtain ⟨i, rfl⟩ := hs t
      exact ⟨Hp i, i, hest i⟩)
  have hne : ∀ n, (B n).event.Nonempty := by
    intro n
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := BlockProduct.law_block_event B hdis n
    rw [h, measure_empty] at this
    exact zero_ne_one this
  have hcolsB : ∀ n, cols 𝔭 (cc n) ⊆ (B n).support := fun n =>
    cols_subset_support (B n) (cc n) (hev n) (hne n)
  let P : ℕ → Finset ℕ := fun k => (Finset.range k).biUnion (fun k' => (pts q b k').toFinset)
  have hcolsAbove : ∀ k n, BlockProduct.cutoff B (P k) ≤ n →
      ∀ x ∈ cols 𝔭 (cc n), ∃ k', k ≤ k' ∧ x ∈ pts q b k' := by
    intro k n hn x hx
    have hxB := hcolsB n hx
    obtain ⟨k', hk'⟩ := hconf n x hxB
    refine ⟨k', ?_, hk'⟩
    by_contra hlt
    push Not at hlt
    have hdj := BlockProduct.disjoint_of_cutoff_le B hdis (P k) hn
    exact Finset.disjoint_left.mp hdj (Finset.mem_biUnion.mpr ⟨k', Finset.mem_range.mpr hlt,
      List.mem_toFinset.mpr hk'⟩) hxB
  have hnWin : ∀ n, nWin q b 𝔭 (cc n) ≤ w n := by
    intro n
    rw [nWin_eq]
    refine (Finset.card_le_card (winSet_subset 𝔭 (S := S n) fun x hx => ?_)).trans (hS n)
    obtain ⟨m, hm, hxm⟩ := hsupp n x (hcolsB n hx)
    exact ⟨m, hm, hxm⟩
  have hinj : Function.Injective pp := by
    intro n m hnm
    have hcc : cc n = cc m := Part.mem_unique (hcc n) (hnm ▸ hcc m)
    by_contra hne'
    have hr1 : 1 ≤ rank (cc n) := by have := hrank n; omega
    obtain ⟨x, hx⟩ := cols_nonempty (hvalid n) hr1
    have hxn := hcolsB n hx
    rw [hcc] at hx
    have hxm := hcolsB m hx
    exact Finset.disjoint_left.mp (hdis hne') hxn hxm
  set lam := lamQ (BB q b)
  set K := KK q b
  have hsum0 : ∑' p : List Bool, lam ^ (K * p.length) ≠ ⊤ := by
    rw [Gen4.tsum_list_bool (fun d => lam ^ (K * d))]
    have e : ∀ d : ℕ, (2 : ℝ≥0∞) ^ d * lam ^ (K * d) = (2 * lam ^ K) ^ d := by
      intro d; rw [mul_pow, pow_mul]
    simp_rw [e]
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (two_lam_pow_KK_lt (q := q) (b := b))).ne'
  have hsum : ∑' n, lam ^ (K * (pp n).length) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum0 (ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun p : List Bool => lam ^ (K * p.length)))
  have htend : Tendsto (fun n => lam ^ (K * (pp n).length)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
  let n0 : ℕ → ℕ := fun i => max i (BlockProduct.cutoff B (P i))
  have helig : ∀ i n, n0 i ≤ n → eligible q b 𝔭 (cc n) (pp n).length i = true := by
    intro i n hn
    exact true_eligible (hvalid n) (hcolsAbove i n (le_trans (le_max_right _ _) hn)) (hnWin n)
      (hrank n) (le_trans (le_max_left _ _) hn)
  have hiInter : ∀ i, BlockProduct.law B hdis
      (⋂ (n : ℕ) (_ : n0 i ≤ n), Wset q b (𝔭 := 𝔭) (cc n) (pp n).length i) = 0 := by
    intro i
    have hbound : ∀ k, BlockProduct.law B hdis (⋂ (n : ℕ) (_ : n0 i ≤ n),
        Wset q b (𝔭 := 𝔭) (cc n) (pp n).length i) ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ k +
          lam ^ (K * (pp (max (n0 i) (max (BlockProduct.cutoff B (P k)) k))).length +
            i + 10) := by
      intro k
      set n := max (n0 i) (max (BlockProduct.cutoff B (P k)) k)
      have hn1 : n0 i ≤ n := le_max_left _ _
      have hn2 : BlockProduct.cutoff B (P k) ≤ n := (le_max_left _ _).trans (le_max_right _ _)
      calc _ ≤ BlockProduct.law B hdis (Wset q b (𝔭 := 𝔭) (cc n) (pp n).length i) :=
            measure_mono (Set.iInter₂_subset (s := fun (n : ℕ) (_ : n0 i ≤ n) =>
              Wset q b (𝔭 := 𝔭) (cc n) (pp n).length i) n hn1)
        _ ≤ BlockProduct.law B hdis (badAll q b k) + BlockProduct.law B hdis
              (patternEvents (q := q) (b := b) (𝔭 := 𝔭) (cc n) (pp n).length i) := by
            refine (measure_mono ?_).trans (measure_union_le _ _)
            intro X hX
            rcases hX with hX | hX
            · left
              simp only [Set.mem_iUnion] at hX
              obtain ⟨x, hx, hXx⟩ := hX
              obtain ⟨k', hk', hxk'⟩ := hcolsAbove k n hn2 x hx
              exact mem_badAll hk' hxk' hXx
            · exact Or.inr hX
        _ ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ k + lam ^ (K * (pp n).length + i + 10) :=
            add_le_add (law_badAll_le B hdis hconf k)
              (law_patternEvents_le B hdis hconf (helig i n hn1))
    have hlim : Tendsto (fun k : ℕ => 2 * ((2 : ℝ≥0∞)⁻¹) ^ k +
        lam ^ (K * (pp (max (n0 i) (max (BlockProduct.cutoff B (P k)) k))).length + i + 10))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 2 * ((2 : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)) (Or.inr (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num))
        rwa [mul_zero] at this
      have hN : Tendsto (fun k : ℕ => max (n0 i) (max (BlockProduct.cutoff B (P k)) k)) atTop
          atTop := tendsto_atTop_mono (fun k => (le_max_right _ _).trans (le_max_right _ _))
            tendsto_id
      have h2 : Tendsto (fun k : ℕ =>
          lam ^ (K * (pp (max (n0 i) (max (BlockProduct.cutoff B (P k)) k))).length + i + 10))
          atTop (𝓝 0) := by
        have h3 := htend.comp hN
        have h4 := ENNReal.Tendsto.mul_const h3 (Or.inr (ENNReal.pow_ne_top
          (Gen4.lamQ_ne_top (BB q b)) (n := i + 10)))
        rw [zero_mul] at h4
        refine h4.congr fun k => ?_
        simp only [Function.comp_apply]
        rw [← pow_add, add_assoc]
      have := h1.add h2
      rwa [add_zero] at this
    exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hres : ∀ᵐ X ∂BlockProduct.law B hdis, ∀ i, ∃ n, n0 i ≤ n ∧
      X ∉ Wset q b (𝔭 := 𝔭) (cc n) (pp n).length i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hiInter i)] with X hX
    simp only [Set.mem_iInter, not_forall] at hX
    obtain ⟨n, hn, hXn⟩ := hX
    exact ⟨n, hn, hXn⟩
  have hall := (hkl.and (BlockProduct.ae_all_blocks B hdis)).and
    (hres.and (ae_eventually_not_misled B hdis hconf))
  obtain ⟨X, ⟨hXkl, hXb⟩, hXres, hXmis⟩ := hall.exists
  have hX : General.KLRandom b X := (general_klRandom_iff X).mpr hXkl
  refine ⟨X, hX, ?_⟩
  have hnot := Gen4.notEventuallyTop_of_klRandom hbb hX
  obtain ⟨hx0, hx1⟩ := realOf_memB hbb hnot
  have hY : NotEventuallyTop q (Yof q b X) := notEventuallyTop_expansion (b := q) hq hx0 hx1
  have hsucc : (attacker q b 𝔭).Succeeds (Yof q b X) := by
    apply succeeds_of_resolves (Yof q b X) hY
    · intro i
      obtain ⟨n, hn, hW⟩ := hXres i
      exact resolves_of hnot (hcc n) (helig i n hn) (by rw [hev n]; exact hXb n) hW
    · obtain ⟨I, hI⟩ := eventually_atTop.mp hXmis
      exact ⟨I, fun i hi hmis => hI i hi ⟨hnot, hmis⟩⟩
  exact fun hR => hR _ hsucc

end KLIndep.WG
