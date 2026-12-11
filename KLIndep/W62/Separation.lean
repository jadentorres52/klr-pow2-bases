module

public import KLIndep.W62.Run
public import KLIndep.WinBuild.Supply
public import KLIndep.Gen4.Separation
public import Mathlib.Combinatorics.Pigeonhole

/-!
# KL randomness in base `6` does not imply KL randomness in base `2`

The window-confined Liu–Meng construction (`KLIndep.Windows.exists_window_sequence`) over the
window system `win`, with the description budget `16 w |p| + w (16 w + n + 10) + 1 ≤ rank` for a
block inside `w` windows, gives almost surely a sequence `X` that is KL random in base `6`.

For the index `i` and a true block `n` far out, the code of block `n` is eligible for `i`: its
columns lie in windows `≥ i`, and by pigeonhole one of its at most `w` windows carries at least
`rank / w ≥ thr` independent columns (`true_eligible`). Unless the gaps after its columns are bad
or one of its shift patterns occurs (`Wset`), the code resolves the index: all columns are decided
once the frontier passes the blind spots of its windows, the true hypothesis satisfies it, and no
hypothesis that is wrong at the resolved window does (`resolves_of`). The probability of `Wset n i`
tends to `0` along `n` (the programs of distinct blocks are distinct, so their lengths are
summable in `λ^(16 |p|)`), so almost surely every index is resolved. With
`KLIndep.W62.ae_eventually_not_misled` the binary attacker succeeds on the binary expansion of the
real written by `X`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.W62

open MeasureTheory ProbabilityTheory Filter KLBase KLGen KLGen.AffineCode
open KLIndep.Slice KLIndep.RankBound KLIndep.ShiftCode
open scoped ENNReal BigOperators Topology

instance fact_two_dvd_six : Fact (2 ∣ 6) := ⟨by norm_num⟩

/-! ### Satisfied hypothesis words -/

/-- A hypothesis word satisfying the code gives a joint hypothesis satisfying it. -/
theorem hypSat_of_satAt (Y : ℕ → Fin 2) (hY : NotEventuallyTop 2 Y) {c : Data} {f j a : ℕ}
    (hcols : ∀ s ∈ cols 2 c, ∃ k, s ∈ pts k) (hbelow : allBelow 2 c f = true)
    (hdec : allDecided 2 c (Gen4.prefixList (zeroBlind Y) f) f = true)
    (hsat : satAt 2 c (Gen4.prefixList (zeroBlind Y) f) f j a = true) :
    ∃ σ : ℕ → Fin 2, (σ j : ℕ) = a ∧ HypSat 2 c Y σ := by
  classical
  obtain ⟨h, hh, hsat'⟩ := List.any_eq_true.mp hsat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsat'
  obtain ⟨hhj, hmaps⟩ := hsat'
  set D := Gen4.prefixList (zeroBlind Y) f
  set σ : ℕ → Fin 2 := fun k => ⟨h.getD k 0, natCast_lt_two_getD hh k⟩
  refine ⟨σ, hhj, ?_⟩
  have hmv := (SparseSearch.mapsTo_eq_true (𝔭 := 2) c _ _).mp hmaps
  unfold HypSat
  rw [Matrix.mulVecLin_apply] at hmv
  have hsyn : SparseSearch.wordVector (𝔭 := 2) (rank c) (syndrome c) = syndromeVector 2 c := by
    funext r; simp [SparseSearch.wordVector, syndromeVector]
  rw [← hsyn, ← hmv]
  apply mulVec_congr_cols
  intro col hcol
  obtain ⟨k, hk⟩ := hcols col.val hcol
  have hwk : winOf col.val = k := winOf_eq hk
  have hcn : Gen4.colNonzero 2 c col.val = true := ((mem_cols_iff 2).mp hcol).2
  simp only [hcol, ite_true, SparseSearch.wordVector, digitWord]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range col.isLt]
  simp only [Option.map_some, Option.getD_some, hcn, ite_true]
  have hbk : bs k < f := by
    have := allBelow_spec 2 hbelow hcol
    rwa [hwk] at this
  have hval : h.getD (winOf col.val) 0 < 2 := natCast_lt_two_getD hh _
  have hdk : colDecided D f col.val (h.getD (winOf col.val) 0) = true := by
    have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hdec col.val col.isLt
    simp only [hcn, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    rcases (by omega : h.getD (winOf col.val) 0 = 0 ∨ h.getD (winOf col.val) 0 = 1) with
      h0 | h1
    · rw [h0]; exact this.1
    · rw [h1]; exact this.2
  rw [colDigit_eq Y hY hk hval hbk (by rw [← hwk] at hbk; exact hdk)]
  congr 3
  simp only [σ, hwk]

/-- The true hypothesis satisfies a code describing a block that `X` lies in. -/
theorem satAt_true {X : ℕ → Fin 6} (hX : NotEventuallyTop 6 X) {c : Data} {f j : ℕ}
    (hj : j < width c) (hmem : X ∈ AffineCode.event 6 2 c)
    (hcols : ∀ s ∈ cols 2 c, ∃ k, s ∈ pts k) (hbelow : allBelow 2 c f = true)
    (hdec : allDecided 2 c (Gen4.prefixList (zeroBlind (Yof X)) f) f = true) :
    satAt 2 c (Gen4.prefixList (zeroBlind (Yof X)) f) f j (Yof X (bs j) : ℕ) = true := by
  classical
  obtain ⟨hx0, hx1⟩ := realOf_mem6 hX
  set Y := Yof X
  have hY : NotEventuallyTop 2 Y := notEventuallyTop_expansion (b := 2) le_rfl hx0 hx1
  set D := Gen4.prefixList (zeroBlind Y) f
  set hw : List ℕ := List.ofFn (fun k : Fin (width c) => (Y (bs k.val) : ℕ))
  have hmemw : hw ∈ SparseSearch.words 2 (width c) := by
    rw [SparseSearch.mem_words_iff]
    refine ⟨List.length_ofFn, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact (Y (bs k.val)).isLt
  have hget : ∀ k < width c, hw.getD k 0 = (Y (bs k) : ℕ) := by
    intro k hk
    rw [show k = (⟨k, hk⟩ : Fin (width c)).val from rfl, AffineCode.getD_ofFn]
  apply List.any_eq_true.mpr
  refine ⟨hw, hmemw, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hget j hj, ?_⟩
  rw [SparseSearch.mapsTo_eq_true]
  have hev : (matrix 2 c).mulVecLin (FiniteStage.coordinateValues 2
      (fun i : Fin (width c) => i.val) X) = syndromeVector 2 c := hmem
  have hsyn : SparseSearch.wordVector (𝔭 := 2) (rank c) (syndrome c) = syndromeVector 2 c := by
    funext r; simp [SparseSearch.wordVector, syndromeVector]
  rw [hsyn, ← hev, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  apply mulVec_congr_cols
  intro col hcol
  obtain ⟨k, hk⟩ := hcols col.val hcol
  have hwk : winOf col.val = k := winOf_eq hk
  have hcn : Gen4.colNonzero 2 c col.val = true := ((mem_cols_iff 2).mp hcol).2
  simp only [SparseSearch.wordVector, digitWord]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range col.isLt]
  simp only [Option.map_some, Option.getD_some, hcn, ite_true]
  have hkw : k < width c := by
    have := le_of_mem_pts hk
    omega
  rw [hwk, hget k hkw]
  have hbk : bs k < f := by
    have := allBelow_spec 2 hbelow hcol
    rwa [hwk] at this
  have hdk : colDecided D f col.val (Y (bs k) : ℕ) = true := by
    have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hdec col.val col.isLt
    simp only [hcn, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
    rcases (by omega : (Y (bs k) : ℕ) = 0 ∨ (Y (bs k) : ℕ) = 1) with h0 | h1
    · rw [h0]; exact this.1
    · rw [h1]; exact this.2
  rw [colDigit_eq Y hY hk (Y (bs k)).isLt hbk hdk]
  simp only [Fin.eta, Function.update_eq_self]
  rw [show realOf 2 Y = realOf 6 X from realOf_expansion (b := 2) le_rfl hx0 hx1,
    expansion_realOf (b := 6) (by norm_num) X hX]
  simp [FiniteStage.coordinateValues, res]

/-- A wrong hypothesis satisfying an eligible code puts `X` in a pattern event or a bad gap. -/
theorem pattern_or_bad {X : ℕ → Fin 6} (hX : NotEventuallyTop 6 X) {c : Data} {len i : ℕ}
    (he : eligible 2 c len i = true) {σ : ℕ → Fin 2}
    (hσj : σ (jOf 2 c len i) ≠ Yof X (bs (jOf 2 c len i))) (hσ : HypSat 2 c (Yof X) σ) :
    X ∈ patternEvents (𝔭 := 2) c len i ∨ ∃ s ∈ cols 2 c, X ∈ Bad62 s := by
  obtain ⟨_, hcols, hr⟩ := eligible_spec 2 he
  have hcols' : ∀ s ∈ cols 2 c, ∃ k, s ∈ pts k := fun s hs => by
    obtain ⟨k, _, hk⟩ := hcols s hs; exact ⟨k, hk⟩
  set ε' : winSet 2 c → Fin 3 := fun k => if σ k.val = Yof X (bs k.val) then 0 else
      if (Yof X (bs k.val) : ℕ) = 0 then 1 else 2
  have hsat := shiftSat_of_hypSat hX c hcols' σ hσ
  have hε : ∀ s ∈ cols 2 c, epsOf 2 c ε' (winOf s) < Nc s := fun s _ => epsOf_lt c ε' _
  rcases shifted_mem_eventM (by norm_num : 2 ∣ 6) hX c _ hε hsat with hcoup | ⟨s, hs, hbad⟩
  · left
    simp only [patternEvents, Set.mem_iUnion]
    refine ⟨ε', ?_, hcoup⟩
    obtain ⟨T, hT, hTj, hcard, _⟩ := rankCheck_spec 2 hr
    have hpos : 0 < T.card := by unfold thr at hcard; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hj : jOf 2 c len i ∈ winSet 2 c := mem_winSet 2 (hT hx) (hTj x hx)
    unfold epsOf
    rw [dif_pos hj]
    simp only [ε']
    rw [if_neg hσj]
    unfold code3
    have h2 : 2 ≤ 2 ^ (bs (jOf 2 c len i) + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    split_ifs <;> simp_all <;> omega
  · right
    obtain ⟨k, _, hk⟩ := hcols s hs
    refine ⟨s, hs, ?_⟩
    have hb : BadWindow X (2 ^ (bs k + 1)) (epsOf 2 c ε' k) s (Gp k) := by
      have := hbad
      unfold Nc gc at this
      rwa [winOf_eq hk] at this
    exact bad62_of_badWindow hk (epsOf_mem c ε' k) hb

/-! ### Eligibility of the true codes -/

theorem true_eligible {c : Data} (hv : valid 2 c = true) {i n len w : ℕ}
    (hcols : ∀ s ∈ cols 2 c, ∃ k, i ≤ k ∧ s ∈ pts k) (hnw : nWin 2 c ≤ w)
    (hrank : 16 * w * len + w * (16 * w + n + 10) + 1 ≤ rank c) (hin : i ≤ n) :
    eligible 2 c len i = true := by
  classical
  set S := cols 2 c
  let L : (S → ZMod 2) →ₗ[ZMod 2] (Fin (rank c) → ZMod 2) :=
    (matrix 2 c).mulVecLin ∘ₗ
      (LinearMap.pi fun j : Fin (width c) =>
        if hj : j.val ∈ S then LinearMap.proj (⟨j.val, hj⟩ : S) else 0)
  have hLapp : ∀ z : S → ZMod 2, L z = (matrix 2 c).mulVec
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
    refine ⟨fun s => z ⟨s.val, ((mem_cols_iff 2).mp s.property).1⟩, ?_⟩
    rw [hLapp, ← hz, Matrix.mulVecLin_apply]
    apply mulVec_congr_cols
    intro j hj
    have hj' : j.val ∈ S := hj
    simp [hj']
  obtain ⟨T0, hT0S, hrT0, hinj⟩ := exists_injective_coords L hL
  -- independence of subsets of `T0`
  have hind : ∀ T ⊆ T0, IndepOn 2 c T := by
    intro T hT z hz hker
    have h := hinj (fun s => z ⟨s.val, ((mem_cols_iff 2).mp s.property).1⟩) 0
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
  -- every column lies in a window of the code
  have hmaps : ∀ s ∈ T0, winOf s ∈ winSet 2 c := by
    intro s hs
    obtain ⟨k, _, hk⟩ := hcols s (hT0S hs)
    rw [winOf_eq hk]
    exact mem_winSet 2 (hT0S hs) hk
  have hpos : 0 < T0.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hne : (winSet 2 c).Nonempty := ⟨_, hmaps x hx⟩
  have hcount : (winSet 2 c).card * thr len (nWin 2 c) i ≤ T0.card := by
    rw [← nWin_eq]
    unfold thr
    calc nWin 2 c * (16 * len + 16 * nWin 2 c + i + 10)
        ≤ w * (16 * len + 16 * w + n + 10) := Nat.mul_le_mul hnw (by omega)
      _ = 16 * w * len + w * (16 * w + n + 10) := by ring
      _ ≤ rank c := by omega
      _ ≤ T0.card := hrT0
  obtain ⟨k, hk, hkcard⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps hne hcount
  set T := T0.filter (fun s => winOf s = k)
  have hTS : T ⊆ S := fun s hs => hT0S (Finset.mem_filter.mp hs).1
  have hTk : ∀ s ∈ T, s ∈ pts k := by
    intro s hs
    obtain ⟨hs0, hsk⟩ := Finset.mem_filter.mp hs
    obtain ⟨k', _, hk'⟩ := hcols s (hT0S hs0)
    rw [winOf_eq hk'] at hsk
    rwa [← hsk]
  have hkw : k < width c := by
    simp only [winSet, Finset.mem_filter, Finset.mem_range] at hk
    exact hk.1
  exact eligible_of 2 hv hcols hkw
    (rankCheck_of 2 hTS hTk hkcard (hind T (Finset.filter_subset _ _)))

/-! ### Resolution by a true block -/

/-- The failure event of block `n` for the index `i`. -/
def Wset (c : Data) (len i : ℕ) : Set (ℕ → Fin 6) :=
  (⋃ s ∈ cols 2 c, Bad62 s) ∪ patternEvents (𝔭 := 2) c len i

/-- **A true block resolves the index.** -/
theorem resolves_of {X : ℕ → Fin 6} (hX : NotEventuallyTop 6 X) {p : List Bool} {c : Data}
    (hc : c ∈ AffineDescription.run p) (he : eligible 2 c p.length i = true)
    (hmem : X ∈ AffineCode.event 6 2 c) (hW : X ∉ Wset c p.length i) :
    Resolves 2 (Yof X) i := by
  obtain ⟨hx0, hx1⟩ := realOf_mem6 hX
  have hY : NotEventuallyTop 2 (Yof X) := notEventuallyTop_expansion (b := 2) le_rfl hx0 hx1
  obtain ⟨_, hcols, hr⟩ := eligible_spec 2 he
  have hcols' : ∀ s ∈ cols 2 c, ∃ k, s ∈ pts k := fun s hs => by
    obtain ⟨k, _, hk⟩ := hcols s hs; exact ⟨k, hk⟩
  simp only [Wset, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hW
  obtain ⟨hbad, hpat⟩ := hW
  have hjw : (jOf 2 c p.length i) < width c := by
    obtain ⟨T, hT, hTj, hcard, _⟩ := rankCheck_spec 2 hr
    have hpos : 0 < T.card := by unfold thr at hcard; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have := le_of_mem_pts (hTj x hx)
    have := ((mem_cols_iff 2).mp (hT hx)).1
    omega
  refine ⟨p, c, hc, he, bs (width c) + 1, fun f hf => ?_⟩
  -- the windows of the code lie below `width c`
  have hwin : ∀ s ∈ cols 2 c, bs (winOf s + 1) ≤ bs (width c) := by
    intro s hs
    obtain ⟨k, hk⟩ := hcols' s hs
    rw [winOf_eq hk]
    apply bs_strictMono.monotone
    have := le_of_mem_pts hk
    have := ((mem_cols_iff 2).mp hs).1
    omega
  have hbelow : allBelow 2 c f = true := by
    rw [allBelow, Klr.EffectiveScan.boundedAll_eq_true]
    intro s hs
    cases hcn : Gen4.colNonzero 2 c s with
    | false => rfl
    | true =>
      have hsc : s ∈ cols 2 c := (mem_cols_iff 2).mpr ⟨hs, hcn⟩
      have := hwin s hsc
      have := bs_lt_succ (winOf s)
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      omega
  have hdec : allDecided 2 c (Gen4.prefixList (zeroBlind (Yof X)) f) f = true := by
    rw [allDecided, Klr.EffectiveScan.boundedAll_eq_true]
    intro s hs
    cases hcn : Gen4.colNonzero 2 c s with
    | false => rfl
    | true =>
      have hsc : s ∈ cols 2 c := (mem_cols_iff 2).mpr ⟨hs, hcn⟩
      obtain ⟨k, hk⟩ := hcols' s hsc
      have hfk : bs (k + 1) ≤ f := by
        have := hwin s hsc
        rw [winOf_eq hk] at this
        omega
      have hb : X ∉ Bad62 s := fun h => hbad s hsc h
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true]
      exact ⟨colDecided_of hX hk (by norm_num) hfk hb, colDecided_of hX hk (by norm_num) hfk hb⟩
  have htrue := satAt_true hX hjw hmem hcols' hbelow hdec
  have hwrong : satAt 2 c (Gen4.prefixList (zeroBlind (Yof X)) f) f (jOf 2 c p.length i)
      (1 - (Yof X (bs (jOf 2 c p.length i)) : ℕ)) = false := by
    by_contra hcon
    rw [Bool.not_eq_false] at hcon
    obtain ⟨σ, hσj, hσ⟩ := hypSat_of_satAt (Yof X) hY hcols' hbelow hdec hcon
    have hne : σ (jOf 2 c p.length i) ≠ Yof X (bs (jOf 2 c p.length i)) := by
      intro h
      rw [h] at hσj
      have := (Yof X (bs (jOf 2 c p.length i))).isLt
      omega
    rcases pattern_or_bad hX he hne hσ with h | ⟨s, hs, h⟩
    · exact hpat h
    · exact hbad s hs h
  refine ⟨hbelow, ?_⟩
  unfold verdict
  rw [if_pos hdec]
  rcases (by omega : (Yof X (bs (jOf 2 c p.length i)) : ℕ) = 0 ∨
      (Yof X (bs (jOf 2 c p.length i)) : ℕ) = 1) with h0 | h1
  · rw [h0] at htrue hwrong ⊢
    simp only [Nat.sub_zero] at hwrong
    simp [htrue, hwrong]
  · rw [h1] at htrue hwrong ⊢
    simp only [Nat.sub_self] at hwrong
    simp [htrue, hwrong]

/-! ### Distinct blocks have distinct programs -/

theorem cols_nonempty {c : Data} (hv : valid 2 c = true) (hr : 1 ≤ rank c) :
    (cols 2 c).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  obtain ⟨z, hz⟩ := surjective_of_valid c hv (fun _ => 1)
  have h0 : (matrix 2 c).mulVecLin z = 0 := by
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

/-- **KL randomness in base `6` does not imply KL randomness in base `2`** (digit sequences). -/
theorem exists_kl6_not_kl2 :
    ∃ X : ℕ → Fin 6, General.KLRandom 6 X ∧
      ¬ General.KLRandom 2 (expansion 2 (by norm_num) (realOf 6 X)) := by
  classical
  have : Fact (1 < 6) := ⟨by norm_num⟩
  obtain ⟨s, hs⟩ := StageEnumeration.exists_surjective (𝔯 := 6)
  obtain ⟨Hp, B, V, hdis, hest, -, hQ⟩ := Windows.exists_window_sequence (𝔭 := 2) win
    (fun w => 16 * w) (fun n w => w * (16 * w + n + 10)) s
  choose w S hS hsupp pp cc hcc hvalid _ hrank hev using hQ
  have hconf : ∀ n, ∀ x ∈ (B n).support, ∃ k, x ∈ pts k := by
    intro n x hx
    obtain ⟨m, _, hm⟩ := hsupp n x hx
    exact ⟨m, hm⟩
  have hkl : ∀ᵐ X ∂BlockProduct.law B hdis, KLBase.KLRandom 6 X :=
    ae_klRandom_of_stage_estimates B hdis V (fun t => by
      obtain ⟨i, rfl⟩ := hs t
      exact ⟨Hp i, i, hest i⟩)
  -- block events are nonempty, codes use only their block's support
  have hne : ∀ n, (B n).event.Nonempty := by
    intro n
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := BlockProduct.law_block_event B hdis n
    rw [h, measure_empty] at this
    exact zero_ne_one this
  have hcolsB : ∀ n, cols 2 (cc n) ⊆ (B n).support := fun n =>
    cols_subset_support (B n) (cc n) (hev n) (hne n)
  -- points of the windows below `k`
  let P : ℕ → Finset ℕ := fun k => (Finset.range k).biUnion (fun k' => (pts k').toFinset)
  have hcolsAbove : ∀ k n, BlockProduct.cutoff B (P k) ≤ n →
      ∀ x ∈ cols 2 (cc n), ∃ k', k ≤ k' ∧ x ∈ pts k' := by
    intro k n hn x hx
    have hxB := hcolsB n hx
    obtain ⟨k', hk'⟩ := hconf n x hxB
    refine ⟨k', ?_, hk'⟩
    by_contra hlt
    push Not at hlt
    have hdj := BlockProduct.disjoint_of_cutoff_le B hdis (P k) hn
    exact Finset.disjoint_left.mp hdj (Finset.mem_biUnion.mpr ⟨k', Finset.mem_range.mpr hlt,
      List.mem_toFinset.mpr hk'⟩) hxB
  -- the number of windows of a true code
  have hnWin : ∀ n, nWin 2 (cc n) ≤ w n := by
    intro n
    rw [nWin_eq]
    refine (Finset.card_le_card (winSet_subset 2 (S := S n) fun x hx => ?_)).trans (hS n)
    obtain ⟨m, hm, hxm⟩ := hsupp n x (hcolsB n hx)
    exact ⟨m, hm, hxm⟩
  -- the programs are distinct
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
  set lam := lamQ 2
  have hlam1 : lam ≤ 1 := lamQ_le_one 2
  -- `λ^(16 |pp n|)` tends to `0`
  have hsum0 : ∑' p : List Bool, lam ^ (16 * p.length) ≠ ⊤ := by
    rw [Gen4.tsum_list_bool (fun d => lam ^ (16 * d))]
    have e : ∀ d : ℕ, (2 : ℝ≥0∞) ^ d * lam ^ (16 * d) = (2 * lam ^ 16) ^ d := by
      intro d; rw [mul_pow, pow_mul]
    simp_rw [e]
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    have h2 := Gen4.two_lamQ_pow_lt 2 (by norm_num)
    exact (tsub_pos_of_lt (by simpa using h2)).ne'
  have hsum : ∑' n, lam ^ (16 * (pp n).length) ≠ ⊤ :=
    ne_top_of_le_ne_top hsum0 (ENNReal.tsum_comp_le_tsum_of_injective hinj
      (fun p : List Bool => lam ^ (16 * p.length)))
  have htend : Tendsto (fun n => lam ^ (16 * (pp n).length)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum
  -- the first block usable for the index `i`
  let n0 : ℕ → ℕ := fun i => max i (BlockProduct.cutoff B (P i))
  have helig : ∀ i n, n0 i ≤ n → eligible 2 (cc n) (pp n).length i = true := by
    intro i n hn
    exact true_eligible (hvalid n) (hcolsAbove i n (le_trans (le_max_right _ _) hn)) (hnWin n)
      (hrank n)
      (le_trans (le_max_left _ _) hn)
  -- the failure events have vanishing probability
  have hiInter : ∀ i, BlockProduct.law B hdis
      (⋂ (n : ℕ) (_ : n0 i ≤ n), Wset (cc n) (pp n).length i) = 0 := by
    intro i
    have hbound : ∀ k, BlockProduct.law B hdis (⋂ (n : ℕ) (_ : n0 i ≤ n),
        Wset (cc n) (pp n).length i) ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ k +
          lam ^ (16 * (pp (max (n0 i) (max (BlockProduct.cutoff B (P k)) k))).length + i + 10) := by
      intro k
      set n := max (n0 i) (max (BlockProduct.cutoff B (P k)) k)
      have hn1 : n0 i ≤ n := le_max_left _ _
      have hn2 : BlockProduct.cutoff B (P k) ≤ n := (le_max_left _ _).trans (le_max_right _ _)
      calc _ ≤ BlockProduct.law B hdis (Wset (cc n) (pp n).length i) :=
            measure_mono (Set.iInter₂_subset (s := fun (n : ℕ) (_ : n0 i ≤ n) =>
              Wset (cc n) (pp n).length i) n hn1)
        _ ≤ BlockProduct.law B hdis (badAll k) + BlockProduct.law B hdis
              (patternEvents (𝔭 := 2) (cc n) (pp n).length i) := by
            refine (measure_mono ?_).trans (measure_union_le _ _)
            intro X hX
            rcases hX with hX | hX
            · left
              simp only [Set.mem_iUnion] at hX
              obtain ⟨x, hx, hXx⟩ := hX
              obtain ⟨k', hk', hxk'⟩ := hcolsAbove k n hn2 x hx
              exact mem_badAll hk' hxk' hXx
            · exact Or.inr hX
        _ ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ k + lam ^ (16 * (pp n).length + i + 10) :=
            add_le_add (law_badAll_le B hdis hconf k)
              (law_patternEvents_le B hdis hconf (helig i n hn1))
    have hlim : Tendsto (fun k : ℕ => 2 * ((2 : ℝ≥0∞)⁻¹) ^ k +
        lam ^ (16 * (pp (max (n0 i) (max (BlockProduct.cutoff B (P k)) k))).length + i + 10))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => 2 * ((2 : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (show (2 : ℝ≥0∞)⁻¹ < 1 by norm_num)) (Or.inr (show (2 : ℝ≥0∞) ≠ ⊤ by norm_num))
        rwa [mul_zero] at this
      have hN : Tendsto (fun k : ℕ => max (n0 i) (max (BlockProduct.cutoff B (P k)) k)) atTop
          atTop := tendsto_atTop_mono (fun k => (le_max_right _ _).trans (le_max_right _ _))
            tendsto_id
      have h2 : Tendsto (fun k : ℕ =>
          lam ^ (16 * (pp (max (n0 i) (max (BlockProduct.cutoff B (P k)) k))).length + i + 10))
          atTop (𝓝 0) := by
        have h3 := htend.comp hN
        have h4 := ENNReal.Tendsto.mul_const h3 (Or.inr (ENNReal.pow_ne_top
          (Gen4.lamQ_ne_top 2) (n := i + 10)))
        rw [zero_mul] at h4
        refine h4.congr fun k => ?_
        simp only [Function.comp_apply]
        rw [← pow_add, add_assoc]
      have := h1.add h2
      rwa [add_zero] at this
    exact le_antisymm (ge_of_tendsto' hlim hbound) bot_le
  have hres : ∀ᵐ X ∂BlockProduct.law B hdis, ∀ i, ∃ n, n0 i ≤ n ∧
      X ∉ Wset (cc n) (pp n).length i := by
    rw [ae_all_iff]
    intro i
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hiInter i)] with X hX
    simp only [Set.mem_iInter, not_forall] at hX
    obtain ⟨n, hn, hXn⟩ := hX
    exact ⟨n, hn, hXn⟩
  have hall := (hkl.and (BlockProduct.ae_all_blocks B hdis)).and
    (hres.and (ae_eventually_not_misled B hdis hconf))
  obtain ⟨X, ⟨hXkl, hXb⟩, hXres, hXmis⟩ := hall.exists
  have hX : General.KLRandom 6 X := (general_klRandom_iff X).mpr hXkl
  refine ⟨X, hX, ?_⟩
  have hnot := Gen4.notEventuallyTop_of_klRandom (by norm_num) hX
  obtain ⟨hx0, hx1⟩ := realOf_mem6 hnot
  have hY : NotEventuallyTop 2 (Yof X) := notEventuallyTop_expansion (b := 2) le_rfl hx0 hx1
  have hsucc : (attacker 2).Succeeds (Yof X) := by
    apply succeeds_of_resolves (Yof X) hY
    · intro i
      obtain ⟨n, hn, hW⟩ := hXres i
      exact resolves_of hnot (hcc n) (helig i n hn) (by rw [hev n]; exact hXb n) hW
    · obtain ⟨I, hI⟩ := eventually_atTop.mp hXmis
      exact ⟨I, fun i hi hmis => hI i hi ⟨hnot, hmis⟩⟩
  exact fun hR => hR _ hsucc

/-- **KL randomness in base `6` does not imply KL randomness in base `2`** (reals): some real in
`[0, 1)` has a KL random base-`6` expansion and a binary expansion that is not KL random. -/
theorem exists_real_kl6_not_kl2 :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 6 (by norm_num) x ∧ ¬ KLReal 2 (by norm_num) x := by
  obtain ⟨X, hX, hnY⟩ := exists_kl6_not_kl2
  have hnot := Gen4.notEventuallyTop_of_klRandom (by norm_num) hX
  obtain ⟨hx0, hx1⟩ := realOf_mem6 hnot
  refine ⟨realOf 6 X, hx0, hx1, ?_, hnY⟩
  unfold KLReal
  rw [expansion_realOf (b := 6) (by norm_num) X hnot]
  exact hX

end KLIndep.W62
