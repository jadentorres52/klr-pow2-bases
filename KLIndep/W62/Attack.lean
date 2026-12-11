module

public import KLIndep.W62.Tower
public import KLIndep.Gen4.Attack
public import KLIndep.ShiftCode

/-!
# The binary attacker against base-`6` blocks confined to the windows

The attacker reads the binary digits of `x` in increasing order, skipping every blind spot `bs k`
(the frontier `f`; the list `D` holds the digits read by position, with `0` at the blind spots). It
keeps every blind spot from the index `i` on open. For a halting code `c` that is *eligible* for
`i` (valid, every nonzero column a point of a window `≥ i`, and some window `j` carrying an
independent set of at least `thr |p| (nWin c) i` nonzero columns, `nWin c` the number of windows
the code touches) whose windows all have their blind spot below the frontier, it computes the
*verdict* at the last such window `j`:

* each nonzero column `s` of window `k` is evaluated under both values `a` of the blind spot
  `bs k`, from the digits read below `min f (bs (k + 1))` with `a` at `bs k` (`colDecided`,
  `colDigit`): the coarser blind spots (read as `0`) move `6^(s+1) x` by multiples of `6`, and the
  finer ones lie beyond the precision;
* the hypotheses are the binary words `h` (one value per window); the verdict is the common value
  `h j` of all hypotheses whose digits satisfy the code, when it is unique.

It then reads `bs j` and stakes on the verdict, and continues with `i = j + 1`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.W62

open KLBase KLGen KLGen.AffineCode KLIndep.ShiftCode

/-! ### Window points and blind spots -/

/-- `s` is a point of window `k`. -/
def isPt (k s : ℕ) : Bool :=
  decide (bs k - Nb k ≤ s ∧ (s - (bs k - Nb k)) % (Gp k + 1) = 0 ∧
    (s - (bs k - Nb k)) / (Gp k + 1) < Pn k)

/-- The window of a point. -/
def winOf (s : ℕ) : ℕ := (Gen4.countLast (fun k => isPt k s) (s + 1)).2

/-- `s` is a window point. -/
def isWinPt (s : ℕ) : Bool := decide (0 < (Gen4.countLast (fun k => isPt k s) (s + 1)).1)

/-- `p` is a blind spot. -/
def isBlind (p : ℕ) : Bool := decide (0 < (Gen4.countLast (fun k => decide (bs k = p)) (p + 1)).1)

theorem isPt_iff {k s : ℕ} : isPt k s = true ↔ s ∈ pts k := by
  rw [mem_pts, isPt, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(s - (bs k - Nb k)) / (Gp k + 1), h3, ?_⟩
    unfold pt
    have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2)
    omega
  · rintro ⟨t, ht, rfl⟩
    unfold pt
    have e : bs k - Nb k + t * (Gp k + 1) - (bs k - Nb k) = t * (Gp k + 1) := by omega
    rw [e, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega)]
    exact ⟨by omega, rfl, ht⟩

theorem pts_unique {k k' s : ℕ} (h : s ∈ pts k) (h' : s ∈ pts k') : k = k' := by
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd (win.sep k k' hlt s h s h') (lt_irrefl s)
  · exact heq
  · exact absurd (win.sep k' k hgt s h' s h) (lt_irrefl s)

theorem le_of_mem_pts {k s : ℕ} (h : s ∈ pts k) : k ≤ s := by
  obtain ⟨t, _, rfl⟩ := mem_pts.mp h
  exact le_pt k t

theorem winOf_eq {k s : ℕ} (h : s ∈ pts k) : winOf s = k := by
  obtain ⟨_, h2⟩ := Gen4.countLast_spec (fun k => isPt k s) (s + 1)
  have hk : isPt k s = true := isPt_iff.mpr h
  have hpos : 0 < (Gen4.countLast (fun k => isPt k s) (s + 1)).1 := by
    obtain ⟨h1, _⟩ := Gen4.countLast_spec (fun k => isPt k s) (s + 1)
    rw [h1]
    apply Finset.card_pos.mpr
    exact ⟨k, by simp [hk, Nat.lt_succ_of_le (le_of_mem_pts h)]⟩
  obtain ⟨_, hp, _⟩ := h2 hpos
  exact pts_unique (isPt_iff.mp hp) h

theorem isWinPt_iff {s : ℕ} : isWinPt s = true ↔ ∃ k, s ∈ pts k := by
  obtain ⟨h1, h2⟩ := Gen4.countLast_spec (fun k => isPt k s) (s + 1)
  rw [isWinPt, decide_eq_true_eq]
  constructor
  · intro hpos
    obtain ⟨_, hp, _⟩ := h2 hpos
    exact ⟨_, isPt_iff.mp hp⟩
  · rintro ⟨k, hk⟩
    rw [h1]
    apply Finset.card_pos.mpr
    exact ⟨k, by simp [isPt_iff.mpr hk, Nat.lt_succ_of_le (le_of_mem_pts hk)]⟩

theorem mem_pts_winOf {s : ℕ} (h : isWinPt s = true) : s ∈ pts (winOf s) := by
  obtain ⟨k, hk⟩ := isWinPt_iff.mp h
  rwa [winOf_eq hk]

theorem isBlind_iff {p : ℕ} : isBlind p = true ↔ ∃ k, bs k = p := by
  obtain ⟨h1, h2⟩ := Gen4.countLast_spec (fun k => decide (bs k = p)) (p + 1)
  rw [isBlind, decide_eq_true_eq]
  constructor
  · intro hpos
    obtain ⟨_, hp, _⟩ := h2 hpos
    exact ⟨_, of_decide_eq_true hp⟩
  · rintro ⟨k, rfl⟩
    rw [h1]
    apply Finset.card_pos.mpr
    exact ⟨k, by simp [Nat.lt_succ_of_le (le_bs k)]⟩

theorem not_isBlind_succ {p : ℕ} (h : isBlind p = true) : isBlind (p + 1) = false := by
  obtain ⟨k, rfl⟩ := isBlind_iff.mp h
  by_contra hc
  rw [Bool.not_eq_false] at hc
  obtain ⟨k', hk'⟩ := isBlind_iff.mp hc
  rcases lt_trichotomy k k' with hlt | rfl | hgt
  · have : bs (k + 1) ≤ bs k' := bs_strictMono.monotone hlt
    have := bs_add_two_le k
    omega
  · omega
  · have := bs_strictMono hgt
    omega

/-! ### Columns, windows of a code and the rank test -/

variable (𝔭 : ℕ)

theorem mem_cols_iff {c : Data} {s : ℕ} :
    s ∈ cols 𝔭 c ↔ s < width c ∧ Gen4.colNonzero 𝔭 c s = true := by
  simp only [cols, Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro _
  unfold Gen4.colNonzero
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Klr.EffectiveScan.boundedAll_eq_true]
  simp only [decide_eq_true_eq, not_forall]
  constructor
  · rintro ⟨r, hr, hne⟩
    exact ⟨r, hr, hne⟩
  · rintro ⟨r, hr, hne⟩
    exact ⟨r, hr, hne⟩

/-- Window `k` contains a nonzero column of `c`. -/
def hasCol (c : Data) (k : ℕ) : Bool :=
  !Klr.EffectiveScan.boundedAll
    (fun s => !(Gen4.colNonzero 𝔭 c s && isWinPt s && decide (winOf s = k))) (width c)

/-- The number of windows touched by `c`. -/
def nWin (c : Data) : ℕ := (Gen4.countLast (hasCol 𝔭 c) (width c)).1

/-- The windows touched by `c`. -/
def winSet (c : Data) : Finset ℕ := (Finset.range (width c)).filter (fun k => hasCol 𝔭 c k = true)

theorem hasCol_iff {c : Data} {k : ℕ} : hasCol 𝔭 c k = true ↔ ∃ s ∈ cols 𝔭 c, s ∈ pts k := by
  unfold hasCol
  rw [Bool.not_eq_true', ← Bool.not_eq_true, Klr.EffectiveScan.boundedAll_eq_true]
  simp only [not_forall, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false]
  constructor
  · rintro ⟨s, hs, h⟩
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hw⟩, hk⟩ := h
    refine ⟨s, (mem_cols_iff 𝔭).mpr ⟨hs, hc⟩, ?_⟩
    rw [← hk]
    exact mem_pts_winOf hw
  · rintro ⟨s, hs, hk⟩
    obtain ⟨hsw, hc⟩ := (mem_cols_iff 𝔭).mp hs
    refine ⟨s, hsw, ?_⟩
    simp [hc, isWinPt_iff.mpr ⟨k, hk⟩, winOf_eq hk]

theorem nWin_eq (c : Data) : nWin 𝔭 c = (winSet 𝔭 c).card :=
  (Gen4.countLast_spec (hasCol 𝔭 c) (width c)).1

theorem mem_winSet {c : Data} {k s : ℕ} (hs : s ∈ cols 𝔭 c) (hk : s ∈ pts k) :
    k ∈ winSet 𝔭 c := by
  simp only [winSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, (hasCol_iff 𝔭).mpr ⟨s, hs, hk⟩⟩
  have := le_of_mem_pts hk
  have := ((mem_cols_iff 𝔭).mp hs).1
  omega

theorem winSet_subset {c : Data} {S : Finset ℕ}
    (h : ∀ s ∈ cols 𝔭 c, ∃ k ∈ S, s ∈ pts k) : winSet 𝔭 c ⊆ S := by
  intro k hk
  simp only [winSet, Finset.mem_filter] at hk
  obtain ⟨s, hs, hsk⟩ := (hasCol_iff 𝔭).mp hk.2
  obtain ⟨k', hk', hsk'⟩ := h s hs
  rwa [pts_unique hsk hsk']

/-- The word `z` vanishes where the indicator `ι` is not `1`. -/
def suppIn (n : ℕ) (ι z : List ℕ) : Bool :=
  Klr.EffectiveScan.boundedAll (fun s => decide (ι.getD s 0 = 1) || decide (z.getD s 0 = 0)) n

/-- The columns selected by `ι` are independent modulo `𝔭`. -/
def indep (c : Data) (ι : List ℕ) : Bool :=
  (SparseSearch.words 𝔭 (width c)).all (fun z =>
    !suppIn (width c) ι z || !SparseSearch.mapsTo 𝔭 c z [] ||
      Klr.EffectiveScan.boundedAll (fun s => decide (z.getD s 0 = 0)) (width c))

/-- The number of columns selected by `ι`. -/
def selCount (n : ℕ) (ι : List ℕ) : ℕ := (Gen4.countLast (fun s => decide (ι.getD s 0 = 1)) n).1

/-- `ι` selects at least `τ` independent nonzero columns of window `j`. -/
def selOK (c : Data) (j τ : ℕ) (ι : List ℕ) : Bool :=
  Klr.EffectiveScan.boundedAll (fun s => decide (ι.getD s 0 ≠ 1) ||
    (Gen4.colNonzero 𝔭 c s && isWinPt s && decide (winOf s = j))) (width c) &&
  decide (τ ≤ selCount (width c) ι) && indep 𝔭 c ι

/-- Window `j` carries at least `τ` independent nonzero columns of `c`. -/
def rankCheck (c : Data) (j τ : ℕ) : Bool :=
  (SparseSearch.words 2 (width c)).any (selOK 𝔭 c j τ)

/-- The rank threshold. -/
def thr (len nw i : ℕ) : ℕ := 16 * len + 16 * nw + i + 10

/-- The windows passing the rank test: their number and the last one. -/
def rankWin (c : Data) (len i : ℕ) : ℕ × ℕ :=
  Gen4.countLast (fun j => rankCheck 𝔭 c j (thr len (nWin 𝔭 c) i)) (width c)

/-- Eligibility of a code found by a program of length `len` for the index `i`. -/
def eligible (c : Data) (len i : ℕ) : Bool :=
  valid 𝔭 c &&
    Klr.EffectiveScan.boundedAll (fun s => !Gen4.colNonzero 𝔭 c s ||
      (isWinPt s && decide (i ≤ winOf s))) (width c) &&
    decide (0 < (rankWin 𝔭 c len i).1)

/-- The window resolved by an eligible code. -/
def jOf (c : Data) (len i : ℕ) : ℕ := (rankWin 𝔭 c len i).2

/-- Independence of a set of columns: a vector supported on `T` in the kernel vanishes. -/
def IndepOn [Fact 𝔭.Prime] (c : Data) (T : Finset ℕ) : Prop :=
  ∀ z : Fin (width c) → ZMod 𝔭, (∀ j : Fin (width c), j.val ∉ T → z j = 0) →
    (matrix 𝔭 c).mulVec z = 0 → z = 0

variable [Fact 𝔭.Prime]

theorem wordVector_nil (n : ℕ) : SparseSearch.wordVector (𝔭 := 𝔭) n [] = 0 := by
  funext i; simp [SparseSearch.wordVector]

theorem rankCheck_spec {c : Data} {j τ : ℕ} (h : rankCheck 𝔭 c j τ = true) :
    ∃ T : Finset ℕ, T ⊆ cols 𝔭 c ∧ (∀ s ∈ T, s ∈ pts j) ∧ τ ≤ T.card ∧ IndepOn 𝔭 c T := by
  classical
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  obtain ⟨ι, -, hsel⟩ := List.any_eq_true.mp h
  simp only [selOK, Bool.and_eq_true, decide_eq_true_eq] at hsel
  obtain ⟨⟨hsupp, hcount⟩, hind⟩ := hsel
  set T := (Finset.range (width c)).filter (fun s => ι.getD s 0 = 1) with hT
  have hTmem : ∀ s ∈ T, s < width c ∧ Gen4.colNonzero 𝔭 c s = true ∧ s ∈ pts j := by
    intro s hs
    simp only [T, Finset.mem_filter, Finset.mem_range] at hs
    have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hsupp s hs.1
    simp only [hs.2, ne_eq, not_true_eq_false, decide_false, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at this
    obtain ⟨⟨hc, hw⟩, hk⟩ := this
    refine ⟨hs.1, hc, ?_⟩
    rw [← hk]
    exact mem_pts_winOf hw
  refine ⟨T, fun s hs => (mem_cols_iff 𝔭).mpr ⟨(hTmem s hs).1, (hTmem s hs).2.1⟩,
    fun s hs => (hTmem s hs).2.2, ?_, ?_⟩
  · have := (Gen4.countLast_spec (fun s => decide (ι.getD s 0 = 1)) (width c)).1
    simp only [selCount] at hcount
    rw [this] at hcount
    simpa [T] using hcount
  · intro z hz hker
    set zw := List.ofFn (fun i => (z i).val) with hzw
    have hmem : zw ∈ SparseSearch.words 𝔭 (width c) := SparseSearch.ofFn_val_mem_words z
    have := List.all_eq_true.mp hind zw hmem
    have hs : suppIn (width c) ι zw = true := by
      rw [suppIn, Klr.EffectiveScan.boundedAll_eq_true]
      intro s hs
      by_cases h1 : ι.getD s 0 = 1
      · rw [h1]; rfl
      · have hzs : z ⟨s, hs⟩ = 0 := hz ⟨s, hs⟩ (fun hmem => h1 (Finset.mem_filter.mp hmem).2)
        have hzw0 : zw.getD s 0 = 0 := by
          rw [hzw, show s = (⟨s, hs⟩ : Fin (width c)).val from rfl, AffineCode.getD_ofFn, hzs]
          exact ZMod.val_zero
        rw [hzw0]
        simp
    have hm : SparseSearch.mapsTo 𝔭 c zw [] = true := by
      rw [SparseSearch.mapsTo_eq_true, hzw, SparseSearch.wordVector_ofFn, wordVector_nil,
        Matrix.mulVecLin_apply, hker]
    rw [hs, hm] at this
    simp only [Bool.not_true, Bool.false_or, Klr.EffectiveScan.boundedAll_eq_true,
      decide_eq_true_eq] at this
    funext i
    have h0 := this i.val i.isLt
    simp only [zw, AffineCode.getD_ofFn, i.isLt, dite_true] at h0
    simpa using (ZMod.val_eq_zero (z i)).mp (by simpa using h0)

theorem rankCheck_of {c : Data} {j τ : ℕ} {T : Finset ℕ} (hT : T ⊆ cols 𝔭 c)
    (hTj : ∀ s ∈ T, s ∈ pts j) (hcard : τ ≤ T.card) (hind : IndepOn 𝔭 c T) :
    rankCheck 𝔭 c j τ = true := by
  classical
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  set ι := List.ofFn (fun s : Fin (width c) => if s.val ∈ T then 1 else 0) with hι
  have hgetD : ∀ s, ι.getD s 0 = if s < width c ∧ s ∈ T then 1 else 0 := by
    intro s
    simp only [ι, AffineCode.getD_ofFn]
    by_cases hs : s < width c
    · simp [hs]
    · simp [hs]
  have hTw : ∀ s ∈ T, s < width c := fun s hs => ((mem_cols_iff 𝔭).mp (hT hs)).1
  apply List.any_eq_true.mpr
  refine ⟨ι, ?_, ?_⟩
  · rw [SparseSearch.mem_words_iff]
    refine ⟨List.length_ofFn, fun a ha => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    split_ifs <;> omega
  · simp only [selOK, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Klr.EffectiveScan.boundedAll_eq_true]
      intro s hs
      by_cases hsT : s ∈ T
      · have hc := ((mem_cols_iff 𝔭).mp (hT hsT)).2
        have hk := hTj s hsT
        simp [hc, isWinPt_iff.mpr ⟨j, hk⟩, winOf_eq hk]
      · rw [hgetD, if_neg (fun h => hsT h.2)]
        rfl
    · unfold selCount
      rw [(Gen4.countLast_spec _ _).1]
      have : (Finset.range (width c)).filter (fun s => decide (ι.getD s 0 = 1) = true) = T := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, hgetD, decide_eq_true_eq]
        constructor
        · rintro ⟨hs, h1⟩
          by_contra hsT
          simp [hs, hsT] at h1
        · intro hsT
          simp [hTw s hsT, hsT]
      rw [this]
      exact hcard
    · unfold indep
      apply List.all_eq_true.mpr
      intro z hz
      by_cases hs : suppIn (width c) ι z = true
      · by_cases hm : SparseSearch.mapsTo 𝔭 c z [] = true
        · rw [hs, hm]
          simp only [Bool.not_true, Bool.false_or, Klr.EffectiveScan.boundedAll_eq_true,
            decide_eq_true_eq]
          obtain ⟨hlen, hlt⟩ := (SparseSearch.mem_words_iff _ _).mp hz
          have hv : SparseSearch.wordVector (𝔭 := 𝔭) (width c) z = 0 := by
            apply hind
            · intro i hi
              have h0 := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hs i.val i.isLt
              rw [hgetD, if_neg (fun h => hi h.2)] at h0
              have hz0 : z.getD i.val 0 = 0 := by simpa using h0
              show ((z.getD i.val 0 : ℕ) : ZMod 𝔭) = 0
              rw [hz0, Nat.cast_zero]
            · have := (SparseSearch.mapsTo_eq_true (𝔭 := 𝔭) c z []).mp hm
              rw [Matrix.mulVecLin_apply, wordVector_nil] at this
              exact this
          intro s hsw
          have h1 := congrFun hv ⟨s, hsw⟩
          simp only [SparseSearch.wordVector, Pi.zero_apply] at h1
          have hzlt : z.getD s 0 < 𝔭 := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact hlt _ (List.getElem_mem _)
          rw [ZMod.natCast_eq_zero_iff] at h1
          exact Nat.eq_zero_of_dvd_of_lt h1 hzlt
        · simp [hm]
      · simp [hs]

theorem eligible_spec {c : Data} {len i : ℕ} (he : eligible 𝔭 c len i = true) :
    valid 𝔭 c = true ∧ (∀ s ∈ cols 𝔭 c, ∃ k, i ≤ k ∧ s ∈ pts k) ∧
      rankCheck 𝔭 c (jOf 𝔭 c len i) (thr len (nWin 𝔭 c) i) = true := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨hv, hall⟩, hpos⟩ := he
  refine ⟨hv, fun s hs => ?_, ?_⟩
  · obtain ⟨hsw, hc⟩ := (mem_cols_iff 𝔭).mp hs
    have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hall s hsw
    simp only [hc, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨winOf s, this.2, mem_pts_winOf this.1⟩
  · obtain ⟨_, h2⟩ := Gen4.countLast_spec (fun j => rankCheck 𝔭 c j (thr len (nWin 𝔭 c) i))
      (width c)
    exact (h2 hpos).2.1

theorem eligible_of {c : Data} {len i j : ℕ} (hv : valid 𝔭 c = true)
    (hcols : ∀ s ∈ cols 𝔭 c, ∃ k, i ≤ k ∧ s ∈ pts k)
    (hj : j < width c) (hr : rankCheck 𝔭 c j (thr len (nWin 𝔭 c) i) = true) :
    eligible 𝔭 c len i = true := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, hv, true_and]
  refine ⟨?_, ?_⟩
  · rw [Klr.EffectiveScan.boundedAll_eq_true]
    intro s hs
    cases hc : Gen4.colNonzero 𝔭 c s with
    | false => rfl
    | true =>
      obtain ⟨k, hik, hk⟩ := hcols s ((mem_cols_iff 𝔭).mpr ⟨hs, hc⟩)
      simp [isWinPt_iff.mpr ⟨k, hk⟩, winOf_eq hk, hik]
  · rw [rankWin, (Gen4.countLast_spec _ _).1]
    apply Finset.card_pos.mpr
    exact ⟨j, by simp [hj, hr]⟩

/-- The resolved window carries a column, so it is at least `i`. -/
theorem le_jOf {c : Data} {len i : ℕ} (he : eligible 𝔭 c len i = true) : i ≤ jOf 𝔭 c len i := by
  obtain ⟨_, hcols, hr⟩ := eligible_spec 𝔭 he
  obtain ⟨T, hT, hTj, hcard, _⟩ := rankCheck_spec 𝔭 hr
  have hpos : 0 < T.card := by unfold thr at hcard; omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  obtain ⟨k, hik, hk⟩ := hcols s (hT hs)
  rw [pts_unique (hTj s hs) hk]
  exact hik

/-! ### Column evaluation and the verdict -/

/-- The precision for the columns of window `k`. -/
def prec (f k : ℕ) : ℕ := min f (bs (k + 1))

/-- The binary prefix for column `s` with the value `a` at the blind spot of its window. -/
def hypPrefix (D : List ℕ) (f s a : ℕ) : List ℕ := (D.take (prec f (winOf s))).set (bs (winOf s)) a

/-- The base-`6` digit `s` is determined by the prefix. -/
def colDecided (D : List ℕ) (f s a : ℕ) : Bool :=
  Gen4.decided 2 6 (hypPrefix D f s a) (prec f (winOf s)) (s + 1)

/-- The base-`6` digit `s` computed from the prefix. -/
def colDigit (D : List ℕ) (f s a : ℕ) : ℕ :=
  Gen4.lowB 2 6 (hypPrefix D f s a) (prec f (winOf s)) (s + 1) % 6

/-- Every nonzero column is decided under both values of its blind spot. -/
def allDecided (c : Data) (D : List ℕ) (f : ℕ) : Bool :=
  Klr.EffectiveScan.boundedAll (fun s => !Gen4.colNonzero 𝔭 c s ||
    (colDecided D f s 0 && colDecided D f s 1)) (width c)

/-- Every window of the code has its blind spot below the frontier. -/
def allBelow (c : Data) (f : ℕ) : Bool :=
  Klr.EffectiveScan.boundedAll (fun s => !Gen4.colNonzero 𝔭 c s || decide (bs (winOf s) < f))
    (width c)

/-- The digit word of the hypothesis `h`. -/
def digitWord (c : Data) (D : List ℕ) (f : ℕ) (h : List ℕ) : List ℕ :=
  (List.range (width c)).map (fun s =>
    if Gen4.colNonzero 𝔭 c s then colDigit D f s (h.getD (winOf s) 0) else 0)

/-- Some hypothesis with value `a` at window `j` satisfies the code. -/
def satAt (c : Data) (D : List ℕ) (f j a : ℕ) : Bool :=
  (SparseSearch.words 2 (width c)).any (fun h =>
    decide (h.getD j 0 = a) && SparseSearch.mapsTo 𝔭 c (digitWord 𝔭 c D f h) (syndrome c))

/-- The verdict at window `j`. -/
def verdict (c : Data) (D : List ℕ) (f j : ℕ) : Option ℕ :=
  if allDecided 𝔭 c D f then
    (if satAt 𝔭 c D f j 0 && !satAt 𝔭 c D f j 1 then some 0
      else if satAt 𝔭 c D f j 1 && !satAt 𝔭 c D f j 0 then some 1 else none)
  else none

/-- The bet proposed by program `m` at time `t`: a window and a value. -/
def candidate (t i f : ℕ) (D : List ℕ) (m : ℕ) : Option (ℕ × ℕ) :=
  match Gen4.codeAt t m with
  | none => none
  | some c =>
    if eligible 𝔭 c (Gen4.prog m).length i && allBelow 𝔭 c f then
      (verdict 𝔭 c D f (jOf 𝔭 c (Gen4.prog m).length i)).map
        (fun a => (jOf 𝔭 c (Gen4.prog m).length i, a))
    else none

/-- The first of two options. -/
def firstSome2 : Option (ℕ × ℕ) → Option (ℕ × ℕ) → Option (ℕ × ℕ)
  | some h, _ => some h
  | none, o => o

/-- The first bet among programs `0, …, n - 1`. -/
def searchUpTo (t i f : ℕ) (D : List ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => none
  | n + 1 => firstSome2 (searchUpTo t i f D n) (candidate 𝔭 t i f D n)

/-! ### The state machine -/

/-- The state: steps, frontier, index, digits by position, wins, losses. -/
abbrev St := ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ

abbrev St.t (s : St) : ℕ := s.1
abbrev St.f (s : St) : ℕ := s.2.1
abbrev St.i (s : St) : ℕ := s.2.2.1
abbrev St.D (s : St) : List ℕ := s.2.2.2.1
abbrev St.wins (s : St) : ℕ := s.2.2.2.2.1
abbrev St.losses (s : St) : ℕ := s.2.2.2.2.2

def init : St := (0, 0, 0, [], 0, 0)

/-- The bet in a state. -/
def decision (s : St) : Option (ℕ × ℕ) := searchUpTo 𝔭 s.t s.i s.f s.D s.t

/-- The position read in a state. -/
def queryOf (s : St) : ℕ :=
  match decision 𝔭 s with
  | some (j, _) => bs j
  | none => if isBlind s.f then s.f + 1 else s.f

/-- The state after reading the bit `d`. -/
def update (s : St) (d : Fin 2) : St :=
  match decision 𝔭 s with
  | some (j, a) => (s.t + 1, s.f, j + 1, s.D,
      if d.val = a then s.wins + 1 else s.wins, if d.val = a then s.losses else s.losses + 1)
  | none =>
    if isBlind s.f then (s.t + 1, s.f + 2, s.i, s.D ++ [0, d.val], s.wins, s.losses)
    else (s.t + 1, s.f + 1, s.i, s.D ++ [d.val], s.wins, s.losses)

/-- The state after a history of bits. -/
def stateOf (v : List (Fin 2)) : St := v.foldl (update 𝔭) init

/-! ### Specifications -/

theorem verdict_spec {c : Data} {D : List ℕ} {f j a : ℕ} (hv : verdict 𝔭 c D f j = some a) :
    a < 2 ∧ allDecided 𝔭 c D f = true ∧ satAt 𝔭 c D f j a = true ∧
      satAt 𝔭 c D f j (1 - a) = false := by
  unfold verdict at hv
  split_ifs at hv with h1 h2 h3 <;> simp only [Option.some.injEq, reduceCtorEq] at hv
  · subst hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    exact ⟨by norm_num, h1, h2.1, h2.2⟩
  · subst hv
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
    exact ⟨by norm_num, h1, h3.1, h3.2⟩

theorem candidate_spec {t i f : ℕ} {D : List ℕ} {m j a : ℕ}
    (h : candidate 𝔭 t i f D m = some (j, a)) :
    ∃ c, Gen4.codeAt t m = some c ∧ eligible 𝔭 c (Gen4.prog m).length i = true ∧
      allBelow 𝔭 c f = true ∧ j = jOf 𝔭 c (Gen4.prog m).length i ∧
        verdict 𝔭 c D f j = some a := by
  unfold candidate at h
  cases hc : Gen4.codeAt t m with
  | none => rw [hc] at h; cases h
  | some c =>
    rw [hc] at h
    simp only at h
    split_ifs at h with hel
    · simp only [Bool.and_eq_true] at hel
      obtain ⟨a', ha', heq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨c, rfl, hel.1, hel.2, rfl, ha'⟩

theorem searchUpTo_spec {t i f : ℕ} {D : List ℕ} {n j a : ℕ}
    (h : searchUpTo 𝔭 t i f D n = some (j, a)) :
    ∃ m < n, candidate 𝔭 t i f D m = some (j, a) := by
  induction n with
  | zero => cases h
  | succ n ih =>
    simp only [searchUpTo] at h
    cases hs : searchUpTo 𝔭 t i f D n with
    | some p =>
      rw [hs] at h
      simp only [firstSome2, Option.some.injEq] at h
      subst h
      obtain ⟨m, hm, hc⟩ := ih hs
      exact ⟨m, by omega, hc⟩
    | none =>
      rw [hs] at h
      exact ⟨n, by omega, h⟩

theorem searchUpTo_ne_none {t i f : ℕ} {D : List ℕ} {n m : ℕ} (hm : m < n)
    (hc : candidate 𝔭 t i f D m ≠ none) : searchUpTo 𝔭 t i f D n ≠ none := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [searchUpTo]
    cases hs : searchUpTo 𝔭 t i f D n with
    | some p => simp [firstSome2]
    | none =>
      simp only [firstSome2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact absurd hs (ih hlt)
      · exact hc

theorem decision_spec {s : St} {j a : ℕ} (hd : decision 𝔭 s = some (j, a)) :
    ∃ m < s.t, ∃ c, Gen4.codeAt s.t m = some c ∧
      eligible 𝔭 c (Gen4.prog m).length s.i = true ∧ allBelow 𝔭 c s.f = true ∧
        j = jOf 𝔭 c (Gen4.prog m).length s.i ∧ verdict 𝔭 c s.D s.f j = some a := by
  obtain ⟨m, hm, hc⟩ := searchUpTo_spec 𝔭 hd
  exact ⟨m, hm, candidate_spec 𝔭 hc⟩

theorem decision_lt {s : St} {j a : ℕ} (hd : decision 𝔭 s = some (j, a)) : a < 2 := by
  obtain ⟨_, _, c, _, _, _, _, hv⟩ := decision_spec 𝔭 hd
  exact (verdict_spec 𝔭 hv).1

theorem allBelow_spec {c : Data} {f : ℕ} (h : allBelow 𝔭 c f = true) {s : ℕ}
    (hs : s ∈ cols 𝔭 c) : bs (winOf s) < f := by
  obtain ⟨hsw, hc⟩ := (mem_cols_iff 𝔭).mp hs
  have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp h s hsw
  simpa [hc] using this

/-- At a bet, the window is at least the index and its blind spot lies below the frontier. -/
theorem decision_window {s : St} {j a : ℕ} (hd : decision 𝔭 s = some (j, a)) :
    s.i ≤ j ∧ bs j < s.f := by
  obtain ⟨m, _, c, _, he, hb, rfl, _⟩ := decision_spec 𝔭 hd
  refine ⟨le_jOf 𝔭 he, ?_⟩
  obtain ⟨_, _, hr⟩ := eligible_spec 𝔭 he
  obtain ⟨T, hT, hTj, hcard, _⟩ := rankCheck_spec 𝔭 hr
  have hpos : 0 < T.card := by unfold thr at hcard; omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have := allBelow_spec 𝔭 hb (hT hx)
  rwa [winOf_eq (hTj x hx)] at this

end KLIndep.W62
