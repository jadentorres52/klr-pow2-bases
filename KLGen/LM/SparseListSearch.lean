module

public import KLGen.LM.SparseSearchMask
public import Klr.ComputableRational
public import Klr.SparseCodeCount

/-!
# A finite checker for coded sparse candidate lists

An entry consists of a Boolean support mask and an ordinary affine-matrix
code. The matrix has ambient width `M`, with zero columns off its support.
Certificates and syndromes are irrelevant to this candidate-list check.
The rank tests use the certificate-free exhaustive checker.

All multiplicities are list multiplicities: repeated candidates count as
separate entries. Both density thresholds are rational numbers.
-/

@[expose] public section

namespace KLGen.SparseListSearch

open AffineCode SparseSearch

variable {𝔭 : ℕ}

abbrev Entry := List Bool × AffineCode.Data
abbrev CodeList := List Entry
abbrev Parameters := ℕ × ℕ × ℕ × ℕ × ℚ × ℚ

def universeSize (p : Parameters) : ℕ := p.1
def supportSize (p : Parameters) : ℕ := p.2.1
def rowRank (p : Parameters) : ℕ := p.2.2.1
def listLength (p : Parameters) : ℕ := p.2.2.2.1
def density (p : Parameters) : ℚ := p.2.2.2.2.1
def badFraction (p : Parameters) : ℚ := p.2.2.2.2.2

variable (𝔭) in
/-- Mathematical specification of one supported, full-row-rank candidate. -/
def GoodEntry (M m r : ℕ) (a : Entry) : Prop :=
  a.1.length = M ∧ a.1.countP id = m ∧ width a.2 = M ∧ rank a.2 = r ∧
    Function.Surjective (matrix 𝔭 a.2).mulVecLin ∧
    ∀ i < r, ∀ j < M, a.1.getD j false = false → entry (rows a.2) i j = 0

/-- Deleting the zero padding preserves the candidate's full row rank. -/
theorem GoodEntry.maskedFullRank [Fact 𝔭.Prime] {M m r : ℕ} {a : Entry}
    (h : GoodEntry 𝔭 M m r a) : SparseSearch.maskedFullRank 𝔭 a.2 a.1 = true := by
  obtain ⟨_, _, hw, hr, hf, hz⟩ := h
  have hmatrix : matrix 𝔭 (maskCode a.2 a.1) = matrix 𝔭 a.2 := by
    rw [matrix_maskCode]
    ext i j
    cases hb : a.1.getD j.val false with
    | true => simp
    | false =>
      have hi : i.val < r := by simpa only [hr] using i.isLt
      have hj : j.val < M := by simpa only [hw] using j.isLt
      simp [matrix, hz i.val hi j.val hj hb]
  rw [SparseSearch.maskedFullRank, fullRank_eq_true, hmatrix]
  exact hf

/-- The retained support has exactly the prescribed number of columns. -/
theorem GoodEntry.selectedColumns_card {M m r : ℕ} {a : Entry} (h : GoodEntry 𝔭 M m r a) :
    (selectedColumns a.2 a.1).card = m := by
  obtain ⟨hl, hm, hw, _⟩ := h
  change (Klr.SparseListCode.maskSet (width a.2) a.1).card = m
  rw [Klr.SparseListCode.card_maskSet _ _ (hl.trans hw.symm), hm]

/-- Each accepted padded code gives a genuine full-rank system on its `m` selected columns. -/
theorem GoodEntry.restricted_fullRank [Fact 𝔭.Prime] {M m r : ℕ} {a : Entry}
    (h : GoodEntry 𝔭 M m r a) :
    Function.Surjective (Klr.RandomMatrix.restrictedMap
      (fun j i => matrix 𝔭 a.2 i j) (selectedColumns a.2 a.1) (K := ZMod 𝔭)) :=
  (SparseSearch.maskedFullRank_eq_true a.2 a.1).mp h.maskedFullRank

/-- The finite sparse-list contract, using exact rational comparisons.
`maskedFullRank_eq_true` identifies the final count with failures of the
actual restricted linear map. -/
variable (𝔭) in
def Good (M m r J : ℕ) (τ θ : ℚ) (L : CodeList) : Prop :=
  L.length = J ∧ (∀ a ∈ L, GoodEntry 𝔭 M m r a) ∧
    (∀ i < M, M * L.countP (fun a => a.1.getD i false) ≤ 2 * m * J) ∧
    ∀ d : List Bool, d.length = M → τ * (M : ℚ) ≤ (d.countP id : ℚ) →
      (L.countP (fun a => !maskedFullRank 𝔭 a.2 d) : ℚ) ≤ θ * (J : ℚ)

def offSupportCheck (p : Parameters) (a : Entry) : Bool :=
  Klr.EffectiveScan.boundedAll (fun i => Klr.EffectiveScan.boundedAll
    (fun j => a.1.getD j false || decide (entry (rows a.2) i j = 0)) (universeSize p)) (rowRank p)

theorem offSupportCheck_eq_true (p : Parameters) (a : Entry) :
    offSupportCheck p a = true ↔ ∀ i < rowRank p, ∀ j < universeSize p,
      a.1.getD j false = false → entry (rows a.2) i j = 0 := by
  have hb (b : Bool) (n : ℕ) : (b || decide (n = 0)) = true ↔ (b = false → n = 0) := by
    cases b <;> simp
  simp only [offSupportCheck, Klr.EffectiveScan.boundedAll_eq_true, hb]

variable (𝔭) in
def entryCheck (p : Parameters) (a : Entry) : Bool :=
  decide (a.1.length = universeSize p) &&
    (decide (a.1.countP id = supportSize p) &&
      (decide (width a.2 = universeSize p) &&
        (decide (rank a.2 = rowRank p) && (fullRank 𝔭 a.2 && offSupportCheck p a))))

theorem entryCheck_eq_true [Fact 𝔭.Prime] (p : Parameters) (a : Entry) :
    entryCheck 𝔭 p a = true ↔ GoodEntry 𝔭 (universeSize p) (supportSize p) (rowRank p) a := by
  simp only [entryCheck, Bool.and_eq_true, decide_eq_true_eq, fullRank_eq_true,
    offSupportCheck_eq_true, GoodEntry]

def incidenceCheck (p : Parameters) (L : CodeList) : Bool :=
  Klr.EffectiveScan.boundedAll (fun i => decide
    (universeSize p * L.countP (fun a => a.1.getD i false) ≤
      2 * supportSize p * listLength p)) (universeSize p)

theorem incidenceCheck_eq_true (p : Parameters) (L : CodeList) :
    incidenceCheck p L = true ↔ ∀ i < universeSize p,
      universeSize p * L.countP (fun a => a.1.getD i false) ≤
        2 * supportSize p * listLength p := by
  simp only [incidenceCheck, Klr.EffectiveScan.boundedAll_eq_true, decide_eq_true_eq]

variable (𝔭) in
def restrictionCheck (p : Parameters) (L : CodeList) (d : List Bool) : Bool :=
  !decide (density p * (universeSize p : ℚ) ≤ (d.countP id : ℚ)) ||
    decide ((L.countP (fun a => !maskedFullRank 𝔭 a.2 d) : ℚ) ≤
      badFraction p * (listLength p : ℚ))

theorem restrictionCheck_eq_true (p : Parameters) (L : CodeList) (d : List Bool) :
    restrictionCheck 𝔭 p L d = true ↔
      density p * (universeSize p : ℚ) ≤ (d.countP id : ℚ) →
        (L.countP (fun a => !maskedFullRank 𝔭 a.2 d) : ℚ) ≤
          badFraction p * (listLength p : ℚ) := by
  by_cases h : density p * (universeSize p : ℚ) ≤ (d.countP id : ℚ)
  · simp [restrictionCheck, h]
  · simp [restrictionCheck, h]

variable (𝔭) in
/-- The complete finite verifier for an ordinary finite candidate-list code. -/
def check (p : Parameters) (L : CodeList) : Bool :=
  decide (L.length = listLength p) &&
    (L.all (entryCheck 𝔭 p) && (incidenceCheck p L &&
      (Klr.SparseSearch.words (universeSize p)).all (restrictionCheck 𝔭 p L)))

theorem check_eq_true [Fact 𝔭.Prime] (p : Parameters) (L : CodeList) :
    check 𝔭 p L = true ↔
      Good 𝔭 (universeSize p) (supportSize p) (rowRank p) (listLength p)
        (density p) (badFraction p) L := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    entryCheck_eq_true, incidenceCheck_eq_true, restrictionCheck_eq_true,
    Klr.SparseSearch.mem_words_iff, Good]

end KLGen.SparseListSearch
