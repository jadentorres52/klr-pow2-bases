module

public import KLGen.LM.SparseSearchRank
public import KLGen.Prefix

/-!
# Finite-prefix acceptance for affine-system codes modulo `𝔭`

The checker reads a prefix covering all coordinates of the encoded system and
evaluates every equation on the residues of the digits it read. Its accepted
cylinders have union exactly the actual affine event.
-/

@[expose] public section

namespace KLGen.AffineCode

open MeasureTheory KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime]

/-- Digit values of a finite prefix, as natural numbers. -/
def digitValues (s : List (Fin 𝔯)) : List ℕ := s.map Fin.val

theorem computable_digitValues : Computable (digitValues (𝔯 := 𝔯)) :=
  (Primrec.list_map Primrec.id (Primrec.fin_val.comp Primrec.snd).to₂).to_comp

variable (𝔭) in
/-- The prefix covers the width and satisfies every encoded equation modulo `𝔭`. -/
def accepts (c : Data) (s : List (Fin 𝔯)) : Bool :=
  decide (width c ≤ s.length) && SparseSearch.mapsTo 𝔭 c (digitValues s) (syndrome c)

theorem accepts_eq_true (c : Data) (s : List (Fin 𝔯)) :
    accepts 𝔭 c s = true ↔ width c ≤ s.length ∧
      (matrix 𝔭 c).mulVecLin (SparseSearch.wordVector (width c) (digitValues s)) =
        SparseSearch.wordVector (rank c) (syndrome c) := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, SparseSearch.mapsTo_eq_true]

/-- Row-by-row form of acceptance: every equation's residue matches its syndrome entry. -/
theorem accepts_eq_true_rows (c : Data) (s : List (Fin 𝔯)) :
    accepts 𝔭 c s = true ↔ width c ≤ s.length ∧
      ∀ i < rank c, SparseSearch.rowValue 𝔭 c (digitValues s) i = (syndrome c).getD i 0 % 𝔭 := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq, SparseSearch.mapsTo,
    Klr.EffectiveScan.boundedAll_eq_true]

theorem computable_accepts : Computable₂ (accepts (𝔯 := 𝔯) 𝔭) := by
  have hw : Computable (fun p : Data × List (Fin 𝔯) => width p.1) :=
    computable_width.comp Computable.fst
  have hl : Computable (fun p : Data × List (Fin 𝔯) => p.2.length) :=
    Computable.list_length.comp Computable.snd
  have hwidth := Primrec.nat_le.decide.to_comp.comp hw hl
  have hm := (SparseSearch.computable_mapsTo (𝔭 := 𝔭)).comp
    (Computable.fst.pair (((computable_digitValues (𝔯 := 𝔯)).comp Computable.snd).pair
      (computable_syndrome.comp Computable.fst)))
  have h := Primrec.and.to_comp.comp hwidth hm
  exact h.of_eq fun _ => rfl

/-- On a prefix covering the width, the word read from the prefix is the
vector of residues of the actual coordinates. -/
theorem wordVector_digitValues_of_mem_cylinder {c : Data} {s : List (Fin 𝔯)}
    (hw : width c ≤ s.length) {X : ℕ → Fin 𝔯} (hX : X ∈ KLBase.cylinder s) :
    SparseSearch.wordVector (𝔭 := 𝔭) (width c) (digitValues s) =
      FiniteStage.coordinateValues 𝔭 (fun j : Fin (width c) => j.val) X := by
  funext j
  have hj : j.val < s.length := lt_of_lt_of_le j.isLt hw
  have hj' : j.val < (digitValues s).length := by simpa [digitValues] using hj
  simp only [SparseSearch.wordVector, FiniteStage.coordinateValues, res]
  rw [List.getD_eq_getElem _ _ hj', hX j.val hj]
  simp [digitValues]

theorem wordVector_syndrome (c : Data) :
    SparseSearch.wordVector (𝔭 := 𝔭) (rank c) (syndrome c) = syndromeVector 𝔭 c := rfl

/-- On a prefix covering the width, acceptance is membership in the event. -/
theorem accepts_iff_of_mem_cylinder {c : Data} {s : List (Fin 𝔯)}
    (hw : width c ≤ s.length) {X : ℕ → Fin 𝔯} (hX : X ∈ KLBase.cylinder s) :
    accepts 𝔭 c s = true ↔ X ∈ event 𝔯 𝔭 c := by
  rw [accepts_eq_true, wordVector_digitValues_of_mem_cylinder hw hX, wordVector_syndrome]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

theorem cylinder_subset_event {c : Data} {s : List (Fin 𝔯)} (hs : accepts 𝔭 c s = true) :
    KLBase.cylinder s ⊆ event 𝔯 𝔭 c := by
  intro X hX
  exact (accepts_iff_of_mem_cylinder ((accepts_eq_true c s).mp hs).1 hX).mp hs

/-- Covering a code's width is enough; extra input digits do not affect its event. -/
theorem accepts_inputPrefix_iff {c : Data} {n : ℕ} (hn : width c ≤ n) (X : ℕ → Fin 𝔯) :
    accepts 𝔭 c (inputPrefix X n) = true ↔ X ∈ event 𝔯 𝔭 c :=
  accepts_iff_of_mem_cylinder (by simpa using hn) (mem_cylinder_inputPrefix X n)

theorem accepts_inputPrefix {c : Data} {X : ℕ → Fin 𝔯} (hX : X ∈ event 𝔯 𝔭 c) :
    accepts 𝔭 c (inputPrefix X (width c)) = true :=
  (accepts_inputPrefix_iff le_rfl X).mpr hX

theorem cylinderUnion_accepts (c : Data) :
    cylinderUnion (fun s : List (Fin 𝔯) => accepts 𝔭 c s = true) = event 𝔯 𝔭 c := by
  ext X
  constructor
  · rintro ⟨s, hs, hX⟩
    exact cylinder_subset_event hs hX
  · intro hX
    exact ⟨inputPrefix X (width c), accepts_inputPrefix hX, mem_cylinder_inputPrefix X (width c)⟩

end KLGen.AffineCode

namespace KLBase.ScanRule

open KLGen

variable {r : ℕ}

/-- Reading a prefix inside its length returns the actual digit. -/
theorem getD_inputPrefix (X : ℕ → Fin r) {n k : ℕ} (hk : k < n) {d : Fin r} :
    (inputPrefix X n).getD k d = X k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), getElem_inputPrefix]

end KLBase.ScanRule
