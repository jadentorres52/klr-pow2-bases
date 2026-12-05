module

public import KLGen.LM.SparseSearchRank
public import Klr.SparseSearchMask

/-!
# Computable rank tests modulo `𝔭` after restricting the columns

A finite Boolean mask selects columns of the coded matrix. Zeroing its other
columns is a concrete computation, and the certificate-free rank checker on
this new code agrees with surjectivity of the actual restricted column map.
-/

@[expose] public section

namespace KLGen.SparseSearch

open AffineCode Klr.RandomMatrix

variable {𝔭 : ℕ}

/-- Zero every column whose mask bit is false. -/
def maskCode (c : Data) (d : List Bool) : Data :=
  (c.1, (Klr.SparseSearch.tabulate (fun i => Klr.SparseSearch.tabulate
    (fun j => bif d.getD j false then entry (rows c) i j else 0) (width c)) (rank c),
      (syndrome c, certificate c)))

@[simp] theorem width_maskCode (c : Data) (d : List Bool) : width (maskCode c d) = width c := rfl
@[simp] theorem rank_maskCode (c : Data) (d : List Bool) : rank (maskCode c d) = rank c := rfl
@[simp] theorem syndrome_maskCode (c : Data) (d : List Bool) :
    syndrome (maskCode c d) = syndrome c := rfl

theorem computable_maskCode : Computable₂ maskCode := by
  have hc : Computable (fun p : ((Data × List Bool) × ℕ) × ℕ => p.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hd : Computable (fun p : ((Data × List Bool) × ℕ) × ℕ => p.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hi : Computable (fun p : ((Data × List Bool) × ℕ) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hj : Computable (fun p : ((Data × List Bool) × ℕ) × ℕ => p.2) := Computable.snd
  have he := computable_entry.comp ((computable_rows.comp hc).pair (hi.pair hj))
  have hb := (Primrec.list_getD false).to_comp.comp hd hj
  have hrow := (Klr.SparseSearch.computable_tabulate
    (f := fun p : (Data × List Bool) × ℕ => fun j =>
      bif p.1.2.getD j false then entry (rows p.1.1) p.2 j else 0)
    (Computable.cond hb he (Computable.const 0))).comp
      (Computable.id.pair (computable_width.comp (Computable.fst.comp Computable.fst)))
  have hrows := (Klr.SparseSearch.computable_tabulate
    (f := fun p : Data × List Bool => fun i => Klr.SparseSearch.tabulate
      (fun j => bif p.2.getD j false then entry (rows p.1) i j else 0) (width p.1)) hrow).comp
      (Computable.id.pair (computable_rank.comp Computable.fst))
  have hresult := (Computable.fst.comp Computable.fst).pair
    (hrows.pair ((computable_syndrome.comp Computable.fst).pair
      (computable_certificate.comp Computable.fst)))
  exact hresult.of_eq fun _ => rfl

theorem matrix_maskCode (c : Data) (d : List Bool) :
    matrix 𝔭 (maskCode c d) = fun i j => if d.getD j.val false then matrix 𝔭 c i j else 0 := by
  ext i j
  change Fin (rank c) at i
  change Fin (width c) at j
  change (((Klr.SparseSearch.tabulate (fun i => Klr.SparseSearch.tabulate
    (fun j => bif d.getD j false then entry (rows c) i j else 0) (width c)) (rank c)).getD i.val []
      |>.getD j.val 0 : ℕ) : ZMod 𝔭) = _
  rw [Klr.SparseSearch.getD_tabulate _ i.isLt, Klr.SparseSearch.getD_tabulate _ j.isLt]
  cases d.getD j.val false <;> simp [matrix]

/-- The actual set of selected column indices. -/
def selectedColumns (c : Data) (d : List Bool) : Finset (Fin (width c)) :=
  Finset.univ.filter (fun j => d.getD j.val false = true)

@[simp] theorem mem_selectedColumns (c : Data) (d : List Bool) (j : Fin (width c)) :
    j ∈ selectedColumns c d ↔ d.getD j.val false = true := by simp [selectedColumns]

variable [Fact 𝔭.Prime]

theorem mulVecLin_eq_columnMap {m r : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 𝔭)) :
    A.mulVecLin = columnMap (K := ZMod 𝔭) (fun j i => A i j) := by
  ext x i
  simp [columnMap, Matrix.mulVec, dotProduct, mul_comm]

variable (𝔭) in
/-- A computable check of full row rank on only the selected columns. -/
def maskedFullRank (c : Data) (d : List Bool) : Bool := fullRank 𝔭 (maskCode c d)

theorem computable_maskedFullRank : Computable₂ (maskedFullRank 𝔭) :=
  ((computable_fullRank (𝔭 := 𝔭)).comp computable_maskCode).to₂

/-- The executable masked checker is the restriction-rank predicate. -/
theorem maskedFullRank_eq_true (c : Data) (d : List Bool) :
    maskedFullRank 𝔭 c d = true ↔ Function.Surjective
      (restrictedMap (fun j i => matrix 𝔭 c i j) (selectedColumns c d) (K := ZMod 𝔭)) := by
  rw [maskedFullRank, fullRank_eq_true, mulVecLin_eq_columnMap]
  have he : (fun j i => matrix 𝔭 (maskCode c d) i j) =
      fun j => if j ∈ selectedColumns c d then (fun i => matrix 𝔭 c i j) else 0 := by
    funext j i
    change Fin (width c) at j
    change Fin (rank c) at i
    rw [matrix_maskCode]
    simp only [mem_selectedColumns]
    split_ifs <;> rfl
  rw [he]
  exact Klr.SparseSearch.zero_columns_surjective_iff _ _

end KLGen.SparseSearch
