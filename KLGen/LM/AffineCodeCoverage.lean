module

public import KLGen.LM.AffineCode
public import KLGen.LM.AffineBlock
public import Mathlib.Data.List.OfFn

/-!
# Coverage of full-row-rank residue systems

Every surjective finite matrix over `ZMod 𝔭` has a right inverse, so supplying a
certificate imposes no restriction on the affine events representable by the
concrete codes. Entries are encoded by their canonical representatives `< 𝔭`.
-/

@[expose] public section

namespace KLGen.AffineCode

open FiniteStage KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [hp : Fact 𝔭.Prime]

instance : NeZero 𝔭 := ⟨hp.out.ne_zero⟩

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (d : α) :
    (List.ofFn f).getD i.val d = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Encode a finite matrix, syndrome and right-inverse candidate as finite data. -/
def encode {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭)) (y : Fin r → ZMod 𝔭)
    (R : Matrix (Fin m) (Fin r) (ZMod 𝔭)) : Data :=
  ((m, r), (List.ofFn (fun i => List.ofFn (fun j => (A i j).val)),
    (List.ofFn (fun i => (y i).val),
      List.ofFn (fun i => List.ofFn (fun j => (R i j).val)))))

@[simp] theorem width_encode {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭))
    (y : Fin r → ZMod 𝔭) (R : Matrix (Fin m) (Fin r) (ZMod 𝔭)) :
    width (encode A y R) = m := rfl

@[simp] theorem rank_encode {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭))
    (y : Fin r → ZMod 𝔭) (R : Matrix (Fin m) (Fin r) (ZMod 𝔭)) :
    rank (encode A y R) = r := rfl

@[simp] theorem matrix_encode {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭))
    (y : Fin r → ZMod 𝔭) (R : Matrix (Fin m) (Fin r) (ZMod 𝔭)) :
    matrix 𝔭 (encode A y R) = A := by
  ext i j
  change Fin r at i
  change Fin m at j
  dsimp only [matrix, rows, encode, entry]
  rw [getD_ofFn _ i, getD_ofFn _ j, ZMod.natCast_zmod_val]

@[simp] theorem rightMatrix_encode {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭))
    (y : Fin r → ZMod 𝔭) (R : Matrix (Fin m) (Fin r) (ZMod 𝔭)) :
    rightMatrix 𝔭 (encode A y R) = R := by
  ext i j
  change Fin m at i
  change Fin r at j
  dsimp only [rightMatrix, certificate, encode, entry]
  rw [getD_ofFn _ i, getD_ofFn _ j, ZMod.natCast_zmod_val]

@[simp] theorem syndromeVector_encode {m r : ℕ}
    (A : Matrix (Fin r) (Fin m) (ZMod 𝔭)) (y : Fin r → ZMod 𝔭)
    (R : Matrix (Fin m) (Fin r) (ZMod 𝔭)) : syndromeVector 𝔭 (encode A y R) = y := by
  funext i
  change Fin r at i
  dsimp only [syndromeVector, syndrome, encode]
  rw [getD_ofFn _ i, ZMod.natCast_zmod_val]

theorem valid_encode_iff {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭))
    (y : Fin r → ZMod 𝔭) (R : Matrix (Fin m) (Fin r) (ZMod 𝔭)) :
    valid 𝔭 (encode A y R) = true ↔ A * R = 1 := by
  rw [valid_iff_right_inverse, matrix_encode, rightMatrix_encode]
  rfl

@[simp] theorem event_encode {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭))
    (y : Fin r → ZMod 𝔭) (R : Matrix (Fin m) (Fin r) (ZMod 𝔭)) :
    event 𝔯 𝔭 (encode A y R) =
      FiniteStage.affineEvent (𝔯 := 𝔯) (fun i : Fin m => i.val) A.mulVecLin y := by
  simp only [event, matrix_encode, syndromeVector_encode, width_encode]
  rfl

/-- Preimages of the standard basis vectors are the columns of a right inverse. -/
theorem exists_right_inverse {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭))
    (hA : Function.Surjective A.mulVecLin) :
    ∃ R : Matrix (Fin m) (Fin r) (ZMod 𝔭), A * R = 1 := by
  classical
  choose x hx using fun j : Fin r => hA (fun i => (1 : Matrix (Fin r) (Fin r) (ZMod 𝔭)) i j)
  refine ⟨fun k j => x j k, ?_⟩
  ext i j
  exact congrFun (hx j) i

/-- Every full-row-rank finite residue system occurs in the concrete code family. -/
theorem exists_valid_code {m r : ℕ} (A : Matrix (Fin r) (Fin m) (ZMod 𝔭))
    (hA : Function.Surjective A.mulVecLin) (y : Fin r → ZMod 𝔭) :
    ∃ c : Data, width c = m ∧ rank c = r ∧ valid 𝔭 c = true ∧
      event 𝔯 𝔭 c = FiniteStage.affineEvent (𝔯 := 𝔯) (fun i : Fin m => i.val) A.mulVecLin y := by
  obtain ⟨R, hR⟩ := exists_right_inverse A hA
  exact ⟨encode A y R, rfl, rfl, (valid_encode_iff A y R).mpr hR, event_encode A y R⟩

/-- Padding unused coordinates by zero columns represents every finite-support block. -/
theorem exists_valid_code_of_affineBlock (B : AffineBlock 𝔯 𝔭) :
    ∃ c : Data, rank c = B.rank ∧ valid 𝔭 c = true ∧ event 𝔯 𝔭 c = B.event := by
  classical
  let m := B.support.sup id + 1
  have hbound (i : B.support) : i.val < m :=
    Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
  let restrict : (Fin m → ZMod 𝔭) →ₗ[ZMod 𝔭] (B.support → ZMod 𝔭) :=
    { toFun := fun x i => x ⟨i.val, hbound i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrestrict : Function.Surjective restrict := by
    intro x
    refine ⟨fun j => if hj : j.val ∈ B.support then x ⟨j.val, hj⟩ else 0, ?_⟩
    funext i
    change (if hi : i.val ∈ B.support then x ⟨i.val, hi⟩ else 0) = x i
    simp [i.property]
  let D := B.matrix.comp restrict
  let A := LinearMap.toMatrix' D
  have hA : Function.Surjective A.mulVecLin := by
    intro y
    obtain ⟨x, hx⟩ := B.fullRank y
    obtain ⟨v, hv⟩ := hrestrict x
    refine ⟨v, ?_⟩
    change Matrix.mulVec (LinearMap.toMatrix' D) v = y
    rw [LinearMap.toMatrix'_mulVec]
    change B.matrix (restrict v) = y
    rw [hv, hx]
  obtain ⟨c, _, hr, hv, he⟩ := exists_valid_code (𝔯 := 𝔯) A hA B.syndrome
  refine ⟨c, hr, hv, he.trans ?_⟩
  ext X
  change Matrix.mulVec (LinearMap.toMatrix' D)
    (coordinateValues 𝔭 (fun i : Fin m => i.val) X) = B.syndrome ↔ _
  rw [LinearMap.toMatrix'_mulVec]
  rfl

end KLGen.AffineCode
