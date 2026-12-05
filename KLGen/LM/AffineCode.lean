module

public import KLGen.LM.FiniteStage
public import Klr.EffectiveScan
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Effective finite systems of residue equations modulo `𝔭`

A code gives a width, a row count, matrix rows with natural-number entries
(read modulo `𝔭`), a syndrome, and rows of a right-inverse certificate.
Missing entries are zero. A finite computation checks `A * R = 1` modulo `𝔭`,
which proves full row rank. Equations use the residues of the initial input
segment; arbitrary finite supports are represented by inserting zero columns.
-/

@[expose] public section

namespace KLGen.AffineCode

open FiniteStage AffineObservation MeasureTheory KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ}

abbrev Data := (ℕ × ℕ) × (List (List ℕ) × (List ℕ × List (List ℕ)))

def width (c : Data) : ℕ := c.1.1
def rows (c : Data) : List (List ℕ) := c.2.1
def syndrome (c : Data) : List ℕ := c.2.2.1
def certificate (c : Data) : List (List ℕ) := c.2.2.2
def rank (c : Data) : ℕ := c.1.2

def entry (a : List (List ℕ)) (i j : ℕ) : ℕ := (a.getD i []).getD j 0

/-- The sum modulo `p` of the first `n` values of `f`. -/
def sumMod (p : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (sumMod p f n + f n) % p

theorem value_sumMod (f : ℕ → ℕ) (n : ℕ) :
    ((sumMod 𝔭 f n : ℕ) : ZMod 𝔭) = ∑ i : Fin n, ((f i.val : ℕ) : ZMod 𝔭) := by
  induction n with
  | zero => simp [sumMod]
  | succ n ih =>
    rw [sumMod, ZMod.natCast_mod, Nat.cast_add, ih, Fin.sum_univ_castSucc]
    rfl

theorem sumMod_lt (hp : 0 < 𝔭) (f : ℕ → ℕ) (n : ℕ) : sumMod 𝔭 f n < 𝔭 := by
  cases n with
  | zero => simpa [sumMod] using hp
  | succ n => exact Nat.mod_lt _ hp

theorem computable_sumMod {α : Type*} [Primcodable α] {f : α → ℕ → ℕ}
    (hf : Computable₂ f) (p : ℕ) : Computable (fun a : α × ℕ => sumMod p (f a.1) a.2) := by
  have hs : Computable₂ (fun (a : α × ℕ) (b : ℕ × ℕ) => (b.2 + f a.1 b.1) % p) := by
    have h1 : Computable (fun x : (α × ℕ) × (ℕ × ℕ) => x.2.2 + f x.1.1 x.2.1) :=
      Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
    exact (Primrec.nat_mod.to_comp.comp h1 (Computable.const p)).to₂
  apply (Computable.nat_rec Computable.snd (Computable.const 0) hs).of_eq
  intro a
  induction a.2 with
  | zero => rfl
  | succ n ih =>
    simpa only [sumMod, Nat.rec_add_one] using congrArg (fun b => (b + f a.1 n) % p) ih

theorem computable_entry :
    Computable (fun p : List (List ℕ) × (ℕ × ℕ) => entry p.1 p.2.1 p.2.2) := by
  have hr := (Primrec.list_getD ([] : List ℕ)).to_comp.comp
    (Computable.fst : Computable (fun p : List (List ℕ) × (ℕ × ℕ) => p.1))
    (Computable.fst.comp Computable.snd)
  have hc := (Primrec.list_getD (0 : ℕ)).to_comp.comp hr (Computable.snd.comp Computable.snd)
  exact hc.of_eq fun _ => rfl

theorem computable_width : Computable width := Computable.fst.comp Computable.fst
theorem computable_rows : Computable rows := Computable.fst.comp Computable.snd
theorem computable_syndrome : Computable syndrome :=
  Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem computable_certificate : Computable certificate :=
  Computable.snd.comp (Computable.snd.comp Computable.snd)
theorem computable_rank : Computable rank := Computable.snd.comp Computable.fst

variable (𝔭) in
/-- An entry of the product of the matrix with the certificate, modulo `𝔭`. -/
def productEntry (c : Data) (i j : ℕ) : ℕ :=
  sumMod 𝔭 (fun k => entry (rows c) i k * entry (certificate c) k j) (width c)

theorem computable_productEntry :
    Computable (fun p : Data × (ℕ × ℕ) => productEntry 𝔭 p.1 p.2.1 p.2.2) := by
  have ha : Computable (fun p : (Data × (ℕ × ℕ)) × ℕ =>
      entry (rows p.1.1) p.1.2.1 p.2) := by
    have hd : Computable (fun p : (Data × (ℕ × ℕ)) × ℕ => p.1.1) :=
      Computable.fst.comp Computable.fst
    have hi : Computable (fun p : (Data × (ℕ × ℕ)) × ℕ => p.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have hk : Computable (fun p : (Data × (ℕ × ℕ)) × ℕ => p.2) := Computable.snd
    have hc := computable_entry.comp ((computable_rows.comp hd).pair (hi.pair hk))
    exact hc.of_eq fun _ => rfl
  have hb : Computable (fun p : (Data × (ℕ × ℕ)) × ℕ =>
      entry (certificate p.1.1) p.2 p.1.2.2) := by
    have hd : Computable (fun p : (Data × (ℕ × ℕ)) × ℕ => p.1.1) :=
      Computable.fst.comp Computable.fst
    have hj : Computable (fun p : (Data × (ℕ × ℕ)) × ℕ => p.1.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have hk : Computable (fun p : (Data × (ℕ × ℕ)) × ℕ => p.2) := Computable.snd
    have hc := computable_entry.comp ((computable_certificate.comp hd).pair (hk.pair hj))
    exact hc.of_eq fun _ => rfl
  have hp := Primrec.nat_mul.to_comp.comp ha hb
  have hw : Computable (fun p : Data × (ℕ × ℕ) => width p.1) :=
    computable_width.comp Computable.fst
  have hc := (computable_sumMod (f := fun p : Data × (ℕ × ℕ) => fun k =>
    entry (rows p.1) p.2.1 k * entry (certificate p.1) k p.2.2) hp 𝔭).comp
      (Computable.id.pair hw)
  exact hc.of_eq fun _ => rfl

variable (𝔭) in
/-- Finite verification of a supplied right inverse modulo `𝔭`. -/
def valid (c : Data) : Bool :=
  EffectiveScan.boundedAll (fun i => EffectiveScan.boundedAll
    (fun j => decide (productEntry 𝔭 c i j = if i = j then 1 else 0)) (rank c)) (rank c)

theorem valid_eq_true (c : Data) : valid 𝔭 c = true ↔
    ∀ i < rank c, ∀ j < rank c, productEntry 𝔭 c i j = if i = j then 1 else 0 := by
  simp only [valid, EffectiveScan.boundedAll_eq_true, decide_eq_true_eq]

theorem computable_valid : Computable (valid 𝔭) := by
  have hp : Computable (fun p : (Data × ℕ) × ℕ =>
      decide (productEntry 𝔭 p.1.1 p.1.2 p.2 = if p.1.2 = p.2 then 1 else 0)) := by
    have hd : Computable (fun p : (Data × ℕ) × ℕ => p.1.1) :=
      Computable.fst.comp Computable.fst
    have hrow : Computable (fun p : (Data × ℕ) × ℕ => p.1.2) :=
      Computable.snd.comp Computable.fst
    have hcol : Computable (fun p : (Data × ℕ) × ℕ => p.2) := Computable.snd
    have he := (computable_productEntry (𝔭 := 𝔭)).comp (hd.pair (hrow.pair hcol))
    have hi : Computable (fun p : (Data × ℕ) × ℕ => if p.1.2 = p.2 then 1 else 0) :=
      Computable.ite (Primrec.eq.decide.to_comp.comp hrow hcol |>.of_eq fun _ => rfl)
        (Computable.const 1) (Computable.const 0)
    have hc := Primrec.eq.decide.to_comp.comp he hi
    exact hc.of_eq fun _ => rfl
  have hr : Computable (fun p : Data × ℕ => rank p.1) :=
    computable_rank.comp Computable.fst
  have inner := (EffectiveScan.computable_boundedAll
    (p := fun p : Data × ℕ => fun j =>
      decide (productEntry 𝔭 p.1 p.2 j = if p.2 = j then 1 else 0)) hp).comp
      (Computable.id.pair hr)
  have hc := (EffectiveScan.computable_boundedAll
    (p := fun c : Data => fun i => EffectiveScan.boundedAll
      (fun j => decide (productEntry 𝔭 c i j = if i = j then 1 else 0)) (rank c)) inner).comp
    (Computable.id.pair computable_rank)
  exact hc.of_eq fun _ => rfl

variable (𝔭) in
def matrix (c : Data) : Matrix (Fin (rank c)) (Fin (width c)) (ZMod 𝔭) :=
  fun i j => ((entry (rows c) i.val j.val : ℕ) : ZMod 𝔭)

variable (𝔭) in
def rightMatrix (c : Data) : Matrix (Fin (width c)) (Fin (rank c)) (ZMod 𝔭) :=
  fun i j => ((entry (certificate c) i.val j.val : ℕ) : ZMod 𝔭)

variable (𝔭) in
def syndromeVector (c : Data) : Fin (rank c) → ZMod 𝔭 :=
  fun i => (((syndrome c).getD i.val 0 : ℕ) : ZMod 𝔭)

theorem value_productEntry (c : Data) (i j : Fin (rank c)) :
    ((productEntry 𝔭 c i.val j.val : ℕ) : ZMod 𝔭) = (matrix 𝔭 c * rightMatrix 𝔭 c) i j := by
  simp only [productEntry, value_sumMod, Nat.cast_mul, Matrix.mul_apply, matrix, rightMatrix]

theorem valid_iff_right_inverse [Fact 𝔭.Prime] (c : Data) :
    valid 𝔭 c = true ↔ matrix 𝔭 c * rightMatrix 𝔭 c = 1 := by
  have hp := (Fact.out : 𝔭.Prime)
  rw [valid_eq_true]
  constructor
  · intro h
    ext i j
    rw [← value_productEntry, h i.val i.isLt j.val j.isLt]
    by_cases he : i = j
    · subst j
      simp
    · have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
      simp [hv, he]
  · intro h i hi j hj
    have hv := value_productEntry (𝔭 := 𝔭) c ⟨i, hi⟩ ⟨j, hj⟩
    rw [h] at hv
    have hlt := sumMod_lt hp.pos (fun k => entry (rows c) i k * entry (certificate c) k j)
      (width c)
    by_cases he : i = j
    · subst j
      simp only [Matrix.one_apply_eq, if_true] at hv ⊢
      have h1 : ((productEntry 𝔭 c i i : ℕ) : ZMod 𝔭) = ((1 : ℕ) : ZMod 𝔭) := by
        rw [hv, Nat.cast_one]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1
    · have hne : (⟨i, hi⟩ : Fin (rank c)) ≠ ⟨j, hj⟩ := fun h => he (congrArg Fin.val h)
      simp only [Matrix.one_apply_ne hne, he, if_false] at hv ⊢
      have h0 : ((productEntry 𝔭 c i j : ℕ) : ZMod 𝔭) = ((0 : ℕ) : ZMod 𝔭) := by
        rw [hv, Nat.cast_zero]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.zero_mod] at h0
      exact h0

theorem surjective_of_valid [Fact 𝔭.Prime] (c : Data) (hc : valid 𝔭 c = true) :
    Function.Surjective (matrix 𝔭 c).mulVecLin := by
  intro y
  refine ⟨Matrix.mulVec (rightMatrix 𝔭 c) y, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, (valid_iff_right_inverse c).mp hc,
    Matrix.one_mulVec]

variable (𝔯 𝔭) in
/-- The actual finite affine event decoded from this system. -/
def event (c : Data) : Set (ℕ → Fin 𝔯) :=
  FiniteStage.affineEvent (𝔭 := 𝔭) (fun i : Fin (width c) => i.val) (matrix 𝔭 c).mulVecLin
    (syndromeVector 𝔭 c)

theorem measurableSet_event (c : Data) : MeasurableSet (event 𝔯 𝔭 c) :=
  FiniteStage.measurableSet_affineEvent _ _ _

/-- A surjective residue system on finitely many distinct coordinates has uniform
probability `𝔭^-k`. -/
theorem uniformMeasure_affineEvent_of_surjective [NeZero 𝔯] [Fact 𝔭.Prime]
    (hpr : 𝔭 ∣ 𝔯) {ι : Type*} [Finite ι] (e : ι → ℕ) (he : Function.Injective e) {k : ℕ}
    (D : (ι → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin k → ZMod 𝔭)) (hD : Function.Surjective D)
    (y : Fin k → ZMod 𝔭) :
    uniformMeasure 𝔯 (FiniteStage.affineEvent (𝔯 := 𝔯) e D y) = ((𝔭 : ℝ≥0∞)⁻¹) ^ k := by
  classical
  have hsurj : Function.Surjective (unreadMap D (∅ : Set ι)) := by
    intro z
    obtain ⟨x, hx⟩ := hD z
    refine ⟨fun i => x i.val, ?_⟩
    rw [← hx]
    change D (extendUnread ∅ (fun i => x i.val)) = D x
    congr 1
    funext i
    simp [extendUnread]
  have h := uniformMeasure_observed_inter_affine (𝔯 := 𝔯) hpr e he D (∅ : Set ι)
    (fun _ => True) y hsurj
  have huniv : FiniteStage.observedEvent (𝔯 := 𝔯) e (∅ : Set ι) (fun _ => True) = Set.univ := by
    ext X
    simp [FiniteStage.observedEvent]
  rw [huniv, Set.univ_inter, measure_univ, mul_one] at h
  exact h

/-- The verified rank determines the exact measure of every decoded syndrome event. -/
theorem uniformMeasure_event [NeZero 𝔯] [Fact 𝔭.Prime] (hpr : 𝔭 ∣ 𝔯) (c : Data)
    (hc : valid 𝔭 c = true) :
    uniformMeasure 𝔯 (event 𝔯 𝔭 c) = ((𝔭 : ℝ≥0∞)⁻¹) ^ rank c :=
  uniformMeasure_affineEvent_of_surjective hpr _ Fin.val_injective _ (surjective_of_valid c hc) _

end KLGen.AffineCode
