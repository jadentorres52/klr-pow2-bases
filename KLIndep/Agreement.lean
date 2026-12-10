module

public import KLBase.StatementIndependent
public import KLBase.Combined
public import KLIndep.Real

/-!
# Agreement of `KLBase.StatementIndependent` with the definitions used in `KLIndep`

`KLBase/StatementIndependent.lean` may import only Mathlib, so it restates the `q`-ary
definitions of `KLBase/StatementGeneral.lean` and `KLBase/StatementPartial.lean` verbatim.
This file proves that the restated notions coincide with the originals:

* `indep_klRandom_iff`: total strategies (`KLBase.General.KLRandom`);
* `indep_partialKLRandom_iff`: partial strategies (`KLBase.PartialKLRandom`);
* `indep_mlRandom_iff`: Martin-Löf randomness (`KLBase.General.MLRandom`);
* `indep_baseView_eq`: base views (`KLBase.General.baseView`);
* `indep_expansion_eq`, `indep_klReal_iff`, `indep_mlReal_iff`: the real-number layer of
  `KLIndep/Expansion.lean` and `KLIndep/Real.lean`.
-/

@[expose] public section

namespace KLIndep

open KLBase

variable {q : ℕ}

/-! ### Total strategies -/

/-- A strategy of the independent statement as a general strategy (same fields). -/
def toGeneral (s : Independent.Strategy q) : General.Strategy q where
  scan := ⟨s.scan.query, s.scan.computable_query, s.scan.fresh⟩
  capital := ⟨s.capital.value, s.capital.initial, s.capital.nonneg, s.capital.fair⟩
  computable_capital := s.computable_capital

/-- A general strategy as a strategy of the independent statement (same fields). -/
def ofGeneral (s : General.Strategy q) : Independent.Strategy q where
  scan := ⟨s.scan.query, s.scan.computable_query, s.scan.fresh⟩
  capital := ⟨s.capital.value, s.capital.initial, s.capital.nonneg, s.capital.fair⟩
  computable_capital := s.computable_capital

theorem transcript_toGeneral (s : Independent.Strategy q) (Y : ℕ → Fin q) (n : ℕ) :
    (toGeneral s).scan.transcript Y n = s.scan.transcript Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (toGeneral s).scan.transcript Y n ++
      [Y ((toGeneral s).scan.query ((toGeneral s).scan.transcript Y n))] =
        s.scan.transcript Y n ++ [Y (s.scan.query (s.scan.transcript Y n))]
    rw [ih]
    rfl

theorem transcript_ofGeneral (s : General.Strategy q) (Y : ℕ → Fin q) (n : ℕ) :
    (ofGeneral s).scan.transcript Y n = s.scan.transcript Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ofGeneral s).scan.transcript Y n ++
      [Y ((ofGeneral s).scan.query ((ofGeneral s).scan.transcript Y n))] =
        s.scan.transcript Y n ++ [Y (s.scan.query (s.scan.transcript Y n))]
    rw [ih]
    rfl

theorem succeeds_toGeneral_iff (s : Independent.Strategy q) (Y : ℕ → Fin q) :
    (toGeneral s).Succeeds Y ↔ s.Succeeds Y := by
  simp only [General.Strategy.Succeeds, Independent.Strategy.Succeeds, transcript_toGeneral]
  rfl

theorem succeeds_ofGeneral_iff (s : General.Strategy q) (Y : ℕ → Fin q) :
    (ofGeneral s).Succeeds Y ↔ s.Succeeds Y := by
  simp only [General.Strategy.Succeeds, Independent.Strategy.Succeeds, transcript_ofGeneral]
  rfl

/-- The restated KL randomness is that of `KLBase/StatementGeneral.lean`. -/
theorem indep_klRandom_iff (Y : ℕ → Fin q) :
    Independent.KLRandom q Y ↔ General.KLRandom q Y := by
  constructor
  · intro h s hs
    exact h (ofGeneral s) ((succeeds_ofGeneral_iff s Y).mpr hs)
  · intro h s hs
    exact h (toGeneral s) ((succeeds_toGeneral_iff s Y).mpr hs)

/-! ### Partial strategies -/

/-- A partial strategy of the independent statement as a `KLBase` partial strategy. -/
def toPartial (s : Independent.PartialStrategy q) : KLBase.PartialStrategy q where
  scan := ⟨s.scan.query, s.scan.partrec_query, s.scan.fresh⟩
  capital := ⟨s.capital.value, s.capital.initial, s.capital.nonneg, s.capital.fair⟩
  approx := s.approx
  partrec_approx := s.partrec_approx
  approx_le := s.approx_le

/-- A `KLBase` partial strategy as a partial strategy of the independent statement. -/
def ofPartial (s : KLBase.PartialStrategy q) : Independent.PartialStrategy q where
  scan := ⟨s.scan.query, s.scan.partrec_query, s.scan.fresh⟩
  capital := ⟨s.capital.value, s.capital.initial, s.capital.nonneg, s.capital.fair⟩
  approx := s.approx
  partrec_approx := s.partrec_approx
  approx_le := s.approx_le

theorem transcript_toPartial (s : Independent.PartialStrategy q) (Y : ℕ → Fin q) (n : ℕ) :
    (toPartial s).scan.transcript Y n = s.scan.transcript Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((toPartial s).scan.transcript Y n).bind
        (fun v => ((toPartial s).scan.query v).map fun i => v ++ [Y i]) =
      (s.scan.transcript Y n).bind (fun v => (s.scan.query v).map fun i => v ++ [Y i])
    rw [ih]
    rfl

theorem transcript_ofPartial (s : KLBase.PartialStrategy q) (Y : ℕ → Fin q) (n : ℕ) :
    (ofPartial s).scan.transcript Y n = s.scan.transcript Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((ofPartial s).scan.transcript Y n).bind
        (fun v => ((ofPartial s).scan.query v).map fun i => v ++ [Y i]) =
      (s.scan.transcript Y n).bind (fun v => (s.scan.query v).map fun i => v ++ [Y i])
    rw [ih]
    rfl

theorem succeeds_toPartial_iff (s : Independent.PartialStrategy q) (Y : ℕ → Fin q) :
    (toPartial s).Succeeds Y ↔ s.Succeeds Y := by
  simp only [KLBase.PartialStrategy.Succeeds, Independent.PartialStrategy.Succeeds,
    transcript_toPartial]
  rfl

theorem succeeds_ofPartial_iff (s : KLBase.PartialStrategy q) (Y : ℕ → Fin q) :
    (ofPartial s).Succeeds Y ↔ s.Succeeds Y := by
  simp only [KLBase.PartialStrategy.Succeeds, Independent.PartialStrategy.Succeeds,
    transcript_ofPartial]
  rfl

/-- The restated partial KL randomness is that of `KLBase/StatementPartial.lean`. -/
theorem indep_partialKLRandom_iff (Y : ℕ → Fin q) :
    Independent.PartialKLRandom q Y ↔ KLBase.PartialKLRandom q Y := by
  constructor
  · intro h s hs
    exact h (ofPartial s) ((succeeds_ofPartial_iff s Y).mpr hs)
  · intro h s hs
    exact h (toPartial s) ((succeeds_toPartial_iff s Y).mpr hs)

/-! ### Martin-Löf randomness -/

theorem indep_uniformMeasure_eq (q : ℕ) [NeZero q] :
    Independent.uniformMeasure q = General.uniformMeasure q := rfl

theorem indep_cylinder_eq (v : List (Fin q)) : Independent.cylinder v = General.cylinder v := rfl

/-- The restated Martin-Löf randomness is that of `KLBase/StatementGeneral.lean`. -/
theorem indep_mlRandom_iff [NeZero q] (Y : ℕ → Fin q) :
    Independent.MLRandom q Y ↔ General.MLRandom q Y := Iff.rfl

/-! ### Base views and expansions -/

theorem indep_digitsVal_eq (r : ℕ) (l : List (Fin r)) :
    Independent.digitsVal r l = General.digitsVal r l := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [Independent.digitsVal, General.digitsVal, ih]

theorem indep_baseView_eq (r a : ℕ) (X : ℕ → Fin r) :
    Independent.baseView r a X = General.baseView r a X := by
  funext n
  apply Fin.ext
  simp only [Independent.baseView, General.baseView, indep_digitsVal_eq]

theorem indep_expansion_eq (b : ℕ) [NeZero b] (x : ℝ) :
    Independent.expansion b x = expansion b (Nat.pos_of_ne_zero (NeZero.ne b)) x := rfl

theorem indep_klReal_iff (b : ℕ) [NeZero b] (x : ℝ) :
    Independent.KLReal b x ↔ KLReal b (Nat.pos_of_ne_zero (NeZero.ne b)) x :=
  indep_klRandom_iff _

theorem indep_partialKLReal_iff (b : ℕ) [NeZero b] (x : ℝ) :
    Independent.PartialKLReal b x ↔ KLReal b (Nat.pos_of_ne_zero (NeZero.ne b)) x :=
  (indep_partialKLRandom_iff _).trans (partialKLRandom_iff_general_klRandom b _)

theorem indep_mlReal_iff (b : ℕ) [NeZero b] (x : ℝ) :
    Independent.MLReal b x ↔ MLReal b (Nat.pos_of_ne_zero (NeZero.ne b)) x := Iff.rfl

end KLIndep
