module

public import KLBase.StatementGeneral
public import KLBase.Statement
public import KLBase.QAry

/-!
# Agreement of `KLBase.StatementGeneral` with `KLBase.Statement`

`KLBase/StatementGeneral.lean` may import only Mathlib, so it restates the
`q`-ary definitions of `KLBase/Statement.lean` verbatim. This file proves that
the restated notions coincide with the originals, that the base-`2^a` view of
a `Fin 2`-valued sequence is the binary `KLBase.baseView`, and that the
general statement at `r = 2` implies `KLBase.MainStatement`.
-/

@[expose] public section

namespace KLGen

open KLBase

variable {q : ℕ}

/-! ### Strategies and KL randomness -/

/-- A general strategy as a `KLBase` strategy (same fields). -/
def toStrategy (s : General.Strategy q) : KLBase.Strategy q where
  scan := ⟨s.scan.query, s.scan.computable_query, s.scan.fresh⟩
  capital := ⟨s.capital.value, s.capital.initial, s.capital.nonneg, s.capital.fair⟩
  computable_capital := s.computable_capital

/-- A `KLBase` strategy as a general strategy (same fields). -/
def ofStrategy (s : KLBase.Strategy q) : General.Strategy q where
  scan := ⟨s.scan.query, s.scan.computable_query, s.scan.fresh⟩
  capital := ⟨s.capital.value, s.capital.initial, s.capital.nonneg, s.capital.fair⟩
  computable_capital := s.computable_capital

theorem transcript_toStrategy (s : General.Strategy q) (Y : ℕ → Fin q) (n : ℕ) :
    (toStrategy s).scan.transcript Y n = s.scan.transcript Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [KLBase.ScanRule.transcript_succ, ih]
    rfl

theorem transcript_ofStrategy (s : KLBase.Strategy q) (Y : ℕ → Fin q) (n : ℕ) :
    (ofStrategy s).scan.transcript Y n = s.scan.transcript Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ofStrategy s).scan.transcript Y n ++
      [Y ((ofStrategy s).scan.query ((ofStrategy s).scan.transcript Y n))] = _
    rw [ih, KLBase.ScanRule.transcript_succ]
    rfl

theorem succeeds_toStrategy_iff (s : General.Strategy q) (Y : ℕ → Fin q) :
    (toStrategy s).Succeeds Y ↔ s.Succeeds Y := by
  simp only [KLBase.Strategy.Succeeds, General.Strategy.Succeeds, transcript_toStrategy]
  rfl

theorem succeeds_ofStrategy_iff (s : KLBase.Strategy q) (Y : ℕ → Fin q) :
    (ofStrategy s).Succeeds Y ↔ s.Succeeds Y := by
  simp only [KLBase.Strategy.Succeeds, General.Strategy.Succeeds, transcript_ofStrategy]
  rfl

/-- The restated KL randomness is the original one. -/
theorem general_klRandom_iff (Y : ℕ → Fin q) : General.KLRandom q Y ↔ KLBase.KLRandom q Y := by
  constructor
  · intro h s hs
    exact h (ofStrategy s) ((succeeds_ofStrategy_iff s Y).mpr hs)
  · intro h s hs
    exact h (toStrategy s) ((succeeds_toStrategy_iff s Y).mpr hs)

/-! ### Martin-Löf randomness -/

theorem general_uniformMeasure_eq (q : ℕ) [NeZero q] :
    General.uniformMeasure q = KLBase.uniformMeasure q := rfl

theorem general_cylinder_eq (v : List (Fin q)) : General.cylinder v = KLBase.cylinder v := rfl

/-- The restated Martin-Löf randomness is the original one. -/
theorem general_mlRandom_iff [NeZero q] (Y : ℕ → Fin q) :
    General.MLRandom q Y ↔ KLBase.MLRandom q Y := Iff.rfl

/-! ### Base views for `r = 2` -/

/-- The digit of a bit. -/
def ofBool (b : Bool) : Fin 2 := if b then 1 else 0

/-- The bit of a binary digit. -/
def toBool (d : Fin 2) : Bool := decide (d = 1)

@[simp] theorem toBool_ofBool (b : Bool) : toBool (ofBool b) = b := by
  cases b <;> rfl

@[simp] theorem ofBool_toBool (d : Fin 2) : ofBool (toBool d) = d := by
  fin_cases d <;> rfl

theorem digitsVal_map_ofBool (l : List Bool) : General.digitsVal 2 (l.map ofBool) = bitsVal l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, General.digitsVal, List.length_map, ih, bitsVal]
    cases b <;> simp [ofBool]

/-- The general base-`2^a` view of a `Fin 2`-valued sequence is the binary view. -/
theorem general_baseView_two (a : ℕ) (X : ℕ → Bool) :
    General.baseView 2 a (fun i => ofBool (X i)) = baseView a X := by
  funext n
  apply Fin.ext
  simp only [General.baseView, baseView]
  rw [← digitsVal_map_ofBool]
  simp [List.map_map, Function.comp_def]

/-- **The general statement specializes to the powers-of-two statement.** -/
theorem mainStatement_of_general (h : General.GeneralStatement) : MainStatement := by
  intro a c ha hc
  rw [← h 2 a c le_rfl ha hc]
  constructor
  · intro hX X hK
    have hX' : X = fun i => ofBool (toBool (X i)) := funext fun i => (ofBool_toBool (X i)).symm
    rw [hX', general_baseView_two, general_klRandom_iff] at hK ⊢
    exact hX _ hK
  · intro hX X hK
    have := hX (fun i => ofBool (X i))
    rw [general_baseView_two, general_baseView_two, general_klRandom_iff,
      general_klRandom_iff] at this
    exact this hK

end KLGen
