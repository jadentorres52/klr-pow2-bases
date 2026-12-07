module

public import KLBase.StatementCombined
public import KLBase.PartialMain
public import KLGen.Main

/-!
# Proof of the combined statement

* Agreement of definitions: `KLBase/StatementGeneral.lean` restates KL and Martin-Löf
  randomness separately from `KLBase/Statement.lean`; the two versions coincide for every
  alphabet size (`General.klRandom_iff_klRandom`, `General.mlRandom_iff_mlRandom`, proved in
  `KLGen/Agreement.lean`).
* Branch `partial-strategies`: `partialKLRandom_iff_klRandom` (partial and total strategies
  give the same KL randomness, for every alphabet size).
* Branch `general-bases`: `General.generalStatement` (the theorem for total strategies and
  all related bases).
-/

@[expose] public section

namespace KLBase

/-- The KL randomness of `StatementGeneral` is that of `Statement`, for every alphabet size. -/
theorem General.klRandom_iff_klRandom (q : ℕ) (Y : ℕ → Fin q) :
    KLBase.General.KLRandom q Y ↔ KLBase.KLRandom q Y :=
  KLGen.general_klRandom_iff Y

/-- The Martin-Löf randomness of `StatementGeneral` is that of `Statement`, for every alphabet
size (both definitions require `NeZero q`). -/
theorem General.mlRandom_iff_mlRandom (q : ℕ) [NeZero q] (Y : ℕ → Fin q) :
    KLBase.General.MLRandom q Y ↔ KLBase.MLRandom q Y :=
  KLGen.general_mlRandom_iff Y

/-- KL randomness against partial strategies is the KL randomness of `StatementGeneral`. -/
theorem partialKLRandom_iff_general_klRandom (q : ℕ) (Y : ℕ → Fin q) :
    PartialKLRandom q Y ↔ General.KLRandom q Y :=
  (partialKLRandom_iff_klRandom q Y).trans (General.klRandom_iff_klRandom q Y).symm

/-- **Combined theorem**: related bases `r^a`, `r^c` and partial computable strategies. -/
theorem combinedStatement : CombinedStatement := by
  intro r a c hr ha hc
  simp only [partialKLRandom_iff_general_klRandom]
  exact General.generalStatement r a c hr ha hc

end KLBase
