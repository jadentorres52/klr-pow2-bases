module

public import KLBase.StatementPartial
public import KLBase.TotalizeSimulation
public import KLBase.PartialAudit
public import KLBase.Main

/-!
# Partial and total strategies give the same KL randomness

For every alphabet `Fin q`, a sequence is KL random against partial computable
nonmonotonic strategies iff it is KL random against total ones:

* every total strategy is a partial one (`KLBase.PartialAudit`);
* if a partial strategy succeeds on `Y`, one of the two total parity schedulers built
  from codes for it succeeds on `Y` (`KLBase.TotalizeSimulation`).

The main theorem of `KLBase.Main` then holds verbatim for partial strategies.
-/

@[expose] public section

namespace KLBase

/-- KL randomness implies KL randomness against partial strategies. -/
theorem KLRandom.partialKLRandom {q : ℕ} {Y : ℕ → Fin q} (h : KLRandom q Y) :
    PartialKLRandom q Y := by
  intro s hs
  obtain ⟨t, ht⟩ := Totalize.exists_strategy_succeeds hs
  exact h t ht

/-- **Merkle's theorem over `Fin q`.** Partial and total computable nonmonotonic strategies
give the same KL randomness, for every alphabet size. -/
theorem partialKLRandom_iff_klRandom (q : ℕ) (Y : ℕ → Fin q) :
    PartialKLRandom q Y ↔ KLRandom q Y :=
  ⟨PartialKLRandom.klRandom, KLRandom.partialKLRandom⟩

theorem partialTotalStatement : PartialTotalStatement :=
  fun q _ Y => partialKLRandom_iff_klRandom q Y

/-- **Milestone**: Merkle's theorem for binary sequences. -/
theorem binaryPartialTotalStatement : BinaryPartialTotalStatement :=
  fun Y => partialKLRandom_iff_klRandom 2 Y

/-- **Main theorem for partial strategies**: for `a, c ≥ 1`, KL randomness against partial
computable strategies in base `2^a` implies it in base `2^c` for every binary sequence
exactly when `a ∣ c`. -/
theorem mainStatementPartial : MainStatementPartial := by
  intro a c ha hc
  simp only [partialKLRandom_iff_klRandom]
  exact mainStatement a c ha hc

/-- **Audit.** Martin-Löf randomness implies KL randomness against partial strategies
(over every nonempty alphabet), checked here through the equivalence as well. -/
theorem MLRandom.partialKLRandom_of_klRandom {q : ℕ} [NeZero q] {Y : ℕ → Fin q}
    (hY : MLRandom q Y) : PartialKLRandom q Y :=
  (MLRandom.klRandom_of_neZero hY).partialKLRandom

end KLBase
