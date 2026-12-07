module

public import Mathlib.Computability.Partrec
public import KLBase.Statement

/-!
# KL randomness against partial computable strategies: the statements

This file imports only Mathlib and `KLBase.Statement`. It defines
Kolmogorov–Loveland randomness over the alphabet `Fin q` for *partial*
computable nonmonotonic strategies, in the convention of Merkle, Miller, Nies,
Reimann and Stephan (Ann. Pure Appl. Logic 138 (2006), Section 2), and states
that it coincides with the total-strategy notion `KLBase.KLRandom`.

* A partial scan rule is a partial computable map (Mathlib's `Partrec`) from
  the digits read so far to the position read next. It never chooses a
  position twice: whenever it halts on a history and on one of its prefixes,
  the two positions differ (the condition `s(w) ∉ dom(w)` of MMNRS).
* A partial strategy has a capital process as in `KLBase.Statement` (a fair
  nonnegative real martingale on histories, initial capital one) together with
  a partial computable map giving rational approximations of the capital: an
  approximation at precision `n`, when it halts, is within `2⁻ⁿ` of the
  capital. A total strategy is the special case where the scan rule and the
  approximations always halt.
* The strategy is defined at a history when the scan rule halts there and the
  bet placed there is determined, i.e. the capital after each of the `q`
  possible next digits is computable (every approximation halts). For `q = 2`
  this is the definedness of the scan rule and of the stake function of MMNRS.
* Run on `Y`, the transcript is undefined as soon as the scan rule diverges. The
  strategy succeeds on `Y` if it is defined at every history along `Y` and its
  capital is unbounded there; in particular it fails on `Y` if it is undefined
  at some history along `Y`.
-/

@[expose] public section

namespace KLBase

/-! ### Partial scan rules -/

/-- A partial computable rule choosing, from the digits read so far, the position to
read next. Whenever it halts on a history and on a proper prefix of it, the two positions
differ, so no position is read twice. -/
structure PartialScanRule (q : ℕ) where
  query : List (Fin q) →. ℕ
  partrec_query : Partrec query
  fresh : ∀ (v : List (Fin q)) (n : ℕ), n < v.length →
    ∀ i ∈ query (v.take n), ∀ j ∈ query v, i ≠ j

namespace PartialScanRule

variable {q : ℕ}

/-- The digits read from `Y` during the first `n` steps of the scan. It is undefined as
soon as the scan rule diverges on the history reached. -/
def transcript (π : PartialScanRule q) (Y : ℕ → Fin q) : ℕ → Part (List (Fin q))
  | 0 => Part.some []
  | n + 1 => (transcript π Y n).bind fun v => (π.query v).map fun i => v ++ [Y i]

end PartialScanRule

/-! ### Partial strategies -/

/-- A partial computable nonmonotonic betting strategy over the alphabet `Fin q`: a partial
scan rule, a capital process, and a partial computable map giving rational approximations
of the capital, within `2⁻ⁿ` at precision `n` whenever they halt. Rationals are coded by
numerator and denominator, as in `ComputableRealCapital`. -/
structure PartialStrategy (q : ℕ) where
  scan : PartialScanRule q
  capital : CapitalProcess q
  approx : List (Fin q) → ℕ →. ℚ
  partrec_approx :
    Partrec fun p : List (Fin q) × ℕ => (approx p.1 p.2).map fun x => (x.num, x.den)
  approx_le : ∀ (v : List (Fin q)) (n : ℕ), ∀ x ∈ approx v n,
    |(x : ℝ) - capital.value v| ≤ (1 / 2 : ℝ) ^ n

namespace PartialStrategy

variable {q : ℕ}

/-- The strategy is defined at the history `v` when the scan rule halts on `v` and the bet
placed at `v` is computable: every approximation of the capital after each possible next
digit halts. -/
def DefinedAt (s : PartialStrategy q) (v : List (Fin q)) : Prop :=
  (s.scan.query v).Dom ∧ ∀ (d : Fin q) (n : ℕ), (s.approx (v ++ [d]) n).Dom

/-- Success: the strategy is defined at every history it reaches along `Y`, and its
capital along the digits actually read is unbounded. -/
def Succeeds (s : PartialStrategy q) (Y : ℕ → Fin q) : Prop :=
  (∀ n, ∃ v ∈ s.scan.transcript Y n, s.DefinedAt v) ∧
    ∀ bound : ℝ, ∃ n, ∃ v ∈ s.scan.transcript Y n, bound < s.capital.value v

end PartialStrategy

/-- Kolmogorov–Loveland randomness against partial computable strategies. -/
def PartialKLRandom (q : ℕ) (Y : ℕ → Fin q) : Prop :=
  ∀ s : PartialStrategy q, ¬s.Succeeds Y

/-! ### The statements -/

/-- **Partial and total strategies give the same KL randomness** over every alphabet with
at least two letters. -/
def PartialTotalStatement : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ Y : ℕ → Fin q, PartialKLRandom q Y ↔ KLRandom q Y

/-- **Milestone**: Merkle's theorem for binary sequences. -/
def BinaryPartialTotalStatement : Prop :=
  ∀ Y : ℕ → Fin 2, PartialKLRandom 2 Y ↔ KLRandom 2 Y

/-- **Main theorem for partial strategies**: for `a, c ≥ 1`, KL randomness against partial
computable strategies in base `2^a` implies it in base `2^c` for every binary sequence
exactly when `a` divides `c`. -/
def MainStatementPartial : Prop :=
  ∀ a c : ℕ, 1 ≤ a → 1 ≤ c →
    ((∀ X : ℕ → Bool, PartialKLRandom (2 ^ a) (baseView a X) →
        PartialKLRandom (2 ^ c) (baseView c X)) ↔ a ∣ c)

end KLBase
