module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Computability.RE
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-!
# Base dependence of Kolmogorov–Loveland randomness for related bases: the statement

This file imports only Mathlib. It fixes every definition used by the general
theorem (all pairs of multiplicatively dependent bases) and states it, together
with the base-9/base-27 milestone, as propositions. The proofs live in `KLGen`.

* `baseView r a X` is the base-`r^a` expansion of the base-`r` sequence
  `X : ℕ → Fin r`: digit `n` is the number written by the base-`r` digits
  `a*n, …, a*n+a-1` of `X`, most significant digit first (so it is the
  base-`r^a` expansion of the real `Σ X i r^-(i+1)`).
* `KLRandom q Y` is Kolmogorov–Loveland randomness of `Y : ℕ → Fin q` for the
  alphabet `Fin q`: no total computable nonmonotonic strategy succeeds on `Y`.
  A strategy reads whole digits, in an adaptively chosen order, never reading a
  position twice; before each read it bets fairly over the `q` possible digits,
  with a nonnegative real capital process that is uniformly computable. Success
  means unbounded capital.
* `MLRandom q Y` is Martin-Löf randomness for the uniform product measure on
  `ℕ → Fin q`, with uniformly c.e. tests of measure at most `2⁻ⁿ`.

The definitions of `KLRandom` and `MLRandom` are verbatim copies of those in
`KLBase/Statement.lean` (this file may import only Mathlib); their agreement,
and the agreement of `baseView 2 a` with the binary `KLBase.baseView a`, are
proved in `KLGen/Agreement.lean`.

Computability always means Mathlib's `Computable`/`REPred`.
-/

@[expose] public section

namespace KLBase.General

open MeasureTheory
open scoped ENNReal

/-! ### Base-`r^a` digits of a base-`r` sequence -/

/-- The number written by a list of base-`r` digits, the first digit being the
most significant. -/
def digitsVal (r : ℕ) : List (Fin r) → ℕ
  | [] => 0
  | d :: l => d.val * r ^ l.length + digitsVal r l

theorem digitsVal_lt (r : ℕ) (l : List (Fin r)) : digitsVal r l < r ^ l.length := by
  induction l with
  | nil => simp [digitsVal]
  | cons d l ih =>
    simp only [digitsVal, List.length_cons, pow_succ]
    have hd : d.val + 1 ≤ r := d.isLt
    calc d.val * r ^ l.length + digitsVal r l
        < d.val * r ^ l.length + r ^ l.length := by omega
      _ = (d.val + 1) * r ^ l.length := by ring
      _ ≤ r * r ^ l.length := Nat.mul_le_mul_right _ hd
      _ = r ^ l.length * r := by ring

/-- The base-`r^a` view of a base-`r` sequence: digit `n` is the number written
by the digits `a*n, …, a*n + a - 1` of `X`, most significant digit first. -/
def baseView (r a : ℕ) (X : ℕ → Fin r) : ℕ → Fin (r ^ a) := fun n =>
  ⟨digitsVal r ((List.range a).map fun j => X (a * n + j)), by
    simpa using digitsVal_lt r ((List.range a).map fun j => X (a * n + j))⟩

/-! ### Kolmogorov–Loveland randomness over the alphabet `Fin q` -/

/-- Uniform computability of a real-valued function on finite digit histories:
one computable function gives rational approximations at every history and
precision `n`, with error at most `2⁻ⁿ`. Rationals are coded canonically by
numerator and denominator. -/
def ComputableRealCapital {q : ℕ} (d : List (Fin q) → ℝ) : Prop :=
  ∃ r : List (Fin q) → ℕ → ℚ,
    Computable (fun p : List (Fin q) × ℕ => ((r p.1 p.2).num, (r p.1 p.2).den)) ∧
    ∀ v n, |(r v n : ℝ) - d v| ≤ (1 / 2 : ℝ) ^ n

/-- A total computable rule choosing, from the digits read so far, the position
to read next. It never chooses a position twice, on every possible history. -/
structure ScanRule (q : ℕ) where
  query : List (Fin q) → ℕ
  computable_query : Computable query
  fresh : ∀ (v : List (Fin q)) (n : ℕ), n < v.length → query (v.take n) ≠ query v

namespace ScanRule

variable {q : ℕ}

/-- The digits read from `Y` during the first `n` steps of the scan. -/
def transcript (π : ScanRule q) (Y : ℕ → Fin q) : ℕ → List (Fin q)
  | 0 => []
  | n + 1 => transcript π Y n ++ [Y (π.query (transcript π Y n))]

end ScanRule

/-- A nonnegative capital process with initial capital one which is fair for
the alphabet `Fin q`: the current capital is the average of the `q` possible
capitals after the next digit. -/
structure CapitalProcess (q : ℕ) where
  value : List (Fin q) → ℝ
  initial : value [] = 1
  nonneg : ∀ v, 0 ≤ value v
  fair : ∀ v, ∑ d : Fin q, value (v ++ [d]) = q * value v

/-- A total computable nonmonotonic betting strategy over the alphabet `Fin q`. -/
structure Strategy (q : ℕ) where
  scan : ScanRule q
  capital : CapitalProcess q
  computable_capital : ComputableRealCapital capital.value

/-- Success means unbounded capital along the digits actually read. -/
def Strategy.Succeeds {q : ℕ} (s : Strategy q) (Y : ℕ → Fin q) : Prop :=
  ∀ bound : ℝ, ∃ n, bound < s.capital.value (s.scan.transcript Y n)

/-- Kolmogorov–Loveland randomness of a sequence of digits from `Fin q`. -/
def KLRandom (q : ℕ) (Y : ℕ → Fin q) : Prop :=
  ∀ s : Strategy q, ¬s.Succeeds Y

/-! ### Martin-Löf randomness over the alphabet `Fin q` -/

/-- The sequences extending a finite list of digits. -/
def cylinder {q : ℕ} (v : List (Fin q)) : Set (ℕ → Fin q) :=
  {Y | ∀ (i : ℕ) (hi : i < v.length), Y i = v[i]}

/-- The uniform probability measure on one digit. -/
noncomputable def digitMeasure (q : ℕ) : Measure (Fin q) :=
  (q : ℝ≥0∞)⁻¹ • Measure.count

instance digitMeasure.isProbabilityMeasure (q : ℕ) [NeZero q] :
    IsProbabilityMeasure (digitMeasure q) := by
  constructor
  have hq : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [digitMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, smul_eq_mul, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel hq (ENNReal.natCast_ne_top q)

/-- Independent uniformly distributed digits. -/
noncomputable def uniformMeasure (q : ℕ) [NeZero q] : Measure (ℕ → Fin q) :=
  Measure.infinitePi fun _ : ℕ => digitMeasure q

/-- A uniformly effectively open sequence of classes: one c.e. predicate
enumerates the generating cylinders of every level. -/
def IsUniformlyEffectivelyOpen {q : ℕ} (U : ℕ → Set (ℕ → Fin q)) : Prop :=
  ∃ W : ℕ × List (Fin q) → Prop, REPred W ∧
    ∀ n, U n = {Y | ∃ v, W (n, v) ∧ Y ∈ cylinder v}

/-- Martin-Löf randomness for the uniform measure on `ℕ → Fin q`. -/
def MLRandom (q : ℕ) [NeZero q] (Y : ℕ → Fin q) : Prop :=
  ∀ U : ℕ → Set (ℕ → Fin q), IsUniformlyEffectivelyOpen U →
    (∀ n, uniformMeasure q (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n) → ∃ n, Y ∉ U n

/-! ### The statements -/

/-- **General theorem** (Kjos-Hanssen's Question 11.9 for multiplicatively
dependent bases): for `r ≥ 2` and `a, c ≥ 1`, KL randomness of the base-`r^a`
view implies KL randomness of the base-`r^c` view for every base-`r` sequence
exactly when `a` divides `c`. Any two multiplicatively dependent bases are
`r^a` and `r^c` for some `r`. -/
def GeneralStatement : Prop :=
  ∀ r a c : ℕ, 2 ≤ r → 1 ≤ a → 1 ≤ c →
    ((∀ X : ℕ → Fin r, KLRandom (r ^ a) (baseView r a X) →
        KLRandom (r ^ c) (baseView r c X)) ↔ a ∣ c)

/-- **Milestone**: bases 9 and 27 are incomparable for KL randomness. -/
def MilestoneStatement : Prop :=
  (∃ X : ℕ → Fin 3, KLRandom 9 (baseView 3 2 X) ∧ ¬KLRandom 27 (baseView 3 3 X)) ∧
    (∃ X : ℕ → Fin 3, KLRandom 27 (baseView 3 3 X) ∧ ¬KLRandom 9 (baseView 3 2 X))

end KLBase.General
