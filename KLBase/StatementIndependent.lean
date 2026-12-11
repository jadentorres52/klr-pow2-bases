module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Computability.RE
public import Mathlib.Computability.Partrec
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic

/-!
# KL randomness of reals in multiplicatively independent bases: the statement

This file imports only Mathlib. It fixes every definition used by the results on independent
bases and states them as propositions. The proofs live in `KLIndep` (`KLIndep/Main.lean`).

* `expansion b x` is the base-`b` expansion of the real `x`: digit `n` (counting from `0`) is
  `⌊b^(n+1) x⌋₊ mod b`. For `x ∈ [0,1)` this is the expansion that does not end in an infinite
  run of the top digit `b - 1`; in particular a `b`-adic rational gets its terminating
  expansion. (For `x ≥ 1` it is the expansion of the fractional part; for `x < 0` all digits are
  `0`.)
* `KLReal b x`, `PartialKLReal b x`, `MLReal b x`: the base-`b` expansion of `x` is
  Kolmogorov–Loveland random (total strategies), Kolmogorov–Loveland random (partial
  strategies), Martin-Löf random, for the alphabet `Fin b`.
* `KLRandom`, `MLRandom`, `baseView` and their auxiliary definitions are verbatim copies of
  those in `KLBase/StatementGeneral.lean`; `PartialKLRandom` and its auxiliary definitions are
  verbatim copies of those in `KLBase/StatementPartial.lean` (this file may import only
  Mathlib). Their agreement with the originals is proved in `KLIndep/Agreement.lean`.
* `ComputableReal x`: one computable sequence of rationals approximates `x` within `2⁻ⁿ`.

The main statement (`IndependentStatement`) is that KL randomness of reals in bases 2 and 3 is
incomparable, for total strategies and for partial strategies. The audit statements check the
definitions: computable reals are KL random in no base, ML randomness of reals does not depend
on the base, ML randomness implies KL randomness in every base, base-`b^k` expansions are
`baseView`s of base-`b` expansions, and partial and total strategies agree for reals. The free
corollary of Kjos-Hanssen's Corollary 1.3 is stated in both forms.

Computability always means Mathlib's `Computable`/`REPred`.
-/

@[expose] public section

namespace KLBase.Independent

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

/-! ### Kolmogorov–Loveland randomness against partial computable strategies -/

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

/-! ### Reals -/

/-- The base-`b` expansion of a real `x`: digit `n` (counting from `0`) is `⌊b^(n+1) x⌋₊ mod b`.
For `x ∈ [0,1)` it does not end in an infinite run of `b - 1`s: `b`-adic rationals get their
terminating expansion. -/
noncomputable def expansion (b : ℕ) [NeZero b] (x : ℝ) : ℕ → Fin b :=
  fun n => ⟨⌊(b : ℝ) ^ (n + 1) * x⌋₊ % b, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne b))⟩

/-- A real is KL random in base `b` if its base-`b` expansion is (total strategies). -/
def KLReal (b : ℕ) [NeZero b] (x : ℝ) : Prop := KLRandom b (expansion b x)

/-- A real is KL random in base `b` against partial strategies if its base-`b` expansion is. -/
def PartialKLReal (b : ℕ) [NeZero b] (x : ℝ) : Prop := PartialKLRandom b (expansion b x)

/-- A real is Martin-Löf random in base `b` if its base-`b` expansion is. -/
def MLReal (b : ℕ) [NeZero b] (x : ℝ) : Prop := MLRandom b (expansion b x)

/-- A computable real: one computable sequence of rationals approximates it within `2⁻ⁿ` at
index `n`. Rationals are coded by numerator and denominator. -/
def ComputableReal (x : ℝ) : Prop :=
  ∃ r : ℕ → ℚ, Computable (fun n => ((r n).num, (r n).den)) ∧
    ∀ n, |(r n : ℝ) - x| ≤ (1 / 2 : ℝ) ^ n

/-! ### The main statement -/

/-- **Main theorem**: KL randomness of reals in the multiplicatively independent bases 2 and 3
is incomparable. Some real in `[0,1)` is KL random in base 2 and not in base 3, and some real in
`[0,1)` is KL random in base 3 and not in base 2. -/
def IndependentStatement : Prop :=
  (∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 2 x ∧ ¬KLReal 3 x) ∧
    (∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 3 x ∧ ¬KLReal 2 x)

/-- The main theorem for KL randomness against partial computable strategies. -/
def IndependentStatementPartial : Prop :=
  (∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ PartialKLReal 2 x ∧ ¬PartialKLReal 3 x) ∧
    (∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ PartialKLReal 3 x ∧ ¬PartialKLReal 2 x)

/-! ### The free corollary -/

/-- **Free corollary, general form**: for `r ≥ 2` and `a ∤ c`, no base `s` satisfies both
"KL random in base `r^a` implies KL random in base `s`" and "KL random in base `s` implies KL
random in base `r^c`", for reals in `[0,1)`. -/
def FreeCorollaryStatement : Prop :=
  ∀ (r : ℕ) [NeZero r] (a c : ℕ), 2 ≤ r → 1 ≤ a → 1 ≤ c → ¬a ∣ c → ∀ (s : ℕ) [NeZero s],
    ¬((∀ x : ℝ, 0 ≤ x → x < 1 → KLReal (r ^ a) x → KLReal s x) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → KLReal s x → KLReal (r ^ c) x))

/-- **Free corollary, bases 4 and 2**: no base `s` satisfies both "base 4 implies base `s`" and
"base `s` implies base 2". With `s = 3`: base 4 does not imply base 3, or base 3 does not imply
base 2. -/
def FreeCorollaryFourTwoStatement : Prop :=
  ∀ (s : ℕ) [NeZero s],
    ¬((∀ x : ℝ, 0 ≤ x → x < 1 → KLReal 4 x → KLReal s x) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 → KLReal s x → KLReal 2 x))

/-! ### Audit statements -/

/-- **Audit**: computable reals are KL random in no base. -/
def ComputableNotKLStatement : Prop :=
  ∀ (b : ℕ) [NeZero b], 2 ≤ b → ∀ x : ℝ, ComputableReal x → ¬KLReal b x

/-- **Audit**: Martin-Löf randomness of reals does not depend on the base. -/
def MLBaseInvariantStatement : Prop :=
  ∀ (b c : ℕ) [NeZero b] [NeZero c], 2 ≤ b → 2 ≤ c → ∀ x : ℝ, MLReal b x ↔ MLReal c x

/-- **Audit**: Martin-Löf randomness implies KL randomness, in every base. -/
def MLImpliesKLStatement : Prop :=
  ∀ (b : ℕ) [NeZero b], ∀ x : ℝ, MLReal b x → KLReal b x

/-- **Audit**: the base-`b^k` expansion of a real is the `baseView` of its base-`b`
expansion. -/
def ExpansionBaseViewStatement : Prop :=
  ∀ (b : ℕ) [NeZero b] (k : ℕ) (x : ℝ), expansion (b ^ k) x = baseView b k (expansion b x)

/-- **Audit**: partial and total strategies give the same KL randomness of reals. -/
def PartialTotalRealStatement : Prop :=
  ∀ (b : ℕ) [NeZero b], 2 ≤ b → ∀ x : ℝ, PartialKLReal b x ↔ KLReal b x

/-- **Audit**: Martin-Löf random reals exist, and the ones in `[0,1)` are random in every
base at once. -/
def MLRealExistsStatement : Prop :=
  ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ ∀ (b : ℕ) [NeZero b], 2 ≤ b → MLReal b x

end KLBase.Independent
