module

public import KLGen.LM.AffineCodePrefix
public import KLGen.LM.PoolAdviceComputable
public import KLGen.LM.PoolAdviceMeasure
public import Mathlib.Probability.ConditionalProbability

/-!
# Exact rational integration under finitely many affine constraints

The old stage is represented by a finite list of ordinary affine codes. At any
prefix depth covering their widths, conditioning is an exact ratio of two
finite rational sums. The same algorithm works when the codes themselves vary;
in particular it can be used to compare all syndromes of a proposed new block.

The identities include inconsistent constraints (both the conditional measure
and the rational quotient then vanish). Positivity is needed only when the law
is subsequently used as a probability measure.
-/

@[expose] public section

namespace KLGen.StageFiniteProbability

open MeasureTheory ProbabilityTheory SparseSearch Klr.RationalComputability KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

variable (𝔯 𝔭) in
/-- The actual simultaneous event represented by a finite list of codes. -/
def event (cs : List AffineCode.Data) : Set (ℕ → Fin 𝔯) :=
  {X | ∀ c ∈ cs, X ∈ AffineCode.event 𝔯 𝔭 c}

@[simp] theorem event_nil : event 𝔯 𝔭 [] = Set.univ := by ext X; simp [event]

@[simp] theorem event_cons (c : AffineCode.Data) (cs : List AffineCode.Data) :
    event 𝔯 𝔭 (c :: cs) = AffineCode.event 𝔯 𝔭 c ∩ event 𝔯 𝔭 cs := by
  ext X
  simp [event]

theorem measurableSet_event (cs : List AffineCode.Data) : MeasurableSet (event 𝔯 𝔭 cs) := by
  induction cs with
  | nil => simp
  | cons c cs ih => simpa only [event_cons] using (AffineCode.measurableSet_event c).inter ih

variable (𝔯 𝔭) in
/-- The finite-stage law, with all previous affine equations in the header. -/
noncomputable def law (cs : List AffineCode.Data) : Measure (ℕ → Fin 𝔯) :=
  cond (uniformMeasure 𝔯) (event 𝔯 𝔭 cs)

variable (𝔭) in
/-- Check all old equations on one input prefix. -/
def accepts (cs : List AffineCode.Data) (s : List (Fin 𝔯)) : Bool :=
  cs.all (fun c => AffineCode.accepts 𝔭 c s)

theorem computable_accepts : Computable₂ (accepts (𝔯 := 𝔯) 𝔭) := by
  exact Klr.SparseSearch.computable_list_all Computable.fst
    ((AffineCode.computable_accepts (𝔯 := 𝔯) (𝔭 := 𝔭)).comp Computable.snd
      (Computable.snd.comp Computable.fst))

/-- Covering a code's width is enough; extra input bits do not affect its event. -/
theorem accepts_code_inputPrefix (c : AffineCode.Data) (n : ℕ)
    (hn : AffineCode.width c ≤ n) (X : (ℕ → Fin 𝔯)) :
    AffineCode.accepts 𝔭 c (inputPrefix X n) = true ↔ X ∈ AffineCode.event 𝔯 𝔭 c :=
  AffineCode.accepts_inputPrefix_iff hn X

theorem accepts_inputPrefix (cs : List AffineCode.Data) (n : ℕ)
    (hn : ∀ c ∈ cs, AffineCode.width c ≤ n) (X : (ℕ → Fin 𝔯)) :
    accepts 𝔭 cs (inputPrefix X n) = true ↔ X ∈ event 𝔯 𝔭 cs := by
  simp only [accepts, List.all_eq_true, event, Set.mem_ofPred_eq]
  exact forall₂_congr fun c hc => accepts_code_inputPrefix c n (hn c hc) X

variable (𝔭) in
/-- Finite conditional expectation, computed with exact rational arithmetic. -/
def expectation (cs : List AffineCode.Data) (n : ℕ) (f : List (Fin 𝔯) → ℚ) : ℚ :=
  PoolAdvice.average n (fun s => if accepts 𝔭 cs s then f s else 0) /
    PoolAdvice.average n (fun s : List (Fin 𝔯) => if accepts 𝔭 cs s then 1 else 0)

/-- The finite ratio is uniformly computable in the old constraints, depth,
and every additional parameter of a computable rational integrand. -/
theorem computable_expectation {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {n : α → ℕ} {f : α → List (Fin 𝔯) → ℚ}
    (hcs : Computable cs) (hn : Computable n) (hf : Computable₂ f) :
    Computable (fun a => expectation 𝔭 (cs a) (n a) (f a)) := by
  have ha := (computable_accepts (𝔯 := 𝔯) (𝔭 := 𝔭)).comp (hcs.comp Computable.fst) Computable.snd
  have hnum := PoolAdvice.computable_average (f := fun a s =>
    _root_.cond (accepts 𝔭 (cs a) s) (f a s) (0 : ℚ)) hn
    (Computable.cond ha hf (Computable.const (0 : ℚ)))
  have hden := PoolAdvice.computable_average (f := fun a s =>
    _root_.cond (accepts 𝔭 (cs a) s) (1 : ℚ) 0) hn
    (Computable.cond ha (Computable.const (1 : ℚ)) (Computable.const 0))
  exact (primrec_rat_div.to_comp.comp hnum hden).of_eq fun _ => by
    simp only [expectation, Bool.cond_eq_ite]

theorem denominator_eq_measureReal (cs : List AffineCode.Data) (n : ℕ)
    (hn : ∀ c ∈ cs, AffineCode.width c ≤ n) :
    (PoolAdvice.average n (fun s : List (Fin 𝔯) => if accepts 𝔭 cs s then (1 : ℚ) else 0) : ℝ) =
      (uniformMeasure 𝔯).real (event 𝔯 𝔭 cs) := by
  rw [PoolAdvice.average_eq_integral, ← integral_indicator_one (measurableSet_event cs)]
  apply integral_congr_ae
  filter_upwards [] with X
  by_cases hX : X ∈ event 𝔯 𝔭 cs
  · simp [Set.indicator_of_mem hX, (accepts_inputPrefix cs n hn X).mpr hX]
  · simp [Set.indicator_of_notMem hX, mt (accepts_inputPrefix cs n hn X).mp hX]

/-- The executable finite sum is the integral under the actual conditional law. -/
theorem expectation_eq_integral (cs : List AffineCode.Data) (n : ℕ)
    (hn : ∀ c ∈ cs, AffineCode.width c ≤ n) (f : List (Fin 𝔯) → ℚ) :
    (expectation 𝔭 cs n f : ℝ) =
      ∫ X, (f (inputPrefix X n) : ℝ) ∂law 𝔯 𝔭 cs := by
  have hnum :
      (PoolAdvice.average n (fun s => if accepts 𝔭 cs s then f s else 0) : ℝ) =
        ∫ X in event 𝔯 𝔭 cs, (f (inputPrefix X n) : ℝ) ∂(uniformMeasure 𝔯) := by
    rw [PoolAdvice.average_eq_integral, ← integral_indicator (measurableSet_event cs)]
    apply integral_congr_ae
    filter_upwards [] with X
    by_cases hX : X ∈ event 𝔯 𝔭 cs
    · simp [Set.indicator_of_mem hX, (accepts_inputPrefix cs n hn X).mpr hX]
    · simp [Set.indicator_of_notMem hX, mt (accepts_inputPrefix cs n hn X).mp hX]
  rw [expectation, Rat.cast_div, hnum, denominator_eq_measureReal cs n hn]
  simp [law, ProbabilityTheory.cond, integral_smul_measure, measureReal_def, ENNReal.toReal_inv,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

variable (𝔭) in
/-- A Boolean prefix event has an exact rational finite-stage probability. -/
def probability (cs : List AffineCode.Data) (n : ℕ) (p : List (Fin 𝔯) → Bool) : ℚ :=
  expectation 𝔭 cs n (fun s => if p s then 1 else 0)

theorem computable_probability {α : Type*} [Primcodable α]
    {cs : α → List AffineCode.Data} {n : α → ℕ} {p : α → List (Fin 𝔯) → Bool}
    (hcs : Computable cs) (hn : Computable n) (hp : Computable₂ p) :
    Computable (fun a => probability 𝔭 (cs a) (n a) (p a)) := by
  exact (computable_expectation (𝔭 := 𝔭) (f := fun a s => _root_.cond (p a s) (1 : ℚ) 0) hcs hn
    (Computable.cond hp (Computable.const (1 : ℚ)) (Computable.const 0))).of_eq
      fun _ => by simp only [probability, Bool.cond_eq_ite]

theorem probability_eq_measureReal (cs : List AffineCode.Data) (n : ℕ)
    (hn : ∀ c ∈ cs, AffineCode.width c ≤ n) (p : List (Fin 𝔯) → Bool) :
    (probability 𝔭 cs n p : ℝ) =
      (law 𝔯 𝔭 cs).real {X | p (inputPrefix X n) = true} := by
  have hm : Measurable (fun X : (ℕ → Fin 𝔯) => p (inputPrefix X n)) := by
    simpa only [monotoneScan_transcript] using
      DropEvents.measurable_transcript_eval (monotoneScan 𝔯) n p
  have hs : MeasurableSet {X | p (inputPrefix X n) = true} :=
    hm (measurableSet_singleton true)
  rw [probability, expectation_eq_integral cs n hn, ← integral_indicator_one hs]
  apply integral_congr_ae
  filter_upwards [] with X
  by_cases h : p (inputPrefix X n) = true <;> simp [h, Set.indicator]

end KLGen.StageFiniteProbability
