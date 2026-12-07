module

public import KLBase.StatementPartial
public import KLBase.Audit
public import KLBase.PartialVille

/-!
# Sanity checks on the definitions of `KLBase.StatementPartial`

* Every total strategy is a partial strategy, with the same transcripts, capital and
  success set (`Strategy.toPartial`, `Strategy.toPartial_succeeds_iff`); hence KL
  randomness against partial strategies implies KL randomness.
* Computable sequences are not KL random against partial strategies, over any alphabet
  with at least two letters.
* Martin-Löf random sequences are KL random against partial strategies, over every
  nonempty alphabet (`MLRandom.partialKLRandom`, proved directly in
  `KLBase.PartialVille`, without the totalization theorem).
* For computable `Y` over at least two letters, a partial strategy whose scan rule
  diverges on some history (so it is not the partial version of a total strategy)
  succeeds on `Y` (`exists_partialStrategy_not_total`).
-/

@[expose] public section

namespace KLBase

variable {q : ℕ}

/-! ### Total strategies are partial strategies -/

/-- A total scan rule, as a partial one. -/
def ScanRule.toPartial (π : ScanRule q) : PartialScanRule q where
  query v := Part.some (π.query v)
  partrec_query := π.computable_query
  fresh v n hn i hi j hj := by
    rw [Part.mem_some_iff] at hi hj
    subst hi
    subst hj
    exact π.fresh v n hn

theorem ScanRule.toPartial_transcript (π : ScanRule q) (Y : ℕ → Fin q) (n : ℕ) :
    π.toPartial.transcript Y n = Part.some (π.transcript Y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PartialScanRule.transcript_succ, ih, Part.bind_some]
    simp [ScanRule.toPartial, Part.map_some]

/-- A total strategy, as a partial one: the approximations are the total computable ones
chosen from `computable_capital`. -/
noncomputable def Strategy.toPartial (s : Strategy q) : PartialStrategy q where
  scan := s.scan.toPartial
  capital := s.capital
  approx v n := Part.some (Classical.choose s.computable_capital v n)
  partrec_approx := (Classical.choose_spec s.computable_capital).1.partrec.of_eq fun _ =>
    (Part.map_some _ _).symm
  approx_le v n x hx := by
    rw [Part.mem_some_iff] at hx
    subst hx
    exact (Classical.choose_spec s.computable_capital).2 v n

theorem Strategy.toPartial_definedAt (s : Strategy q) (v : List (Fin q)) :
    s.toPartial.DefinedAt v :=
  ⟨trivial, fun _ _ => trivial⟩

/-- **Audit.** A total strategy and its partial version succeed on the same sequences. -/
theorem Strategy.toPartial_succeeds_iff (s : Strategy q) (Y : ℕ → Fin q) :
    s.toPartial.Succeeds Y ↔ s.Succeeds Y := by
  have hmem : ∀ n v, v ∈ s.toPartial.scan.transcript Y n ↔ v = s.scan.transcript Y n := by
    intro n v
    change v ∈ s.scan.toPartial.transcript Y n ↔ _
    rw [ScanRule.toPartial_transcript, Part.mem_some_iff]
  constructor
  · rintro ⟨-, h⟩ bound
    obtain ⟨n, v, hv, hb⟩ := h bound
    rw [hmem] at hv
    subst hv
    exact ⟨n, hb⟩
  · intro h
    refine ⟨fun n => ⟨s.scan.transcript Y n, (hmem n _).mpr rfl, s.toPartial_definedAt _⟩,
      fun bound => ?_⟩
    obtain ⟨n, hn⟩ := h bound
    exact ⟨n, s.scan.transcript Y n, (hmem n _).mpr rfl, hn⟩

/-- KL randomness against partial strategies implies KL randomness. -/
theorem PartialKLRandom.klRandom {Y : ℕ → Fin q} (h : PartialKLRandom q Y) : KLRandom q Y :=
  fun s hs => h s.toPartial ((s.toPartial_succeeds_iff Y).mpr hs)

/-! ### Computable sequences -/

/-- **Audit.** No computable sequence is KL random against partial strategies, over an
alphabet with at least two letters. -/
theorem not_partialKLRandom_of_computable (hq : 2 ≤ q) {Y : ℕ → Fin q} (hY : Computable Y) :
    ¬PartialKLRandom q Y :=
  fun h => not_klRandom_of_computable hq hY h.klRandom

/-! ### A genuinely partial strategy -/

/-- Read the digits in order while they agree with `Y`; diverge as soon as they disagree. -/
def predictQuery (Y : ℕ → Fin q) (v : List (Fin q)) : Option ℕ :=
  if v = (List.range v.length).map Y then some v.length else none

theorem computable_predictQuery {Y : ℕ → Fin q} (hY : Computable Y) :
    Computable (predictQuery Y) := by
  have hpre : Computable (fun v : List (Fin q) => (List.range v.length).map Y) :=
    Selection.computable_range_map Computable.list_length (hY.comp Computable.snd).to₂
  have he : Computable (fun v : List (Fin q) => decide (v = (List.range v.length).map Y)) :=
    Primrec.eq.decide.to_comp.comp Computable.id hpre
  exact (Computable.cond he (Computable.option_some.comp Computable.list_length)
    (Computable.const none)).of_eq fun v => by
      unfold predictQuery
      by_cases h : v = (List.range v.length).map Y
      · rw [ite_eq_left h, decide_eq_true h]
        rfl
      · rw [ite_eq_right h, decide_eq_false h]
        rfl

/-- The partial scan rule that follows `Y` and diverges off it. -/
def predictScan {Y : ℕ → Fin q} (hY : Computable Y) : PartialScanRule q where
  query v := predictQuery Y v
  partrec_query := Computable.ofOption (computable_predictQuery hY)
  fresh v n hn i hi j hj := by
    have hi' : i = (v.take n).length := by
      unfold predictQuery at hi
      split at hi
      · simpa using hi
      · simp at hi
    have hj' : j = v.length := by
      unfold predictQuery at hj
      split at hj
      · simpa using hj
      · simp at hj
    rw [hi', hj', List.length_take, Nat.min_eq_left hn.le]
    exact hn.ne

theorem predictScan_transcript {Y : ℕ → Fin q} (hY : Computable Y) (n : ℕ) :
    (predictScan hY).transcript Y n = Part.some ((List.range n).map Y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PartialScanRule.transcript_succ, ih, Part.bind_some]
    have hq : (predictScan hY).query ((List.range n).map Y) = Part.some n := by
      change ((predictQuery Y ((List.range n).map Y) : Option ℕ) : Part ℕ) = _
      unfold predictQuery
      rw [ite_eq_left (by simp)]
      simp
    rw [hq, Part.map_some]
    simp [List.range_succ]

/-- **Audit.** For a computable `Y` over at least two letters there is a partial strategy
that succeeds on `Y` although its scan rule diverges on some history. -/
theorem exists_partialStrategy_not_total (hq : 2 ≤ q) {Y : ℕ → Fin q} (hY : Computable Y) :
    ∃ s : PartialStrategy q, s.Succeeds Y ∧ ∃ v, ¬(s.scan.query v).Dom := by
  let d : CapitalProcess q :=
    { value := fun v => (predictValue Y v : ℝ)
      initial := by simp [predictValue]
      nonneg := fun v => by
        unfold predictValue
        split_ifs <;> positivity
      fair := fun v => by
        have := predictValue_fair Y v
        exact_mod_cast this }
  let s : PartialStrategy q :=
    { scan := predictScan hY
      capital := d
      approx := fun v _ => Part.some (predictValue Y v)
      partrec_approx := (Klr.RationalComputability.primrec_rat_numDen.to_comp.comp
          ((computable_predictValue hY).comp Computable.fst)).partrec.of_eq fun _ =>
        (Part.map_some _ _).symm
      approx_le := fun v n x hx => by
        rw [Part.mem_some_iff] at hx
        subst hx
        simp [d] }
  refine ⟨s, ⟨fun n => ⟨(List.range n).map Y, ?_, ?_, fun _ _ => trivial⟩, fun bound => ?_⟩, ?_⟩
  · rw [predictScan_transcript hY n]
    exact Part.mem_some _
  · change (((predictQuery Y ((List.range n).map Y) : Option ℕ) : Part ℕ)).Dom
    unfold predictQuery
    rw [ite_eq_left (by simp)]
    trivial
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt bound (show (1 : ℝ) < q by exact_mod_cast hq)
    refine ⟨n, (List.range n).map Y, by rw [predictScan_transcript hY n]; exact Part.mem_some _,
      ?_⟩
    change bound < (predictValue Y ((List.range n).map Y) : ℝ)
    have hp : predictValue Y ((List.range n).map Y) = (q : ℚ) ^ n := by
      unfold predictValue
      rw [ite_eq_left (by simp)]
      simp
    rw [hp]
    exact_mod_cast hn
  · -- the history consisting of one wrong digit
    let e : Fin q := if Y 0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have he : e ≠ Y 0 := by
      simp only [e]
      split <;> rename_i h
      · rw [h]
        simp [Fin.ext_iff]
      · exact fun h' => h h'.symm
    refine ⟨[e], ?_⟩
    change ¬(((predictQuery Y [e] : Option ℕ) : Part ℕ)).Dom
    unfold predictQuery
    rw [ite_eq_right (by simpa using he)]
    exact fun h => h

end KLBase
