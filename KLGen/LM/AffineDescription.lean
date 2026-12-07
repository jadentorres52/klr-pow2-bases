module

public import KLGen.LM.AffineCodePrefix
public import KLGen.LM.AffineCodeCoverage
public import KLGen.LM.DescriptionBudget
public import Klr.AffineDescription

/-!
# A concrete affine-description Martin-Löf test over `Fin 𝔯`

Plain binary strings are interpreted exactly as in `Klr.AffineDescription`:
as binary numerals encoding a Mathlib partial-recursive program and its
natural input. A halting program's output now decodes to finite affine data
modulo `𝔭`. The verifier, rank threshold and finite prefix checker are total
computable functions, giving a uniformly c.e. description family. A valid
code of rank `k` describes an event of uniform measure `𝔭^(-k) ≤ 2^(-k)`, so
the binary description budget applies unchanged.
-/

@[expose] public section

namespace KLGen.AffineDescription

open MeasureTheory KLBase
open scoped ENNReal

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- Interpret a natural output as affine data; unused encodings decode to zero data. -/
def decodeOutput (n : ℕ) : AffineCode.Data :=
  (Encodable.decode (α := AffineCode.Data) n).getD default

theorem computable_decodeOutput : Computable decodeOutput :=
  Primrec.option_getD_default.to_comp.comp Computable.decode

@[simp] theorem decodeOutput_encode (c : AffineCode.Data) :
    decodeOutput (Encodable.encode c) = c := by
  simp only [decodeOutput, Encodable.encodek, Option.getD_some]

/-- Run the designated partial-recursive code on its designated input and decode the output. -/
def run (p : List Bool) : Part AffineCode.Data :=
  ((Klr.AffineDescription.programCode p).eval (Klr.AffineDescription.programInput p)).map
    decodeOutput

/-- Package a fixed partial-recursive algorithm and a numerical parameter as plain bits. -/
abbrev programFor (e : Nat.Partrec.Code) (n : ℕ) : List Bool :=
  Klr.AffineDescription.programFor e n

@[simp] theorem run_programFor (e : Nat.Partrec.Code) (n : ℕ) :
    run (programFor e n) = (e.eval n).map decodeOutput := by
  simp [run, programFor]

theorem partrec_run : Partrec run := by
  have he := Nat.Partrec.Code.eval_part.comp Klr.AffineDescription.computable_programCode
    Klr.AffineDescription.computable_programInput
  have hd : Computable₂ (fun (_ : List Bool) (n : ℕ) => decodeOutput n) :=
    computable_decodeOutput.comp Computable.snd
  exact he.map hd

/-- Every finite affine code is the output of some plain binary program. -/
theorem exists_program (c : AffineCode.Data) : ∃ p : List Bool, c ∈ run p := by
  refine ⟨programFor Nat.Partrec.Code.id (Encodable.encode c), ?_⟩
  simp

variable (𝔭) in
/-- The wholly finite filter following a successful program evaluation. -/
def check (a : ℕ × List Bool × List (Fin 𝔯)) (c : AffineCode.Data) : Bool :=
  AffineCode.valid 𝔭 c && (decide (2 * a.2.1.length + a.1 + 1 ≤ AffineCode.rank c) &&
    AffineCode.accepts 𝔭 c a.2.2)

theorem check_eq_true (a : ℕ × List Bool × List (Fin 𝔯)) (c : AffineCode.Data) :
    check 𝔭 a c = true ↔ AffineCode.valid 𝔭 c = true ∧
      2 * a.2.1.length + a.1 + 1 ≤ AffineCode.rank c ∧
      AffineCode.accepts 𝔭 c a.2.2 = true := by
  simp [check]

theorem computable_check : Computable₂ (check (𝔯 := 𝔯) 𝔭) := by
  have hd : Computable (fun p : (ℕ × List Bool × List (Fin 𝔯)) × AffineCode.Data => p.2) :=
    Computable.snd
  have hn : Computable (fun p : (ℕ × List Bool × List (Fin 𝔯)) × AffineCode.Data => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hp : Computable (fun p : (ℕ × List Bool × List (Fin 𝔯)) × AffineCode.Data => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hs : Computable (fun p : (ℕ × List Bool × List (Fin 𝔯)) × AffineCode.Data => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hlen := Computable.list_length.comp hp
  have htwice := Primrec.nat_mul.to_comp.comp (Computable.const 2) hlen
  have hbudget := Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp htwice hn) (Computable.const 1)
  have hrank := Primrec.nat_le.decide.to_comp.comp hbudget (AffineCode.computable_rank.comp hd)
  have ha := (AffineCode.computable_accepts (𝔯 := 𝔯) (𝔭 := 𝔭)).comp hd hs
  have hc := Primrec.and.to_comp.comp ((AffineCode.computable_valid (𝔭 := 𝔭)).comp hd)
    (Primrec.and.to_comp.comp hrank ha)
  exact hc.of_eq fun _ => rfl

variable (𝔯 𝔭) in
/-- The affine-description cylinder enumeration. -/
def W (a : ℕ × List Bool × List (Fin 𝔯)) : Prop :=
  ∃ c : AffineCode.Data, c ∈ run a.2.1 ∧ AffineCode.valid 𝔭 c = true ∧
    2 * a.2.1.length + a.1 + 1 ≤ AffineCode.rank c ∧
    AffineCode.accepts 𝔭 c a.2.2 = true

/-- Uniform enumerability follows from actual partial evaluation and the total finite filter. -/
theorem rePred_W : REPred (W 𝔯 𝔭) := by
  let accept (a : ℕ × List Bool × List (Fin 𝔯)) : Part Unit :=
    (run a.2.1).bind fun c => if check 𝔭 a c then Part.some () else Part.none
  have hp : Computable (fun a : ℕ × List Bool × List (Fin 𝔯) => a.2.1) :=
    Computable.fst.comp Computable.snd
  have hfilter : Partrec (fun p : (ℕ × List Bool × List (Fin 𝔯)) × AffineCode.Data =>
      if check 𝔭 p.1 p.2 then Part.some () else Part.none) := by
    have ht : Partrec (fun _ : (ℕ × List Bool × List (Fin 𝔯)) × AffineCode.Data =>
        Part.some ()) := (Computable.const ()).partrec
    have hf : Partrec (fun _ : (ℕ × List Bool × List (Fin 𝔯)) × AffineCode.Data =>
        (Part.none : Part Unit)) := Partrec.none
    have hc := Partrec.cond (c := fun p : (ℕ × List Bool × List (Fin 𝔯)) × AffineCode.Data =>
      check 𝔭 p.1 p.2) (computable_check (𝔯 := 𝔯) (𝔭 := 𝔭)) ht hf
    exact hc.of_eq fun p => by cases check 𝔭 p.1 p.2 <;> rfl
  have he : Partrec accept := (partrec_run.comp hp).bind
    (g := fun a c => if check 𝔭 a c then Part.some () else Part.none) hfilter.to₂
  apply he.dom_re.of_eq
  intro a
  simp only [accept, Part.dom_iff_mem, Part.mem_bind_iff]
  constructor
  · rintro ⟨u, c, hc, hu⟩
    have hcheck : check 𝔭 a c = true := by
      cases hh : check 𝔭 a c <;> simp [hh] at hu ⊢
    exact ⟨c, hc, (check_eq_true a c).mp hcheck⟩
  · rintro ⟨c, hc, hv, hr, hs⟩
    refine ⟨(), c, hc, ?_⟩
    simp [(check_eq_true a c).mpr ⟨hv, hr, hs⟩]

/-- A successful verified program enumerates exactly its affine event at every eligible level. -/
theorem cylinderUnion_W_eq {n : ℕ} {p : List Bool} {c : AffineCode.Data}
    (hc : c ∈ run p) (hv : AffineCode.valid 𝔭 c = true)
    (hr : 2 * p.length + n + 1 ≤ AffineCode.rank c) :
    cylinderUnion (fun s => W 𝔯 𝔭 (n, p, s)) = AffineCode.event 𝔯 𝔭 c := by
  rw [← AffineCode.cylinderUnion_accepts c]
  congr 1
  funext s
  apply propext
  constructor
  · rintro ⟨d, hd, _, _, hs⟩
    have hdc : d = c := Part.mem_unique hd hc
    simpa only [hdc] using hs
  · intro hs
    exact ⟨c, hc, hv, hr, hs⟩

/-- `𝔭^(-k) ≤ 2^(-k)`. -/
theorem inv_prime_pow_le (k : ℕ) : ((𝔭 : ℝ≥0∞)⁻¹) ^ k ≤ (1 / 2 : ℝ≥0∞) ^ k := by
  apply pow_le_pow_left₀ (zero_le')
  rw [one_div]
  apply ENNReal.inv_le_inv.mpr
  exact_mod_cast (Fact.out : 𝔭.Prime).two_le

/-- A valid code of rank at least `k` describes an event of measure at most `2^(-k)`. -/
theorem uniformMeasure_event_le {c : AffineCode.Data} (hv : AffineCode.valid 𝔭 c = true)
    {k : ℕ} (hk : k ≤ AffineCode.rank c) :
    uniformMeasure 𝔯 (AffineCode.event 𝔯 𝔭 c) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
  rw [AffineCode.uniformMeasure_event (Fact.out : 𝔭 ∣ 𝔯) c hv]
  exact (inv_prime_pow_le _).trans (pow_le_pow_of_le_one (by positivity) (by norm_num) hk)

/-- Every program receives its declared plain-description measure budget. -/
theorem per_program_bound (n : ℕ) (p : List Bool) :
    uniformMeasure 𝔯 (cylinderUnion (fun s => W 𝔯 𝔭 (n, p, s))) ≤
      (1 / 2 : ℝ≥0∞) ^ (2 * p.length + n + 1) := by
  classical
  by_cases h : ∃ c : AffineCode.Data, c ∈ run p ∧ AffineCode.valid 𝔭 c = true ∧
      2 * p.length + n + 1 ≤ AffineCode.rank c
  · obtain ⟨c, hc, hv, hr⟩ := h
    rw [cylinderUnion_W_eq hc hv hr]
    exact uniformMeasure_event_le hv hr
  · have hempty : cylinderUnion (fun s => W 𝔯 𝔭 (n, p, s)) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro X ⟨s, ⟨c, hc, hv, hr, _⟩, _⟩
      exact h ⟨c, hc, hv, hr⟩
    rw [hempty, measure_empty]
    positivity

theorem event_subset_level {n : ℕ} {p : List Bool} {c : AffineCode.Data}
    (hc : c ∈ run p) (hv : AffineCode.valid 𝔭 c = true)
    (hr : 2 * p.length + n + 1 ≤ AffineCode.rank c) :
    AffineCode.event 𝔯 𝔭 c ⊆ descriptionLevel (W 𝔯 𝔭) n := by
  rw [← cylinderUnion_W_eq hc hv hr]
  exact Set.subset_iUnion (fun p : List Bool => cylinderUnion (fun s => W 𝔯 𝔭 (n, p, s))) p

/-- Short verified descriptions at every level witness failure of Martin-Löf randomness. -/
theorem not_mlRandom_of_programs {X : ℕ → Fin 𝔯}
    (hX : ∀ n, ∃ (p : List Bool) (c : AffineCode.Data), c ∈ run p ∧
      AffineCode.valid 𝔭 c = true ∧ 2 * p.length + n + 1 ≤ AffineCode.rank c ∧
      X ∈ AffineCode.event 𝔯 𝔭 c) : ¬MLRandom 𝔯 X := by
  apply not_mlRandom_of_descriptions (rePred_W (𝔯 := 𝔯) (𝔭 := 𝔭)) per_program_bound
  intro n
  obtain ⟨p, c, hc, hv, hr, hmem⟩ := hX n
  exact ⟨p, by rwa [cylinderUnion_W_eq hc hv hr]⟩

end KLGen.AffineDescription
