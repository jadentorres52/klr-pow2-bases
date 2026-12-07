module

public import KLGen.Prefix

/-!
# Programs for effectively open classes over `Fin r`, and bounded simulation

A single partial-recursive program enumerating pairs `(n, s)` describes a
uniformly effectively open sequence of classes. Bounded simulation of the
program gives finite-prefix events that exhaust each class. A Martin-Löf test
over `Fin r` is one such program with the usual measure bounds.
-/

@[expose] public section

namespace KLGen

open KLBase MeasureTheory
open scoped ENNReal

variable {r : ℕ}

/-- The uniformly effectively open sequence enumerated by a single program. -/
def programOpen (c : Nat.Partrec.Code) (n : ℕ) : Set (ℕ → Fin r) :=
  cylinderUnion (fun s : List (Fin r) => Klr.programAccepts c (n, s))

theorem programOpen_uniform (c : Nat.Partrec.Code) :
    IsUniformlyEffectivelyOpen (programOpen (r := r) c) :=
  ⟨Klr.programAccepts c, Klr.programAccepts_re c, fun _ => rfl⟩

theorem isUniformlyEffectivelyOpen_iff_exists_program (U : ℕ → Set (ℕ → Fin r)) :
    IsUniformlyEffectivelyOpen U ↔ ∃ c : Nat.Partrec.Code, ∀ n, U n = programOpen c n := by
  constructor
  · rintro ⟨W, hW, hU⟩
    obtain ⟨c, hc⟩ := Klr.exists_programAccepts hW
    refine ⟨c, fun n => ?_⟩
    rw [hU n]
    ext Y
    simp only [programOpen, cylinderUnion, Set.mem_setOf_eq, hc]
  · rintro ⟨c, hU⟩
    exact ⟨Klr.programAccepts c, Klr.programAccepts_re c, hU⟩

theorem measurableSet_programOpen (c : Nat.Partrec.Code) (n : ℕ) :
    MeasurableSet (programOpen (r := r) c n) :=
  measurableSet_cylinderUnion _

/-! ### Bounded simulation -/

/-- Check all prefixes of length at most the simulation budget. -/
def accepts (c : Nat.Partrec.Code) (n t : ℕ) (s : List (Fin r)) : Bool :=
  (List.range (t + 1)).any fun k =>
    (c.evaln t (Encodable.encode (n, s.take k))).isSome

theorem accepts_iff (c : Nat.Partrec.Code) (n t : ℕ) (s : List (Fin r)) :
    accepts c n t s = true ↔
      ∃ k ≤ t, ∃ a, c.evaln t (Encodable.encode (n, s.take k)) = some a := by
  simp only [accepts, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨k, hk, h⟩
    cases he : c.evaln t (Encodable.encode (n, s.take k)) with
    | none => rw [he] at h; cases h
    | some a => exact ⟨k, by omega, a, he⟩
  · rintro ⟨k, hk, a, ha⟩
    refine ⟨k, by omega, ?_⟩
    rw [ha]
    rfl

theorem accepts_take (c : Nat.Partrec.Code) (n t : ℕ) (s : List (Fin r)) :
    accepts c n t (s.take t) = accepts c n t s := by
  rw [Bool.eq_iff_iff, accepts_iff, accepts_iff]
  constructor <;> rintro ⟨k, hk, a, ha⟩ <;> refine ⟨k, hk, a, ?_⟩
  · simpa only [List.take_take, Nat.min_eq_left hk] using ha
  · simpa only [List.take_take, Nat.min_eq_left hk] using ha

theorem accepts_prefix (c : Nat.Partrec.Code) (n t d : ℕ) (hd : t ≤ d) (Y : ℕ → Fin r) :
    accepts c n t (inputPrefix Y d) = accepts c n t (inputPrefix Y t) := by
  rw [← accepts_take c n t, inputPrefix_take Y hd]

/-- The event discovered by time `t`, with all its cylinders truncated at depth `t`. -/
def event (c : Nat.Partrec.Code) (n t : ℕ) : Set (ℕ → Fin r) :=
  {Y | accepts c n t (inputPrefix Y t) = true}

theorem measurableSet_event (c : Nat.Partrec.Code) (n t : ℕ) :
    MeasurableSet (event (r := r) c n t) :=
  measurableSet_prefix_event (fun s => accepts c n t s = true) t

theorem event_subset (c : Nat.Partrec.Code) (n t : ℕ) :
    event (r := r) c n t ⊆ programOpen c n := by
  intro Y hY
  obtain ⟨k, hk, a, ha⟩ := (accepts_iff _ _ _ _).mp hY
  refine ⟨(inputPrefix Y t).take k, ?_, ?_⟩
  · exact Part.dom_iff_mem.mpr ⟨a, Nat.Partrec.Code.evaln_sound ha⟩
  · rw [inputPrefix_take Y hk]
    exact mem_cylinder_inputPrefix Y k

theorem event_mono (c : Nat.Partrec.Code) (n : ℕ) {s t : ℕ} (hst : s ≤ t) :
    event (r := r) c n s ⊆ event c n t := by
  intro Y hY
  obtain ⟨k, hk, a, ha⟩ := (accepts_iff _ _ _ _).mp hY
  apply (accepts_iff _ _ _ _).mpr
  refine ⟨k, hk.trans hst, a, ?_⟩
  rw [inputPrefix_take Y hk] at ha
  rw [inputPrefix_take Y (hk.trans hst)]
  exact Nat.Partrec.Code.evaln_mono hst ha

theorem mem_programOpen_iff (c : Nat.Partrec.Code) (n : ℕ) (Y : ℕ → Fin r) :
    Y ∈ programOpen c n ↔ ∃ t, Y ∈ event c n t := by
  constructor
  · rintro ⟨s, hs, hY⟩
    obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp hs
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp ha
    refine ⟨max t s.length, (accepts_iff _ _ _ _).mpr ?_⟩
    refine ⟨s.length, Nat.le_max_right _ _, a, ?_⟩
    rw [inputPrefix_take Y (Nat.le_max_right _ _),
      (inputPrefix_eq_iff_mem_cylinder Y s.length s rfl).mpr hY]
    exact Nat.Partrec.Code.evaln_mono (Nat.le_max_left _ _) ht
  · rintro ⟨t, ht⟩
    exact event_subset c n t ht

theorem primrec_accepts :
    Primrec (fun p : (Nat.Partrec.Code × (ℕ × ℕ)) × List (Fin r) =>
      accepts p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let α := (Nat.Partrec.Code × (ℕ × ℕ)) × List (Fin r)
  have hc : Primrec (fun p : α × ℕ => p.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec (fun p : α × ℕ => p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have ht : Primrec (fun p : α × ℕ => p.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hs : Primrec (fun p : α × ℕ => p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hp := Primrec.list_take.comp Primrec.snd hs
  have he := Nat.Partrec.Code.primrec_evaln.comp
    ((ht.pair hc).pair (Primrec.encode.comp (hn.pair hp)))
  have hb := Primrec.option_isSome.comp he
  exact Primrec.list_any
    (Primrec.list_range.comp (Primrec.succ.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) hb.to₂

theorem computable_accepts :
    Computable (fun p : (Nat.Partrec.Code × (ℕ × ℕ)) × List (Fin r) =>
      accepts p.1.1 p.1.2.1 p.1.2.2 p.2) := primrec_accepts.to_comp

/-! ### Martin-Löf tests over `Fin r` -/

variable [NeZero r]

/-- A Martin-Löf test over `Fin r`: one program enumerating all its levels. -/
structure MLTest (r : ℕ) [NeZero r] where
  code : Nat.Partrec.Code
  measure_le : ∀ n, uniformMeasure r (programOpen code n) ≤ (1 / 2 : ℝ≥0∞) ^ n

/-- The `n`th open level of a test. -/
def MLTest.level (T : MLTest r) (n : ℕ) : Set (ℕ → Fin r) := programOpen T.code n

/-- A sequence fails a test if it lies in every level. -/
def MLTest.Fails (T : MLTest r) (Y : ℕ → Fin r) : Prop := ∀ n, Y ∈ T.level n

theorem MLTest.exists_of_uniform {U : ℕ → Set (ℕ → Fin r)} (hU : IsUniformlyEffectivelyOpen U)
    (hbound : ∀ n, uniformMeasure r (U n) ≤ (1 / 2 : ℝ≥0∞) ^ n) :
    ∃ T : MLTest r, ∀ n, T.level n = U n := by
  obtain ⟨c, hc⟩ := (isUniformlyEffectivelyOpen_iff_exists_program U).mp hU
  exact ⟨⟨c, fun n => by rw [← hc n]; exact hbound n⟩, fun n => (hc n).symm⟩

theorem mlRandom_iff_tests (Y : ℕ → Fin r) : MLRandom r Y ↔ ∀ T : MLTest r, ¬T.Fails Y := by
  constructor
  · intro h T hT
    obtain ⟨n, hn⟩ := h T.level (programOpen_uniform T.code) T.measure_le
    exact hn (hT n)
  · intro h U hU hbound
    obtain ⟨T, hT⟩ := MLTest.exists_of_uniform hU hbound
    by_contra hall
    push Not at hall
    exact h T fun n => by rw [hT n]; exact hall n

end KLGen
