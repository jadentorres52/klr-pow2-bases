module

public import KLGen.LM.AffineCodeCoverage
public import Klr.RandomMatrixAlgebra
public import Klr.SparseSearchRank

/-!
# A computable full-row-rank test modulo `𝔭` without certificates

The checker exhaustively enumerates all words with entries `< 𝔭` and checks
surjectivity of the coded matrix. The correctness theorem identifies acceptance
with actual linear-map surjectivity over `ZMod 𝔭`.
-/

@[expose] public section

namespace KLGen.SparseSearch

open AffineCode

variable {𝔭 : ℕ}

variable (𝔭) in
/-- Explicit enumeration of all words of the requested length with entries `< 𝔭`. -/
def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (List.range 𝔭).flatMap fun a => (words n).map (a :: ·)

theorem mem_words_iff (n : ℕ) (w : List ℕ) :
    w ∈ words 𝔭 n ↔ w.length = n ∧ ∀ a ∈ w, a < 𝔭 := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons b w =>
      simp only [words, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨a, ha, w', hw', rfl, rfl⟩
        exact ⟨((ih w').mp hw').1, ha, ((ih w').mp hw').2⟩
      · rintro ⟨hl, hb, hw⟩
        exact ⟨b, hb, w, (ih w).mpr ⟨hl, hw⟩, rfl, rfl⟩

theorem primrec_words_step :
    Primrec (fun l : List (List ℕ) => (List.range 𝔭).flatMap fun a => l.map (a :: ·)) := by
  have hm : Primrec₂ (fun (l : List (List ℕ)) (a : ℕ) => l.map (a :: ·)) :=
    (Primrec.list_map Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact Primrec.list_flatMap (Primrec.const _) hm

theorem computable_words : Computable (words 𝔭) := by
  have hs : Computable₂ (fun (_ : ℕ) (p : ℕ × List (List ℕ)) =>
      (List.range 𝔭).flatMap fun a => p.2.map (a :: ·)) :=
    ((primrec_words_step (𝔭 := 𝔭)).to_comp.comp (Computable.snd.comp Computable.snd)).to₂
  apply (Computable.nat_rec Computable.id (Computable.const [[]]) hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [id_eq, words, Nat.rec_add_one] using
      congrArg (fun l => (List.range 𝔭).flatMap fun a => l.map (a :: ·)) ih

variable [hp : Fact 𝔭.Prime]

/-- A word denotes a vector by reading entries modulo `𝔭` and zero-filling. -/
def wordVector (n : ℕ) (w : List ℕ) : Fin n → ZMod 𝔭 :=
  fun i => ((w.getD i.val 0 : ℕ) : ZMod 𝔭)

@[simp] theorem wordVector_ofFn {n : ℕ} (v : Fin n → ZMod 𝔭) :
    wordVector n (List.ofFn (fun i => (v i).val)) = v := by
  funext i
  simp [wordVector, AffineCode.getD_ofFn, ZMod.natCast_zmod_val]

theorem ofFn_val_mem_words {n : ℕ} (v : Fin n → ZMod 𝔭) :
    List.ofFn (fun i => (v i).val) ∈ words 𝔭 n := by
  have : NeZero 𝔭 := ⟨hp.out.ne_zero⟩
  rw [mem_words_iff]
  refine ⟨List.length_ofFn, fun a ha => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact ZMod.val_lt (v i)

variable (𝔭) in
def rowValue (c : Data) (x : List ℕ) (i : ℕ) : ℕ :=
  sumMod 𝔭 (fun j => entry (rows c) i j * x.getD j 0) (width c)

theorem value_rowValue (c : Data) (x : List ℕ) (i : Fin (rank c)) :
    ((rowValue 𝔭 c x i.val : ℕ) : ZMod 𝔭) =
      (matrix 𝔭 c).mulVecLin (wordVector (width c) x) i := by
  simp [rowValue, value_sumMod, matrix, wordVector, Matrix.mulVec, dotProduct]

theorem computable_rowValue :
    Computable (fun p : (Data × List ℕ) × ℕ => rowValue 𝔭 p.1.1 p.1.2 p.2) := by
  have hd : Computable (fun p : ((Data × List ℕ) × ℕ) × ℕ => p.1.1.1) :=
    Computable.fst.comp (Computable.fst.comp Computable.fst)
  have hx : Computable (fun p : ((Data × List ℕ) × ℕ) × ℕ => p.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hi : Computable (fun p : ((Data × List ℕ) × ℕ) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hj : Computable (fun p : ((Data × List ℕ) × ℕ) × ℕ => p.2) := Computable.snd
  have he := computable_entry.comp ((computable_rows.comp hd).pair (hi.pair hj))
  have hb := (Primrec.list_getD (0 : ℕ)).to_comp.comp hx hj
  have hc := (computable_sumMod
    (f := fun p : (Data × List ℕ) × ℕ => fun j => entry (rows p.1.1) p.2 j * p.1.2.getD j 0)
    (Primrec.nat_mul.to_comp.comp he hb) 𝔭).comp
      (Computable.id.pair (computable_width.comp (Computable.fst.comp Computable.fst)))
  exact hc.of_eq fun _ => rfl

variable (𝔭) in
/-- Check the entire coded equation `A x = y` modulo `𝔭` by a bounded row loop. -/
def mapsTo (c : Data) (x y : List ℕ) : Bool :=
  Klr.EffectiveScan.boundedAll (fun i => decide (rowValue 𝔭 c x i = y.getD i 0 % 𝔭)) (rank c)

theorem mapsTo_eq_true (c : Data) (x y : List ℕ) : mapsTo 𝔭 c x y = true ↔
    (matrix 𝔭 c).mulVecLin (wordVector (width c) x) = wordVector (rank c) y := by
  rw [mapsTo, Klr.EffectiveScan.boundedAll_eq_true]
  constructor
  · intro h
    funext i
    rw [← value_rowValue, of_decide_eq_true (h i.val i.isLt)]
    simp [wordVector, ZMod.natCast_mod]
  · intro h i hi
    apply decide_eq_true
    have hv := (value_rowValue (𝔭 := 𝔭) c x ⟨i, hi⟩).trans (congrFun h ⟨i, hi⟩)
    simp only [wordVector] at hv
    have hlt : rowValue 𝔭 c x i < 𝔭 := sumMod_lt hp.out.pos _ _
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt] at hv
    exact hv

theorem computable_mapsTo :
    Computable (fun p : Data × (List ℕ × List ℕ) => mapsTo 𝔭 p.1 p.2.1 p.2.2) := by
  have hd : Computable (fun p : (Data × (List ℕ × List ℕ)) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hx : Computable (fun p : (Data × (List ℕ × List ℕ)) × ℕ => p.1.2.1) :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hy : Computable (fun p : (Data × (List ℕ × List ℕ)) × ℕ => p.1.2.2) :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hi : Computable (fun p : (Data × (List ℕ × List ℕ)) × ℕ => p.2) := Computable.snd
  have hl := (computable_rowValue (𝔭 := 𝔭)).comp ((hd.pair hx).pair hi)
  have hr := Primrec.nat_mod.to_comp.comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp hy hi)
    (Computable.const 𝔭)
  have hp' := Primrec.eq.decide.to_comp.comp hl hr
  have hc := (Klr.EffectiveScan.computable_boundedAll
    (p := fun p : Data × (List ℕ × List ℕ) => fun i =>
      decide (rowValue 𝔭 p.1 p.2.1 i = p.2.2.getD i 0 % 𝔭)) hp').comp
      (Computable.id.pair (computable_rank.comp Computable.fst))
  exact hc.of_eq fun _ => rfl

variable (𝔭) in
/-- A finite, certificate-free exhaustive surjectivity checker. -/
def fullRank (c : Data) : Bool :=
  (words 𝔭 (rank c)).all (fun y => (words 𝔭 (width c)).any (fun x => mapsTo 𝔭 c x y))

theorem computable_fullRank : Computable (fullRank 𝔭) := by
  have hf : Computable (fun p : Data × List ℕ => words 𝔭 (width p.1)) :=
    computable_words.comp (computable_width.comp Computable.fst)
  have hp' : Computable₂ (fun p : Data × List ℕ => fun x => mapsTo 𝔭 p.1 x p.2) :=
    ((computable_mapsTo (𝔭 := 𝔭)).comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.comp Computable.fst)))).to₂
  have hi := Klr.SparseSearch.computable_list_any hf hp'
  exact Klr.SparseSearch.computable_list_all (computable_words.comp computable_rank) hi.to₂

/-- The executable checker decides actual full row rank of the coded matrix. -/
theorem fullRank_eq_true (c : Data) :
    fullRank 𝔭 c = true ↔ Function.Surjective (matrix 𝔭 c).mulVecLin := by
  simp only [fullRank, List.all_eq_true, List.any_eq_true]
  constructor
  · intro h v
    let y := List.ofFn (fun i => (v i).val)
    obtain ⟨x, _, hx⟩ := h y (ofFn_val_mem_words v)
    exact ⟨wordVector (width c) x, by simpa [y] using (mapsTo_eq_true (𝔭 := 𝔭) c x y).mp hx⟩
  · intro h y _
    obtain ⟨v, hv⟩ := h (wordVector (rank c) y)
    let x := List.ofFn (fun i => (v i).val)
    refine ⟨x, ofFn_val_mem_words v, ?_⟩
    apply (mapsTo_eq_true (𝔭 := 𝔭) c x y).mpr
    simpa [x] using hv

theorem computablePred_fullRowRank :
    ComputablePred (fun c : Data => Function.Surjective (matrix 𝔭 c).mulVecLin) := by
  have hc : ComputablePred (fun c => fullRank 𝔭 c = true) :=
    ComputablePred.computable_iff.mpr ⟨fullRank 𝔭, computable_fullRank, rfl⟩
  exact hc.of_eq fullRank_eq_true

end KLGen.SparseSearch
