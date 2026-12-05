module

public import KLGen.LM.StageRankZero
public import KLGen.LM.PoolAdviceComputable

/-!
# Executable unread masks and finite rank predicates

All queries used here are made on a finite prescribed answer transcript.
The unread mask is a total finite computation from the concrete pool list,
and the full-rank and zero-rank tests agree with the mathematical affine
block on that list. No limiting query information is used by these tests.
-/

@[expose] public section

namespace KLGen.StageRankCode

open SparseSearch SparseListSearch Klr.SparseListCode AffineCode Klr.EffectiveScan KLBase

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- The concrete Boolean unread-pool mask after the supplied finite transcript. -/
def unreadMask (π : (ScanRule 𝔯)) (G : List ℕ) (v : List (Fin 𝔯)) : List Bool :=
  Klr.SparseSearch.tabulate (fun j => !PoolAdvice.readsBefore [π] 0 (G.getD j 0) v.length v)
    G.length

@[simp] theorem length_unreadMask (π : (ScanRule 𝔯)) (G : List ℕ) (v : List (Fin 𝔯)) :
    (unreadMask π G v).length = G.length := by simp [unreadMask, Klr.SparseSearch.tabulate]

theorem computable_unreadMask (π : (ScanRule 𝔯)) :
    Computable (fun p : List ℕ × List (Fin 𝔯) => unreadMask π p.1 p.2) := by
  have hG : Computable (fun p : (List ℕ × List (Fin 𝔯)) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hv : Computable (fun p : (List ℕ × List (Fin 𝔯)) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have ha := (Primrec.list_getD (0 : ℕ)).to_comp.comp hG Computable.snd
  have hread := PoolAdvice.computable_readsBefore [π] (Computable.const 0) ha
    (Computable.list_length.comp hv) hv
  have hbit := Primrec.not.to_comp.comp hread
  have htab := (Klr.SparseSearch.computable_tabulate (f := fun p : List ℕ × List (Fin 𝔯) => fun j =>
    !PoolAdvice.readsBefore [π] 0 (p.1.getD j 0) p.2.length p.2) hbit.to₂).comp
      (Computable.id.pair (Computable.list_length.comp Computable.fst))
  exact htab

theorem readsBefore_iff_mem_queriedPositions (π : (ScanRule 𝔯)) (a : ℕ) (v : List (Fin 𝔯)) :
    PoolAdvice.readsBefore [π] 0 a v.length v = true ↔ a ∈ π.queriedPositions v := by
  rw [PoolAdvice.readsBefore_eq_true]
  constructor
  · rintro ⟨t, ht, hq⟩
    exact Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hq⟩
  · intro h
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
    exact ⟨t.val, t.isLt, ht⟩

/-- The executable mask equals the exact finite unread-pool mask. -/
theorem unreadMask_eq_mask (π : (ScanRule 𝔯)) (G : List ℕ) (v : List (Fin 𝔯)) :
    unreadMask π G v = mask (StageRank.unreadPool G.get π v) := by
  apply List.ext_getElem (by simp)
  intro j hj hk
  have hjG : j < G.length := by simpa using hj
  rw [← List.getD_eq_getElem _ false hj, ← List.getD_eq_getElem _ false hk]
  rw [unreadMask, Klr.SparseSearch.getD_tabulate _ hjG]
  rw [getD_mask _ (⟨j, hjG⟩ : Fin G.length)]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff, decide_eq_true_eq,
    StageRank.mem_unreadPool]
  have hget : G.getD j 0 = G.get ⟨j, hjG⟩ := List.getD_eq_getElem _ _ hjG
  rw [hget]
  exact not_congr (readsBefore_iff_mem_queriedPositions π (G.get ⟨j, hjG⟩) v)

variable (𝔭) in
/-- A finite zero test (modulo `𝔭`) for every entry of the coded rectangle. -/
def zeroMatrix (c : Data) : Bool :=
  boundedAll (fun i => boundedAll (fun j => decide (entry (rows c) i j % 𝔭 = 0)) (width c))
    (rank c)

theorem computable_zeroMatrix : Computable (zeroMatrix 𝔭) := by
  have hc : Computable (fun p : (Data × ℕ) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hi : Computable (fun p : (Data × ℕ) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have he := computable_entry.comp ((computable_rows.comp hc).pair (hi.pair Computable.snd))
  have hz := Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp he (Computable.const 𝔭))
    (Computable.const 0)
  have hb := (computable_boundedAll
    (p := fun p : Data × ℕ => fun j => decide (entry (rows p.1) p.2 j % 𝔭 = 0))
    hz.to₂).comp
      (Computable.id.pair (computable_width.comp Computable.fst))
  have hall := (computable_boundedAll
    (p := fun c : Data => fun i =>
      boundedAll (fun j => decide (entry (rows c) i j % 𝔭 = 0)) (width c))
    hb.to₂).comp (Computable.id.pair computable_rank)
  exact hall

theorem zeroMatrix_eq_true (c : Data) : zeroMatrix 𝔭 c = true ↔ matrix 𝔭 c = 0 := by
  rw [zeroMatrix, boundedAll_eq_true]
  constructor
  · intro h
    ext i j
    have hz := (boundedAll_eq_true _ _).mp (h i.val i.isLt) j.val j.isLt
    have he : entry (rows c) i.val j.val % 𝔭 = 0 := of_decide_eq_true hz
    change ((entry (rows c) i.val j.val : ℕ) : ZMod 𝔭) = 0
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero he)
  · intro h i hi
    rw [boundedAll_eq_true]
    intro j hj
    have hz := congrFun (congrFun h (⟨i, hi⟩ : Fin (rank c))) (⟨j, hj⟩ : Fin (width c))
    apply decide_eq_true
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)

variable (𝔭) in
/-- Check whether full unread row rank remains. -/
def fullRankTest (π : (ScanRule 𝔯)) (G : List ℕ) (c : Data) (v : List (Fin 𝔯)) : Bool :=
  maskedFullRank 𝔭 c (unreadMask π G v)

variable (𝔭) in
/-- Check whether unread row rank is zero. -/
def zeroRankTest (π : (ScanRule 𝔯)) (G : List ℕ) (c : Data) (v : List (Fin 𝔯)) : Bool :=
  zeroMatrix 𝔭 (maskCode c (unreadMask π G v))

theorem computable_fullRankTest (π : (ScanRule 𝔯)) {α : Type*} [Primcodable α]
    {G : α → List ℕ} {c : α → Data} {v : α → List (Fin 𝔯)}
    (hG : Computable G) (hc : Computable c) (hv : Computable v) :
    Computable (fun p => fullRankTest 𝔭 π (G p) (c p) (v p)) :=
  (computable_maskedFullRank (𝔭 := 𝔭)).comp hc ((computable_unreadMask π).comp (hG.pair hv))

theorem computable_zeroRankTest (π : (ScanRule 𝔯)) {α : Type*} [Primcodable α]
    {G : α → List ℕ} {c : α → Data} {v : α → List (Fin 𝔯)}
    (hG : Computable G) (hc : Computable c) (hv : Computable v) :
    Computable (fun p => zeroRankTest 𝔭 π (G p) (c p) (v p)) :=
  (computable_zeroMatrix (𝔭 := 𝔭)).comp
    (computable_maskCode.comp hc ((computable_unreadMask π).comp (hG.pair hv)))

theorem fullRankTest_eq_true (π : (ScanRule 𝔯)) (G : List ℕ) (hG : G.Nodup)
    {m r : ℕ} (a : Entry) (ha : GoodEntry 𝔭 G.length m r a)
    (y : Fin r → ZMod 𝔭) (v : List (Fin 𝔯)) :
    fullRankTest 𝔭 π G a.2 v = true ↔
      (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y).UnreadFullRank π v := by
  rw [fullRankTest, unreadMask_eq_mask]
  exact (StageRank.unreadFullRank_iff_maskedFullRank _ _ _ _ _ _ _).symm

theorem zeroRankTest_eq_true (π : (ScanRule 𝔯)) (G : List ℕ) (hG : G.Nodup)
    {m r : ℕ} (a : Entry) (ha : GoodEntry 𝔭 G.length m r a)
    (y : Fin r → ZMod 𝔭) (v : List (Fin 𝔯)) :
    zeroRankTest 𝔭 π G a.2 v = true ↔
      (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y).remainingRank π v = 0 := by
  rw [zeroRankTest, zeroMatrix_eq_true, unreadMask_eq_mask]
  exact (StageRank.remainingRank_eq_zero_iff_masked_matrix_eq_zero _ _ _ _ _ _ _).symm

variable (𝔭) in
/-- A rank drop has already occurred precisely when full unread rank is lost. -/
def dropTest (π : (ScanRule 𝔯)) (G : List ℕ) (c : Data) (v : List (Fin 𝔯)) : Bool :=
  !fullRankTest 𝔭 π G c v

variable (𝔭) in
/-- Strictly partial unread rank is positive and below full rank. -/
def partialTest (π : (ScanRule 𝔯)) (G : List ℕ) (c : Data) (v : List (Fin 𝔯)) : Bool :=
  !zeroRankTest 𝔭 π G c v && !fullRankTest 𝔭 π G c v

theorem computable_dropTest (π : (ScanRule 𝔯)) {α : Type*} [Primcodable α]
    {G : α → List ℕ} {c : α → Data} {v : α → List (Fin 𝔯)}
    (hG : Computable G) (hc : Computable c) (hv : Computable v) :
    Computable (fun p => dropTest 𝔭 π (G p) (c p) (v p)) :=
  Primrec.not.to_comp.comp (computable_fullRankTest π hG hc hv)

theorem computable_partialTest (π : (ScanRule 𝔯)) {α : Type*} [Primcodable α]
    {G : α → List ℕ} {c : α → Data} {v : α → List (Fin 𝔯)}
    (hG : Computable G) (hc : Computable c) (hv : Computable v) :
    Computable (fun p => partialTest 𝔭 π (G p) (c p) (v p)) :=
  Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp (computable_zeroRankTest π hG hc hv))
    (Primrec.not.to_comp.comp (computable_fullRankTest π hG hc hv))

theorem dropTest_eq_true (π : (ScanRule 𝔯)) (G : List ℕ) (hG : G.Nodup)
    {m r : ℕ} (a : Entry) (ha : GoodEntry 𝔭 G.length m r a)
    (y : Fin r → ZMod 𝔭) (v : List (Fin 𝔯)) :
    dropTest 𝔭 π G a.2 v = true ↔
      (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y).remainingRank π v < r := by
  rw [dropTest, Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff]
  let B := StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y
  have h := (fullRankTest_eq_true π G hG a ha y v).trans
    (B.unreadFullRank_iff_remainingRank π v)
  apply (not_congr h).trans
  have hle : B.remainingRank π v ≤ r := B.remainingRank_le π v
  change (¬B.remainingRank π v = r) ↔ B.remainingRank π v < r
  omega

theorem partialTest_eq_true (π : (ScanRule 𝔯)) (G : List ℕ) (hG : G.Nodup)
    {m r : ℕ} (a : Entry) (ha : GoodEntry 𝔭 G.length m r a)
    (y : Fin r → ZMod 𝔭) (v : List (Fin 𝔯)) :
    partialTest 𝔭 π G a.2 v = true ↔
      0 < (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y).remainingRank π v ∧
        (StageCandidate.block (𝔯 := 𝔯) G.get hG.injective_get a ha y).remainingRank π v < r := by
  change (!zeroRankTest 𝔭 π G a.2 v && dropTest 𝔭 π G a.2 v) = true ↔ _
  rw [Bool.and_eq_true, dropTest_eq_true π G hG a ha y v,
    Bool.not_eq_true_eq_eq_false, Bool.eq_false_iff]
  apply and_congr _ Iff.rfl
  exact (not_congr (zeroRankTest_eq_true π G hG a ha y v)).trans Nat.pos_iff_ne_zero.symm

end KLGen.StageRankCode
