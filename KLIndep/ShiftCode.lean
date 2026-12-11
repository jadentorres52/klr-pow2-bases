module

public import KLIndep.RankBound
public import KLGen.LM.AffineDescription

/-!
# Codes satisfied by a shifted real

For an affine code `c` (rows and syndrome modulo `𝔭 ∣ b`), `cols c` is its set of nonzero columns.

* `shifted_mem_event`: if the base-`b` expansion of `fract (realOf b X + e / N)` satisfies `c`,
  then either `X` lies in the *coupled event* of `c` (the same equations with every carry
  replaced by the carry of the window of `g s` digits after `s`) or some window after a column of
  `c` takes its single bad value (`BadWindow`).
* `law_coupledEvent_le`: under the block law, if the windows after the columns are free and
  disjoint, and every winVal carry has both values with probability at most `69/100`, the coupled
  event has probability at most `(69/100)^rank c`.
* `cols_subset_support`: a valid code describing a block's event only uses that block's support.
-/

@[expose] public section

namespace KLIndep.ShiftCode

open MeasureTheory ProbabilityTheory KLBase KLGen KLIndep.Slice KLIndep.RankBound
open KLGen.AffineCode
open scoped ENNReal BigOperators

variable {b 𝔭 : ℕ}

variable (𝔭) in
/-- The nonzero columns of a code. -/
def cols (c : Data) : Finset ℕ :=
  (Finset.range (width c)).filter (fun j => ∃ i < rank c, entry (rows c) i j % 𝔭 ≠ 0)

theorem matrix_eq_zero_of_not_mem_cols [NeZero 𝔭] {c : Data} (i : Fin (rank c))
    (j : Fin (width c)) (hj : j.val ∉ cols 𝔭 c) : matrix 𝔭 c i j = 0 := by
  simp only [cols, Finset.mem_filter, Finset.mem_range, j.isLt, true_and, not_exists,
    not_and, not_not] at hj
  simp only [matrix]
  rw [← ZMod.natCast_mod, hj i.val i.isLt, Nat.cast_zero]

theorem mulVec_congr_cols [NeZero 𝔭] {c : Data} {z z' : Fin (width c) → ZMod 𝔭}
    (h : ∀ j : Fin (width c), j.val ∈ cols 𝔭 c → z j = z' j) :
    (matrix 𝔭 c).mulVec z = (matrix 𝔭 c).mulVec z' := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val ∈ cols 𝔭 c
  · rw [h j hj]
  · rw [matrix_eq_zero_of_not_mem_cols i j hj, zero_mul, zero_mul]

variable (b 𝔭) in
/-- The digit of the shifted real at `s` with the winVal carry, as a residue. -/
def coupledValue (X : ℕ → Fin b) (N e : ℕ) (g : ℕ → ℕ) (s : ℕ) : ZMod 𝔭 :=
  (((X s : ℕ) + b ^ (s + 1) * e / N : ℕ) : ZMod 𝔭) +
    (if carryWindow X N e s (g s) then 1 else 0)

variable (b 𝔭) in
/-- The coupled event of a code. -/
def coupledEvent (c : Data) (N e : ℕ) (g : ℕ → ℕ) : Set (ℕ → Fin b) :=
  {X | (matrix 𝔭 c).mulVec
      (fun j => if j.val ∈ cols 𝔭 c then coupledValue b 𝔭 X N e g j.val else 0) =
    syndromeVector 𝔭 c}

/-- The single winVal value at which the real and winVal carries may differ. -/
def BadWindow (X : ℕ → Fin b) (N e s g : ℕ) : Prop :=
  winVal X s g * N < (N - b ^ (s + 1) * e % N) * b ^ g ∧
    (N - b ^ (s + 1) * e % N) * b ^ g < (winVal X s g + 1) * N

theorem natCast_mod_of_dvd (h : 𝔭 ∣ b) (n : ℕ) : (((n % b : ℕ)) : ZMod 𝔭) = (n : ZMod 𝔭) := by
  rw [← ZMod.natCast_mod (n % b), Nat.mod_mod_of_dvd n h, ZMod.natCast_mod]

/-- **Deterministic inclusion** for a shifted real. -/
theorem shifted_mem_event [NeZero b] [NeZero 𝔭] (hb : 2 ≤ b) (hpb : 𝔭 ∣ b) {X : ℕ → Fin b}
    (hX : NotEventuallyTop b X) {N e : ℕ} (hN : 0 < N) (he : e < N) (g : ℕ → ℕ) (c : Data)
    (hmem : expansion b (by omega) (Int.fract (realOf b X + (e : ℝ) / N)) ∈
      AffineCode.event b 𝔭 c) :
    X ∈ coupledEvent b 𝔭 c N e g ∨ ∃ s ∈ cols 𝔭 c, BadWindow X N e s (g s) := by
  classical
  by_cases hbad : ∃ s ∈ cols 𝔭 c, BadWindow X N e s (g s)
  · exact Or.inr hbad
  · left
    push Not at hbad
    set Z := expansion b (by omega) (Int.fract (realOf b X + (e : ℝ) / N))
    have hval : ∀ s ∈ cols 𝔭 c, (((Z s : ℕ)) : ZMod 𝔭) = coupledValue b 𝔭 X N e g s := by
      intro s hs
      have hd := shifted_digit hb hX hN he s
      have hcarry : (CarryReal X N e s ↔ carryWindow X N e s (g s)) := by
        rcases carry_coupling hb hX hN s (g s) with hiff | hb'
        · exact hiff
        · exact absurd hb' (hbad s hs)
      rw [show (Z s : ℕ) = _ from hd, natCast_mod_of_dvd hpb]
      simp only [coupledValue]
      by_cases hc : CarryReal X N e s
      · have hw := hcarry.mp hc
        simp [hc, hw]
      · have hw : ¬ carryWindow X N e s (g s) := fun h => hc (hcarry.mpr h)
        simp [hc, hw]
    change (matrix 𝔭 c).mulVecLin
      (FiniteStage.coordinateValues 𝔭 (fun i : Fin (width c) => i.val) Z) =
        syndromeVector 𝔭 c at hmem
    change (matrix 𝔭 c).mulVec _ = syndromeVector 𝔭 c
    rw [Matrix.mulVecLin_apply] at hmem
    rw [← hmem]
    apply mulVec_congr_cols
    intro j hj
    simp only [hj, ite_true, FiniteStage.coordinateValues, res]
    exact (hval j.val hj).symm

/-- The winVal coordinates after the columns of a code. -/
def gapSet (c : Data) (g : ℕ → ℕ) : Finset ℕ := (cols 𝔭 c).biUnion (fun s => windowCoords s (g s))

theorem carryWindow_congr {X Y : ℕ → Fin b} {N e s g : ℕ} (h : winVal X s g = winVal Y s g) :
    carryWindow X N e s g ↔ carryWindow Y N e s g := by
  change _ ≤ winVal X s g * N + _ ↔ _ ≤ winVal Y s g * N + _
  rw [h]

variable [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)]

omit [Fact (𝔭 ∣ b)] in
/-- A window carry takes each value with probability at most `69/100`. -/
theorem uniform_carry_le {N e s g : ℕ} (hN : 0 < N) (hg : 100 ≤ b ^ g)
    (hF1 : 100 * (b ^ (s + 1) * e % N) ≤ 68 * N)
    (hF0 : 100 * (N - b ^ (s + 1) * e % N) ≤ 68 * N) (z : ZMod 𝔭) :
    uniformMeasure b {X | (if carryWindow X N e s g then (1 : ZMod 𝔭) else 0) = z} ≤
      (69 : ℝ≥0∞) / 100 := by
  classical
  set F := b ^ (s + 1) * e % N with hF
  have hFN : F ≤ N := (Nat.mod_lt _ hN).le
  set B := b ^ g with hB
  have hB0 : 0 < B := by omega
  have hcw : ∀ X : ℕ → Fin b, carryWindow X N e s g ↔ B * N ≤ winVal X s g * N + F * B := by
    intro X; rfl
  have key : ∀ (p : ℕ → Prop) [DecidablePred p],
      100 * ((Finset.range B).filter p).card ≤ 69 * B →
      uniformMeasure b {X | p (winVal X s g)} ≤ (69 : ℝ≥0∞) / 100 := by
    intro p _ hp
    rw [uniform_window s g p, ← ENNReal.inv_pow, ← Nat.cast_pow, ← hB, ← div_eq_mul_inv]
    apply ENNReal.div_le_of_le_mul
    have hc : ((100 * ((Finset.range B).filter p).card : ℕ) : ℝ≥0∞) ≤ ((69 * B : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hp
    push_cast at hc
    calc (((Finset.range B).filter p).card : ℝ≥0∞)
        = (100 * ((Finset.range B).filter p).card) / 100 := by
          rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
      _ ≤ (69 * B) / 100 := by gcongr
      _ = 69 / 100 * B := by rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  by_cases hz1 : z = 1
  · have hsub : {X : ℕ → Fin b | (if carryWindow X N e s g then (1 : ZMod 𝔭) else 0) = z} ⊆
        {X | B * N ≤ winVal X s g * N + F * B} := by
      intro X hX
      simp only [Set.mem_ofPred_eq] at hX ⊢
      by_contra h
      rw [← hcw] at h
      simp only [h, ite_false, hz1] at hX
      exact zero_ne_one hX
    refine (measure_mono hsub).trans (key (fun D => B * N ≤ D * N + F * B) ?_)
    have h1 := card_carry_le B N F hN hFN
    have : 100 * ((Finset.range B).filter (fun D => B * N ≤ D * N + F * B)).card * N ≤
        69 * B * N := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hN
  · have hsub : {X : ℕ → Fin b | (if carryWindow X N e s g then (1 : ZMod 𝔭) else 0) = z} ⊆
        {X | ¬ B * N ≤ winVal X s g * N + F * B} := by
      intro X hX
      simp only [Set.mem_ofPred_eq] at hX ⊢
      intro h
      rw [← hcw] at h
      simp only [h, ite_true] at hX
      exact hz1 hX.symm
    refine (measure_mono hsub).trans (key (fun D => ¬ B * N ≤ D * N + F * B) ?_)
    have h1 := card_noCarry_le B N F hN hFN
    have : 100 * ((Finset.range B).filter (fun D => ¬ B * N ≤ D * N + F * B)).card * N ≤
        69 * B * N := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hN

/-- **The coupled event is rare** under the block law. -/
theorem law_coupledEvent_le (B : ℕ → AffineBlock b 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (c : Data) (hc : valid 𝔭 c = true) {N e : ℕ} (hN : 0 < N) (g : ℕ → ℕ)
    (hgap : ∀ s ∈ cols 𝔭 c, 100 ≤ b ^ g s)
    (hpair : ((cols 𝔭 c : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun s => windowCoords s (g s)))
    (hsep : Disjoint (cols 𝔭 c) (gapSet (𝔭 := 𝔭) c g))
    (hfree : ∀ k, Disjoint (gapSet (𝔭 := 𝔭) c g) (B k).support)
    (hF1 : ∀ s ∈ cols 𝔭 c, 100 * (b ^ (s + 1) * e % N) ≤ 68 * N)
    (hF0 : ∀ s ∈ cols 𝔭 c, 100 * (N - b ^ (s + 1) * e % N) ≤ 68 * N) :
    BlockProduct.law B hdis (coupledEvent b 𝔭 c N e g) ≤ ((69 : ℝ≥0∞) / 100) ^ rank c := by
  classical
  set S := cols 𝔭 c
  set I := gapSet (𝔭 := 𝔭) c g
  have hwin_sub : ∀ s ∈ S, windowCoords s (g s) ⊆ I := fun s hs =>
    Finset.subset_biUnion_of_mem (fun s => windowCoords s (g s)) hs
  -- the coupled event depends on the columns and the windows
  have hdep : DependsOn (fun X : ℕ → Fin b => X ∈ coupledEvent b 𝔭 c N e g)
      ((S ∪ I : Finset ℕ) : Set ℕ) := by
    intro X Y h
    have hv : (fun j : Fin (width c) => if j.val ∈ S then coupledValue b 𝔭 X N e g j.val else 0) =
        (fun j : Fin (width c) => if j.val ∈ S then coupledValue b 𝔭 Y N e g j.val else 0) := by
      funext j
      split_ifs with hj
      · simp only [coupledValue]
        rw [h j.val (Finset.mem_union_left _ hj)]
        congr 1
        have hw : winVal X j.val (g j.val) = winVal Y j.val (g j.val) := by
          have := window_dependsOn (b := b) j.val (g j.val) (fun v => v = winVal Y j.val (g j.val))
            (fun n hn => h n (Finset.mem_union_right _ (hwin_sub j.val hj hn)))
          simp only [eq_iff_iff, iff_true] at this
          exact this
        simp only [carryWindow_congr (N := N) (e := e) hw]
      · rfl
    change ((matrix 𝔭 c).mulVec
        (fun j : Fin (width c) => if j.val ∈ S then coupledValue b 𝔭 X N e g j.val else 0) =
          syndromeVector 𝔭 c) =
      ((matrix 𝔭 c).mulVec
        (fun j : Fin (width c) => if j.val ∈ S then coupledValue b 𝔭 Y N e g j.val else 0) =
          syndromeVector 𝔭 c)
    rw [hv]
  -- the linear map restricted to the columns
  let L : (S → ZMod 𝔭) →ₗ[ZMod 𝔭] (Fin (rank c) → ZMod 𝔭) :=
    (matrix 𝔭 c).mulVecLin ∘ₗ
      (LinearMap.pi fun j : Fin (width c) =>
        if hj : j.val ∈ S then LinearMap.proj (⟨j.val, hj⟩ : S) else 0)
  have hLapp : ∀ z : S → ZMod 𝔭, L z = (matrix 𝔭 c).mulVec
      (fun j : Fin (width c) => if hj : j.val ∈ S then z ⟨j.val, hj⟩ else 0) := by
    intro z
    simp only [L, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
    congr 1
    funext j
    simp only [LinearMap.pi_apply]
    split_ifs <;> rfl
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨z, hz⟩ := surjective_of_valid c hc y
    refine ⟨fun s => z ⟨s.val, ?_⟩, ?_⟩
    · have := s.property
      simp only [S, cols, Finset.mem_filter, Finset.mem_range] at this
      exact this.1
    · rw [hLapp, ← hz, Matrix.mulVecLin_apply]
      apply mulVec_congr_cols
      intro j hj
      have hj' : j.val ∈ S := hj
      simp [hj']
  apply Slice.law_le_of_slice B hdis hsep hfree _ hdep
  intro X
  -- the section is a linear condition on the winVal carries
  let κ : ℕ → (ℕ → Fin b) → ZMod 𝔭 := fun s Y => if carryWindow Y N e s (g s) then 1 else 0
  let w : Fin (rank c) → ZMod 𝔭 := syndromeVector 𝔭 c - (matrix 𝔭 c).mulVec
    (fun j : Fin (width c) => if j.val ∈ S then
      (((X j.val : ℕ) + b ^ (j.val + 1) * e / N : ℕ) : ZMod 𝔭) else 0)
  have hsec : sec (coupledEvent b 𝔭 c N e g) I X ⊆ {Y | L (fun s => κ s.val Y) = w} := by
    intro Y hY
    simp only [sec, coupledEvent, Set.mem_ofPred_eq] at hY ⊢
    rw [hLapp]
    have hsplit : (fun j : Fin (width c) =>
          if j.val ∈ S then coupledValue b 𝔭 (merge I X Y) N e g j.val else 0) =
        (fun j : Fin (width c) => if j.val ∈ S then
            (((X j.val : ℕ) + b ^ (j.val + 1) * e / N : ℕ) : ZMod 𝔭) else 0) +
          (fun j : Fin (width c) => if hj : j.val ∈ S then κ j.val Y else 0) := by
      funext j
      simp only [Pi.add_apply]
      split_ifs with hj
      · simp only [coupledValue, κ]
        have hjI : j.val ∉ I := Finset.disjoint_left.mp hsep hj
        have hm : merge I X Y j.val = X j.val := by simp [merge, hjI]
        rw [hm]
        congr 1
        have hw : winVal (merge I X Y) j.val (g j.val) = winVal Y j.val (g j.val) := by
          have := window_dependsOn (b := b) j.val (g j.val)
            (fun v => v = winVal Y j.val (g j.val))
            (x := merge I X Y) (y := Y) (fun n hn => by
              have : n ∈ I := hwin_sub j.val hj hn
              simp [merge, this])
          simp only [eq_iff_iff, iff_true] at this
          exact this
        simp only [carryWindow_congr (N := N) (e := e) hw]
      · simp
    rw [hsplit, Matrix.mulVec_add] at hY
    simp only [w]
    rw [← hY]
    abel
  refine (measure_mono hsec).trans ?_
  apply rank_bound L hL (fun s => windowCoords s (g s)) hpair κ
  · intro s hs z Y Y' h
    have := window_dependsOn (b := b) s (g s) (fun v => v = winVal Y' s (g s))
      (x := Y) (y := Y') h
    simp only [eq_iff_iff, iff_true] at this
    simp only [κ, carryWindow_congr (N := N) (e := e) this]
  · exact ENNReal.div_le_of_le_mul (by norm_num)
  · intro s hs z
    exact uniform_carry_le hN (hgap s hs) (hF1 s hs) (hF0 s hs) z

/-- A valid code describing a block's event uses only columns in the block's support. -/
theorem cols_subset_support (B : AffineBlock b 𝔭) (c : Data)
    (hev : AffineCode.event b 𝔭 c = B.event) (hne : B.event.Nonempty) :
    cols 𝔭 c ⊆ B.support := by
  classical
  intro j hj
  by_contra hjS
  obtain ⟨X, hX⟩ := hne
  have hpb : 𝔭 ∣ b := Fact.out
  have hb1 : 1 < b := lt_of_lt_of_le (Fact.out : 𝔭.Prime).one_lt (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (NeZero.ne b)) hpb)
  let X' : ℕ → Fin b := Function.update X j ⟨((X j : ℕ) + 1) % b, Nat.mod_lt _ (by omega)⟩
  have hX' : X' ∈ B.event := by
    have := B.dependsOn_event (x := X) (y := X') (fun n hn => by
      have : n ≠ j := fun h => hjS (h ▸ hn)
      simp [X', Function.update_of_ne this])
    simp only [eq_iff_iff] at this
    exact this.mp hX
  rw [← hev] at hX hX'
  have hjw : j < width c := by
    simp only [cols, Finset.mem_filter, Finset.mem_range] at hj
    exact hj.1
  obtain ⟨i, hi, hij⟩ : ∃ i < rank c, entry (rows c) i j % 𝔭 ≠ 0 := by
    simp only [cols, Finset.mem_filter, Finset.mem_range] at hj
    exact hj.2
  change (matrix 𝔭 c).mulVecLin
    (FiniteStage.coordinateValues 𝔭 (fun i : Fin (width c) => i.val) X) =
      syndromeVector 𝔭 c at hX
  change (matrix 𝔭 c).mulVecLin
    (FiniteStage.coordinateValues 𝔭 (fun i : Fin (width c) => i.val) X') =
      syndromeVector 𝔭 c at hX'
  have hdiff : FiniteStage.coordinateValues 𝔭 (fun i : Fin (width c) => i.val) X' =
      FiniteStage.coordinateValues 𝔭 (fun i : Fin (width c) => i.val) X +
        Pi.single (⟨j, hjw⟩ : Fin (width c)) 1 := by
    funext k
    simp only [FiniteStage.coordinateValues, res, Pi.add_apply, X']
    by_cases hk : k.val = j
    · have hk' : k = ⟨j, hjw⟩ := Fin.ext hk
      subst hk'
      simp only [Function.update_self, Pi.single_eq_same]
      rw [natCast_mod_of_dvd hpb]
      push_cast
      ring
    · have hk' : k ≠ ⟨j, hjw⟩ := fun h => hk (congrArg Fin.val h)
      simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk']
  rw [hdiff, map_add, hX, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hX'
  have hcol := congrFun (add_eq_left.mp hX') ⟨i, hi⟩
  simp only [Matrix.col_apply, Pi.zero_apply, matrix] at hcol
  rw [← ZMod.natCast_mod, ZMod.natCast_eq_zero_iff] at hcol
  exact hij (Nat.eq_zero_of_dvd_of_lt hcol (Nat.mod_lt _ (Fact.out : 𝔭.Prime).pos))

end KLIndep.ShiftCode
