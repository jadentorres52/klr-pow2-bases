module

public import KLIndep.ShiftCode

/-!
# Coupled events with the carry bound `(4q - 1) / (4q)`

`KLIndep.ShiftCode.law_coupledEvent_le` bounds the coupled event of a code by `(69/100)^rank`
when every carry fraction lies in `[0.32, 0.68]`. Here the fractions only satisfy
`1/(2q) ≤ F/N ≤ 1 - 1/(2q)` and the windows have `b^g ≥ 4q` values; each window carry then takes
each value with probability at most `lamQ q = (4q - 1)/(4q)` (`uniform_carry_leQ`), and the coupled
event has probability at most `lamQ q ^ rank` (`law_coupledEvent_leQ`).
-/

@[expose] public section

namespace KLIndep.ShiftCode

open MeasureTheory ProbabilityTheory KLBase KLGen KLIndep.Slice KLIndep.RankBound
open KLGen.AffineCode
open scoped ENNReal BigOperators

/-- The carry bound `(4q - 1) / (4q)`. -/
noncomputable def lamQ (q : ℕ) : ℝ≥0∞ := ((4 * q - 1 : ℕ) : ℝ≥0∞) / ((4 * q : ℕ) : ℝ≥0∞)

theorem lamQ_le_one (q : ℕ) : lamQ q ≤ 1 :=
  ENNReal.div_le_of_le_mul (by rw [one_mul]; exact_mod_cast Nat.sub_le _ _)

/-- `card / B ≤ (4q - 1)/(4q)` from `4q card ≤ (4q - 1) B`. -/
theorem div_le_lamQ (q c B : ℕ) (hq : 1 ≤ q) (hB : 0 < B) (h : 4 * q * c ≤ (4 * q - 1) * B) :
    (c : ℝ≥0∞) * ((B : ℝ≥0∞)⁻¹) ≤ lamQ q := by
  unfold lamQ
  have hD0 : ((4 * q : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show 4 * q ≠ 0 by omega)
  have hDt : ((4 * q : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hB0 : (B : ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.ne'
  have hBt : (B : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← div_eq_mul_inv, ENNReal.div_le_iff hB0 hBt, ENNReal.div_eq_inv_mul,
    mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hD0) (Or.inl hDt)]
  exact_mod_cast (by rw [mul_comm c (4 * q)]; exact h : c * (4 * q) ≤ (4 * q - 1) * B)

variable {b 𝔭 : ℕ} [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)]

omit [Fact (𝔭 ∣ b)] in
/-- A window carry takes each value with probability at most `lamQ q`. -/
theorem uniform_carry_leQ (q : ℕ) (hq : 1 ≤ q) {N e s g : ℕ} (hN : 0 < N) (hg : 4 * q ≤ b ^ g)
    (hlow : N ≤ 2 * q * (b ^ (s + 1) * e % N))
    (hhigh : 2 * q * (b ^ (s + 1) * e % N) + N ≤ 2 * q * N) (z : ZMod 𝔭) :
    uniformMeasure b {X | (if carryWindow X N e s g then (1 : ZMod 𝔭) else 0) = z} ≤
      lamQ q := by
  classical
  set F := b ^ (s + 1) * e % N with hF
  have hFN : F ≤ N := (Nat.mod_lt _ hN).le
  set B := b ^ g with hB
  have hB0 : 0 < B := by omega
  set A := 4 * q - 1 with hAdef
  have hA : A * B * N + B * N = 4 * q * B * N := by
    have : A + 1 = 4 * q := by omega
    rw [← this]; ring
  have hcw : ∀ X : ℕ → Fin b, carryWindow X N e s g ↔ B * N ≤ winVal X s g * N + F * B := by
    intro X; rfl
  have key : ∀ (p : ℕ → Prop) [DecidablePred p],
      4 * q * ((Finset.range B).filter p).card ≤ A * B →
      uniformMeasure b {X | p (winVal X s g)} ≤ lamQ q := by
    intro p _ hp
    rw [uniform_window s g p, ← ENNReal.inv_pow, ← Nat.cast_pow, ← hB]
    exact div_le_lamQ q _ B hq hB0 hp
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
    set c := ((Finset.range B).filter (fun D => B * N ≤ D * N + F * B)).card
    have h1 : c * N ≤ F * B := card_carry_le B N F hN hFN
    have h2 : 4 * q * (c * N) ≤ 4 * q * (F * B) := Nat.mul_le_mul_left _ h1
    have h3 : (2 * q * F + N) * B ≤ (2 * q * N) * B := Nat.mul_le_mul_right _ hhigh
    have : 4 * q * c * N ≤ A * B * N := by nlinarith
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
    set c := ((Finset.range B).filter (fun D => ¬ B * N ≤ D * N + F * B)).card
    have h1 : c * N ≤ (N - F) * B + N := card_noCarry_le B N F hN hFN
    set G := N - F with hGdef
    have hG : G + F = N := by omega
    have h2 : 4 * q * (c * N) ≤ 4 * q * (G * B + N) := Nat.mul_le_mul_left _ h1
    have h3 : 4 * q * (G * B) + 4 * q * (F * B) = 4 * q * (N * B) := by rw [← hG]; ring
    have h4 : N * B ≤ 2 * q * F * B := Nat.mul_le_mul_right _ hlow
    have h5 : 4 * q * N ≤ B * N := Nat.mul_le_mul_right _ hg
    have : 4 * q * c * N ≤ A * B * N := by nlinarith
    exact Nat.le_of_mul_le_mul_right this hN

/-- **The coupled event is rare** under the block law, with the carry bound `lamQ q`. -/
theorem law_coupledEvent_leQ (q : ℕ) (hq : 1 ≤ q) (B : ℕ → AffineBlock b 𝔭)
    (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
    (c : Data) (hc : valid 𝔭 c = true) {N e : ℕ} (hN : 0 < N) (g : ℕ → ℕ)
    (hgap : ∀ s ∈ cols 𝔭 c, 4 * q ≤ b ^ g s)
    (hpair : ((cols 𝔭 c : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun s => windowCoords s (g s)))
    (hsep : Disjoint (cols 𝔭 c) (gapSet (𝔭 := 𝔭) c g))
    (hfree : ∀ k, Disjoint (gapSet (𝔭 := 𝔭) c g) (B k).support)
    (hlow : ∀ s ∈ cols 𝔭 c, N ≤ 2 * q * (b ^ (s + 1) * e % N))
    (hhigh : ∀ s ∈ cols 𝔭 c, 2 * q * (b ^ (s + 1) * e % N) + N ≤ 2 * q * N) :
    BlockProduct.law B hdis (coupledEvent b 𝔭 c N e g) ≤ lamQ q ^ rank c := by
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
  · exact lamQ_le_one q
  · intro s hs z
    exact uniform_carry_leQ q hq hN (hgap s hs) (hlow s hs) (hhigh s hs) z

end KLIndep.ShiftCode
