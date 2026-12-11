module

public import KLIndep.Gen4.Prob
public import KLIndep.SetPools
public import KLIndep.FreeCorollary
public import KLGen.LM.ConfinedStageConstruction
public import KLIndep.Budget.Recursion
public import KLGen.LM.StageEnumeration
public import KLGen.LM.StageEstimates

/-!
# KL randomness in base `b` does not imply KL randomness in base `q` (admissible `q`, `b`)

Admissible pairs (`KLIndep.Gen4.Good`): `q = P R` with `P ≥ 2` coprime to `b` and `R ≥ 2`,
`R ∣ b^e`.
Let `𝔭` be a prime dividing `b`. The base-`b` Liu–Meng block law over `Z/𝔭`, with every block on
the positions `apos q b m` and with the description budget `8 M |p| + n + 1 ≤ rank`
(`KLGen.ConfinedStageConstruction.exists_sequenceK`), gives almost surely a sequence `X` that is
KL random in base `b` (`KLGen`). Almost surely every blind spot `rho q b i` is resolved by one of
the true blocks, and only finitely many indices have a misleading eligible code
(`KLIndep.Gen4.Prob`). Hence the base-`q` attacker succeeds on the base-`q` expansion of the real
written by `X` (`KLIndep.Gen4.succeeds_of_resolves`).
-/

@[expose] public section

noncomputable section

namespace KLIndep.Gen4

open MeasureTheory ProbabilityTheory Filter KLBase KLGen KLGen.AffineCode
open KLIndep.Slice KLIndep.RankBound KLIndep.ShiftCode
open scoped ENNReal BigOperators Topology

/-! ### Consequences of KL randomness -/

theorem floor_natCast_div' (m d : ℕ) (hd : 0 < d) : ⌊(m : ℝ) / d⌋₊ = m / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self m d
  · rw [div_lt_iff₀ hd']
    have := Nat.lt_div_mul_add (a := m) hd
    exact_mod_cast (by rw [Nat.add_mul, one_mul]; exact this : m < (m / d + 1) * d)

variable {b : ℕ}

theorem notEventuallyTop_of_klRandom (hb : 2 ≤ b) {X : ℕ → Fin b} (hX : General.KLRandom b X) :
    NotEventuallyTop b X := by
  intro n
  by_contra hcon
  push Not at hcon
  have hconst : ∀ m, n ≤ m → X m = ⟨b - 1, by omega⟩ := by
    intro m hm
    have := hcon m hm
    have h2 := (X m).isLt
    exact Fin.ext (by simp only; omega)
  exact general_not_klRandom_of_computable hb
    (computable_of_eventually_const X n _ hconst) hX

theorem irrational_of_klRandom (hb : 2 ≤ b) {X : ℕ → Fin b} (hX : General.KLRandom b X) (r : ℚ) :
    realOf b X ≠ r := by
  intro hr
  have hnot := notEventuallyTop_of_klRandom hb hX
  have hx0 := realOf_nonneg hb X
  have hexp := expansion_realOf hb X hnot
  rw [hr] at hexp hx0
  have hr0 : 0 ≤ r := by exact_mod_cast hx0
  set a := r.num.toNat
  set d := r.den
  have hra : (r : ℝ) = (a : ℝ) / d := by
    have h1 : (r.num : ℝ) = (a : ℝ) := by
      have : (0 : ℤ) ≤ r.num := Rat.num_nonneg.mpr hr0
      exact_mod_cast (Int.toNat_of_nonneg this).symm
    rw [← h1]
    exact_mod_cast (Rat.num_div_den r).symm
  have hd : 0 < d := r.den_pos
  have hcomp : Computable X := by
    have hform :
        X = fun n => (⟨(b ^ (n + 1) * a / d) % b, Nat.mod_lt _ (by omega)⟩ : Fin b) := by
      funext n
      rw [← hexp]
      apply Fin.ext
      simp only [expansion, digitNat, hra]
      congr 1
      rw [show ((b : ℕ) : ℝ) ^ (n + 1) * ((a : ℝ) / d) = ((b ^ (n + 1) * a : ℕ) : ℝ) / d by
        push_cast; ring]
      exact floor_natCast_div' _ _ hd
    rw [hform]
    have h1 : Primrec (fun n : ℕ => (b ^ (n + 1) * a / d) % b) :=
      Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.nat_mul.comp
        (primrec_pow.comp (Primrec.const b) Primrec.succ) (Primrec.const a)) (Primrec.const d))
        (Primrec.const b)
    exact (Primrec.fin_val_iff.mp h1).to_comp
  exact general_not_klRandom_of_computable hb hcomp hX

/-! ### Eligibility from its specification -/

theorem eligible_of {q 𝔭 : ℕ} (H : Good q b) {c : Data} {len i : ℕ} (hv : valid 𝔭 c = true)
    (hr : 8 * Mq q b * len + i + 10 ≤ rank c) (hcols : ∀ s ∈ cols 𝔭 c, ∃ m ≥ i, apos q b m = s) :
    eligible q b 𝔭 c len i = true := by
  simp only [eligible, hv, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hr, true_and]
  rw [Klr.EffectiveScan.boundedAll_eq_true]
  intro j hj
  cases hcn : colNonzero 𝔭 c j with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    have hjc : j ∈ cols 𝔭 c := by
      simp only [cols, Finset.mem_filter, Finset.mem_range]
      refine ⟨hj, ?_⟩
      unfold colNonzero at hcn
      by_contra hcon
      push Not at hcon
      have : Klr.EffectiveScan.boundedAll (fun r => decide (entry (rows c) r j % 𝔭 = 0))
          (rank c) = true := by
        rw [Klr.EffectiveScan.boundedAll_eq_true]
        intro r hr'
        simp [hcon r hr']
      rw [this] at hcn
      cases hcn
    obtain ⟨m, hm, rfl⟩ := hcols j hjc
    unfold isPoint
    cases hb : Klr.EffectiveScan.boundedAll
      (fun m' => !(decide (i ≤ m') && decide (apos q b m' = apos q b m))) (apos q b m + 1) with
    | false => rfl
    | true =>
      have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hb m
        (by have := le_apos H m; omega)
      simp [hm] at this

/-! ### Resolution by the true blocks -/

section Resolution

variable {q 𝔭 : ℕ} (H : Good q b) [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)]
  (B : ℕ → AffineBlock b 𝔭)
  (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
  (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range (apos q b))
  (pp : ℕ → List Bool) (cc : ℕ → Data)

variable (q 𝔭) in
/-- Wrong hypotheses at the blind spot `rho q b i` satisfying the code of block `n`. -/
def W (n i : ℕ) : Set (ℕ → Fin b) := ⋃ e ∈ shiftSet q b i, shiftHit b 𝔭 (cc n) (modN q b i) e

variable (q) in
/-- The first block index usable for the blind spot `rho q b i`. -/
noncomputable def n0 (i : ℕ) : ℕ :=
  max (i + 9) (BlockProduct.cutoff B ((Finset.range i).image (apos q b)))

include hdis in
theorem block_event_nonempty (n : ℕ) : (B n).event.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := BlockProduct.law_block_event B hdis n
  rw [h, measure_empty] at this
  exact zero_ne_one this

variable (hev : ∀ n, AffineCode.event b 𝔭 (cc n) = (B n).event)

include hdis hev in
theorem cols_cc_subset (n : ℕ) : cols 𝔭 (cc n) ⊆ (B n).support :=
  cols_subset_support (B n) (cc n) (hev n) (block_event_nonempty B hdis n)

include hdis hev in
theorem cols_cc_ge (n L : ℕ) (hn : BlockProduct.cutoff B (Finset.range L) ≤ n) :
    ∀ s ∈ cols 𝔭 (cc n), L ≤ s := by
  intro s hs
  have hsB := cols_cc_subset B hdis cc hev n hs
  have hdj := BlockProduct.disjoint_of_cutoff_le B hdis (Finset.range L) hn
  by_contra hlt
  exact Finset.disjoint_left.mp hdj (Finset.mem_range.mpr (by omega)) hsB

include hdis hconf hev in
theorem cols_cc_above (i n : ℕ) (hn : n0 q B i ≤ n) :
    ∀ s ∈ cols 𝔭 (cc n), ∃ m ≥ i, apos q b m = s := by
  intro s hs
  have hsB := cols_cc_subset B hdis cc hev n hs
  obtain ⟨m, rfl⟩ := hconf n s hsB
  refine ⟨m, ?_, rfl⟩
  by_contra hlt
  push Not at hlt
  have hdj := BlockProduct.disjoint_of_cutoff_le B hdis ((Finset.range i).image (apos q b))
    (le_trans (le_max_right _ _) hn)
  exact Finset.disjoint_left.mp hdj (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hlt, rfl⟩) hsB

variable (hvalid : ∀ n, valid 𝔭 (cc n) = true)
  (hrank : ∀ n, 8 * Mq q b * (pp n).length + n + 1 ≤ rank (cc n))

include H hconf hev hvalid hrank in
theorem law_W_le (i n L : ℕ) (hn : n0 q B i ≤ n)
    (hL : BlockProduct.cutoff B (Finset.range L) ≤ n) :
    BlockProduct.law B hdis (W q 𝔭 cc n i) ≤
      (2 * q) * (lamQ (Mq q b) ^ (n + 1) + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7)) := by
  classical
  have habove := cols_cc_above B hdis hconf cc hev i n hn
  have hge := cols_cc_ge B hdis cc hev n L hL
  have hbadsum : ∑ s ∈ cols 𝔭 (cc n), ((2 : ℝ≥0∞)⁻¹) ^ gapLen s ≤
      2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) := by
    calc ∑ s ∈ cols 𝔭 (cc n), ((2 : ℝ≥0∞)⁻¹) ^ gapLen s
        = ∑ s ∈ cols 𝔭 (cc n), ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) * ((2 : ℝ≥0∞)⁻¹) ^ (s - L) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [← pow_add]
          congr 1
          have := hge s hs
          simp only [gapLen]
          omega
      _ = ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) *
            ∑ k ∈ (cols 𝔭 (cc n)).image (· - L), ((2 : ℝ≥0∞)⁻¹) ^ k := by
          rw [← Finset.mul_sum, Finset.sum_image]
          intro a ha c hc hac
          have := hge a ha
          have := hge c hc
          simp only at hac
          omega
      _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := by
          gcongr
          exact sum_le_tsum _
      _ = 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) := by
          rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  have hsub : W q 𝔭 cc n i ⊆ ⋃ e ∈ shiftSet q b i, (coupledEvent b 𝔭 (cc n) (modN q b i) e gapLen ∪
      ⋃ s ∈ cols 𝔭 (cc n), badW b (modN q b i) e s) := by
    intro X hX
    simp only [W, Set.mem_iUnion] at hX ⊢
    obtain ⟨e, he, hhit⟩ := hX
    obtain ⟨_, heN⟩ := shiftSet_lt H he
    exact ⟨e, he, shiftHit_subset H (cc n) (by omega) heN hhit⟩
  calc BlockProduct.law B hdis (W q 𝔭 cc n i)
      ≤ ∑ e ∈ shiftSet q b i, BlockProduct.law B hdis
          (coupledEvent b 𝔭 (cc n) (modN q b i) e gapLen ∪
            ⋃ s ∈ cols 𝔭 (cc n), badW b (modN q b i) e s) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _e ∈ shiftSet q b i, (lamQ (Mq q b) ^ (n + 1) + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7)) := by
        apply Finset.sum_le_sum
        intro e he
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · refine (law_coupled_le H B hdis hconf (cc n) (hvalid n) i habove he).trans ?_
          exact pow_le_pow_of_le_one bot_le (lamQ_le_one (Mq q b)) (by have := hrank n; omega)
        · refine (measure_biUnion_finset_le _ _).trans (le_trans ?_ hbadsum)
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨m, _, rfl⟩ := habove s hs
          exact law_badW_le H B hdis hconf _ _ _
    _ ≤ (2 * q) * (lamQ (Mq q b) ^ (n + 1) + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast card_shiftSet_le i

include H hconf hev hvalid hrank in
theorem law_iInter_W (i : ℕ) :
    BlockProduct.law B hdis (⋂ (n : ℕ) (_ : n0 q B i ≤ n), W q 𝔭 cc n i) = 0 := by
  have hbound : ∀ k : ℕ, BlockProduct.law B hdis (⋂ (n : ℕ) (_ : n0 q B i ≤ n), W q 𝔭 cc n i) ≤
      (2 * q) * (lamQ (Mq q b) ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) := by
    intro k
    set n := max (n0 q B i) (max (BlockProduct.cutoff B (Finset.range k)) k)
    have hn1 : n0 q B i ≤ n := le_max_left _ _
    have hn2 : BlockProduct.cutoff B (Finset.range k) ≤ n :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hn3 : k ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    calc _ ≤ BlockProduct.law B hdis (W q 𝔭 cc n i) :=
          measure_mono (Set.iInter₂_subset (s := fun (n : ℕ) (_ : n0 q B i ≤ n) => W q 𝔭 cc n i) n
            hn1)
      _ ≤ (2 * q) * (lamQ (Mq q b) ^ (n + 1) + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) :=
          law_W_le H B hdis hconf pp cc hev hvalid hrank i n k hn1 hn2
      _ ≤ (2 * q) * (lamQ (Mq q b) ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) :=
          mul_le_mul_right (add_le_add
            (pow_le_pow_of_le_one bot_le (lamQ_le_one (Mq q b)) (by omega : k ≤ n + 1)) le_rfl) _
  have hq1 : 1 ≤ Mq q b := one_le_M H
  have htend : Tendsto
      (fun k : ℕ => (2 * q : ℝ≥0∞) * (lamQ (Mq q b) ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => lamQ (Mq q b) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (lamQ_lt_one (Mq q b) hq1)
    have h2 : Tendsto (fun k : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have h3 : Tendsto (fun k : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) atTop (𝓝 0) :=
      h2.comp (tendsto_add_atTop_nat 7)
    have h4 : Tendsto (fun k : ℕ => 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) atTop (𝓝 (2 * 0)) :=
      ENNReal.Tendsto.const_mul h3 (Or.inr (by norm_num))
    rw [mul_zero] at h4
    have h5 : Tendsto (fun k : ℕ => lamQ (Mq q b) ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) atTop
        (𝓝 (0 + 0)) := h1.add h4
    rw [add_zero] at h5
    have h6 : Tendsto
        (fun k : ℕ => (2 * q : ℝ≥0∞) * (lamQ (Mq q b) ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)))
        atTop (𝓝 ((2 * q : ℝ≥0∞) * 0)) := ENNReal.Tendsto.const_mul h5
          (Or.inr (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top q)))
    rwa [mul_zero] at h6
  exact le_antisymm (ge_of_tendsto' htend hbound) bot_le

omit [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] [NeZero b] in
theorem prefixList_set (Z : ℕ → Fin q) (f β : ℕ) (h : Fin q) :
    (prefixList Z f).set β h = prefixList (Function.update Z β h) f := by
  apply List.ext_getElem
  · simp [prefixList]
  · intro r h1 h2
    simp only [List.getElem_set, prefixList, List.getElem_map, List.getElem_range]
    split_ifs with hr
    · subst hr; simp
    · rw [Function.update_of_ne (Ne.symm hr)]

include H hdis hconf hev hvalid hrank in
/-- **A true block resolves the blind spot.** -/
theorem resolves_of [NeZero q] (X : ℕ → Fin b) (hX : General.KLRandom b X)
    (hblocks : ∀ n, X ∈ (B n).event) (hcc : ∀ n, cc n ∈ AffineDescription.run (pp n))
    (i n : ℕ) (hn : n0 q B i ≤ n) (hW : X ∉ W q 𝔭 cc n i) : Resolves b 𝔭 (Yof q X) i := by
  classical
  have hq := two_le_q H
  have hb := H.hb
  set x := realOf b X with hxdef
  have hnot := notEventuallyTop_of_klRandom hb hX
  obtain ⟨hx0, hx1⟩ := realOf_mem H hnot
  set Y := Yof q X with hYdef
  have hY : NotEventuallyTop q Y := notEventuallyTop_expansion (b := q) hq hx0 hx1
  have hYx : realOf q Y = x := realOf_expansion (b := q) hq hx0 hx1
  set β := rho q b i
  set c := cc n
  -- non-integrality of every scaled hypothesis
  have hnd : ∀ (h : Fin q) (w : ℕ) (k : ℤ), (b : ℝ) ^ w * realOf q (hypSeq q Y β h) ≠ k := by
    intro h w k hk
    have hupd := realOf_update (b := q) hq Y β h
    rw [hYx] at hupd
    have hr : x = ((k : ℚ) / (b : ℚ) ^ w -
        (((h : ℕ) : ℚ) - ((Y β : ℕ) : ℚ)) / (q : ℚ) ^ (β + 1) : ℚ) := by
      have hbw : (0 : ℝ) < (b : ℝ) ^ w := by
        have : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
        positivity
      have hk' : realOf q (hypSeq q Y β h) = (k : ℝ) / (b : ℝ) ^ w := by
        rw [eq_div_iff hbw.ne', mul_comm]; exact hk
      unfold hypSeq at hk'
      rw [hupd] at hk'
      push_cast
      linarith
    exact irrational_of_klRandom hb hX _ hr
  -- every hypothesis is eventually decided
  have hdec : ∀ h : Fin q, ∃ F, ∀ f ≥ F,
      decided q b (prefixList (hypSeq q Y β h) f) f (width c) = true :=
    fun h => eventually_decided hq hb (notEventuallyTop_update hY β h) (width c)
      (hnd h (width c))
  choose F hF using hdec
  -- the satisfying hypotheses are exactly the true one
  have hsat : ∀ (h : Fin q) (f : ℕ), f ≥ F h →
      (sat q b 𝔭 c (prefixList (hypSeq q Y β h) f) f = true ↔ h = Y β) := by
    intro h f hf
    rw [sat_iff hq hb (Z := hypSeq q Y β h) (notEventuallyTop_update hY β h) c f (hF h f hf)]
    constructor
    · intro hmem
      by_contra hne
      apply hW
      have hne' : (h : ℕ) ≠ (Yof q X β : ℕ) := fun heq => hne (Fin.ext heq)
      have hshift := hyp_eq_fract hq hx0 hx1 β h hne'
      have he : shiftNum (q ^ (β + 1)) h (Yof q X β) ∈ shiftSet q b i := by
        obtain ⟨j, hj0, hjq, hj⟩ := shiftNum_mem (q ^ (β + 1)) h.isLt (Yof q X β).isLt hne'
        simp only [shiftSet, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image, modN]
        rcases hj with hj | hj
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨j, ⟨hj0, hjq⟩, hj.symm⟩
      simp only [W, Set.mem_iUnion]
      refine ⟨_, he, hnot, ?_⟩
      have : hypSeq q Y β h = Function.update (expansion q (by omega) (realOf b X)) β h := rfl
      rw [this, hshift] at hmem
      unfold modN
      exact hmem
    · intro heq
      subst heq
      have hself : hypSeq q Y β (Y β) = Y := Function.update_eq_self β Y
      rw [hself, hYx, expansion_realOf hb X hnot, hev n]
      exact hblocks n
  let Fmax := (Finset.univ : Finset (Fin q)).sup F
  have hFmax : ∀ h : Fin q, F h ≤ Fmax := fun h => Finset.le_sup (Finset.mem_univ h)
  refine ⟨pp n, c, hcc n, ?_, Fmax, fun f hf _ => ?_⟩
  · apply eligible_of H (hvalid n)
    · have := hrank n
      have : i + 9 ≤ n := le_trans (le_max_left _ _) hn
      omega
    · exact cols_cc_above B hdis hconf cc hev i n hn
  · have hset : ∀ h : Fin q, ((prefixList Y f).set β 0).set β h =
        prefixList (hypSeq q Y β h) f := by
      intro h
      rw [List.set_set, prefixList_set]
      rfl
    unfold verdict
    have hall : Klr.EffectiveScan.boundedAll
        (fun h => decided q b (((prefixList Y f).set β 0).set β h) f (width c)) q = true := by
      rw [Klr.EffectiveScan.boundedAll_eq_true]
      intro h hh
      rw [hset ⟨h, hh⟩]
      exact hF ⟨h, hh⟩ f ((hFmax _).trans hf)
    rw [ite_eq_left hall]
    apply unique_eq_of (Y β).isLt
    intro h hh
    rw [hset ⟨h, hh⟩, hsat ⟨h, hh⟩ f ((hFmax _).trans hf), Fin.ext_iff]

end Resolution

/-! ### The separation -/

/-- **KL randomness in base `b` does not imply KL randomness in base `q`** (digit sequences),
for admissible `q, b`. -/
theorem exists_klb_not_klq {q : ℕ} (H : Good q b) :
    ∃ X : ℕ → Fin b, General.KLRandom b X ∧
      ¬ General.KLRandom q (expansion q (by have := two_le_q H; omega) (realOf b X)) := by
  have hb := H.hb
  have hq := two_le_q H
  have : NeZero b := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < b) := ⟨by omega⟩
  have : Fact b.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have : Fact (b.minFac ∣ b) := ⟨Nat.minFac_dvd b⟩
  obtain ⟨s, hs⟩ := StageEnumeration.exists_surjective (𝔯 := b)
  obtain ⟨Hp, hHp, hpools⟩ := SetPools.exists_fixed_partitions_set_pools (𝔯 := b)
    (computable_apos q b) (apos_strictMono H) (fun i => (s i).normalize.scan)
  have hpool : ConfinedStageConstruction.PoolSupply s Hp (fun _ c => c ∈ Set.range (apos q b)) :=
    fun n η hη z => hpools (n + 1) η hη z
  obtain ⟨B, V, hdis, hconf, hest, -, hprog⟩ :=
    ConfinedStageConstruction.exists_sequenceK (𝔭 := b.minFac) (8 * Mq q b) s Hp hHp _ hpool
  choose pp cc hcc hvalid _ hrank hev using hprog
  have hkl : ∀ᵐ X ∂BlockProduct.law B hdis, KLBase.KLRandom b X :=
    ae_klRandom_of_stage_estimates B hdis V (fun t => by
      obtain ⟨i, rfl⟩ := hs t
      exact ⟨Hp i, i, hest i⟩)
  have hres : ∀ᵐ X ∂BlockProduct.law B hdis, ∀ i, ∃ n, n0 q B i ≤ n ∧ X ∉ W q b.minFac cc n i := by
    rw [ae_all_iff]
    intro i
    have h0 := law_iInter_W H B hdis hconf pp cc hev hvalid hrank i
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with X hX
    simp only [Set.mem_iInter, not_forall] at hX
    obtain ⟨n, hn, hXn⟩ := hX
    exact ⟨n, hn, hXn⟩
  have hall := (hkl.and (BlockProduct.ae_all_blocks B hdis)).and
    (hres.and (ae_eventually_not_misled H B hdis hconf))
  obtain ⟨X, ⟨hXkl, hXb⟩, hXres, hXmis⟩ := hall.exists
  have hX : General.KLRandom b X := (general_klRandom_iff X).mpr hXkl
  refine ⟨X, hX, ?_⟩
  have hnot := notEventuallyTop_of_klRandom hb hX
  obtain ⟨hx0, hx1⟩ := realOf_mem H hnot
  have hY : NotEventuallyTop q (Yof q X) := notEventuallyTop_expansion (b := q) hq hx0 hx1
  have hsucc : (attacker q b b.minFac H).Succeeds (Yof q X) := by
    apply succeeds_of_resolves (Yof q X) H hY
    · intro i
      obtain ⟨n, hn, hW⟩ := hXres i
      exact resolves_of H B hdis hconf pp cc hev hvalid hrank X hX hXb hcc i n hn hW
    · obtain ⟨I, hI⟩ := eventually_atTop.mp hXmis
      exact ⟨I, fun i hi hmis => hI i hi ⟨hnot, hmis⟩⟩
  exact fun hR => hR _ hsucc

/-- **Theorem A for `q = P R`** (`P ≥ 2` coprime to `b`, `R ≥ 2` with `R ∣ b^e`): some real in
`[0, 1)` has a KL random base-`b` expansion and a base-`q` expansion that is not KL random. -/
theorem exists_real_klb_not_klq {q : ℕ} (H : Good q b) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal b (by have := H.hb; omega) x ∧
      ¬ KLReal q (by have := two_le_q H; omega) x := by
  obtain ⟨X, hX, hnY⟩ := exists_klb_not_klq H
  have hnot := notEventuallyTop_of_klRandom H.hb hX
  obtain ⟨hx0, hx1⟩ := realOf_mem H hnot
  refine ⟨realOf b X, hx0, hx1, ?_, hnY⟩
  unfold KLReal
  rw [expansion_realOf H.hb X hnot]
  exact hX

end KLIndep.Gen4
