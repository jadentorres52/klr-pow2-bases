module

public import KLIndep.Prob23
public import KLIndep.SetPools
public import KLIndep.FreeCorollary
public import KLGen.LM.ConfinedStageConstruction
public import KLGen.LM.StageEnumeration
public import KLGen.LM.StageEstimates

/-!
# KL randomness in base 2 does not imply KL randomness in base 3

The binary Liu–Meng block law with every block on the positions `apos m` gives almost surely a
sequence `X` that is KL random in base 2 (`KLGen`). Almost surely, every blind spot `rho i` is
resolved by one of the true blocks, and only finitely many indices have a misleading eligible code
(`KLIndep.Prob23`). Hence the base-3 attacker succeeds on the ternary expansion of the real written
by `X` (`KLIndep.Attack.succeeds_of_resolves`).
-/

@[expose] public section

namespace KLIndep.Separation23

open MeasureTheory ProbabilityTheory Filter KLBase KLGen KLGen.AffineCode KLIndep.Tower
open KLIndep.Slice KLIndep.RankBound KLIndep.ShiftCode KLIndep.Attack KLIndep.Prob23
open scoped ENNReal BigOperators Topology

/-! ### Consequences of KL randomness -/

theorem floor_natCast_div (m d : ℕ) (hd : 0 < d) : ⌊(m : ℝ) / d⌋₊ = m / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hd']
    exact_mod_cast Nat.div_mul_le_self m d
  · rw [div_lt_iff₀ hd']
    have := Nat.lt_div_mul_add (a := m) hd
    exact_mod_cast (by rw [Nat.add_mul, one_mul]; exact this : m < (m / d + 1) * d)

theorem notEventuallyTop_of_klRandom {X : ℕ → Fin 2} (hX : General.KLRandom 2 X) :
    NotEventuallyTop 2 X := by
  intro n
  by_contra hcon
  push Not at hcon
  have hconst : ∀ m, n ≤ m → X m = 1 := by
    intro m hm
    have := hcon m hm
    have h2 := (X m).isLt
    exact Fin.ext (by simp only [Fin.val_one]; omega)
  exact general_not_klRandom_of_computable (by norm_num)
    (computable_of_eventually_const X n 1 hconst) hX

theorem irrational_of_klRandom {X : ℕ → Fin 2} (hX : General.KLRandom 2 X) (q : ℚ) :
    realOf 2 X ≠ q := by
  intro hq
  have hnot := notEventuallyTop_of_klRandom hX
  have hx0 := realOf_nonneg (b := 2) (by norm_num) X
  have hexp := expansion_realOf (b := 2) (by norm_num) X hnot
  rw [hq] at hexp hx0
  have hq0 : 0 ≤ q := by exact_mod_cast hx0
  set a := q.num.toNat
  set d := q.den
  have hqa : (q : ℝ) = (a : ℝ) / d := by
    have h1 : (q.num : ℝ) = (a : ℝ) := by
      have : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq0
      exact_mod_cast (Int.toNat_of_nonneg this).symm
    rw [← h1]
    exact_mod_cast (Rat.num_div_den q).symm
  have hd : 0 < d := q.den_pos
  have hcomp : Computable X := by
    have hform :
        X = fun n => (⟨(2 ^ (n + 1) * a / d) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) := by
      funext n
      rw [← hexp]
      apply Fin.ext
      simp only [expansion, digitNat, hqa]
      congr 1
      rw [show ((2 : ℕ) : ℝ) ^ (n + 1) * ((a : ℝ) / d) = ((2 ^ (n + 1) * a : ℕ) : ℝ) / d by
        push_cast; ring]
      exact floor_natCast_div _ _ hd
    rw [hform]
    have h1 : Primrec (fun n : ℕ => (2 ^ (n + 1) * a / d) % 2) :=
      Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.nat_mul.comp
        (primrec_pow.comp (Primrec.const 2) Primrec.succ) (Primrec.const a)) (Primrec.const d))
        (Primrec.const 2)
    exact (Primrec.fin_val_iff.mp h1).to_comp
  exact general_not_klRandom_of_computable (by norm_num) hcomp hX

/-! ### Eligibility from its specification -/

theorem eligible_of {c : Data} {len i : ℕ} (hv : valid 2 c = true) (hr : 2 * len + i + 10 ≤ rank c)
    (hcols : ∀ s ∈ cols 2 c, ∃ m ≥ i, apos m = s) : eligible c len i = true := by
  simp only [eligible, hv, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, hr, true_and]
  rw [Klr.EffectiveScan.boundedAll_eq_true]
  intro j hj
  cases hcn : colNonzero c j with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    have hjc : j ∈ cols 2 c := by
      simp only [cols, Finset.mem_filter, Finset.mem_range]
      refine ⟨hj, ?_⟩
      unfold colNonzero at hcn
      by_contra hcon
      push Not at hcon
      have : Klr.EffectiveScan.boundedAll (fun r => decide (entry (rows c) r j % 2 = 0)) (rank c) =
          true := by
        rw [Klr.EffectiveScan.boundedAll_eq_true]
        intro r hr'
        simp [hcon r hr']
      rw [this] at hcn
      cases hcn
    obtain ⟨m, hm, rfl⟩ := hcols j hjc
    unfold isPoint
    cases hb : Klr.EffectiveScan.boundedAll
      (fun m' => !(decide (i ≤ m') && decide (apos m' = apos m))) (apos m + 1) with
    | false => rfl
    | true =>
      have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hb m (by have := le_apos m; omega)
      simp [hm] at this

/-! ### Resolution by the true blocks -/

section Resolution

variable (B : ℕ → AffineBlock 2 2)
  (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))
  (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range apos)
  (pp : ℕ → List Bool) (cc : ℕ → Data)

/-- Wrong hypotheses at the blind spot `rho i` satisfying the code of block `n`. -/
def W (n i : ℕ) : Set (ℕ → Fin 2) := ⋃ e ∈ shiftSet i, shiftHit (cc n) (modN i) e

/-- The first block index usable for the blind spot `rho i`. -/
noncomputable def n0 (i : ℕ) : ℕ :=
  max (i + 9) (BlockProduct.cutoff B ((Finset.range i).image apos))

include hdis in
theorem block_event_nonempty (n : ℕ) : (B n).event.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := BlockProduct.law_block_event B hdis n
  rw [h, measure_empty] at this
  exact zero_ne_one this

variable (hev : ∀ n, AffineCode.event 2 2 (cc n) = (B n).event)

include hdis hev in
theorem cols_cc_subset (n : ℕ) : cols 2 (cc n) ⊆ (B n).support :=
  cols_subset_support (B n) (cc n) (hev n) (block_event_nonempty B hdis n)

include hdis hev in
theorem cols_cc_ge (n L : ℕ) (hn : BlockProduct.cutoff B (Finset.range L) ≤ n) :
    ∀ s ∈ cols 2 (cc n), L ≤ s := by
  intro s hs
  have hsB := cols_cc_subset B hdis cc hev n hs
  have hdj := BlockProduct.disjoint_of_cutoff_le B hdis (Finset.range L) hn
  by_contra hlt
  exact Finset.disjoint_left.mp hdj (Finset.mem_range.mpr (by omega)) hsB

include hdis hconf hev in
theorem cols_cc_above (i n : ℕ) (hn : n0 B i ≤ n) : ∀ s ∈ cols 2 (cc n), ∃ m ≥ i, apos m = s := by
  intro s hs
  have hsB := cols_cc_subset B hdis cc hev n hs
  obtain ⟨m, rfl⟩ := hconf n s hsB
  refine ⟨m, ?_, rfl⟩
  by_contra hlt
  push Not at hlt
  have hdj := BlockProduct.disjoint_of_cutoff_le B hdis ((Finset.range i).image apos)
    (le_trans (le_max_right _ _) hn)
  exact Finset.disjoint_left.mp hdj (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hlt, rfl⟩) hsB

variable (hvalid : ∀ n, valid 2 (cc n) = true)
  (hrank : ∀ n, 2 * (pp n).length + n + 1 ≤ rank (cc n))

include hconf hev hvalid hrank in
theorem law_W_le (i n L : ℕ) (hn : n0 B i ≤ n) (hL : BlockProduct.cutoff B (Finset.range L) ≤ n) :
    BlockProduct.law B hdis (W cc n i) ≤ 4 * (lam ^ (n + 1) + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7)) := by
  classical
  have habove := cols_cc_above B hdis hconf cc hev i n hn
  have hge := cols_cc_ge B hdis cc hev n L hL
  have hcard : (shiftSet i).card ≤ 4 := by
    unfold shiftSet
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_insert_le _ _))))
  have hbadsum : ∑ s ∈ cols 2 (cc n), ((2 : ℝ≥0∞)⁻¹) ^ gapLen s ≤ 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) := by
    calc ∑ s ∈ cols 2 (cc n), ((2 : ℝ≥0∞)⁻¹) ^ gapLen s
        = ∑ s ∈ cols 2 (cc n), ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) * ((2 : ℝ≥0∞)⁻¹) ^ (s - L) := by
          apply Finset.sum_congr rfl
          intro s hs
          rw [← pow_add]
          congr 1
          have := hge s hs
          simp only [gapLen]
          omega
      _ = ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) * ∑ k ∈ (cols 2 (cc n)).image (· - L), ((2 : ℝ≥0∞)⁻¹) ^ k := by
          rw [← Finset.mul_sum, Finset.sum_image]
          intro a ha b hb hab
          have := hge a ha
          have := hge b hb
          simp only at hab
          omega
      _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) * ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k := by
          gcongr
          exact sum_le_tsum _
      _ = 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7) := by
          rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  have hsub : W cc n i ⊆ ⋃ e ∈ shiftSet i, (coupledEvent 2 2 (cc n) (modN i) e gapLen ∪
      ⋃ s ∈ cols 2 (cc n), badW (modN i) e s) := by
    intro X hX
    simp only [W, Set.mem_iUnion] at hX ⊢
    obtain ⟨e, he, hhit⟩ := hX
    obtain ⟨_, heN⟩ := shiftSet_lt he
    exact ⟨e, he, shiftHit_subset (cc n) (by omega) heN hhit⟩
  calc BlockProduct.law B hdis (W cc n i)
      ≤ ∑ e ∈ shiftSet i, BlockProduct.law B hdis (coupledEvent 2 2 (cc n) (modN i) e gapLen ∪
          ⋃ s ∈ cols 2 (cc n), badW (modN i) e s) :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ _e ∈ shiftSet i, (lam ^ (n + 1) + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7)) := by
        apply Finset.sum_le_sum
        intro e he
        refine (measure_union_le _ _).trans (add_le_add ?_ ?_)
        · refine (law_coupled_le B hdis hconf (cc n) (hvalid n) i habove he).trans ?_
          exact pow_le_pow_of_le_one bot_le lam_le_one (by have := hrank n; omega)
        · refine (measure_biUnion_finset_le _ _).trans (le_trans ?_ hbadsum)
          apply Finset.sum_le_sum
          intro s hs
          obtain ⟨m, _, rfl⟩ := habove s hs
          exact law_badW_le B hdis hconf _ _ _
    _ ≤ 4 * (lam ^ (n + 1) + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (L + 7)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact_mod_cast hcard

include hconf hev hvalid hrank in
theorem law_iInter_W (i : ℕ) :
    BlockProduct.law B hdis (⋂ (n : ℕ) (_ : n0 B i ≤ n), W cc n i) = 0 := by
  have hlam : lam < 1 := lt_of_le_of_ne lam_le_one (by
    intro h
    have := two_lam_sq_lt
    rw [h] at this
    norm_num at this)
  have hbound : ∀ k : ℕ, BlockProduct.law B hdis (⋂ (n : ℕ) (_ : n0 B i ≤ n), W cc n i) ≤
      4 * (lam ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) := by
    intro k
    set n := max (n0 B i) (max (BlockProduct.cutoff B (Finset.range k)) k)
    have hn1 : n0 B i ≤ n := le_max_left _ _
    have hn2 : BlockProduct.cutoff B (Finset.range k) ≤ n :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hn3 : k ≤ n := (le_max_right _ _).trans (le_max_right _ _)
    calc _ ≤ BlockProduct.law B hdis (W cc n i) :=
          measure_mono (Set.iInter₂_subset (s := fun (n : ℕ) (_ : n0 B i ≤ n) => W cc n i) n hn1)
      _ ≤ 4 * (lam ^ (n + 1) + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) :=
          law_W_le B hdis hconf pp cc hev hvalid hrank i n k hn1 hn2
      _ ≤ 4 * (lam ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) :=
          mul_le_mul_right (add_le_add
            (pow_le_pow_of_le_one bot_le lam_le_one (by omega : k ≤ n + 1)) le_rfl) 4
  have htend : Tendsto (fun k : ℕ => 4 * (lam ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => lam ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlam
    have h2 : Tendsto (fun k : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ k) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    have h3 : Tendsto (fun k : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) atTop (𝓝 0) :=
      h2.comp (tendsto_add_atTop_nat 7)
    have h4 : Tendsto (fun k : ℕ => 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) atTop (𝓝 (2 * 0)) :=
      ENNReal.Tendsto.const_mul h3 (Or.inr (by norm_num))
    rw [mul_zero] at h4
    have h5 : Tendsto (fun k : ℕ => lam ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7)) atTop (𝓝 (0 + 0)) :=
      h1.add h4
    rw [add_zero] at h5
    have h6 : Tendsto (fun k : ℕ => 4 * (lam ^ k + 2 * ((2 : ℝ≥0∞)⁻¹) ^ (k + 7))) atTop
        (𝓝 (4 * 0)) := ENNReal.Tendsto.const_mul h5 (Or.inr (by norm_num))
    rwa [mul_zero] at h6
  exact le_antisymm (ge_of_tendsto' htend hbound) bot_le

theorem prefixList_set (Z : ℕ → Fin 3) (f β : ℕ) (h : Fin 3) :
    (prefixList Z f).set β h = prefixList (Function.update Z β h) f := by
  apply List.ext_getElem
  · simp [prefixList]
  · intro q h1 h2
    simp only [List.getElem_set, prefixList, List.getElem_map, List.getElem_range]
    split_ifs with hq
    · subst hq; simp
    · rw [Function.update_of_ne (Ne.symm hq)]

theorem pick3_spec (y : Fin 3) (s : Fin 3 → Bool) (hs : ∀ h, s h = true ↔ h = y) :
    pick3 (s 0, s 1, s 2) = some (y : ℕ) := by
  have e : ∀ h, s h = decide (h = y) := by
    intro h
    by_cases hh : h = y
    · rw [(hs h).mpr hh, decide_eq_true hh]
    · rw [decide_eq_false hh]
      exact Bool.eq_false_iff.mpr (fun h' => hh ((hs h).mp h'))
  rw [e 0, e 1, e 2]
  fin_cases y <;> rfl

include hdis hconf hev hvalid hrank in
/-- **A true block resolves the blind spot.** -/
theorem resolves_of (X : ℕ → Fin 2) (hX : General.KLRandom 2 X)
    (hblocks : ∀ n, X ∈ (B n).event) (hcc : ∀ n, cc n ∈ AffineDescription.run (pp n))
    (i n : ℕ) (hn : n0 B i ≤ n) (hW : X ∉ W cc n i) : Resolves (Yof X) i := by
  classical
  set x := realOf 2 X with hxdef
  have hnot := notEventuallyTop_of_klRandom hX
  obtain ⟨hx0, hx1⟩ := realOf_two_mem hnot
  set Y := Yof X with hYdef
  have hY : NotEventuallyTop 3 Y := notEventuallyTop_expansion (b := 3) (by norm_num) hx0 hx1
  have hYx : realOf 3 Y = x := realOf_expansion (b := 3) (by norm_num) hx0 hx1
  set β := rho i
  set c := cc n
  -- non-integrality of every scaled hypothesis
  have hnd : ∀ (h : Fin 3) (w : ℕ) (k : ℤ), (2 : ℝ) ^ w * realOf 3 (hypSeq Y β h) ≠ k := by
    intro h w k hk
    have hupd := realOf_update (b := 3) (by norm_num) Y β h
    rw [hYx] at hupd
    have hq : x = ((k : ℚ) / 2 ^ w - (((h : ℕ) : ℚ) - ((Y β : ℕ) : ℚ)) / 3 ^ (β + 1) : ℚ) := by
      have h2w : (0 : ℝ) < 2 ^ w := by positivity
      have hk' : realOf 3 (hypSeq Y β h) = (k : ℝ) / 2 ^ w := by
        rw [eq_div_iff h2w.ne', mul_comm]; exact hk
      unfold hypSeq at hk'
      rw [hupd] at hk'
      push_cast
      linarith
    exact irrational_of_klRandom hX _ hq
  -- every hypothesis is eventually decided
  have hdec : ∀ h : Fin 3, ∃ F, ∀ f ≥ F, decided (prefixList (hypSeq Y β h) f) f (width c) = true :=
    fun h => eventually_decided (notEventuallyTop_update hY β h) (width c) (hnd h (width c))
  choose F hF using hdec
  -- the satisfying hypotheses are exactly the true one
  have hsat : ∀ (h : Fin 3) (f : ℕ), f ≥ F h →
      (sat c (prefixList (hypSeq Y β h) f) f = true ↔ h = Y β) := by
    intro h f hf
    rw [sat_iff (Z := hypSeq Y β h) (notEventuallyTop_update hY β h) c f (hF h f hf)]
    constructor
    · intro hmem
      by_contra hne
      apply hW
      have hne' : (h : ℕ) ≠ (Yof X β : ℕ) := fun heq => hne (Fin.ext heq)
      have hshift := hyp_eq_fract hx0 hx1 β h hne'
      have he : shiftNum (3 ^ (β + 1)) h (Yof X β) ∈ shiftSet i := by
        have := shiftNum_mem (3 ^ (β + 1)) h.isLt (Yof X β).isLt hne'
        simp only [shiftSet, modN, Finset.mem_insert, Finset.mem_singleton]
        exact this
      simp only [W, Set.mem_iUnion]
      refine ⟨_, he, hnot, ?_⟩
      have : hypSeq Y β h = Function.update (expansion 3 (by norm_num) (realOf 2 X)) β h := rfl
      rw [this, hshift] at hmem
      unfold modN
      exact hmem
    · intro heq
      subst heq
      have hself : hypSeq Y β (Y β) = Y := Function.update_eq_self β Y
      rw [hself, hYx, expansion_realOf (b := 2) (by norm_num) X hnot, hev n]
      exact hblocks n
  refine ⟨pp n, c, hcc n, ?_, max (F 0) (max (F 1) (F 2)), fun f hf _ => ?_⟩
  · apply eligible_of (hvalid n)
    · have := hrank n
      have : i + 9 ≤ n := le_trans (le_max_left _ _) hn
      omega
    · exact cols_cc_above B hdis hconf cc hev i n hn
  · have hf0 : f ≥ F 0 := le_trans (le_max_left _ _) hf
    have hf1 : f ≥ F 1 := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hf
    have hf2 : f ≥ F 2 := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hf
    have hset : ∀ h : Fin 3, ((prefixList Y f).set β 0).set β h = prefixList (hypSeq Y β h) f := by
      intro h
      rw [List.set_set, prefixList_set]
      rfl
    unfold verdict
    rw [show ((prefixList Y f).set β 0).set β 0 = prefixList (hypSeq Y β 0) f from hset 0,
      show ((prefixList Y f).set β 0).set β 1 = prefixList (hypSeq Y β 1) f from hset 1,
      show ((prefixList Y f).set β 0).set β 2 = prefixList (hypSeq Y β 2) f from hset 2,
      hF 0 f hf0, hF 1 f hf1, hF 2 f hf2]
    simp only [Bool.and_self, ite_true]
    exact pick3_spec (Y β) (fun h => sat c (prefixList (hypSeq Y β h) f) f) (fun h =>
      hsat h f (by fin_cases h <;> assumption))

end Resolution

/-! ### The separation -/

instance : Fact (1 < 2) := ⟨by norm_num⟩

/-- **KL randomness in base 2 does not imply KL randomness in base 3** (digit sequences). -/
theorem exists_kl2_not_kl3 :
    ∃ X : ℕ → Fin 2, General.KLRandom 2 X ∧ ¬ General.KLRandom 3 (Yof X) := by
  obtain ⟨s, hs⟩ := StageEnumeration.exists_surjective (𝔯 := 2)
  obtain ⟨H, hH, hpools⟩ := SetPools.exists_fixed_partitions_set_pools (𝔯 := 2) computable_apos
    apos_strictMono (fun i => (s i).normalize.scan)
  have hpool : ConfinedStageConstruction.PoolSupply s H (fun _ b => b ∈ Set.range apos) :=
    fun n η hη z => hpools (n + 1) η hη z
  obtain ⟨B, V, hdis, hconf, hest, hprog⟩ :=
    ConfinedStageConstruction.exists_sequence (𝔭 := 2) s H hH _ hpool
  choose pp cc hcc hvalid hrank hev using hprog
  have hkl : ∀ᵐ X ∂BlockProduct.law B hdis, KLBase.KLRandom 2 X :=
    ae_klRandom_of_stage_estimates B hdis V (fun t => by
      obtain ⟨i, rfl⟩ := hs t
      exact ⟨H i, i, hest i⟩)
  have hres : ∀ᵐ X ∂BlockProduct.law B hdis, ∀ i, ∃ n, n0 B i ≤ n ∧ X ∉ W cc n i := by
    rw [ae_all_iff]
    intro i
    have h0 := law_iInter_W B hdis hconf pp cc hev hvalid hrank i
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with X hX
    simp only [Set.mem_iInter, not_forall] at hX
    obtain ⟨n, hn, hXn⟩ := hX
    exact ⟨n, hn, hXn⟩
  have hall := (hkl.and (BlockProduct.ae_all_blocks B hdis)).and
    (hres.and (ae_eventually_not_misled B hdis hconf))
  obtain ⟨X, ⟨hXkl, hXb⟩, hXres, hXmis⟩ := hall.exists
  have hX : General.KLRandom 2 X := (general_klRandom_iff X).mpr hXkl
  refine ⟨X, hX, ?_⟩
  have hnot := notEventuallyTop_of_klRandom hX
  obtain ⟨hx0, hx1⟩ := realOf_two_mem hnot
  have hY : NotEventuallyTop 3 (Yof X) := notEventuallyTop_expansion (b := 3) (by norm_num) hx0 hx1
  have hsucc : attacker.Succeeds (Yof X) := by
    apply succeeds_of_resolves (Yof X) hY
    · intro i
      obtain ⟨n, hn, hW⟩ := hXres i
      exact resolves_of B hdis hconf pp cc hev hvalid hrank X hX hXb hcc i n hn hW
    · obtain ⟨I, hI⟩ := eventually_atTop.mp hXmis
      exact ⟨I, fun i hi hmis => hI i hi ⟨hnot, hmis⟩⟩
  exact fun hR => hR attacker hsucc

/-- **Theorem A, bases 2 and 3.** Some real in `[0, 1)` has a KL random binary expansion and a
ternary expansion that is not KL random. -/
theorem exists_real_kl2_not_kl3 :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ KLReal 2 (by norm_num) x ∧ ¬ KLReal 3 (by norm_num) x := by
  obtain ⟨X, hX, hnY⟩ := exists_kl2_not_kl3
  have hnot := notEventuallyTop_of_klRandom hX
  obtain ⟨hx0, hx1⟩ := realOf_two_mem hnot
  refine ⟨realOf 2 X, hx0, hx1, ?_, hnY⟩
  unfold KLReal
  rw [expansion_realOf (b := 2) (by norm_num) X hnot]
  exact hX

end KLIndep.Separation23
