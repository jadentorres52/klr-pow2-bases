module

public import KLIndep.AttackRun32
public import KLIndep.Prob23

/-!
# Probability estimates for the base-2 attacker against the ternary confined block law

Throughout, `B` is a family of binary affine blocks with pairwise disjoint supports inside the
positions `apos3 m`. The window after `apos3 m` has length `apos3 m + 7`; it contains no point of
the form `apos3 m'`, so its digits are free under the block law.

* `law_badWindow_le`: a window takes its single bad value with probability at most `2^-(g)`.
* `shiftHit_subset`: a shifted real satisfying a code lies in the coupled event or in a bad window.
* `law_misled_le`: the indices `i` at which some eligible code is satisfied by a wrong hypothesis
  have summable probabilities.
-/

@[expose] public section

namespace KLIndep.Prob32

open MeasureTheory ProbabilityTheory Filter KLBase KLGen KLGen.AffineCode KLIndep.Tower
open KLIndep.Slice KLIndep.RankBound KLIndep.ShiftCode KLIndep.Attack32
open KLIndep.Attack (codeAt prog)
open KLIndep.Prob23 (gapLen lam lam_le_one lam_ne_top two_lam_sq_lt tsum_list_bool tsum_programs
  tsum_misled_ne_top)
open scoped ENNReal BigOperators

instance fact_three_dvd_three : Fact (3 ∣ 3) := ⟨dvd_refl 3⟩
instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### Geometry of the confined positions -/

theorem apos3_gap (m : ℕ) : 2 * apos3 m + 7 < apos3 (m + 1) := by
  have h1 := apos3_add_one m
  have h2 := apos3_add_one (m + 1)
  have ht : texp2 (m + 1) = texp2 m + 2 ^ (rho2 (m + 1) - 3) := rfl
  have hle := texp2_le m
  have hr : rho2 m + 3 ≤ rho2 (m + 1) - 3 := by
    have : rho2 (m + 1) = 4 * 2 ^ rho2 m + 10 := rfl
    have := Nat.lt_pow_self (show 1 < 2 by norm_num) (n := rho2 m)
    omega
  have hp : 2 ^ (rho2 m + 3) ≤ 2 ^ (rho2 (m + 1) - 3) := Nat.pow_le_pow_right (by norm_num) hr
  have h5 : 2 ^ 8 ≤ 2 ^ rho2 m := Nat.pow_le_pow_right (by norm_num) (eight_le_rho2 m)
  rw [pow_add] at hp
  omega

theorem apos3_lt_apos3_iff {m m' : ℕ} : apos3 m < apos3 m' ↔ m < m' := apos3_strictMono.lt_iff_lt

/-- No window coordinate is a confined position. -/
theorem window_not_apos (m : ℕ) {q : ℕ} (hq : q ∈ windowCoords (apos3 m) (gapLen (apos3 m)))
    (m' : ℕ) : apos3 m' ≠ q := by
  simp only [windowCoords, gapLen, Finset.mem_Ico] at hq
  intro h
  subst h
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · have := apos3_strictMono hlt; omega
  · omega
  · have h1 : apos3 (m + 1) ≤ apos3 m' := apos3_strictMono.monotone hgt
    have := apos3_gap m
    omega

theorem windows_disjoint {m m' : ℕ} (hne : m ≠ m') :
    Disjoint (windowCoords (apos3 m) (gapLen (apos3 m)))
      (windowCoords (apos3 m') (gapLen (apos3 m'))) := by
  wlog hlt : m < m' generalizing m m'
  · exact (this hne.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro q h1 h2
  simp only [windowCoords, gapLen, Finset.mem_Ico] at h1 h2
  have h3 : apos3 (m + 1) ≤ apos3 m' := apos3_strictMono.monotone hlt
  have := apos3_gap m
  omega

/-! ### Bad windows -/

/-- The modulus of the blind spot `rho2 i`. -/
def modN (i : ℕ) : ℕ := 2 ^ (rho2 i + 1)

/-- The four shift numerators for the blind spot `rho2 i`. -/
def shiftSet (i : ℕ) : Finset ℕ := {1, modN i - 1}

theorem modN_ge (i : ℕ) : 512 ≤ modN i := by
  have h := eight_le_rho2 i
  calc 512 = 2 ^ 9 := by norm_num
    _ ≤ 2 ^ (rho2 i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem mem_shiftSet {i e : ℕ} (he : e ∈ shiftSet i) :
    e = 1 ∨ e = modN i - 1 := by
  simpa [shiftSet] using he

theorem shiftSet_lt {i e : ℕ} (he : e ∈ shiftSet i) : 0 < e ∧ e < modN i := by
  have := modN_ge i
  rcases mem_shiftSet he with rfl | rfl <;> omega

/-- The bad-window event at position `s`. -/
def badW (N e s : ℕ) : Set (ℕ → Fin 3) := {X | BadWindow X N e s (gapLen s)}

theorem badW_eq (N e s : ℕ) : badW N e s = {X | (fun D => D * N < (N - 3 ^ (s + 1) * e % N) *
    3 ^ gapLen s ∧ (N - 3 ^ (s + 1) * e % N) * 3 ^ gapLen s < (D + 1) * N)
      (winVal X s (gapLen s))} :=
  rfl

theorem uniform_badW_le (N e s : ℕ) :
    uniformMeasure 3 (badW N e s) ≤ ((2 : ℝ≥0∞)⁻¹) ^ gapLen s := by
  classical
  set M := (N - 3 ^ (s + 1) * e % N) * 3 ^ gapLen s
  rw [badW_eq, uniform_window (b := 3) s (gapLen s) (fun D => D * N < M ∧ M < (D + 1) * N)]
  have hcard : ((Finset.range (3 ^ gapLen s)).filter
      (fun D => D * N < M ∧ M < (D + 1) * N)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    have h1 : a * N < (b + 1) * N := ha.2.1.trans hb.2.2
    have h2 : b * N < (a + 1) * N := hb.2.1.trans ha.2.2
    have h1' : a < b + 1 := lt_of_mul_lt_mul_right h1 (Nat.zero_le N)
    have h2' : b < a + 1 := lt_of_mul_lt_mul_right h2 (Nat.zero_le N)
    omega
  calc (((Finset.range (3 ^ gapLen s)).filter (fun D => D * N < M ∧ M < (D + 1) * N)).card :
        ℝ≥0∞) * ((3 : ℝ≥0∞)⁻¹) ^ gapLen s
      ≤ 1 * ((3 : ℝ≥0∞)⁻¹) ^ gapLen s := by gcongr; exact_mod_cast hcard
    _ = ((3 : ℝ≥0∞)⁻¹) ^ gapLen s := one_mul _
    _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ gapLen s :=
        pow_le_pow_left₀ bot_le (ENNReal.inv_le_inv.mpr (by norm_num)) _

variable (B : ℕ → AffineBlock 3 3)
  (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))

theorem window_free (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range apos3) (m k : ℕ) :
    Disjoint (windowCoords (apos3 m) (gapLen (apos3 m))) (B k).support := by
  rw [Finset.disjoint_left]
  intro q hq hqB
  obtain ⟨m', hm'⟩ := hconf k q hqB
  exact window_not_apos m hq m' hm'

theorem law_badW_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range apos3) (N e m : ℕ) :
    BlockProduct.law B hdis (badW N e (apos3 m)) ≤ ((2 : ℝ≥0∞)⁻¹) ^ gapLen (apos3 m) := by
  set M := (N - 3 ^ (apos3 m + 1) * e % N) * 3 ^ gapLen (apos3 m)
  have hdep : DependsOn (fun X : ℕ → Fin 3 => X ∈ badW N e (apos3 m))
      (((∅ : Finset ℕ) ∪ windowCoords (apos3 m) (gapLen (apos3 m)) : Finset ℕ) : Set ℕ) := by
    rw [Finset.empty_union]
    intro X Y h
    exact window_dependsOn (b := 3) (apos3 m) (gapLen (apos3 m))
      (fun v => v * N < M ∧ M < (v + 1) * N) h
  apply Slice.law_le_of_slice B hdis (Finset.disjoint_empty_left _) (window_free B hconf m) _ hdep
  intro X
  have hsec : sec (badW N e (apos3 m)) (windowCoords (apos3 m) (gapLen (apos3 m))) X =
      badW N e (apos3 m) := by
    ext Y
    have := window_dependsOn (b := 3) (apos3 m) (gapLen (apos3 m))
      (fun v => v * N < M ∧ M < (v + 1) * N)
      (x := merge (windowCoords (apos3 m) (gapLen (apos3 m))) X Y) (y := Y)
      (fun n hn => by
        have hn' : n ∈ windowCoords (apos3 m) (gapLen (apos3 m)) := hn
        simp [merge, hn'])
    exact iff_of_eq this
  rw [hsec]
  exact uniform_badW_le N e (apos3 m)

/-! ### Shifted reals satisfying a code -/

/-- The binary expansion of the shifted real satisfies the code. -/
def shiftHit (c : Data) (N e : ℕ) : Set (ℕ → Fin 3) :=
  {X | NotEventuallyTop 3 X ∧
    expansion 3 (by norm_num) (Int.fract (realOf 3 X + (e : ℝ) / N)) ∈ AffineCode.event 3 3 c}

theorem shiftHit_subset (c : Data) {N e : ℕ} (hN : 0 < N) (he : e < N) :
    shiftHit c N e ⊆ coupledEvent 3 3 c N e gapLen ∪ ⋃ s ∈ cols 3 c, badW N e s := by
  rintro X ⟨hX, hmem⟩
  rcases shifted_mem_event (b := 3) (𝔭 := 3) (by norm_num) (dvd_refl 3) hX hN he gapLen c hmem with
    h | ⟨s, hs, hbad⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_biUnion hs hbad)

/-- **Coupled events of codes above `i`** are rare. -/
theorem law_coupled_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range apos3)
    (c : Data) (hc : valid 3 c = true) (i : ℕ) (hcols : ∀ s ∈ cols 3 c, ∃ m ≥ i, apos3 m = s)
    {e : ℕ} (he : e ∈ shiftSet i) :
    BlockProduct.law B hdis (coupledEvent 3 3 c (modN i) e gapLen) ≤
      ((69 : ℝ≥0∞) / 100) ^ rank c := by
  have hN : 0 < modN i := by have := modN_ge i; omega
  apply law_coupledEvent_le B hdis c hc hN gapLen
  · intro s _
    calc 100 ≤ 3 ^ 7 := by norm_num
      _ ≤ 3 ^ gapLen s := Nat.pow_le_pow_right (by norm_num) (by simp [gapLen])
  · intro s hs s' hs' hne
    obtain ⟨m, _, rfl⟩ := hcols s hs
    obtain ⟨m', _, rfl⟩ := hcols s' hs'
    exact windows_disjoint (fun h => hne (by rw [h]))
  · rw [Finset.disjoint_left]
    intro s hs hsI
    obtain ⟨m, _, rfl⟩ := hcols s hs
    obtain ⟨s', hs', hq⟩ := Finset.mem_biUnion.mp hsI
    obtain ⟨m', _, rfl⟩ := hcols s' hs'
    exact window_not_apos m' hq m rfl
  · intro k
    rw [Finset.disjoint_left]
    intro q hq hqB
    obtain ⟨s', hs', hq'⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨m', _, rfl⟩ := hcols s' hs'
    obtain ⟨m'', hm''⟩ := hconf k q hqB
    exact window_not_apos m' hq' m'' hm''
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := hcols s hs
    exact (frac_bounds32 hm (mem_shiftSet he)).2
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := hcols s hs
    have h := (frac_bounds32 hm (mem_shiftSet he)).1
    have hlt : 3 ^ (apos3 m + 1) * e % modN i < modN i := Nat.mod_lt _ hN
    unfold modN at hlt ⊢
    omega

/-! ### Eligible codes -/

theorem eligible_spec {c : Data} {len i : ℕ} (he : eligible c len i = true) :
    valid 3 c = true ∧ 2 * len + i + 10 ≤ rank c ∧ ∀ s ∈ cols 3 c, ∃ m ≥ i, apos3 m = s := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq,
    Klr.EffectiveScan.boundedAll_eq_true] at he
  obtain ⟨hv, hr, hall⟩ := he
  refine ⟨hv, hr, fun s hs => ?_⟩
  simp only [cols, Finset.mem_filter, Finset.mem_range] at hs
  obtain ⟨hsw, r, hr', hne⟩ := hs
  have h := hall s hsw
  have hcn : colNonzero c s = true := by
    unfold colNonzero
    cases hb : Klr.EffectiveScan.boundedAll (fun r => decide (entry (rows c) r s % 3 = 0))
      (rank c) with
    | false => rfl
    | true =>
      have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hb r hr'
      simp only [decide_eq_true_eq] at this
      exact absurd this hne
  rw [hcn, Bool.not_true, Bool.false_or] at h
  simp only [isPoint, Bool.not_eq_true'] at h
  by_contra hcon
  push Not at hcon
  have : Klr.EffectiveScan.boundedAll
      (fun m => !(decide (i ≤ m) && decide (apos3 m = s))) (s + 1) = true := by
    rw [Klr.EffectiveScan.boundedAll_eq_true]
    intro m _
    by_cases him : i ≤ m
    · simp [him, hcon m him]
    · simp [him]
  rw [this] at h
  cases h

/-- The ternary expansion of the real written by `X`. -/
noncomputable def Yof (X : ℕ → Fin 3) : ℕ → Fin 2 := expansion 2 (by norm_num) (realOf 3 X)

/-- `X` admits a misleading eligible code at index `i`. -/
def misledSet (i : ℕ) : Set (ℕ → Fin 3) := {X | NotEventuallyTop 3 X ∧ Misled (Yof X) i}

theorem realOf_three_mem {X : ℕ → Fin 3} (hX : NotEventuallyTop 3 X) :
    0 ≤ realOf 3 X ∧ realOf 3 X < 1 := by
  refine ⟨realOf_nonneg (b := 3) (by norm_num) X, realOf_lt_one (b := 3) (by norm_num) X ?_⟩
  obtain ⟨m, _, hm⟩ := hX 0
  exact ⟨m, hm⟩

theorem misled_subset (i : ℕ) :
    misledSet i ⊆ ⋃ e ∈ shiftSet i, ⋃ (p : List Bool), ⋃ (c : Data),
      ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible c p.length i = true),
        shiftHit c (modN i) e := by
  rintro X ⟨hX, p, c, hc, helig, h, hne, hmem⟩
  obtain ⟨hx0, hx1⟩ := realOf_three_mem hX
  have hne' : (h : ℕ) ≠ (Yof X (rho2 i) : ℕ) := fun heq => hne (Fin.ext heq)
  have hshift := hyp_eq_fract2 hx0 hx1 (rho2 i) h hne'
  set e := shiftNum (2 ^ (rho2 i + 1)) h (Yof X (rho2 i))
  have he : e ∈ shiftSet i := by
    have := shiftNum_mem2 (2 ^ (rho2 i + 1)) h.isLt (Yof X (rho2 i)).isLt hne'
    simp only [shiftSet, modN, Finset.mem_insert, Finset.mem_singleton]
    exact this
  simp only [Set.mem_iUnion]
  refine ⟨e, he, p, c, ⟨hc, helig⟩, hX, ?_⟩
  have : hypSeq (Yof X) (rho2 i) h =
      Function.update (expansion 2 (by norm_num) (realOf 3 X)) (rho2 i) h := rfl
  rw [this, hshift] at hmem
  unfold modN
  exact hmem

/-! ### The misleading indices have summable probabilities -/

theorem law_codes_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range apos3) (i : ℕ) {e : ℕ}
    (he : e ∈ shiftSet i) (p : List Bool) :
    BlockProduct.law B hdis (⋃ (c : Data),
      ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible c p.length i = true),
        coupledEvent 3 3 c (modN i) e gapLen) ≤ lam ^ (2 * p.length + i + 10) := by
  by_cases hex : ∃ c, c ∈ AffineDescription.run p ∧ eligible c p.length i = true
  · obtain ⟨c₀, hc₀, he₀⟩ := hex
    have hsub : (⋃ (c : Data), ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible c p.length i = true),
        coupledEvent 3 3 c (modN i) e gapLen) ⊆ coupledEvent 3 3 c₀ (modN i) e gapLen := by
      intro X hX
      simp only [Set.mem_iUnion] at hX
      obtain ⟨c, ⟨hc, _⟩, hXc⟩ := hX
      rwa [Part.mem_unique hc hc₀] at hXc
    obtain ⟨hv, hr, hcols⟩ := eligible_spec he₀
    calc _ ≤ BlockProduct.law B hdis (coupledEvent 3 3 c₀ (modN i) e gapLen) := measure_mono hsub
      _ ≤ ((69 : ℝ≥0∞) / 100) ^ rank c₀ := law_coupled_le B hdis hconf c₀ hv i hcols he
      _ ≤ lam ^ (2 * p.length + i + 10) := pow_le_pow_of_le_one bot_le lam_le_one hr
  · push Not at hex
    have hempty : (⋃ (c : Data), ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible c p.length i = true),
        coupledEvent 3 3 c (modN i) e gapLen) = ∅ := by
      ext X
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro c ⟨hc, hel⟩
      exact absurd hel (hex c hc)
    rw [hempty, measure_empty]
    exact bot_le

theorem law_badAll_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range apos3) (i e : ℕ) :
    BlockProduct.law B hdis (⋃ k : ℕ, badW (modN i) e (apos3 (i + k))) ≤
      2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) := by
  calc _ ≤ ∑' k : ℕ, BlockProduct.law B hdis (badW (modN i) e (apos3 (i + k))) :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) * ((2 : ℝ≥0∞)⁻¹) ^ k := by
        gcongr with k
        refine (law_badW_le B hdis hconf _ _ _).trans ?_
        rw [← pow_add]
        apply pow_le_pow_of_le_one bot_le (by norm_num)
        have := le_apos3 (i + k)
        simp only [gapLen]
        omega
    _ = 2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

/-- **Misleading indices are rare.** -/
theorem law_misled_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range apos3) (i : ℕ) :
    BlockProduct.law B hdis (misledSet i) ≤
      4 * (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) + lam ^ (i + 10) * (1 - 2 * lam ^ 2)⁻¹) := by
  have hsub : misledSet i ⊆ ⋃ e ∈ shiftSet i, ((⋃ k : ℕ, badW (modN i) e (apos3 (i + k))) ∪
      ⋃ (p : List Bool), ⋃ (c : Data),
        ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible c p.length i = true),
          coupledEvent 3 3 c (modN i) e gapLen) := by
    intro X hX
    have h := misled_subset i hX
    simp only [Set.mem_iUnion, Set.mem_union] at h ⊢
    obtain ⟨e, he, p, c, ⟨hc, hel⟩, hhit⟩ := h
    obtain ⟨hN0, heN⟩ := shiftSet_lt he
    refine ⟨e, he, ?_⟩
    rcases shiftHit_subset c (show 0 < modN i by omega) heN hhit with hcoup | hbad
    · exact Or.inr ⟨p, c, ⟨hc, hel⟩, hcoup⟩
    · left
      simp only [Set.mem_iUnion] at hbad
      obtain ⟨s, hs, hXs⟩ := hbad
      obtain ⟨m, hm, rfl⟩ := (eligible_spec hel).2.2 s hs
      exact ⟨m - i, by rwa [Nat.add_sub_cancel' hm]⟩
  have hcard : (shiftSet i).card ≤ 4 := by
    unfold shiftSet
    exact (Finset.card_insert_le _ _).trans (by simp)
  calc BlockProduct.law B hdis (misledSet i)
      ≤ BlockProduct.law B hdis (⋃ e ∈ shiftSet i, ((⋃ k : ℕ, badW (modN i) e (apos3 (i + k))) ∪
          ⋃ (p : List Bool), ⋃ (c : Data),
            ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible c p.length i = true),
              coupledEvent 3 3 c (modN i) e gapLen)) := measure_mono hsub
    _ ≤ ∑ e ∈ shiftSet i, BlockProduct.law B hdis ((⋃ k : ℕ, badW (modN i) e (apos3 (i + k))) ∪
          ⋃ (p : List Bool), ⋃ (c : Data),
            ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible c p.length i = true),
              coupledEvent 3 3 c (modN i) e gapLen) := measure_biUnion_finset_le _ _
    _ ≤ ∑ e ∈ shiftSet i,
          (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) + lam ^ (i + 10) * (1 - 2 * lam ^ 2)⁻¹) := by
        apply Finset.sum_le_sum
        intro e he
        refine (measure_union_le _ _).trans (add_le_add (law_badAll_le B hdis hconf i e) ?_)
        rw [← tsum_programs i]
        refine (measure_iUnion_le _).trans ?_
        exact tsum_le_tsum fun p => law_codes_le B hdis hconf i he p
    _ = (shiftSet i).card *
          (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) + lam ^ (i + 10) * (1 - 2 * lam ^ 2)⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) + lam ^ (i + 10) * (1 - 2 * lam ^ 2)⁻¹) := by
        gcongr
        exact_mod_cast hcard

/-- **Borel–Cantelli**: almost surely only finitely many indices are misleading. -/
theorem ae_eventually_not_misled (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range apos3) :
    ∀ᵐ X ∂BlockProduct.law B hdis, ∀ᶠ i in atTop, X ∉ misledSet i := by
  apply ae_eventually_notMem
  exact ne_top_of_le_ne_top tsum_misled_ne_top (tsum_le_tsum fun i =>
    law_misled_le B hdis hconf i)

end KLIndep.Prob32
