module

public import KLIndep.Gen2.AttackRun
public import KLIndep.ShiftCode
public import KLIndep.Gen2.Coupled

/-!
# Probability estimates for the base-`q` attacker against confined base-`b` blocks (general `q`)

Throughout, `B` is a family of base-`b` affine blocks over `Z/𝔭` with pairwise disjoint supports
inside the positions `apos q b m`. The window after `apos q b m` has length `apos q b m + 7`; it
contains no point of the form `apos q b m'`, so its digits are free under the block law.

* `law_badW_le`: a window takes its single bad value with probability at most `2^-(g)`.
* `shiftHit_subset`: a shifted real satisfying a code lies in the coupled event or in a bad window.
* `law_misled_le`: the indices `i` at which some eligible code is satisfied by a wrong hypothesis
  have summable probabilities: a coupled event has probability at most `lamQ q ^ rank`, the codes
  of programs `p` have rank at least `8 q |p| + i + 10`, and `2 lamQ q ^ (8 q) < 1`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.Gen2

open MeasureTheory ProbabilityTheory Filter KLBase KLGen KLGen.AffineCode
open KLIndep.Slice KLIndep.RankBound KLIndep.ShiftCode
open scoped ENNReal BigOperators

variable {q b : ℕ} (H : Good q b)

/-! ### Geometry of the confined positions -/

/-- The window length after a position. -/
def gapLen (s : ℕ) : ℕ := s + 7

include H in
theorem apos_gap (m : ℕ) : 2 * apos q b m + 7 < apos q b (m + 1) := by
  have hq := two_le_q H
  have h1 := apos_add_one H m
  have h2 := apos_add_one H (m + 1)
  have ht : texp q b (m + 1) = texp q b m + q ^ (rho q b (m + 1) - tb q b) := rfl
  have hle := texp_le H m
  have hr : rho q b m + 4 ≤ rho q b (m + 1) - tb q b := by
    have : rho q b (m + 1) = uu q b * q ^ rho q b m + tb q b + 10 := rfl
    have h3 := Nat.lt_pow_self (show 1 < q by omega) (n := rho q b m)
    have h5 : q ^ rho q b m ≤ uu q b * q ^ rho q b m := Nat.le_mul_of_pos_left _ (one_le_uu H)
    omega
  have hp : q ^ (rho q b m + 4) ≤ q ^ (rho q b (m + 1) - tb q b) :=
    Nat.pow_le_pow_right (by omega) hr
  have h16 : 16 * q ^ rho q b m ≤ q ^ (rho q b m + 4) := by
    rw [pow_add, mul_comm]
    have : 16 ≤ q ^ 4 := (Nat.pow_le_pow_left hq 4).trans' (by norm_num)
    exact Nat.mul_le_mul_left _ this
  have hpos : 1 ≤ q ^ rho q b m := Nat.one_le_pow _ _ (by omega)
  have hnb := one_le_nb H
  set Q := q ^ (rho q b (m + 1) - tb q b)
  set T := texp q b m
  have hQT : T + 8 ≤ Q := by omega
  have h3 : nb q b * (T + 8) ≤ nb q b * Q := Nat.mul_le_mul_left _ hQT
  rw [ht] at h2
  have h4 : nb q b * (T + Q) = nb q b * T + nb q b * Q := by ring
  have h5 : nb q b * (T + 8) = nb q b * T + 8 * nb q b := by ring
  omega

include H in
theorem apos_lt_apos_iff {m m' : ℕ} : apos q b m < apos q b m' ↔ m < m' :=
  (apos_strictMono H).lt_iff_lt

include H in
/-- No window coordinate is a confined position. -/
theorem window_not_apos (m : ℕ) {r : ℕ} (hr : r ∈ windowCoords (apos q b m) (gapLen (apos q b m)))
    (m' : ℕ) : apos q b m' ≠ r := by
  simp only [windowCoords, gapLen, Finset.mem_Ico] at hr
  intro h
  subst h
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · have := apos_strictMono H hlt; omega
  · omega
  · have h1 : apos q b (m + 1) ≤ apos q b m' := (apos_strictMono H).monotone hgt
    have := apos_gap H m
    omega

include H in
theorem windows_disjoint {m m' : ℕ} (hne : m ≠ m') :
    Disjoint (windowCoords (apos q b m) (gapLen (apos q b m)))
      (windowCoords (apos q b m') (gapLen (apos q b m'))) := by
  wlog hlt : m < m' generalizing m m'
  · exact (this hne.symm (by omega)).symm
  rw [Finset.disjoint_left]
  intro r h1 h2
  simp only [windowCoords, gapLen, Finset.mem_Ico] at h1 h2
  have h3 : apos q b (m + 1) ≤ apos q b m' := (apos_strictMono H).monotone hlt
  have := apos_gap H m
  omega

/-! ### Bad windows -/

variable (q b) in
/-- The modulus of the blind spot `rho q b i`. -/
def modN (i : ℕ) : ℕ := q ^ (rho q b i + 1)

variable (q b) in
/-- The shift numerators for the blind spot `rho q b i`. -/
def shiftSet (i : ℕ) : Finset ℕ :=
  Finset.Ioo 0 q ∪ (Finset.Ioo 0 q).image (fun j => modN q b i - j)

include H in
theorem modN_ge (i : ℕ) : 1024 ≤ modN q b i := by
  have hq := two_le_q H
  have h9 := nine_le_rho (q := q) (b := b) i
  calc 1024 = 2 ^ 10 := by norm_num
    _ ≤ 2 ^ (rho q b i + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ q ^ (rho q b i + 1) := Nat.pow_le_pow_left hq _

theorem mem_shiftSet {i e : ℕ} (he : e ∈ shiftSet q b i) :
    ∃ j, 0 < j ∧ j < q ∧ (e = j ∨ e = q ^ (rho q b i + 1) - j) := by
  simp only [shiftSet, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image] at he
  rcases he with ⟨h0, hq⟩ | ⟨j, ⟨h0, hq⟩, rfl⟩
  · exact ⟨e, h0, hq, Or.inl rfl⟩
  · exact ⟨j, h0, hq, Or.inr rfl⟩

include H in
theorem shiftSet_lt {i e : ℕ} (he : e ∈ shiftSet q b i) : 0 < e ∧ e < modN q b i := by
  have h1 := modN_ge H i
  have hq : q ≤ modN q b i := by unfold modN; exact Nat.le_self_pow (by omega) q
  obtain ⟨j, hj0, hjq, rfl | rfl⟩ := mem_shiftSet he
  · omega
  · unfold modN at h1 hq ⊢; omega

theorem card_shiftSet_le (i : ℕ) : (shiftSet q b i).card ≤ 2 * q := by
  unfold shiftSet
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (Finset.Ioo 0 q).card = q - 1 := by simp
  have h2 := Finset.card_image_le (s := Finset.Ioo 0 q) (f := fun j => modN q b i - j)
  omega

variable (b) in
/-- The bad-window event at position `s`. -/
def badW (N e s : ℕ) : Set (ℕ → Fin b) := {X | BadWindow X N e s (gapLen s)}

theorem badW_eq (N e s : ℕ) : badW b N e s = {X | (fun D => D * N < (N - b ^ (s + 1) * e % N) *
    b ^ gapLen s ∧ (N - b ^ (s + 1) * e % N) * b ^ gapLen s < (D + 1) * N)
      (winVal X s (gapLen s))} :=
  rfl

variable [NeZero b]

include H in
theorem uniform_badW_le (N e s : ℕ) :
    uniformMeasure b (badW b N e s) ≤ ((2 : ℝ≥0∞)⁻¹) ^ gapLen s := by
  classical
  set M := (N - b ^ (s + 1) * e % N) * b ^ gapLen s
  rw [badW_eq, uniform_window (b := b) s (gapLen s) (fun D => D * N < M ∧ M < (D + 1) * N)]
  have hcard : ((Finset.range (b ^ gapLen s)).filter
      (fun D => D * N < M ∧ M < (D + 1) * N)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha c hc
    simp only [Finset.mem_filter] at ha hc
    have h1 : a * N < (c + 1) * N := ha.2.1.trans hc.2.2
    have h2 : c * N < (a + 1) * N := hc.2.1.trans ha.2.2
    have h1' : a < c + 1 := lt_of_mul_lt_mul_right h1 (Nat.zero_le N)
    have h2' : c < a + 1 := lt_of_mul_lt_mul_right h2 (Nat.zero_le N)
    omega
  have hb2 : ((b : ℝ≥0∞)⁻¹) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.inv_le_inv]
    exact_mod_cast H.hb
  calc (((Finset.range (b ^ gapLen s)).filter (fun D => D * N < M ∧ M < (D + 1) * N)).card :
        ℝ≥0∞) * ((b : ℝ≥0∞)⁻¹) ^ gapLen s
      ≤ 1 * ((b : ℝ≥0∞)⁻¹) ^ gapLen s := by gcongr; exact_mod_cast hcard
    _ = ((b : ℝ≥0∞)⁻¹) ^ gapLen s := one_mul _
    _ ≤ ((2 : ℝ≥0∞)⁻¹) ^ gapLen s := by gcongr

variable {𝔭 : ℕ} [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)]
  (B : ℕ → AffineBlock b 𝔭)
  (hdis : Pairwise (fun i j => Disjoint (B i).support (B j).support))

omit [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] in
include H in
theorem window_free (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range (apos q b)) (m k : ℕ) :
    Disjoint (windowCoords (apos q b m) (gapLen (apos q b m))) (B k).support := by
  rw [Finset.disjoint_left]
  intro r hr hrB
  obtain ⟨m', hm'⟩ := hconf k r hrB
  exact window_not_apos H m hr m' hm'

include H in
theorem law_badW_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range (apos q b)) (N e m : ℕ) :
    BlockProduct.law B hdis (badW b N e (apos q b m)) ≤
      ((2 : ℝ≥0∞)⁻¹) ^ gapLen (apos q b m) := by
  set M := (N - b ^ (apos q b m + 1) * e % N) * b ^ gapLen (apos q b m)
  have hdep : DependsOn (fun X : ℕ → Fin b => X ∈ badW b N e (apos q b m))
      (((∅ : Finset ℕ) ∪ windowCoords (apos q b m) (gapLen (apos q b m)) : Finset ℕ) : Set ℕ) := by
    rw [Finset.empty_union]
    intro X Y h
    exact window_dependsOn (b := b) (apos q b m) (gapLen (apos q b m))
      (fun v => v * N < M ∧ M < (v + 1) * N) h
  apply Slice.law_le_of_slice B hdis (Finset.disjoint_empty_left _) (window_free H B hconf m) _
    hdep
  intro X
  have hsec : sec (badW b N e (apos q b m)) (windowCoords (apos q b m) (gapLen (apos q b m))) X =
      badW b N e (apos q b m) := by
    ext Y
    have := window_dependsOn (b := b) (apos q b m) (gapLen (apos q b m))
      (fun v => v * N < M ∧ M < (v + 1) * N)
      (x := merge (windowCoords (apos q b m) (gapLen (apos q b m))) X Y) (y := Y)
      (fun n hn => by
        have hn' : n ∈ windowCoords (apos q b m) (gapLen (apos q b m)) := hn
        simp [merge, hn'])
    exact iff_of_eq this
  rw [hsec]
  exact uniform_badW_le H N e (apos q b m)

/-! ### Shifted reals satisfying a code -/

variable (b 𝔭) in
/-- The base-`b` expansion of the shifted real satisfies the code. -/
def shiftHit (c : Data) (N e : ℕ) : Set (ℕ → Fin b) :=
  {X | NotEventuallyTop b X ∧
    expansion b (Nat.pos_of_ne_zero (NeZero.ne b)) (Int.fract (realOf b X + (e : ℝ) / N)) ∈
      AffineCode.event b 𝔭 c}

include H in
theorem shiftHit_subset (c : Data) {N e : ℕ} (hN : 0 < N) (he : e < N) :
    shiftHit b 𝔭 c N e ⊆ coupledEvent b 𝔭 c N e gapLen ∪ ⋃ s ∈ cols 𝔭 c, badW b N e s := by
  rintro X ⟨hX, hmem⟩
  rcases shifted_mem_event (b := b) (𝔭 := 𝔭) H.hb Fact.out hX hN he gapLen c hmem with
    h | ⟨s, hs, hbad⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_biUnion hs hbad)

omit [NeZero b] in
include H in
/-- The windows after the confined positions have at least `4 q` values. -/
theorem four_q_le_pow_gap (m : ℕ) : 4 * q ≤ b ^ gapLen (apos q b m) := by
  have hq := two_le_q H
  have h0 : apos q b 0 + 1 = nb q b * q ^ 9 := by
    rw [apos_add_one H]
    congr 1
    change q ^ (tb q b + 9 - tb q b) = q ^ 9
    rw [Nat.add_sub_cancel_left]
  have h1 : 4 * q ≤ q ^ 9 := by
    have : 4 ≤ q ^ 8 := (Nat.pow_le_pow_left hq 8).trans' (by norm_num)
    calc 4 * q ≤ q ^ 8 * q := Nat.mul_le_mul_right _ this
      _ = q ^ 9 := (pow_succ q 8).symm
  have h2 : q ^ 9 ≤ nb q b * q ^ 9 := Nat.le_mul_of_pos_left _ (one_le_nb H)
  have h3 : apos q b 0 ≤ apos q b m := (apos_strictMono H).monotone (Nat.zero_le m)
  have h4 : apos q b m + 7 < 2 ^ (apos q b m + 7) := Nat.lt_two_pow_self
  have h5 : 2 ^ (apos q b m + 7) ≤ b ^ (apos q b m + 7) := Nat.pow_le_pow_left H.hb _
  simp only [gapLen]
  omega

include H in
/-- **Coupled events of codes above `i`** are rare. -/
theorem law_coupled_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range (apos q b))
    (c : Data) (hc : valid 𝔭 c = true) (i : ℕ)
    (hcols : ∀ s ∈ cols 𝔭 c, ∃ m ≥ i, apos q b m = s)
    {e : ℕ} (he : e ∈ shiftSet q b i) :
    BlockProduct.law B hdis (coupledEvent b 𝔭 c (modN q b i) e gapLen) ≤
      lamQ q ^ rank c := by
  have hN : 0 < modN q b i := by have := modN_ge H i; omega
  apply law_coupledEvent_leQ q (by have := two_le_q H; omega) B hdis c hc hN gapLen
  · intro s hs
    obtain ⟨m, _, rfl⟩ := hcols s hs
    exact four_q_le_pow_gap H m
  · intro s hs s' hs' hne
    obtain ⟨m, _, rfl⟩ := hcols s hs
    obtain ⟨m', _, rfl⟩ := hcols s' hs'
    exact windows_disjoint H (fun h => hne (by rw [h]))
  · rw [Finset.disjoint_left]
    intro s hs hsI
    obtain ⟨m, _, rfl⟩ := hcols s hs
    obtain ⟨s', hs', hr⟩ := Finset.mem_biUnion.mp hsI
    obtain ⟨m', _, rfl⟩ := hcols s' hs'
    exact window_not_apos H m' hr m rfl
  · intro k
    rw [Finset.disjoint_left]
    intro r hr hrB
    obtain ⟨s', hs', hr'⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨m', _, rfl⟩ := hcols s' hs'
    obtain ⟨m'', hm''⟩ := hconf k r hrB
    exact window_not_apos H m' hr' m'' hm''
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := hcols s hs
    exact (frac_bounds H hm (mem_shiftSet he)).1
  · intro s hs
    obtain ⟨m, hm, rfl⟩ := hcols s hs
    exact (frac_bounds H hm (mem_shiftSet he)).2

/-! ### Eligible codes -/

omit [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] in
theorem eligible_spec {c : Data} {len i : ℕ} (he : eligible q b 𝔭 c len i = true) :
    valid 𝔭 c = true ∧ 8 * q * len + i + 10 ≤ rank c ∧
      ∀ s ∈ cols 𝔭 c, ∃ m ≥ i, apos q b m = s := by
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq,
    Klr.EffectiveScan.boundedAll_eq_true] at he
  obtain ⟨hv, hr, hall⟩ := he
  refine ⟨hv, hr, fun s hs => ?_⟩
  simp only [cols, Finset.mem_filter, Finset.mem_range] at hs
  obtain ⟨hsw, r, hr', hne⟩ := hs
  have h := hall s hsw
  have hcn : colNonzero 𝔭 c s = true := by
    unfold colNonzero
    cases hb : Klr.EffectiveScan.boundedAll (fun r => decide (entry (rows c) r s % 𝔭 = 0))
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
      (fun m => !(decide (i ≤ m) && decide (apos q b m = s))) (s + 1) = true := by
    rw [Klr.EffectiveScan.boundedAll_eq_true]
    intro m _
    by_cases him : i ≤ m
    · simp [him, hcon m him]
    · simp [him]
  rw [this] at h
  cases h

variable (q) in
/-- The base-`q` expansion of the real written by `X`. -/
noncomputable def Yof [NeZero q] (X : ℕ → Fin b) : ℕ → Fin q :=
  expansion q (Nat.pos_of_ne_zero (NeZero.ne q)) (realOf b X)

variable (q 𝔭) in
/-- `X` admits a misleading eligible code at index `i`. -/
def misledSet [NeZero q] (i : ℕ) : Set (ℕ → Fin b) :=
  {X | NotEventuallyTop b X ∧ Misled b 𝔭 (Yof q X) i}

omit [NeZero b] [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] in
include H in
theorem realOf_mem {X : ℕ → Fin b} (hX : NotEventuallyTop b X) :
    0 ≤ realOf b X ∧ realOf b X < 1 := by
  refine ⟨realOf_nonneg H.hb X, realOf_lt_one H.hb X ?_⟩
  obtain ⟨m, _, hm⟩ := hX 0
  exact ⟨m, hm⟩

variable [NeZero q]

omit [Fact 𝔭.Prime] [Fact (𝔭 ∣ b)] in
include H in
theorem misled_subset (i : ℕ) :
    misledSet q 𝔭 i ⊆ ⋃ e ∈ shiftSet q b i, ⋃ (p : List Bool), ⋃ (c : Data),
      ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
        shiftHit b 𝔭 c (modN q b i) e := by
  rintro X ⟨hX, p, c, hc, helig, h, hne, hmem⟩
  obtain ⟨hx0, hx1⟩ := realOf_mem H hX
  have hq := two_le_q H
  have hne' : (h : ℕ) ≠ (Yof q X (rho q b i) : ℕ) := fun heq => hne (Fin.ext heq)
  have hshift := hyp_eq_fract hq hx0 hx1 (rho q b i) h hne'
  set e := shiftNum (q ^ (rho q b i + 1)) h (Yof q X (rho q b i))
  have he : e ∈ shiftSet q b i := by
    obtain ⟨j, hj0, hjq, hj⟩ := shiftNum_mem (q ^ (rho q b i + 1)) h.isLt
      (Yof q X (rho q b i)).isLt hne'
    simp only [shiftSet, Finset.mem_union, Finset.mem_Ioo, Finset.mem_image, modN]
    rcases hj with hj | hj
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨j, ⟨hj0, hjq⟩, hj.symm⟩
  simp only [Set.mem_iUnion]
  refine ⟨e, he, p, c, ⟨hc, helig⟩, hX, ?_⟩
  have : hypSeq q (Yof q X) (rho q b i) h =
      Function.update (expansion q (by omega) (realOf b X)) (rho q b i) h := rfl
  rw [this, hshift] at hmem
  unfold modN
  exact hmem

/-! ### The misleading indices have summable probabilities -/

/-- `a^(n+1) + (n+1) a^n ≤ (a+1)^(n+1)`. -/
theorem pow_succ_add_le (a n : ℕ) : a ^ (n + 1) + (n + 1) * a ^ n ≤ (a + 1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_right (a + 1) ih
    have e1 : (a + 1) ^ (n + 1 + 1) = (a + 1) ^ (n + 1) * (a + 1) := pow_succ _ _
    have e2 : (a ^ (n + 1) + (n + 1) * a ^ n) * (a + 1) =
        a ^ (n + 1 + 1) + (n + 1 + 1) * a ^ (n + 1) + (n + 1) * a ^ n := by ring
    rw [e1]
    omega

/-- `2 (4q - 1)^(8q) < (4q)^(8q)`. -/
theorem two_mul_pow_lt (q : ℕ) (hq : 1 ≤ q) :
    2 * (4 * q - 1) ^ (8 * q) < (4 * q) ^ (8 * q) := by
  set a := 4 * q - 1 with ha
  have ha1 : a + 1 = 4 * q := by omega
  obtain ⟨n, hn⟩ : ∃ n, 8 * q = n + 1 := ⟨8 * q - 1, by omega⟩
  have h := pow_succ_add_le a n
  rw [ha1] at h
  have h2 : 2 * a * a ^ n ≤ (n + 1) * a ^ n := Nat.mul_le_mul_right _ (by omega)
  have h3 : a ^ (n + 1) = a * a ^ n := by rw [pow_succ, mul_comm]
  have h4 : 1 ≤ a ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
  rw [hn]
  linarith

theorem lamQ_ne_top (q : ℕ) : lamQ q ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (lamQ_le_one q)

theorem two_lamQ_pow_lt (q : ℕ) (hq : 1 ≤ q) : 2 * lamQ q ^ (8 * q) < 1 := by
  unfold lamQ
  have hD0 : ((4 * q : ℕ) : ℝ≥0∞) ^ (8 * q) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega))
  have hDt : ((4 * q : ℕ) : ℝ≥0∞) ^ (8 * q) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← div_eq_mul_inv, ← mul_div_assoc,
    ENNReal.div_lt_iff (Or.inl hD0) (Or.inl hDt), one_mul]
  exact_mod_cast two_mul_pow_lt q hq

theorem lamQ_lt_one (q : ℕ) (hq : 1 ≤ q) : lamQ q < 1 := by
  refine lt_of_le_of_ne (lamQ_le_one q) (fun h => ?_)
  have := two_lamQ_pow_lt q hq
  rw [h, one_pow, mul_one] at this
  exact absurd this (by norm_num)

theorem tsum_list_bool (f : ℕ → ℝ≥0∞) :
    ∑' p : List Bool, f p.length = ∑' d : ℕ, 2 ^ d * f d := by
  rw [← (List.equivSigmaTuple (α := Bool)).symm.tsum_eq (fun p : List Bool => f p.length)]
  have h := tsum_sigma' (fun x : (d : ℕ) × (Fin d → Bool) => f x.1)
  simp only [List.equivSigmaTuple, Equiv.coe_fn_symm_mk, List.length_ofFn] at h ⊢
  rw [h]
  congr 1
  funext d
  simp [tsum_fintype, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]

theorem tsum_programs (q i : ℕ) :
    ∑' p : List Bool, lamQ q ^ (8 * q * p.length + i + 10) =
      lamQ q ^ (i + 10) * (1 - 2 * lamQ q ^ (8 * q))⁻¹ := by
  rw [tsum_list_bool (fun d => lamQ q ^ (8 * q * d + i + 10))]
  have : ∀ d : ℕ, (2 : ℝ≥0∞) ^ d * lamQ q ^ (8 * q * d + i + 10) =
      lamQ q ^ (i + 10) * (2 * lamQ q ^ (8 * q)) ^ d := by
    intro d
    rw [mul_pow, ← pow_mul, show 8 * q * d + i + 10 = (i + 10) + 8 * q * d by omega, pow_add]
    ring
  simp_rw [this]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

omit [NeZero q] in
include H in
theorem law_codes_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range (apos q b)) (i : ℕ)
    {e : ℕ} (he : e ∈ shiftSet q b i) (p : List Bool) :
    BlockProduct.law B hdis (⋃ (c : Data),
      ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
        coupledEvent b 𝔭 c (modN q b i) e gapLen) ≤ lamQ q ^ (8 * q * p.length + i + 10) := by
  by_cases hex : ∃ c, c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true
  · obtain ⟨c₀, hc₀, he₀⟩ := hex
    have hsub : (⋃ (c : Data),
        ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
          coupledEvent b 𝔭 c (modN q b i) e gapLen) ⊆
        coupledEvent b 𝔭 c₀ (modN q b i) e gapLen := by
      intro X hX
      simp only [Set.mem_iUnion] at hX
      obtain ⟨c, ⟨hc, _⟩, hXc⟩ := hX
      rwa [Part.mem_unique hc hc₀] at hXc
    obtain ⟨hv, hr, hcols⟩ := eligible_spec he₀
    calc _ ≤ BlockProduct.law B hdis (coupledEvent b 𝔭 c₀ (modN q b i) e gapLen) :=
          measure_mono hsub
      _ ≤ lamQ q ^ rank c₀ := law_coupled_le H B hdis hconf c₀ hv i hcols he
      _ ≤ lamQ q ^ (8 * q * p.length + i + 10) := pow_le_pow_of_le_one bot_le (lamQ_le_one q) hr
  · push Not at hex
    have hempty : (⋃ (c : Data),
        ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
          coupledEvent b 𝔭 c (modN q b i) e gapLen) = ∅ := by
      ext X
      simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
      intro c ⟨hc, hel⟩
      exact absurd hel (hex c hc)
    rw [hempty, measure_empty]
    exact bot_le

omit [NeZero q] in
include H in
theorem law_badAll_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range (apos q b)) (i e : ℕ) :
    BlockProduct.law B hdis (⋃ k : ℕ, badW b (modN q b i) e (apos q b (i + k))) ≤
      2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) := by
  calc _ ≤ ∑' k : ℕ, BlockProduct.law B hdis (badW b (modN q b i) e (apos q b (i + k))) :=
        measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) * ((2 : ℝ≥0∞)⁻¹) ^ k := by
        gcongr with k
        refine (law_badW_le H B hdis hconf _ _ _).trans ?_
        rw [← pow_add]
        apply pow_le_pow_of_le_one bot_le (by norm_num)
        have := le_apos H (i + k)
        simp only [gapLen]
        omega
    _ = 2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
          mul_comm]

include H in
/-- **Misleading indices are rare.** -/
theorem law_misled_le (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range (apos q b)) (i : ℕ) :
    BlockProduct.law B hdis (misledSet q 𝔭 i) ≤
      (2 * q) * (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) +
        lamQ q ^ (i + 10) * (1 - 2 * lamQ q ^ (8 * q))⁻¹) := by
  have hsub : misledSet q 𝔭 i ⊆ ⋃ e ∈ shiftSet q b i,
      ((⋃ k : ℕ, badW b (modN q b i) e (apos q b (i + k))) ∪
        ⋃ (p : List Bool), ⋃ (c : Data),
          ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
            coupledEvent b 𝔭 c (modN q b i) e gapLen) := by
    intro X hX
    have h := misled_subset H i hX
    simp only [Set.mem_iUnion, Set.mem_union] at h ⊢
    obtain ⟨e, he, p, c, ⟨hc, hel⟩, hhit⟩ := h
    obtain ⟨hN0, heN⟩ := shiftSet_lt H he
    refine ⟨e, he, ?_⟩
    rcases shiftHit_subset H c (show 0 < modN q b i by omega) heN hhit with hcoup | hbad
    · exact Or.inr ⟨p, c, ⟨hc, hel⟩, hcoup⟩
    · left
      simp only [Set.mem_iUnion] at hbad
      obtain ⟨s, hs, hXs⟩ := hbad
      obtain ⟨m, hm, rfl⟩ := (eligible_spec hel).2.2 s hs
      exact ⟨m - i, by rwa [Nat.add_sub_cancel' hm]⟩
  calc BlockProduct.law B hdis (misledSet q 𝔭 i)
      ≤ BlockProduct.law B hdis (⋃ e ∈ shiftSet q b i,
          ((⋃ k : ℕ, badW b (modN q b i) e (apos q b (i + k))) ∪
            ⋃ (p : List Bool), ⋃ (c : Data),
              ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
                coupledEvent b 𝔭 c (modN q b i) e gapLen)) := measure_mono hsub
    _ ≤ ∑ e ∈ shiftSet q b i, BlockProduct.law B hdis
          ((⋃ k : ℕ, badW b (modN q b i) e (apos q b (i + k))) ∪
            ⋃ (p : List Bool), ⋃ (c : Data),
              ⋃ (_ : c ∈ AffineDescription.run p ∧ eligible q b 𝔭 c p.length i = true),
                coupledEvent b 𝔭 c (modN q b i) e gapLen) := measure_biUnion_finset_le _ _
    _ ≤ ∑ e ∈ shiftSet q b i,
          (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) + lamQ q ^ (i + 10) * (1 - 2 * lamQ q ^ (8 * q))⁻¹) := by
        apply Finset.sum_le_sum
        intro e he
        refine (measure_union_le _ _).trans (add_le_add (law_badAll_le H B hdis hconf i e) ?_)
        rw [← tsum_programs q i]
        refine (measure_iUnion_le _).trans ?_
        exact tsum_le_tsum fun p => law_codes_le H B hdis hconf i he p
    _ = (shiftSet q b i).card *
          (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) + lamQ q ^ (i + 10) * (1 - 2 * lamQ q ^ (8 * q))⁻¹) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * q) * (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) +
          lamQ q ^ (i + 10) * (1 - 2 * lamQ q ^ (8 * q))⁻¹) := by
        gcongr
        exact_mod_cast card_shiftSet_le i

omit [NeZero q] in
theorem tsum_misled_ne_top (hq : 1 ≤ q) :
    ∑' i : ℕ, (2 * q : ℝ≥0∞) * (2 * ((2 : ℝ≥0∞)⁻¹) ^ (i + 7) +
      lamQ q ^ (i + 10) * (1 - 2 * lamQ q ^ (8 * q))⁻¹) ≠ ⊤ := by
  have hK : (1 - 2 * lamQ q ^ (8 * q))⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (two_lamQ_pow_lt q hq)).ne'
  rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  simp_rw [pow_add]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, ENNReal.tsum_geometric,
    ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top q))
    (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
  · refine ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ?_ (by simp))
    rw [ENNReal.one_sub_inv_two, inv_inv]; norm_num
  · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ (ENNReal.pow_ne_top (lamQ_ne_top q))) hK
    rw [ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (lamQ_lt_one q hq)).ne'

include H in
/-- **Borel–Cantelli**: almost surely only finitely many indices are misleading. -/
theorem ae_eventually_not_misled (hconf : ∀ n, ∀ p ∈ (B n).support, p ∈ Set.range (apos q b)) :
    ∀ᵐ X ∂BlockProduct.law B hdis, ∀ᶠ i in atTop, X ∉ misledSet q 𝔭 i := by
  apply ae_eventually_notMem
  exact ne_top_of_le_ne_top (tsum_misled_ne_top (by have := two_le_q H; omega))
    (tsum_le_tsum fun i => law_misled_le H B hdis hconf i)

end KLIndep.Gen2
