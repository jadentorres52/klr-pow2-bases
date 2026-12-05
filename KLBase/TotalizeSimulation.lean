module

public import KLBase.PartialCodes
public import KLBase.QAry

/-!
# Totalizing partial strategies over `Fin q`: the simulation

Let `s` be a partial strategy that succeeds on `Y`, and let `cq`, `cr` be program codes
for its scan rule and its capital approximations. Run on `Y`, each scheduler of
`KLBase.Totalize` passes through every stage of the run of `s` on `Y`:

* cached digits are true digits of `Y`, and every cached position is a filler (inactive
  parity) or an earlier position of `s`;
* hence a position of `s` of the active parity is never cached when `s` reaches it, so
  the scheduler bets on it, with a factor at least `(1 - 2^-(k+2))` times the factor of
  the shifted capital `w = (d + 1) / 2` of `s` at stage `k`.

The shifted capital of `s` at stage `k` is the product of its factors, which splits
into the even-position and odd-position products. If the capital of `s` is unbounded,
one of the two products is unbounded, and the scheduler of that parity, whose capital
is at least half of that product, succeeds on `Y`.
-/

@[expose] public section

namespace KLBase.Totalize

open Nat.Partrec

variable {q : ℕ}

/-! ### The run of a partial strategy -/

/-- The run of a partial strategy on a sequence along which it is defined everywhere. -/
structure SourceRun (s : PartialStrategy q) (Y : ℕ → Fin q) where
  hist : ℕ → List (Fin q)
  pos : ℕ → ℕ
  hist_zero : hist 0 = []
  hist_succ : ∀ n, hist (n + 1) = hist n ++ [Y (pos n)]
  pos_mem : ∀ n, pos n ∈ s.scan.query (hist n)
  bet_dom : ∀ n (d : Fin q) m, (s.approx (hist n ++ [d]) m).Dom
  hist_mem : ∀ n, hist n ∈ s.scan.transcript Y n

namespace SourceRun

variable {s : PartialStrategy q} {Y : ℕ → Fin q}

/-- The run of a partial strategy that is defined at every history along `Y`. -/
noncomputable def ofDefined (s : PartialStrategy q) (Y : ℕ → Fin q)
    (h : ∀ n, ∃ v ∈ s.scan.transcript Y n, s.DefinedAt v) : SourceRun s Y where
  hist n := Classical.choose (h n)
  pos n := (s.scan.query (Classical.choose (h n))).get (Classical.choose_spec (h n)).2.1
  hist_zero := by
    have hm := (Classical.choose_spec (h 0)).1
    simpa [PartialScanRule.transcript] using hm
  hist_succ n := by
    have hm := (Classical.choose_spec (h (n + 1))).1
    simp only [PartialScanRule.transcript] at hm
    obtain ⟨v, hv, hw⟩ := Part.mem_bind_iff.mp hm
    obtain ⟨i, hi, hiw⟩ := (Part.mem_map_iff _).mp hw
    have hvn : v = Classical.choose (h n) := Part.mem_unique hv (Classical.choose_spec (h n)).1
    subst hvn
    rw [← hiw, Part.get_eq_of_mem hi]
  pos_mem n := Part.get_mem _
  bet_dom n := (Classical.choose_spec (h n)).2.2
  hist_mem n := (Classical.choose_spec (h n)).1

theorem length_hist (r : SourceRun s Y) (n : ℕ) : (r.hist n).length = n := by
  induction n with
  | zero => simp [r.hist_zero]
  | succ n ih => simp [r.hist_succ, ih]

theorem hist_take (r : SourceRun s Y) {j n : ℕ} (h : j ≤ n) : (r.hist n).take j = r.hist j := by
  induction n with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    simp [r.hist_zero]
  | succ n ih =>
    rcases Nat.lt_or_ge j (n + 1) with hj | hj
    · rw [r.hist_succ, List.take_append_of_le_length (by rw [r.length_hist]; omega)]
      exact ih (by omega)
    · have hj' : j = n + 1 := by omega
      subst hj'
      exact List.take_of_length_le (by rw [r.length_hist])

theorem pos_ne (r : SourceRun s Y) {j n : ℕ} (hjn : j < n) : r.pos j ≠ r.pos n := by
  have hfresh := s.scan.fresh (r.hist n) j (by rw [r.length_hist]; exact hjn)
  rw [r.hist_take hjn.le] at hfresh
  exact hfresh _ (r.pos_mem j) _ (r.pos_mem n)

theorem eq_hist_of_mem (r : SourceRun s Y) {n : ℕ} {v : List (Fin q)}
    (hv : v ∈ s.scan.transcript Y n) : v = r.hist n :=
  Part.mem_unique hv (r.hist_mem n)

/-- The capital shifted to `(d + 1) / 2`, which is at least `1/2`. -/
noncomputable def shifted (s : PartialStrategy q) (v : List (Fin q)) : ℝ :=
  (s.capital.value v + 1) / 2

theorem half_le_shifted (s : PartialStrategy q) (v : List (Fin q)) :
    (1 / 2 : ℝ) ≤ shifted s v := by
  have := s.capital.nonneg v
  unfold shifted
  linarith

theorem shifted_pos (s : PartialStrategy q) (v : List (Fin q)) : 0 < shifted s v :=
  lt_of_lt_of_le (by norm_num) (half_le_shifted s v)

theorem sum_shifted (s : PartialStrategy q) (v : List (Fin q)) :
    ∑ d : Fin q, shifted s (v ++ [d]) = q * shifted s v := by
  unfold shifted
  rw [← Finset.sum_div, Finset.sum_add_distrib, s.capital.fair]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

/-- The factor of the shifted capital at stage `k`. -/
noncomputable def ratio (r : SourceRun s Y) (k : ℕ) : ℝ :=
  shifted s (r.hist (k + 1)) / shifted s (r.hist k)

theorem ratio_nonneg (r : SourceRun s Y) (k : ℕ) : 0 ≤ r.ratio k :=
  div_nonneg (shifted_pos s _).le (shifted_pos s _).le

theorem prod_ratio (r : SourceRun s Y) (n : ℕ) :
    ∏ k ∈ Finset.range n, r.ratio k = shifted s (r.hist n) := by
  induction n with
  | zero =>
    simp [r.hist_zero, shifted, s.capital.initial]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ratio, mul_div_cancel₀ _ (shifted_pos s _).ne']

/-- The product of the factors at the positions of parity `side`. -/
noncomputable def parityProd (r : SourceRun s Y) (side : Bool) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, if (r.pos k).bodd = side then r.ratio k else 1

theorem parityProd_nonneg (r : SourceRun s Y) (side : Bool) (n : ℕ) :
    0 ≤ r.parityProd side n :=
  Finset.prod_nonneg fun k _ => by
    split
    · exact r.ratio_nonneg k
    · norm_num

theorem parityProd_succ (r : SourceRun s Y) (side : Bool) (n : ℕ) :
    r.parityProd side (n + 1) =
      r.parityProd side n * if (r.pos n).bodd = side then r.ratio n else 1 := by
  simp [parityProd, Finset.prod_range_succ]

theorem parityProd_mul (r : SourceRun s Y) (n : ℕ) :
    r.parityProd false n * r.parityProd true n = shifted s (r.hist n) := by
  rw [← r.prod_ratio, parityProd, parityProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  cases (r.pos k).bodd <;> simp

/-- If the capital of `s` is unbounded along the run, one of the parity products is. -/
theorem unbounded_parityProd (r : SourceRun s Y)
    (hr : ∀ bound : ℝ, ∃ n, bound < s.capital.value (r.hist n)) :
    ∃ side : Bool, ∀ bound : ℝ, ∃ n, bound < r.parityProd side n := by
  by_contra! h
  obtain ⟨A, hA⟩ := h false
  obtain ⟨B, hB⟩ := h true
  obtain ⟨n, hn⟩ := hr (2 * (max 0 A * max 0 B))
  have hprod : r.parityProd false n * r.parityProd true n ≤ max 0 A * max 0 B :=
    mul_le_mul ((hA n).trans (le_max_right _ _)) ((hB n).trans (le_max_right _ _))
      (r.parityProd_nonneg true n) (le_max_left _ _)
  rw [r.parityProd_mul] at hprod
  unfold shifted at hprod
  linarith

end SourceRun

/-! ### The bet of the scheduler -/

section Gain

variable {s : PartialStrategy q} {cr : Code}

/-- **The scheduler's bet.** Once the bet at the simulated history `v` is computed, the
factor for each digit is at least `1 - 2^-(|v|+2)` times the factor of the shifted capital
of the simulated strategy. -/
theorem ratio_le_gain (hcr : ApproxCode s cr) (hq : 0 < q) {v : List (Fin q)} {t : ℕ}
    (hd : ∀ d, ∃ x, approxAt cr v t d = some x) (e : Fin q) :
    SourceRun.shifted s (v ++ [e]) / SourceRun.shifted s v * (1 - (1 / 2 : ℝ) ^ (v.length + 2))
      ≤ (gain cr v t e : ℝ) := by
  classical
  have hδpos : (0 : ℝ) < (1 / 2 : ℝ) ^ precision v := by positivity
  have hδsmall : (1 / 2 : ℝ) ^ precision v ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ precision v ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold precision; omega)
      _ = 1 / 16 := by norm_num
  have hfour : (1 / 2 : ℝ) ^ (v.length + 2) = 4 * (1 / 2 : ℝ) ^ precision v := by
    rw [precision]
    ring
  -- each lower estimate is within `2δ` below the shifted capital
  have hlow : ∀ d, SourceRun.shifted s (v ++ [d]) - 2 * (1 / 2 : ℝ) ^ precision v ≤
      (lower cr v t d : ℝ) ∧ (lower cr v t d : ℝ) ≤ SourceRun.shifted s (v ++ [d]) := by
    intro d
    obtain ⟨x, hx⟩ := hd d
    have herr := s.approx_le _ _ x (mem_approx_of_approxAt hcr hx)
    have habs := abs_le.mp herr
    have hl : (lower cr v t d : ℝ) =
        max (((x : ℝ) + 1) / 2 - (1 / 2 : ℝ) ^ precision v) 0 := by
      simp only [lower, hx, Option.getD_some]
      norm_cast
    rw [hl]
    have hsh := SourceRun.half_le_shifted s (v ++ [d])
    unfold SourceRun.shifted at hsh ⊢
    constructor
    · exact le_trans (by linarith [habs.1]) (le_max_left _ _)
    · exact max_le (by linarith [habs.2]) (by linarith)
  have hsum_le : (lowerSum cr v t : ℝ) ≤ q * SourceRun.shifted s v := by
    rw [← sum_lower, ← SourceRun.sum_shifted]
    push_cast
    exact Finset.sum_le_sum fun d _ => (hlow d).2
  have hlow_pos : ∀ d, 0 < (lower cr v t d : ℝ) := by
    intro d
    have h1 := (hlow d).1
    have h2 := SourceRun.half_le_shifted s (v ++ [d])
    linarith
  have hsum_pos : (0 : ℝ) < lowerSum cr v t := by
    rw [← sum_lower]
    push_cast
    exact Finset.sum_pos (fun d _ => hlow_pos d) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  have hsum_ne : lowerSum cr v t ≠ 0 := by
    intro h0
    rw [h0] at hsum_pos
    simp at hsum_pos
  have hgain : (gain cr v t e : ℝ) = q * (lower cr v t e : ℝ) / (lowerSum cr v t : ℝ) := by
    simp only [gain, hsum_ne, ite_false]
    rw [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
  have hw := SourceRun.shifted_pos s v
  have hwe := SourceRun.half_le_shifted s (v ++ [e])
  rw [hgain, hfour]
  -- `q ℓ / Σℓ ≥ ℓ / w ≥ (w_e - 2δ) / w ≥ (w_e / w) (1 - 4δ)`
  have step1 : (lower cr v t e : ℝ) / SourceRun.shifted s v ≤
      q * (lower cr v t e : ℝ) / (lowerSum cr v t : ℝ) := by
    rw [div_le_div_iff₀ hw hsum_pos]
    calc (lower cr v t e : ℝ) * (lowerSum cr v t : ℝ)
        ≤ (lower cr v t e : ℝ) * (q * SourceRun.shifted s v) :=
          mul_le_mul_of_nonneg_left hsum_le (hlow_pos e).le
      _ = q * (lower cr v t e : ℝ) * SourceRun.shifted s v := by ring
  have step2 : SourceRun.shifted s (v ++ [e]) / SourceRun.shifted s v *
      (1 - 4 * (1 / 2 : ℝ) ^ precision v) ≤ (lower cr v t e : ℝ) / SourceRun.shifted s v := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hw]
    have hprod := mul_nonneg hδpos.le (sub_nonneg.mpr hwe)
    nlinarith [(hlow e).1]
  exact step2.trans step1

end Gain

/-! ### The run of a scheduler -/

section Run

variable (cq cr : Code) (side : Bool) (Y : ℕ → Fin q)

/-- The scheduler state after `m` reads from `Y`. -/
def run (m : ℕ) : State q := state cq cr side ((scanRule cq cr side).transcript Y m)

/-- The scheduler capital after `m` reads from `Y`. -/
def runCapital (m : ℕ) : ℚ := rationalCapital cq cr side ((scanRule cq cr side).transcript Y m)

@[simp] theorem run_zero : run cq cr side Y 0 = initial := rfl

theorem run_succ (m : ℕ) :
    run cq cr side Y (m + 1) =
      advance cq cr side (run cq cr side Y m) (Y (query cq cr side (run cq cr side Y m))) := by
  simp only [run, ScanRule.transcript_succ, state_snoc]
  rfl

@[simp] theorem runCapital_zero : runCapital cq cr side Y 0 = 1 := rfl

theorem runCapital_succ (m : ℕ) :
    runCapital cq cr side Y (m + 1) = runCapital cq cr side Y m *
      factor cq cr side (run cq cr side Y m) (Y (query cq cr side (run cq cr side Y m))) := by
  simp only [runCapital, ScanRule.transcript_succ, rationalCapital_snoc]
  rfl

end Run

section Invariant

variable {s : PartialStrategy q} {Y : ℕ → Fin q} {cq cr : Code} {side : Bool}

/-- The invariant of a scheduler run against a source run: cached digits are correct,
the simulated history is a stage of the source run, and every cached position is a
filler or an earlier source position. -/
structure Good (r : SourceRun s Y) (side : Bool) (st : State q) : Prop where
  cache_correct : ∀ i d, (i, d) ∈ st.2.1 → d = Y i
  stage : st.1 = r.hist st.1.length
  cached_pos : ∀ i d, (i, d) ∈ st.2.1 → i.bodd = !side ∨ ∃ j < st.1.length, r.pos j = i

theorem pos_eq_of_readyAt (hcq : QueryCode s cq) (r : SourceRun s Y) {k t p : ℕ}
    (h : readyAt cq cr (r.hist k) t = some p) : p = r.pos k :=
  Part.mem_unique (mem_query_of_queryAt hcq (readyAt_eq_some_iff.mp h).1) (r.pos_mem k)

/-- A source position of the active parity is not cached when it is reached. -/
theorem lookup_pos_eq_none (r : SourceRun s Y) {st : State q} (hg : Good r side st)
    {k : ℕ} (hk : st.1.length = k) (hside : (r.pos k).bodd = side) :
    lookup (r.pos k) st.2.1 = none := by
  apply (lookup_eq_none_iff _ _).mpr
  intro d hd
  rcases hg.cached_pos _ _ hd with h | ⟨j, hj, hjk⟩
  · rw [hside] at h
    cases side <;> simp at h
  · exact r.pos_ne (hk ▸ hj) hjk

/-- One step of a scheduler run at a ready state: the simulated history advances by the
true digit, and the capital factor is the bet on an active position. -/
theorem advance_ready (hcq : QueryCode s cq) (r : SourceRun s Y) {st : State q}
    (hg : Good r side st) {k : ℕ} (hk : st.1.length = k)
    (hready : readyAt cq cr st.1 st.2.2 = some (r.pos k)) :
    (advance cq cr side st (Y (query cq cr side st))).1 = r.hist (k + 1) ∧
      factor cq cr side st (Y (query cq cr side st)) =
        if (r.pos k).bodd = side then gain cr st.1 st.2.2 (Y (r.pos k)) else 1 := by
  have hst : st.1 = r.hist k := hk ▸ hg.stage
  cases hl : lookup (r.pos k) st.2.1 with
  | none =>
    have hq : query cq cr side st = r.pos k := by simp [query, hready, hl]
    refine ⟨?_, ?_⟩
    · simp [advance, hready, hl, hq, hst, r.hist_succ]
    · simp [factor, hready, hl, hq]
  | some d =>
    have hd : d = Y (r.pos k) := hg.cache_correct _ _ (mem_of_lookup_eq_some hl)
    have hinactive : (r.pos k).bodd ≠ side := by
      intro hside
      rw [lookup_pos_eq_none r hg hk hside] at hl
      simp at hl
    refine ⟨?_, ?_⟩
    · simp [advance, hready, hl, hst, r.hist_succ, hd]
    · simp [factor, hready, hl, hinactive]

theorem good_advance (hcq : QueryCode s cq) (r : SourceRun s Y) {st : State q}
    (hg : Good r side st) :
    Good r side (advance cq cr side st (Y (query cq cr side st))) := by
  have hcache := advance_cache cq cr side st (Y (query cq cr side st))
  cases hready : readyAt cq cr st.1 st.2.2 with
  | none =>
    have hfill : query cq cr side st = filler side st.2.1 := by simp [query, hready]
    have hsim : (advance cq cr side st (Y (query cq cr side st))).1 = st.1 := by
      simp [advance, hready]
    refine ⟨?_, ?_, ?_⟩
    · intro i d hid
      rw [hcache] at hid
      rcases List.mem_cons.mp hid with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl
      · exact hg.cache_correct i d h
    · rw [hsim]
      exact hg.stage
    · intro i d hid
      rw [hcache, hsim] at hid ⊢
      rcases List.mem_cons.mp hid with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        left
        rw [hfill, bodd_filler]
      · exact hg.cached_pos i d h
  | some p =>
    have hstage := hg.stage
    have hp : p = r.pos st.1.length := by
      rw [hstage] at hready
      exact pos_eq_of_readyAt hcq r (by rw [r.length_hist] at hready; exact hready)
    subst hp
    have hready' : readyAt cq cr st.1 st.2.2 = some (r.pos st.1.length) := hready
    obtain ⟨hsim, -⟩ := advance_ready (cr := cr) hcq r hg rfl hready'
    have hlen : (advance cq cr side st (Y (query cq cr side st))).1.length = st.1.length + 1 := by
      rw [hsim, r.length_hist]
    refine ⟨?_, ?_, ?_⟩
    · intro i d hid
      rw [hcache] at hid
      rcases List.mem_cons.mp hid with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rfl
      · exact hg.cache_correct i d h
    · rw [hlen, hsim]
    · intro i d hid
      rw [hcache, hlen] at hid ⊢
      rcases List.mem_cons.mp hid with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        unfold query
        rw [hready']
        cases hl : lookup (r.pos st.1.length) st.2.1 with
        | none => exact Or.inr ⟨st.1.length, Nat.lt_succ_self _, rfl⟩
        | some _ =>
          left
          simp
      · rcases hg.cached_pos i d h with h' | ⟨j, hj, hji⟩
        · exact Or.inl h'
        · exact Or.inr ⟨j, by omega, hji⟩

theorem good_run (hcq : QueryCode s cq) (r : SourceRun s Y) (m : ℕ) :
    Good r side (run cq cr side Y m) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp [initial]
    · simp [initial, r.hist_zero]
    · simp [initial]
  | succ m ih =>
    rw [run_succ]
    exact good_advance hcq r ih

end Invariant

/-! ### Reaching every stage -/

section Reach

variable {s : PartialStrategy q} {Y : ℕ → Fin q} {cq cr : Code} {side : Bool}

/-- A ready simulated step is completed after finitely many further reads; waiting reads
leave the capital unchanged. -/
theorem completes (hcq : QueryCode s cq) (r : SourceRun s Y) (k : ℕ) :
    ∀ (budget m : ℕ), (run cq cr side Y m).1 = r.hist k →
      readyAt cq cr (r.hist k) ((run cq cr side Y m).2.2 + budget) = some (r.pos k) →
      ∃ m' t, m < m' ∧ readyAt cq cr (r.hist k) t = some (r.pos k) ∧
        (run cq cr side Y m').1 = r.hist (k + 1) ∧
        runCapital cq cr side Y m' = runCapital cq cr side Y m *
          if (r.pos k).bodd = side then gain cr (r.hist k) t (Y (r.pos k)) else 1 := by
  intro budget
  induction budget with
  | zero =>
    intro m hm hready
    have hg := good_run (cr := cr) (side := side) hcq r m
    have hk : (run cq cr side Y m).1.length = k := by rw [hm, r.length_hist]
    have hready' : readyAt cq cr (run cq cr side Y m).1 (run cq cr side Y m).2.2 =
        some (r.pos k) := by
      rw [hm]
      simpa using hready
    obtain ⟨hsim, hfac⟩ := advance_ready hcq r hg hk hready'
    refine ⟨m + 1, (run cq cr side Y m).2.2, by omega, by simpa [hm] using hready', ?_, ?_⟩
    · rw [run_succ]
      exact hsim
    · rw [runCapital_succ, hfac, hm]
  | succ budget ih =>
    intro m hm hready
    cases hp : readyAt cq cr (r.hist k) (run cq cr side Y m).2.2 with
    | none =>
      have hp' : readyAt cq cr (run cq cr side Y m).1 (run cq cr side Y m).2.2 = none := by
        rw [hm]
        exact hp
      have hw : run cq cr side Y (m + 1) =
          ((run cq cr side Y m).1,
            (query cq cr side (run cq cr side Y m),
              Y (query cq cr side (run cq cr side Y m))) :: (run cq cr side Y m).2.1,
            (run cq cr side Y m).2.2 + 1) := by
        rw [run_succ]
        simp [advance, hp']
      have hcap : runCapital cq cr side Y (m + 1) = runCapital cq cr side Y m := by
        rw [runCapital_succ]
        simp [factor, hp']
      have hm' : (run cq cr side Y (m + 1)).1 = r.hist k := by rw [hw]; exact hm
      have hready' : readyAt cq cr (r.hist k) ((run cq cr side Y (m + 1)).2.2 + budget) =
          some (r.pos k) := by
        rw [hw]
        simpa only [Nat.add_assoc, Nat.add_comm 1 budget] using hready
      obtain ⟨m', t, hlt, ht, hsim, hcap'⟩ := ih (m + 1) hm' hready'
      exact ⟨m', t, by omega, ht, hsim, by rw [hcap', hcap]⟩
    | some p =>
      have hpk : p = r.pos k := pos_eq_of_readyAt hcq r hp
      subst hpk
      have := ih
      -- the step is ready now: apply the base case argument
      have hg := good_run (cr := cr) (side := side) hcq r m
      have hk : (run cq cr side Y m).1.length = k := by rw [hm, r.length_hist]
      have hready' : readyAt cq cr (run cq cr side Y m).1 (run cq cr side Y m).2.2 =
          some (r.pos k) := by
        rw [hm]
        exact hp
      obtain ⟨hsim, hfac⟩ := advance_ready hcq r hg hk hready'
      refine ⟨m + 1, (run cq cr side Y m).2.2, by omega, hp, ?_, ?_⟩
      · rw [run_succ]
        exact hsim
      · rw [runCapital_succ, hfac, hm]

/-- The bet at stage `k` is computed within some budget. -/
theorem exists_ready (hcq : QueryCode s cq) (hcr : ApproxCode s cr) (r : SourceRun s Y)
    (k : ℕ) : ∃ T, readyAt cq cr (r.hist k) T = some (r.pos k) := by
  classical
  obtain ⟨t₀, ht₀⟩ := queryAt_complete hcq (r.pos_mem k)
  have hd : ∀ d : Fin q, ∃ t x, approxAt cr (r.hist k) t d = some x :=
    fun d => approxAt_complete hcr (r.bet_dom k d _)
  choose t x hx using hd
  let T := max t₀ (Finset.univ.sup t)
  refine ⟨T, readyAt_eq_some_iff.mpr ⟨queryAt_mono (le_max_left _ _) ht₀, fun d => ?_⟩⟩
  exact ⟨x d, approxAt_mono ((Finset.le_sup (Finset.mem_univ d)).trans (le_max_right _ _))
    (hx d)⟩

/-- **Simulation.** The scheduler passes through every stage of the source run, with
capital at least `(1/2 + 2^-(k+1))` times the product of the source factors on its
active parity. -/
theorem reaches (hcq : QueryCode s cq) (hcr : ApproxCode s cr) (hq : 0 < q)
    (r : SourceRun s Y) (k : ℕ) :
    ∃ m, (run cq cr side Y m).1 = r.hist k ∧
      r.parityProd side k * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1)) ≤
        (runCapital cq cr side Y m : ℝ) := by
  induction k with
  | zero => exact ⟨0, by simp [r.hist_zero, initial], by simp [SourceRun.parityProd]; norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm, hcap⟩ := ih
    obtain ⟨T, hT⟩ := exists_ready hcq hcr r k
    have hready : readyAt cq cr (r.hist k) ((run cq cr side Y m).2.2 + T) = some (r.pos k) :=
      readyAt_mono (Nat.le_add_left _ _) hT
    obtain ⟨m', t, -, ht, hsim, hcap'⟩ := completes hcq r k T m hm hready
    refine ⟨m', hsim, ?_⟩
    rw [hcap', r.parityProd_succ]
    set x : ℝ := (1 / 2 : ℝ) ^ (k + 2) with hx
    have hx2 : (1 / 2 : ℝ) ^ (k + 1) = 2 * x := by rw [hx]; ring
    have hxs : x ≤ 1 / 4 := by
      rw [hx, pow_add]
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      norm_num
      nlinarith
    have hxpos : 0 < x := by positivity
    have hP := r.parityProd_nonneg side k
    rw [hx2] at hcap
    have hk2 : (1 / 2 : ℝ) ^ (k + 1 + 1) = x := by rw [hx]
    rw [hk2]
    by_cases hside : (r.pos k).bodd = side
    · simp only [hside, ite_true]
      have hgain := ratio_le_gain hcr hq (readyAt_eq_some_iff.mp ht).2 (Y (r.pos k))
      rw [r.length_hist, ← r.hist_succ] at hgain
      change r.ratio k * (1 - x) ≤ _ at hgain
      have hratio := r.ratio_nonneg k
      push_cast
      have h1 : r.parityProd side k * r.ratio k * (1 / 2 + x) ≤
          r.parityProd side k * (1 / 2 + 2 * x) * (r.ratio k * (1 - x)) := by
        have : (1 / 2 + x) ≤ (1 / 2 + 2 * x) * (1 - x) := by nlinarith
        have hPr : 0 ≤ r.parityProd side k * r.ratio k := mul_nonneg hP hratio
        nlinarith
      calc r.parityProd side k * r.ratio k * (1 / 2 + x)
          ≤ r.parityProd side k * (1 / 2 + 2 * x) * (r.ratio k * (1 - x)) := h1
        _ ≤ (runCapital cq cr side Y m : ℝ) * (gain cr (r.hist k) t (Y (r.pos k)) : ℝ) := by
          apply mul_le_mul hcap hgain
          · exact mul_nonneg hratio (by linarith)
          · exact Rat.cast_nonneg.mpr (rationalCapital_nonneg _ _ _ _)
    · simp only [hside, ite_false, mul_one]
      push_cast
      calc r.parityProd side k * (1 / 2 + x) ≤ r.parityProd side k * (1 / 2 + 2 * x) := by
            nlinarith
        _ ≤ _ := hcap

end Reach

/-! ### Success -/

/-- **Totalization.** If a partial strategy succeeds on `Y`, one of the two total
schedulers built from codes for it succeeds on `Y`. -/
theorem exists_strategy_succeeds {s : PartialStrategy q} {Y : ℕ → Fin q} (hs : s.Succeeds Y) :
    ∃ t : Strategy q, t.Succeeds Y := by
  have hq : 0 < q := Fin.pos (Y 0)
  obtain ⟨cq, hcq⟩ := exists_query_code s.scan
  obtain ⟨cr, hcr⟩ := exists_approx_code s
  let r := SourceRun.ofDefined s Y hs.1
  have hunb : ∀ bound : ℝ, ∃ n, bound < s.capital.value (r.hist n) := by
    intro bound
    obtain ⟨n, v, hv, hb⟩ := hs.2 bound
    exact ⟨n, by rwa [← r.eq_hist_of_mem hv]⟩
  obtain ⟨side, hside⟩ := r.unbounded_parityProd hunb
  refine ⟨strategy cq cr side, fun bound => ?_⟩
  obtain ⟨n, hn⟩ := hside (2 * bound)
  obtain ⟨m, -, hm⟩ := reaches (side := side) hcq hcr hq r n
  refine ⟨m, ?_⟩
  change bound < (runCapital cq cr side Y m : ℝ)
  have hP := r.parityProd_nonneg side n
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
  nlinarith

end KLBase.Totalize
