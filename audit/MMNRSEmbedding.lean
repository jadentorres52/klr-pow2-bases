import KLBase
import KLGen

/-!
# Partial strategies versus Merkle–Miller–Nies–Reimann–Stephan (APAL 138, 2006)

Independent audit of commit 590f256 (branch `combined`).
Check with `lake build && lake env lean audit/MMNRSEmbedding.lean`.

1. The freshness field of `KLBase.PartialScanRule` asks for `π(v.take n) ≠ π(v)` whenever
   both halt, even on histories the scan can never reach (an earlier prefix diverges).
   MMNRS only constrain reachable histories (`s(w) ∉ dom(w)` for the assignments the scan
   produces). `repairScan_transcript` shows the extra condition is no restriction: every
   partial computable scan that is fresh on its reachable histories yields a
   `PartialScanRule` with the same transcript on every sequence.
2. `MStrategy.toPartial_succeeds`: every binary MMNRS strategy (partial computable scan and
   rational stake in `[0, 2]`) yields a `KLBase.PartialStrategy 2` that succeeds on the same
   sequences, so `PartialKLRandom 2` implies MMNRS KL randomness
   (`mmnrs_of_partialKLRandom`).
-/

namespace AuditRepair

open KLBase
open Nat.Partrec (Code)

variable {q : ℕ}

/-- The scan has halted on every proper prefix of `v`. -/
def Reachable (f : List (Fin q) →. ℕ) (v : List (Fin q)) : Prop :=
  ∀ k < v.length, (f (v.take k)).Dom

/-- MMNRS freshness: only on histories the scan can reach. -/
def MMNRSFresh (f : List (Fin q) →. ℕ) : Prop :=
  ∀ v, Reachable f v → ∀ n < v.length, ∀ i ∈ f (v.take n), ∀ j ∈ f v, i ≠ j

/-- The run of an arbitrary partial scan on `Y` (same recursion as
`PartialScanRule.transcript`). -/
def run (f : List (Fin q) →. ℕ) (Y : ℕ → Fin q) : ℕ → Part (List (Fin q))
  | 0 => Part.some []
  | n + 1 => (run f Y n).bind fun v => (f v).map fun i => v ++ [Y i]

/-- Bounded check that every proper prefix of `v` halts within `t` steps. -/
def allHalt (c : Code) (v : List (Fin q)) (t : ℕ) : Bool :=
  (List.range v.length).all fun k => (c.evaln t (Encodable.encode (v.take k))).isSome

theorem primrec_allHalt (c : Code) :
    Primrec (fun p : List (Fin q) × ℕ => allHalt c p.1 p.2) := by
  have hbody : Primrec₂ (fun (p : List (Fin q) × ℕ) (k : ℕ) =>
      (c.evaln p.2 (Encodable.encode (p.1.take k))).isSome) :=
    (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.fst).pair (Primrec.const c)).pair
        (Primrec.encode.comp
          (Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)))))).to₂
  exact Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) hbody

/-- Wait until all proper prefixes halt, then run the scan. -/
def repaired (c : Code) (f : List (Fin q) →. ℕ) (v : List (Fin q)) : Part ℕ :=
  (Nat.rfind fun t => Part.some (allHalt c v t)).bind fun _ => f v

theorem partrec_repaired (c : Code) {f : List (Fin q) →. ℕ} (hf : Partrec f) :
    Partrec (repaired c f) :=
  (Partrec.rfind (primrec_allHalt (q := q) c).to₂.to_comp.partrec₂).bind
    (hf.comp Computable.fst).to₂

section Code

variable {c : Code} {f : List (Fin q) →. ℕ}

theorem exists_allHalt_iff (hc : ∀ v, c.eval (Encodable.encode v) = f v)
    (v : List (Fin q)) : (∃ t, allHalt c v t = true) ↔ Reachable f v := by
  constructor
  · rintro ⟨t, ht⟩ k hk
    simp only [allHalt, List.all_eq_true, List.mem_range] at ht
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (ht k hk)
    have hmem := Nat.Partrec.Code.evaln_sound hx
    rw [hc] at hmem
    exact Part.dom_iff_mem.mpr ⟨x, hmem⟩
  · intro hr
    have hex : ∀ k : Fin v.length, ∃ t, (c.evaln t (Encodable.encode (v.take k.val))).isSome := by
      intro k
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp (hr k.val k.isLt)
      rw [← hc] at hx
      obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hx
      exact ⟨t, Option.isSome_iff_exists.mpr ⟨x, ht⟩⟩
    choose T hT using hex
    classical
    refine ⟨Finset.univ.sup T, ?_⟩
    simp only [allHalt, List.all_eq_true, List.mem_range]
    intro k hk
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hT ⟨k, hk⟩)
    exact Option.isSome_iff_exists.mpr ⟨x, Nat.Partrec.Code.evaln_mono
      (Finset.le_sup (f := T) (Finset.mem_univ ⟨k, hk⟩)) hx⟩

theorem mem_repaired (hc : ∀ v, c.eval (Encodable.encode v) = f v) (v : List (Fin q))
    (j : ℕ) : j ∈ repaired c f v ↔ Reachable f v ∧ j ∈ f v := by
  simp only [repaired, Part.mem_bind_iff]
  constructor
  · rintro ⟨t, ht, hj⟩
    refine ⟨(exists_allHalt_iff hc v).mp ⟨t, ?_⟩, hj⟩
    simpa using Nat.rfind_spec ht
  · rintro ⟨hr, hj⟩
    obtain ⟨t, ht⟩ := (exists_allHalt_iff hc v).mpr hr
    have hdom : (Nat.rfind fun t => Part.some (allHalt c v t)).Dom :=
      Nat.rfind_dom.mpr ⟨t, by simpa using ht, fun _ => trivial⟩
    exact ⟨_, Part.get_mem hdom, hj⟩

theorem repaired_eq (hc : ∀ v, c.eval (Encodable.encode v) = f v) {v : List (Fin q)}
    (hr : Reachable f v) : repaired c f v = f v :=
  Part.ext fun j => by rw [mem_repaired hc]; exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩

end Code

theorem exists_code {f : List (Fin q) →. ℕ} (hf : Partrec f) :
    ∃ c : Code, ∀ v, c.eval (Encodable.encode v) = f v := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hf
  refine ⟨c, fun v => ?_⟩
  rw [hc]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
  exact Part.map_id' (fun n => Encodable.encode_nat n) _

/-- The repaired scan rule. -/
noncomputable def repairScan (f : List (Fin q) →. ℕ) (hf : Partrec f) (hfresh : MMNRSFresh f) :
    PartialScanRule q where
  query := repaired (Classical.choose (exists_code hf)) f
  partrec_query := partrec_repaired _ hf
  fresh := by
    intro v n hn i hi j hj
    have hc := Classical.choose_spec (exists_code hf)
    rw [mem_repaired hc] at hi hj
    exact hfresh v hj.1 n hn i hi.2 j hj.2

theorem reachable_of_mem_run {f : List (Fin q) →. ℕ} {Y : ℕ → Fin q} :
    ∀ {n : ℕ} {v : List (Fin q)}, v ∈ run f Y n → Reachable f v ∧ v.length = n
  | 0, v, hv => by
    rw [run, Part.mem_some_iff] at hv
    subst hv
    exact ⟨fun k hk => absurd hk (by simp), rfl⟩
  | n + 1, v, hv => by
    rw [run, Part.mem_bind_iff] at hv
    obtain ⟨u, hu, hv⟩ := hv
    obtain ⟨i, hi, rfl⟩ := (Part.mem_map_iff _).mp hv
    obtain ⟨hr, hl⟩ := reachable_of_mem_run hu
    refine ⟨fun k hk => ?_, by simp [hl]⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k u.length with hlt | hge
    · rw [List.take_append_of_le_length hlt.le]
      exact hr k hlt
    · have hk' : k = u.length := by omega
      subst hk'
      rw [List.take_left]
      exact Part.dom_iff_mem.mpr ⟨i, hi⟩

/-- **No restriction.** The repaired rule has the same transcript as the original scan on
every sequence. -/
theorem repairScan_transcript (f : List (Fin q) →. ℕ) (hf : Partrec f) (hfresh : MMNRSFresh f)
    (Y : ℕ → Fin q) (n : ℕ) : (repairScan f hf hfresh).transcript Y n = run f Y n := by
  have hc := Classical.choose_spec (exists_code hf)
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((repairScan f hf hfresh).transcript Y n).bind
        (fun v => ((repairScan f hf hfresh).query v).map fun i => v ++ [Y i]) = run f Y (n + 1)
    rw [ih, run]
    apply Part.ext
    intro w
    simp only [Part.mem_bind_iff]
    constructor
    · rintro ⟨v, hv, hw⟩
      refine ⟨v, hv, ?_⟩
      have heq : (repairScan f hf hfresh).query v = f v :=
        repaired_eq hc (reachable_of_mem_run hv).1
      rwa [heq] at hw
    · rintro ⟨v, hv, hw⟩
      refine ⟨v, hv, ?_⟩
      have heq : (repairScan f hf hfresh).query v = f v :=
        repaired_eq hc (reachable_of_mem_run hv).1
      rwa [heq]

/-! ## Binary MMNRS strategies (rational stakes) embed into `PartialStrategy 2`

MMNRS (APAL 138, §2): a scan rule and a stake function `q(x) ∈ [0,2]`, both partial;
payoff `q(x)` on bit 0 and `2 - q(x)` on bit 1; the run stops as soon as the scan or the
stake is undefined; success = the run is infinite and the capital has lim sup ∞. Here
histories are digit lists (positions are recomputed by the scan). -/

open KLBase.Totalize (decodeRat decodeRat_encode primrec_decodeRat)
open Klr.RationalComputability

/-- MMNRS payoff of the stake `s` on the bit `d`. -/
def payoff (s : ℚ) (d : Fin 2) : ℚ := if d = 0 then s else 2 - s

/-- A binary MMNRS-style partial computable nonmonotonic strategy. -/
structure MStrategy where
  scan : List (Fin 2) →. ℕ
  partrec_scan : Partrec scan
  fresh : MMNRSFresh scan
  stake : List (Fin 2) →. ℚ
  partrec_stake : Partrec fun v => (stake v).map fun x => (x.num, x.den)
  stake_mem : ∀ v, ∀ s ∈ stake v, 0 ≤ s ∧ s ≤ 2

namespace MStrategy

/-- The MMNRS run with its capital; undefined from the first history where the scan or the
stake is undefined. -/
def runCap (m : MStrategy) (Y : ℕ → Fin 2) : ℕ → Part (List (Fin 2) × ℝ)
  | 0 => Part.some ([], 1)
  | n + 1 => (runCap m Y n).bind fun p =>
      (m.scan p.1).bind fun i => (m.stake p.1).map fun s =>
        (p.1 ++ [Y i], p.2 * (payoff s (Y i) : ℝ))

/-- MMNRS success: an infinite run with unbounded capital. -/
def Succeeds (m : MStrategy) (Y : ℕ → Fin 2) : Prop :=
  (∀ n, (runCap m Y n).Dom) ∧ ∀ bound : ℝ, ∃ n, ∃ p ∈ runCap m Y n, bound < p.2

end MStrategy

/-! ### The capital process: MMNRS capital, frozen where the stake is undefined -/

open Classical in
noncomputable def realFactor (st : List (Fin 2) →. ℚ) (u : List (Fin 2)) (d : Fin 2) : ℝ :=
  if h : (st u).Dom then (payoff ((st u).get h) d : ℝ) else 1

noncomputable def capStep (st : List (Fin 2) →. ℚ) (p : List (Fin 2) × ℝ) (d : Fin 2) :
    List (Fin 2) × ℝ :=
  (p.1 ++ [d], p.2 * realFactor st p.1 d)

noncomputable def capital (st : List (Fin 2) →. ℚ) (v : List (Fin 2)) : ℝ :=
  (v.foldl (capStep st) ([], 1)).2

theorem foldl_capStep_fst (st : List (Fin 2) →. ℚ) (v : List (Fin 2)) :
    (v.foldl (capStep st) ([], 1)).1 = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v d ih => simp [List.foldl_append, capStep, ih]

theorem capital_snoc (st : List (Fin 2) →. ℚ) (v : List (Fin 2)) (d : Fin 2) :
    capital st (v ++ [d]) = capital st v * realFactor st v d := by
  simp [capital, List.foldl_append, capStep, foldl_capStep_fst]

theorem payoff_nonneg {s : ℚ} (h0 : 0 ≤ s) (h2 : s ≤ 2) (d : Fin 2) : 0 ≤ payoff s d := by
  unfold payoff
  split_ifs <;> linarith

theorem realFactor_nonneg (m : MStrategy) (u : List (Fin 2)) (d : Fin 2) :
    0 ≤ realFactor m.stake u d := by
  unfold realFactor
  split_ifs with h
  · have hm := m.stake_mem u _ (Part.get_mem h)
    exact_mod_cast payoff_nonneg hm.1 hm.2 d
  · norm_num

theorem realFactor_sum (st : List (Fin 2) →. ℚ) (u : List (Fin 2)) :
    realFactor st u 0 + realFactor st u 1 = 2 := by
  unfold realFactor
  split_ifs with h
  · have h1 : ¬((1 : Fin 2) = 0) := by decide
    simp only [payoff, ite_eq_right h1]
    push_cast
    ring
  · norm_num

theorem realFactor_of_mem {st : List (Fin 2) →. ℚ} {u : List (Fin 2)} {s : ℚ}
    (hs : s ∈ st u) (d : Fin 2) : realFactor st u d = (payoff s d : ℝ) := by
  have hd : (st u).Dom := Part.dom_iff_mem.mpr ⟨s, hs⟩
  unfold realFactor
  rw [dif_pos hd, Part.get_eq_of_mem hs hd]

noncomputable def capProcess (m : MStrategy) : CapitalProcess 2 where
  value := capital m.stake
  initial := rfl
  nonneg := by
    intro v
    induction v using List.reverseRecOn with
    | nil => show (0 : ℝ) ≤ 1; norm_num
    | append_singleton v d ih =>
      rw [capital_snoc]
      exact mul_nonneg ih (realFactor_nonneg m v d)
  fair := by
    intro v
    rw [Fin.sum_univ_two, capital_snoc, capital_snoc, ← mul_add, realFactor_sum]
    push_cast
    ring

/-! ### Computable approximations: exact rational capital once all stakes have halted -/

def stakeAt (c : Code) (u : List (Fin 2)) (t : ℕ) : Option ℚ :=
  (c.evaln t (Encodable.encode u)).map decodeRat

def ratStep (c : Code) (t : ℕ) (p : List (Fin 2) × ℚ) (d : Fin 2) : List (Fin 2) × ℚ :=
  (p.1 ++ [d], p.2 * payoff ((stakeAt c p.1 t).getD 1) d)

def ratCap (c : Code) (t : ℕ) (v : List (Fin 2)) : ℚ :=
  (v.foldl (ratStep c t) ([], 1)).2

def stakesHalt (c : Code) (v : List (Fin 2)) (t : ℕ) : Bool :=
  (List.range v.length).all fun k => (stakeAt c (v.take k) t).isSome

def approxOf (c : Code) (v : List (Fin 2)) : Part ℚ :=
  (Nat.rfind fun t => Part.some (stakesHalt c v t)).bind fun t => Part.some (ratCap c t v)

theorem primrec_stakeAt (c : Code) :
    Primrec (fun p : List (Fin 2) × ℕ => stakeAt c p.1 p.2) :=
  Primrec.option_map
    (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))
    (primrec_decodeRat.comp Primrec.snd).to₂

theorem primrec_payoff : Primrec₂ payoff :=
  (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const (0 : Fin 2))) Primrec.fst
    (primrec_rat_sub.comp (Primrec.const (2 : ℚ)) Primrec.fst)).to₂

theorem primrec_ratCap (c : Code) :
    Primrec (fun p : List (Fin 2) × ℕ => ratCap c p.2 p.1) := by
  have hstake : Primrec (fun x : (List (Fin 2) × ℕ) × ((List (Fin 2) × ℚ) × Fin 2) =>
      stakeAt c x.2.1.1 x.1.2) :=
    (primrec_stakeAt c).comp
      ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.fst))
  have hpay : Primrec (fun x : (List (Fin 2) × ℕ) × ((List (Fin 2) × ℚ) × Fin 2) =>
      payoff ((stakeAt c x.2.1.1 x.1.2).getD 1) x.2.2) :=
    primrec_payoff.comp (Primrec.option_getD.comp hstake (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ (fun (a : List (Fin 2) × ℕ) (x : (List (Fin 2) × ℚ) × Fin 2) =>
      ratStep c a.2 x.1 x.2) :=
    ((Primrec.list_concat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).pair
      (primrec_rat_mul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) hpay)).to₂
  exact Primrec.snd.comp
    (Primrec.list_foldl Primrec.fst (Primrec.const (([], 1) : List (Fin 2) × ℚ)) hstep)

theorem primrec_stakesHalt (c : Code) :
    Primrec (fun p : List (Fin 2) × ℕ => stakesHalt c p.1 p.2) := by
  have hbody : Primrec₂ (fun (p : List (Fin 2) × ℕ) (k : ℕ) =>
      (stakeAt c (p.1.take k) p.2).isSome) :=
    (Primrec.option_isSome.comp ((primrec_stakeAt c).comp
      ((Primrec.list_take.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).pair
        (Primrec.snd.comp Primrec.fst)))).to₂
  exact Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) hbody

theorem partrec_approxOf (c : Code) :
    Partrec fun p : List (Fin 2) × ℕ => (approxOf c p.1).map fun x => (x.num, x.den) := by
  have h : Partrec (approxOf c) :=
    (Partrec.rfind (primrec_stakesHalt c).to₂.to_comp.partrec₂).bind
      (primrec_ratCap c).to₂.to_comp.partrec₂
  exact (h.map (primrec_rat_numDen.comp Primrec.snd).to₂.to_comp).comp Computable.fst

section Approx

variable {c : Code} {st : List (Fin 2) →. ℚ}

theorem stake_code {st : List (Fin 2) →. ℚ}
    (hst : Partrec fun v => (st v).map fun x => (x.num, x.den)) :
    ∃ c : Code, ∀ u, c.eval (Encodable.encode u) =
      (st u).map fun x => Encodable.encode (x.num, x.den) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hst
  refine ⟨c, fun u => ?_⟩
  rw [hc]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, Part.map_map]
  rfl

theorem mem_of_stakeAt (hc : ∀ u, c.eval (Encodable.encode u) =
      (st u).map fun x => Encodable.encode (x.num, x.den))
    {u : List (Fin 2)} {t : ℕ} {s : ℚ} (h : stakeAt c u t = some s) : s ∈ st u := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  have hmem := Nat.Partrec.Code.evaln_sound hk
  rw [hc] at hmem
  obtain ⟨y, hy, rfl⟩ := (Part.mem_map_iff _).mp hmem
  rw [decodeRat_encode]
  exact hy

theorem foldl_ratStep_fst (t : ℕ) (v : List (Fin 2)) :
    (v.foldl (ratStep c t) ([], 1)).1 = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v d ih => simp [List.foldl_append, ratStep, ih]

theorem ratCap_snoc (t : ℕ) (v : List (Fin 2)) (d : Fin 2) :
    ratCap c t (v ++ [d]) = ratCap c t v * payoff ((stakeAt c v t).getD 1) d := by
  simp [ratCap, List.foldl_append, ratStep, foldl_ratStep_fst]

theorem stakesHalt_snoc {v : List (Fin 2)} {d : Fin 2} {t : ℕ}
    (h : stakesHalt c (v ++ [d]) t = true) :
    stakesHalt c v t = true ∧ (stakeAt c v t).isSome := by
  simp only [stakesHalt, List.all_eq_true, List.mem_range, List.length_append,
    List.length_singleton] at h ⊢
  refine ⟨fun k hk => ?_, ?_⟩
  · have := h k (by omega)
    rwa [List.take_append_of_le_length hk.le] at this
  · have := h v.length (by omega)
    rwa [List.take_left] at this

theorem ratCap_eq (hc : ∀ u, c.eval (Encodable.encode u) =
      (st u).map fun x => Encodable.encode (x.num, x.den)) (t : ℕ) :
    ∀ v : List (Fin 2), stakesHalt c v t = true → (ratCap c t v : ℝ) = capital st v := by
  intro v
  induction v using List.reverseRecOn with
  | nil => intro _; simp [ratCap, capital]
  | append_singleton v d ih =>
    intro h
    obtain ⟨hv, hs⟩ := stakesHalt_snoc h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hs
    rw [ratCap_snoc, capital_snoc, hs, Option.getD_some, realFactor_of_mem (mem_of_stakeAt hc hs),
      ← ih hv]
    push_cast
    rfl

theorem exists_stakesHalt (hc : ∀ u, c.eval (Encodable.encode u) =
      (st u).map fun x => Encodable.encode (x.num, x.den))
    {v : List (Fin 2)} (hd : ∀ k < v.length, (st (v.take k)).Dom) :
    ∃ t, stakesHalt c v t = true := by
  have hex : ∀ k : Fin v.length, ∃ t, (stakeAt c (v.take k.val) t).isSome := by
    intro k
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp (hd k.val k.isLt)
    have hmem : Encodable.encode (x.num, x.den) ∈ c.eval (Encodable.encode (v.take k.val)) := by
      rw [hc]
      exact (Part.mem_map_iff _).mpr ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    exact ⟨t, by simp [stakeAt, Option.mem_def.mp ht]⟩
  choose T hT using hex
  classical
  refine ⟨Finset.univ.sup T, ?_⟩
  simp only [stakesHalt, List.all_eq_true, List.mem_range]
  intro k hk
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hT ⟨k, hk⟩)
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
  have := Nat.Partrec.Code.evaln_mono (Finset.le_sup (f := T) (Finset.mem_univ ⟨k, hk⟩)) hy
  simp only [stakeAt, Option.isSome_map]
  exact Option.isSome_iff_exists.mpr ⟨y, this⟩

theorem approxOf_dom (hc : ∀ u, c.eval (Encodable.encode u) =
      (st u).map fun x => Encodable.encode (x.num, x.den))
    {v : List (Fin 2)} (hd : ∀ k < v.length, (st (v.take k)).Dom) : (approxOf c v).Dom := by
  obtain ⟨t, ht⟩ := exists_stakesHalt hc hd
  have hr : (Nat.rfind fun t => Part.some (stakesHalt c v t)).Dom :=
    Nat.rfind_dom.mpr ⟨t, by simpa using ht, fun _ => trivial⟩
  exact ⟨hr, trivial⟩

theorem approxOf_le (hc : ∀ u, c.eval (Encodable.encode u) =
      (st u).map fun x => Encodable.encode (x.num, x.den))
    {v : List (Fin 2)} {x : ℚ} (hx : x ∈ approxOf c v) : (x : ℝ) = capital st v := by
  simp only [approxOf, Part.mem_bind_iff, Part.mem_some_iff] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ratCap_eq hc t v (by simpa using Nat.rfind_spec ht)

end Approx

/-- The MMNRS strategy as a `PartialStrategy 2`. -/
noncomputable def MStrategy.toPartial (m : MStrategy) : PartialStrategy 2 where
  scan := repairScan m.scan m.partrec_scan m.fresh
  capital := capProcess m
  approx := fun v _ => approxOf (Classical.choose (stake_code m.partrec_stake)) v
  partrec_approx := (partrec_approxOf _).of_eq fun _ => rfl
  approx_le := by
    intro v n x hx
    rw [approxOf_le (Classical.choose_spec (stake_code m.partrec_stake)) hx]
    show |capital m.stake v - capital m.stake v| ≤ _
    rw [sub_self, abs_zero]
    positivity

theorem MStrategy.invariant (m : MStrategy) (Y : ℕ → Fin 2) :
    ∀ (n : ℕ) (p : List (Fin 2) × ℝ), p ∈ m.runCap Y n →
      p.1 ∈ run m.scan Y n ∧ p.2 = capital m.stake p.1 ∧
        ∀ k < p.1.length, (m.stake (p.1.take k)).Dom
  | 0, p, hp => by
    rw [MStrategy.runCap, Part.mem_some_iff] at hp
    subst hp
    exact ⟨Part.mem_some _, rfl, fun k hk => absurd hk (by simp)⟩
  | n + 1, p, hp => by
    rw [MStrategy.runCap, Part.mem_bind_iff] at hp
    obtain ⟨p0, hp0, hp⟩ := hp
    rw [Part.mem_bind_iff] at hp
    obtain ⟨i, hi, hp⟩ := hp
    obtain ⟨s, hs, rfl⟩ := (Part.mem_map_iff _).mp hp
    obtain ⟨hrun, hcap, hpre⟩ := m.invariant Y n p0 hp0
    refine ⟨?_, ?_, ?_⟩
    · rw [run, Part.mem_bind_iff]
      exact ⟨p0.1, hrun, (Part.mem_map_iff _).mpr ⟨i, hi, rfl⟩⟩
    · show p0.2 * (payoff s (Y i) : ℝ) = capital m.stake (p0.1 ++ [Y i])
      rw [capital_snoc, realFactor_of_mem hs, hcap]
    · intro k hk
      simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_or_ge k p0.1.length with hlt | hge
      · rw [List.take_append_of_le_length hlt.le]
        exact hpre k hlt
      · have hk' : k = p0.1.length := by omega
        subst hk'
        rw [List.take_left]
        exact Part.dom_iff_mem.mpr ⟨s, hs⟩

/-- **MMNRS success implies success of the embedded `PartialStrategy`.** So the repository's
partial strategies are at least as strong as MMNRS's (rational stakes): `PartialKLRandom 2 Y`
implies MMNRS KL randomness of `Y`. -/
theorem MStrategy.toPartial_succeeds (m : MStrategy) (Y : ℕ → Fin 2) (h : m.Succeeds Y) :
    m.toPartial.Succeeds Y := by
  have htr : ∀ n, m.toPartial.scan.transcript Y n = run m.scan Y n :=
    repairScan_transcript m.scan m.partrec_scan m.fresh Y
  have hcq := Classical.choose_spec (exists_code m.partrec_scan)
  have hcs := Classical.choose_spec (stake_code m.partrec_stake)
  refine ⟨fun n => ?_, fun bound => ?_⟩
  · obtain ⟨p, hp⟩ := Part.dom_iff_mem.mp (h.1 n)
    obtain ⟨hrun, -, hpre⟩ := m.invariant Y n p hp
    -- the next step of the run exists: the scan and the stake are defined at `p.1`
    obtain ⟨p', hp'⟩ := Part.dom_iff_mem.mp (h.1 (n + 1))
    rw [MStrategy.runCap, Part.mem_bind_iff] at hp'
    obtain ⟨p0, hp0, hp'⟩ := hp'
    have hpp : p0 = p := Part.mem_unique hp0 hp
    subst hpp
    rw [Part.mem_bind_iff] at hp'
    obtain ⟨i, hi, hp'⟩ := hp'
    obtain ⟨s, hs, -⟩ := (Part.mem_map_iff _).mp hp'
    refine ⟨p0.1, by rw [htr]; exact hrun, ?_, ?_⟩
    · show (repaired (Classical.choose (exists_code m.partrec_scan)) m.scan p0.1).Dom
      exact Part.dom_iff_mem.mpr ⟨i, (mem_repaired hcq p0.1 i).mpr
        ⟨(reachable_of_mem_run hrun).1, hi⟩⟩
    · intro d k
      apply approxOf_dom hcs
      intro j hj
      simp only [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_or_ge j p0.1.length with hlt | hge
      · rw [List.take_append_of_le_length hlt.le]
        exact hpre j hlt
      · have hj' : j = p0.1.length := by omega
        subst hj'
        rw [List.take_left]
        exact Part.dom_iff_mem.mpr ⟨s, hs⟩
  · obtain ⟨n, p, hp, hb⟩ := h.2 bound
    obtain ⟨hrun, hcap, -⟩ := m.invariant Y n p hp
    refine ⟨n, p.1, by rw [htr]; exact hrun, ?_⟩
    show bound < capital m.stake p.1
    rw [← hcap]
    exact hb

/-- Consequence: KL randomness against the repository's partial strategies implies MMNRS
KL randomness (binary, rational stakes). -/
theorem mmnrs_of_partialKLRandom {Y : ℕ → Fin 2} (h : PartialKLRandom 2 Y) :
    ∀ m : MStrategy, ¬m.Succeeds Y :=
  fun m hm => h m.toPartial (m.toPartial_succeeds Y hm)

end AuditRepair

#print axioms AuditRepair.repairScan_transcript
#print axioms AuditRepair.MStrategy.toPartial_succeeds
#print axioms AuditRepair.mmnrs_of_partialKLRandom
