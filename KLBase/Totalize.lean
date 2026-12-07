module

public import KLBase.Statement
public import Klr.ComputableRational
public import Mathlib.Computability.PartrecCode
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Totalizing partial strategies over `Fin q`: the scheduler

Merkle's totalization (Merkle, *The complexity of stochastic sequences*, CCC 2003;
Bienvenu, PhD thesis, Remark 1.7.7) for an arbitrary finite alphabet and real-valued
capital. A partial strategy is given here by two program codes: `cq` for its scan
rule and `cr` for the rational approximations of its capital. The scheduler with
*active parity* `side` simulates the strategy with a computation budget that grows by
one at every outward query:

* While the next position, or an approximation of the capital after one of the `q`
  possible next digits, is still running, it reads a fresh position of the inactive
  parity (a *filler*) without betting.
* When everything has halted within the budget and the position `p` has not been
  read yet, it reads `p`; it bets only if `p` has the active parity.
* If `p` was already read (necessarily as a filler), the cached digit is replayed and
  a fresh filler is read instead, without betting.

The bet at simulated history `v` uses approximations at precision `|v| + 4` of the
capital `d` after each digit `e`, shifted to `w = (d + 1) / 2 ≥ 1/2`: the lower
estimates `ℓ e = max (ŵ e - 2^-(|v|+4)) 0` are normalized to the fair factors
`q * ℓ e / Σ ℓ`. This file defines the scheduler, proves that its scan is total,
computable and never reads a position twice on any history, and that its rational
capital is fair and computable. The simulation argument is in
`KLBase.TotalizeSimulation`.
-/

@[expose] public section

namespace KLBase.Totalize

open Klr.RationalComputability
open Nat.Partrec (Code)

variable {q : ℕ}

/-! ### Data -/

/-- Observed (position, digit) pairs, newest first. -/
abbrev Cache (q : ℕ) := List (ℕ × Fin q)

/-- The simulated history, the observed answers, and the current computation budget. -/
abbrev State (q : ℕ) := List (Fin q) × (Cache q × ℕ)

/-- The initial state. -/
def initial : State q := ([], [], 0)

/-- Look up an observed answer. -/
def lookup (p : ℕ) : Cache q → Option (Fin q)
  | [] => none
  | (i, d) :: xs => if p = i then some d else lookup p xs

@[simp] theorem lookup_nil (p : ℕ) : lookup p ([] : Cache q) = none := rfl

@[simp] theorem lookup_cons (p i : ℕ) (d : Fin q) (xs : Cache q) :
    lookup p ((i, d) :: xs) = if p = i then some d else lookup p xs := rfl

theorem lookup_eq_none_iff (p : ℕ) (xs : Cache q) :
    lookup p xs = none ↔ ∀ d, (p, d) ∉ xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨i, e⟩
    by_cases h : p = i
    · subst i
      constructor
      · intro h
        simp at h
      · intro h
        exact False.elim (h e (by simp))
    · simp [h, ih]

theorem mem_of_lookup_eq_some {p : ℕ} {d : Fin q} {xs : Cache q}
    (h : lookup p xs = some d) : (p, d) ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨i, e⟩
    by_cases hp : p = i
    · simp only [lookup_cons, hp, ite_true, Option.some.injEq] at h
      rw [hp, ← h]
      exact List.mem_cons_self
    · simp only [lookup_cons, hp, ite_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A strict upper bound on the positions in a cache. -/
def bound : Cache q → ℕ
  | [] => 0
  | (i, _) :: xs => i + bound xs + 1

theorem lt_bound_of_mem {p : ℕ} {d : Fin q} {xs : Cache q} (h : (p, d) ∈ xs) :
    p < bound xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨i, e⟩
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [bound]
    · have := ih h
      simp only [bound]
      omega

/-- A fresh position of the inactive parity: `side = false` bets on even positions and
reads odd fillers. -/
def filler (side : Bool) (xs : Cache q) : ℕ :=
  2 * bound xs + if side then 0 else 1

@[simp] theorem bodd_filler (side : Bool) (xs : Cache q) :
    (filler side xs).bodd = !side := by
  cases side <;> simp [filler]

theorem filler_not_mem (side : Bool) (xs : Cache q) (d : Fin q) :
    (filler side xs, d) ∉ xs := by
  intro h
  have := lt_bound_of_mem h
  cases side <;> simp only [filler, Bool.false_eq_true, ite_false, ite_true] at this <;> omega

/-! ### Bounded runs of the partial strategy -/

/-- The precision of the approximations requested at the simulated history `v`. -/
def precision (v : List (Fin q)) : ℕ := v.length + 4

/-- Decode a rational from the code of its numerator and denominator. -/
def decodeRat (n : ℕ) : ℚ :=
  ((Denumerable.ofNat (ℤ × ℕ) n).1 : ℚ) / ((Denumerable.ofNat (ℤ × ℕ) n).2 : ℚ)

theorem decodeRat_encode (x : ℚ) : decodeRat (Encodable.encode (x.num, x.den)) = x := by
  simp only [decodeRat, Denumerable.ofNat_encode]
  exact Rat.num_div_den x

/-- The scan rule run for `t` steps on the history `v`. -/
def queryAt (cq : Code) (v : List (Fin q)) (t : ℕ) : Option ℕ :=
  cq.evaln t (Encodable.encode v)

/-- The approximation of the capital after `v ++ [d]` at precision `precision v`, run for
`t` steps. -/
def approxAt (cr : Code) (v : List (Fin q)) (t : ℕ) (d : Fin q) : Option ℚ :=
  (cr.evaln t (Encodable.encode (v ++ [d], precision v))).map decodeRat

/-- The next position, provided it and the whole bet at `v` are computed within `t` steps. -/
def readyAt (cq cr : Code) (v : List (Fin q)) (t : ℕ) : Option ℕ :=
  if (List.finRange q).all (fun d => (approxAt cr v t d).isSome) then queryAt cq v t else none

/-- Lower estimate of the shifted capital `(d + 1) / 2` after the digit `e`. -/
def lower (cr : Code) (v : List (Fin q)) (t : ℕ) (e : Fin q) : ℚ :=
  max (((approxAt cr v t e).getD 0 + 1) / 2 - (1 / 2 : ℚ) ^ precision v) 0

/-- The sum of the lower estimates over all digits. -/
def lowerSum (cr : Code) (v : List (Fin q)) (t : ℕ) : ℚ :=
  ((List.finRange q).map (lower cr v t)).sum

/-- The fair capital factor of the bet on the digit `e`. -/
def gain (cr : Code) (v : List (Fin q)) (t : ℕ) (e : Fin q) : ℚ :=
  if lowerSum cr v t = 0 then 1 else (q : ℚ) * lower cr v t e / lowerSum cr v t

theorem lower_nonneg (cr : Code) (v : List (Fin q)) (t : ℕ) (e : Fin q) :
    0 ≤ lower cr v t e := le_max_right _ _

theorem sum_lower (cr : Code) (v : List (Fin q)) (t : ℕ) :
    ∑ e : Fin q, lower cr v t e = lowerSum cr v t := by
  rw [Fin.sum_univ_def]
  rfl

theorem lowerSum_nonneg (cr : Code) (v : List (Fin q)) (t : ℕ) : 0 ≤ lowerSum cr v t := by
  rw [← sum_lower]
  exact Finset.sum_nonneg fun e _ => lower_nonneg cr v t e

theorem gain_nonneg (cr : Code) (v : List (Fin q)) (t : ℕ) (e : Fin q) :
    0 ≤ gain cr v t e := by
  unfold gain
  split
  · norm_num
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (lower_nonneg _ _ _ _))
      (lowerSum_nonneg _ _ _)

theorem sum_gain (cr : Code) (v : List (Fin q)) (t : ℕ) :
    ∑ e : Fin q, gain cr v t e = q := by
  by_cases h : lowerSum cr v t = 0
  · simp [gain, h]
  · simp only [gain, h, ite_false]
    rw [← Finset.sum_div, ← Finset.mul_sum, sum_lower, mul_div_assoc, div_self h, mul_one]

/-! ### The scheduler -/

/-- The position actually read. -/
def query (cq cr : Code) (side : Bool) (s : State q) : ℕ :=
  match readyAt cq cr s.1 s.2.2 with
  | none => filler side s.2.1
  | some p => match lookup p s.2.1 with
    | none => p
    | some _ => filler side s.2.1

/-- The capital factor on reading the digit `e`. Only fresh reads of positions of the
active parity carry a bet. -/
def factor (cq cr : Code) (side : Bool) (s : State q) (e : Fin q) : ℚ :=
  match readyAt cq cr s.1 s.2.2 with
  | none => 1
  | some p => match lookup p s.2.1 with
    | none => if p.bodd = side then gain cr s.1 s.2.2 e else 1
    | some _ => 1

/-- Record the digit read and perform at most one simulated step. -/
def advance (cq cr : Code) (side : Bool) (s : State q) (e : Fin q) : State q :=
  match readyAt cq cr s.1 s.2.2 with
  | none => (s.1, (query cq cr side s, e) :: s.2.1, s.2.2 + 1)
  | some p => (s.1 ++ [(lookup p s.2.1).getD e], (query cq cr side s, e) :: s.2.1, 0)

section Cases

variable (cq cr : Code) (side : Bool) {s : State q} {p : ℕ}

theorem query_of_readyAt_none (h : readyAt cq cr s.1 s.2.2 = none) :
    query cq cr side s = filler side s.2.1 := by
  unfold query
  rw [h]

theorem query_of_lookup_none (h : readyAt cq cr s.1 s.2.2 = some p)
    (hl : lookup p s.2.1 = none) : query cq cr side s = p := by
  unfold query
  rw [h]
  dsimp only
  rw [hl]

theorem query_of_lookup_some (h : readyAt cq cr s.1 s.2.2 = some p) {d : Fin q}
    (hl : lookup p s.2.1 = some d) : query cq cr side s = filler side s.2.1 := by
  unfold query
  rw [h]
  dsimp only
  rw [hl]

theorem factor_of_readyAt_none (h : readyAt cq cr s.1 s.2.2 = none) (e : Fin q) :
    factor cq cr side s e = 1 := by
  unfold factor
  rw [h]

theorem factor_of_lookup_none (h : readyAt cq cr s.1 s.2.2 = some p)
    (hl : lookup p s.2.1 = none) (e : Fin q) :
    factor cq cr side s e = if p.bodd = side then gain cr s.1 s.2.2 e else 1 := by
  unfold factor
  rw [h]
  dsimp only
  rw [hl]

theorem factor_of_lookup_some (h : readyAt cq cr s.1 s.2.2 = some p) {d : Fin q}
    (hl : lookup p s.2.1 = some d) (e : Fin q) : factor cq cr side s e = 1 := by
  unfold factor
  rw [h]
  dsimp only
  rw [hl]

theorem advance_of_readyAt_none (h : readyAt cq cr s.1 s.2.2 = none) (e : Fin q) :
    advance cq cr side s e = (s.1, (query cq cr side s, e) :: s.2.1, s.2.2 + 1) := by
  unfold advance
  rw [h]

theorem advance_of_readyAt_some (h : readyAt cq cr s.1 s.2.2 = some p) (e : Fin q) :
    advance cq cr side s e =
      (s.1 ++ [(lookup p s.2.1).getD e], (query cq cr side s, e) :: s.2.1, 0) := by
  unfold advance
  rw [h]

/-- The position read is either the simulated position, fresh, or a filler. -/
theorem query_cases (s : State q) :
    (∃ p, readyAt cq cr s.1 s.2.2 = some p ∧ lookup p s.2.1 = none ∧ query cq cr side s = p) ∨
      query cq cr side s = filler side s.2.1 := by
  rcases h : readyAt cq cr s.1 s.2.2 with _ | p
  · exact Or.inr (query_of_readyAt_none cq cr side h)
  · rcases hl : lookup p s.2.1 with _ | d
    · exact Or.inl ⟨p, rfl, hl, query_of_lookup_none cq cr side h hl⟩
    · exact Or.inr (query_of_lookup_some cq cr side h hl)

end Cases

theorem factor_nonneg (cq cr : Code) (side : Bool) (s : State q) (e : Fin q) :
    0 ≤ factor cq cr side s e := by
  unfold factor
  split
  · norm_num
  · split
    · split
      · exact gain_nonneg _ _ _ _
      · norm_num
    · norm_num

theorem sum_factor (cq cr : Code) (side : Bool) (s : State q) :
    ∑ e : Fin q, factor cq cr side s e = q := by
  rcases h : readyAt cq cr s.1 s.2.2 with _ | p
  · simp [factor_of_readyAt_none cq cr side h]
  · rcases hl : lookup p s.2.1 with _ | d
    · simp only [factor_of_lookup_none cq cr side h hl]
      by_cases hb : p.bodd = side
      · simp only [hb, ite_true]
        exact sum_gain _ _ _
      · simp [hb]
    · simp [factor_of_lookup_some cq cr side h hl]

@[simp] theorem advance_cache (cq cr : Code) (side : Bool) (s : State q) (e : Fin q) :
    (advance cq cr side s e).2.1 = (query cq cr side s, e) :: s.2.1 := by
  unfold advance
  split <;> rfl

theorem query_not_mem (cq cr : Code) (side : Bool) (s : State q) (e : Fin q) :
    (query cq cr side s, e) ∉ s.2.1 := by
  unfold query
  split
  · exact filler_not_mem side _ e
  · split
    · exact (lookup_eq_none_iff _ _).mp ‹_› e
    · exact filler_not_mem side _ e

/-- The scheduler state after reading the digits `h`. -/
def state (cq cr : Code) (side : Bool) (h : List (Fin q)) : State q :=
  h.foldl (advance cq cr side) initial

@[simp] theorem state_nil (cq cr : Code) (side : Bool) :
    state cq cr side ([] : List (Fin q)) = initial := rfl

@[simp] theorem state_snoc (cq cr : Code) (side : Bool) (h : List (Fin q)) (e : Fin q) :
    state cq cr side (h ++ [e]) = advance cq cr side (state cq cr side h) e := by
  simp [state, List.foldl_append]

theorem previous_query_mem (cq cr : Code) (side : Bool) (h : List (Fin q)) (n : ℕ)
    (hn : n < h.length) :
    ∃ e, (query cq cr side (state cq cr side (h.take n)), e) ∈ (state cq cr side h).2.1 := by
  induction h using List.reverseRecOn with
  | nil => simp at hn
  | append_singleton h e ih =>
    simp only [List.length_append, List.length_singleton] at hn
    rw [state_snoc, advance_cache]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
    · obtain ⟨d, hd⟩ := ih hlt
      exact ⟨d, List.mem_cons_of_mem _
        (by simpa [List.take_append_of_le_length hlt.le] using hd)⟩
    · exact ⟨e, by simp⟩

/-! ### Capital -/

/-- One step of the scheduler together with its capital. -/
def accountStep (cq cr : Code) (side : Bool) (p : State q × ℚ) (e : Fin q) : State q × ℚ :=
  (advance cq cr side p.1 e, p.2 * factor cq cr side p.1 e)

/-- The scheduler state and its capital after reading the digits `h`. -/
def account (cq cr : Code) (side : Bool) (h : List (Fin q)) : State q × ℚ :=
  h.foldl (accountStep cq cr side) (initial, 1)

/-- The rational capital of the scheduler after reading the digits `h`. -/
def rationalCapital (cq cr : Code) (side : Bool) (h : List (Fin q)) : ℚ :=
  (account cq cr side h).2

@[simp] theorem account_snoc (cq cr : Code) (side : Bool) (h : List (Fin q)) (e : Fin q) :
    account cq cr side (h ++ [e]) = accountStep cq cr side (account cq cr side h) e := by
  simp [account, List.foldl_append]

theorem account_fst (cq cr : Code) (side : Bool) (h : List (Fin q)) :
    (account cq cr side h).1 = state cq cr side h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h e ih => simp [accountStep, ih]

@[simp] theorem rationalCapital_nil (cq cr : Code) (side : Bool) :
    rationalCapital cq cr side ([] : List (Fin q)) = 1 := rfl

theorem rationalCapital_snoc (cq cr : Code) (side : Bool) (h : List (Fin q)) (e : Fin q) :
    rationalCapital cq cr side (h ++ [e]) =
      rationalCapital cq cr side h * factor cq cr side (state cq cr side h) e := by
  simp [rationalCapital, accountStep, account_fst]

theorem rationalCapital_nonneg (cq cr : Code) (side : Bool) (h : List (Fin q)) :
    0 ≤ rationalCapital cq cr side h := by
  induction h using List.reverseRecOn with
  | nil => norm_num
  | append_singleton h e ih =>
    rw [rationalCapital_snoc]
    exact mul_nonneg ih (factor_nonneg _ _ _ _ e)

theorem rationalCapital_fair (cq cr : Code) (side : Bool) (h : List (Fin q)) :
    ∑ e : Fin q, rationalCapital cq cr side (h ++ [e]) = q * rationalCapital cq cr side h := by
  simp only [rationalCapital_snoc]
  rw [← Finset.mul_sum, sum_factor, mul_comm]

/-! ### Computability -/

theorem primrec_lookup : Primrec₂ (lookup : ℕ → Cache q → Option (Fin q)) := by
  have h := Primrec.list_foldr (β := ℕ × Fin q) (σ := Option (Fin q))
    (α := ℕ × Cache q) Primrec.snd (Primrec.const none)
    (Primrec.ite
      (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂
  apply h.of_eq
  rintro ⟨p, xs⟩
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lookup, ih]

theorem primrec_bound : Primrec (bound : Cache q → ℕ) := by
  have h := Primrec.list_foldr (β := ℕ × Fin q) (σ := ℕ)
    (α := Cache q) Primrec.id (Primrec.const 0)
    (Primrec.succ.comp (Primrec.nat_add.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))).to₂
  apply h.of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only at ih
    simp only [bound]
    exact congrArg (fun n => x.1 + n + 1) ih

theorem primrec_filler (side : Bool) : Primrec (filler (q := q) side) :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_bound)
    (Primrec.const (if side then 0 else 1))

theorem primrec_decodeRat : Primrec decodeRat :=
  primrec_rat_div.comp (primrec_rat_intCast.comp (Primrec.fst.comp (Primrec.ofNat (ℤ × ℕ))))
    (primrec_rat_natCast.comp (Primrec.snd.comp (Primrec.ofNat (ℤ × ℕ))))

theorem primrec_half_pow : Primrec (fun n : ℕ => (1 / 2 : ℚ) ^ n) := by
  have h := Primrec.nat_iterate (α := ℕ) (β := ℚ) Primrec.id (Primrec.const 1)
    (primrec_rat_mul.comp Primrec.snd (Primrec.const (1 / 2 : ℚ))).to₂
  apply h.of_eq
  intro n
  simp [mul_right_iterate_apply]

theorem primrec_queryAt (cq : Code) :
    Primrec (fun p : List (Fin q) × ℕ => queryAt cq p.1 p.2) :=
  Nat.Partrec.Code.primrec_evaln.comp
    ((Primrec.snd.pair (Primrec.const cq)).pair (Primrec.encode.comp Primrec.fst))

theorem primrec_approxAt (cr : Code) :
    Primrec (fun p : (List (Fin q) × ℕ) × Fin q => approxAt cr p.1.1 p.1.2 p.2) := by
  have hv : Primrec (fun p : (List (Fin q) × ℕ) × Fin q => p.1.1 ++ [p.2]) :=
    Primrec.list_concat.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hprec : Primrec (fun p : (List (Fin q) × ℕ) × Fin q => precision p.1.1) :=
    Primrec.nat_add.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.const 4)
  exact Primrec.option_map
    (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.fst).pair (Primrec.const cr)).pair
        (Primrec.encode.comp (hv.pair hprec))))
    (primrec_decodeRat.comp Primrec.snd).to₂

theorem primrec_readyAt (cq cr : Code) :
    Primrec (fun p : List (Fin q) × ℕ => readyAt cq cr p.1 p.2) := by
  have hall : Primrec (fun p : List (Fin q) × ℕ =>
      (List.finRange q).all (fun d => (approxAt cr p.1 p.2 d).isSome)) :=
    Primrec.list_all (Primrec.const _)
      (Primrec.option_isSome.comp (primrec_approxAt cr)).to₂
  exact (Primrec.cond hall (primrec_queryAt cq) (Primrec.const none)).of_eq fun p => by
    unfold readyAt
    cases (List.finRange q).all (fun d => (approxAt cr p.1 p.2 d).isSome) <;> rfl

theorem primrec_lower (cr : Code) :
    Primrec (fun p : (List (Fin q) × ℕ) × Fin q => lower cr p.1.1 p.1.2 p.2) := by
  have ha : Primrec (fun p : (List (Fin q) × ℕ) × Fin q =>
      ((approxAt cr p.1.1 p.1.2 p.2).getD 0 + 1) / 2) :=
    primrec_rat_div.comp
      (primrec_rat_add.comp (Primrec.option_getD.comp (primrec_approxAt cr) (Primrec.const 0))
        (Primrec.const 1)) (Primrec.const 2)
  have hd : Primrec (fun p : (List (Fin q) × ℕ) × Fin q => (1 / 2 : ℚ) ^ precision p.1.1) :=
    primrec_half_pow.comp (Primrec.nat_add.comp
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const 4))
  exact primrec_rat_max.comp (primrec_rat_sub.comp ha hd) (Primrec.const 0)

theorem primrec_lowerSum (cr : Code) :
    Primrec (fun p : List (Fin q) × ℕ => lowerSum cr p.1 p.2) := by
  have hmap : Primrec (fun p : List (Fin q) × ℕ =>
      (List.finRange q).map (lower cr p.1 p.2)) :=
    Primrec.list_map (Primrec.const _) (primrec_lower cr).to₂
  have h := Primrec.list_foldr (β := ℚ) (σ := ℚ) (α := List (Fin q) × ℕ) hmap
    (Primrec.const 0)
    (primrec_rat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  apply h.of_eq
  intro p
  unfold lowerSum
  generalize (List.finRange q).map (lower cr p.1 p.2) = l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem primrec_gain (cr : Code) :
    Primrec (fun p : (List (Fin q) × ℕ) × Fin q => gain cr p.1.1 p.1.2 p.2) := by
  have hs : Primrec (fun p : (List (Fin q) × ℕ) × Fin q => lowerSum cr p.1.1 p.1.2) :=
    (primrec_lowerSum cr).comp Primrec.fst
  exact Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) (Primrec.const 1)
    (primrec_rat_div.comp (primrec_rat_mul.comp (Primrec.const (q : ℚ)) (primrec_lower cr)) hs)

theorem primrec_query (cq cr : Code) (side : Bool) :
    Primrec (query (q := q) cq cr side) := by
  have hplan : Primrec (fun s : State q => readyAt cq cr s.1 s.2.2) :=
    (primrec_readyAt cq cr).comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))
  have hfill : Primrec (fun s : State q => filler side s.2.1) :=
    (primrec_filler side).comp (Primrec.fst.comp Primrec.snd)
  have hready : Primrec (fun p : State q × ℕ =>
      match lookup p.2 p.1.2.1 with
      | none => p.2
      | some _ => filler side p.1.2.1) := by
    apply (Primrec.option_casesOn
      (primrec_lookup.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      Primrec.snd (hfill.comp (Primrec.fst.comp Primrec.fst)).to₂).of_eq
    intro p
    cases lookup p.2 p.1.2.1 <;> rfl
  apply (Primrec.option_casesOn hplan hfill hready.to₂).of_eq
  intro s
  unfold query
  cases readyAt cq cr s.1 s.2.2 <;> rfl

theorem primrec_factor (cq cr : Code) (side : Bool) :
    Primrec (fun p : State q × Fin q => factor cq cr side p.1 p.2) := by
  have hplan : Primrec (fun p : State q × Fin q => readyAt cq cr p.1.1 p.1.2.2) :=
    (primrec_readyAt cq cr).comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hgain : Primrec (fun p : State q × Fin q => gain cr p.1.1 p.1.2.2 p.2) := by
    have h := (primrec_gain (q := q) cr).comp (((Primrec.fst.comp Primrec.fst).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
      (Primrec.snd : Primrec (fun p : State q × Fin q => p.2)))
    exact h
  have hbet : Primrec (fun p : (State q × Fin q) × ℕ =>
      if p.2.bodd = side then gain cr p.1.1.1 p.1.1.2.2 p.1.2 else 1) :=
    Primrec.ite (Primrec.eq.comp (Primrec.nat_bodd.comp Primrec.snd) (Primrec.const side))
      (hgain.comp Primrec.fst) (Primrec.const 1)
  have hready : Primrec (fun p : (State q × Fin q) × ℕ =>
      match lookup p.2 p.1.1.2.1 with
      | none => if p.2.bodd = side then gain cr p.1.1.1 p.1.1.2.2 p.1.2 else 1
      | some _ => 1) := by
    apply (Primrec.option_casesOn
      (primrec_lookup.comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      hbet (Primrec.const 1).to₂).of_eq
    intro p
    cases lookup p.2 p.1.1.2.1 <;> rfl
  apply (Primrec.option_casesOn hplan (Primrec.const 1) hready.to₂).of_eq
  intro p
  unfold factor
  cases readyAt cq cr p.1.1 p.1.2.2 <;> rfl

theorem primrec_advance (cq cr : Code) (side : Bool) :
    Primrec (fun p : State q × Fin q => advance cq cr side p.1 p.2) := by
  have hquery : Primrec (fun p : State q × Fin q => query cq cr side p.1) :=
    (primrec_query cq cr side).comp Primrec.fst
  have hcache : Primrec (fun p : State q × Fin q => (query cq cr side p.1, p.2) :: p.1.2.1) :=
    Primrec.list_cons.comp (hquery.pair Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have hplan : Primrec (fun p : State q × Fin q => readyAt cq cr p.1.1 p.1.2.2) :=
    (primrec_readyAt cq cr).comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hwait : Primrec (fun p : State q × Fin q =>
      (p.1.1, (query cq cr side p.1, p.2) :: p.1.2.1, p.1.2.2 + 1)) :=
    (Primrec.fst.comp Primrec.fst).pair
      (hcache.pair (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  have hanswer : Primrec (fun p : (State q × Fin q) × ℕ =>
      (lookup p.2 p.1.1.2.1).getD p.1.2) :=
    Primrec.option_getD.comp
      (primrec_lookup.comp Primrec.snd
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.fst)
  have hready : Primrec (fun p : (State q × Fin q) × ℕ =>
      (p.1.1.1 ++ [(lookup p.2 p.1.1.2.1).getD p.1.2],
        (query cq cr side p.1.1, p.1.2) :: p.1.1.2.1, 0)) :=
    (Primrec.list_concat.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hanswer).pair
      ((hcache.comp Primrec.fst).pair (Primrec.const 0))
  apply (Primrec.option_casesOn hplan hwait hready.to₂).of_eq
  intro p
  unfold advance
  cases readyAt cq cr p.1.1 p.1.2.2 <;> rfl

theorem primrec_state (cq cr : Code) (side : Bool) :
    Primrec (state (q := q) cq cr side) :=
  Primrec.list_foldl Primrec.id (Primrec.const initial)
    ((primrec_advance cq cr side).comp Primrec.snd).to₂

theorem primrec_account (cq cr : Code) (side : Bool) :
    Primrec (account (q := q) cq cr side) := by
  have hstep : Primrec (fun p : (State q × ℚ) × Fin q => accountStep cq cr side p.1 p.2) :=
    ((primrec_advance cq cr side).comp
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).pair
      (primrec_rat_mul.comp (Primrec.snd.comp Primrec.fst)
        ((primrec_factor cq cr side).comp
          ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))
  exact Primrec.list_foldl Primrec.id (Primrec.const (initial, 1)) (hstep.comp Primrec.snd).to₂

theorem primrec_rationalCapital (cq cr : Code) (side : Bool) :
    Primrec (rationalCapital (q := q) cq cr side) :=
  Primrec.snd.comp (primrec_account cq cr side)

/-! ### The total strategy -/

/-- The scheduler's scan: total, computable, and fresh on every history, whether or not
the simulated strategy halts. -/
def scanRule (cq cr : Code) (side : Bool) : ScanRule q where
  query h := query cq cr side (state cq cr side h)
  computable_query := ((primrec_query cq cr side).comp (primrec_state cq cr side)).to_comp
  fresh h n hn := by
    obtain ⟨e, he⟩ := previous_query_mem cq cr side h n hn
    intro heq
    rw [heq] at he
    exact query_not_mem cq cr side (state cq cr side h) e he

/-- The scheduler's fair nonnegative capital process. -/
def capitalProcess (cq cr : Code) (side : Bool) : CapitalProcess q where
  value h := (rationalCapital cq cr side h : ℝ)
  initial := by simp
  nonneg h := Rat.cast_nonneg.mpr (rationalCapital_nonneg cq cr side h)
  fair h := by exact_mod_cast rationalCapital_fair cq cr side h

/-- The total computable strategy simulating the codes `cq`, `cr` on the parity `side`. -/
def strategy (cq cr : Code) (side : Bool) : Strategy q where
  scan := scanRule cq cr side
  capital := capitalProcess cq cr side
  computable_capital := ⟨fun h _ => rationalCapital cq cr side h,
    (primrec_rat_numDen.comp ((primrec_rationalCapital cq cr side).comp Primrec.fst)).to_comp,
    fun h n => by simp [capitalProcess]⟩

end KLBase.Totalize
