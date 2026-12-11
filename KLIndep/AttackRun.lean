module

public import KLIndep.Hypothesis

/-!
# The run of the attacker on a ternary sequence

Along the run on `Y`, the state after `n` steps has `n` steps, a digit table of length equal to the
frontier, and correct digits at every position below the frontier other than the blind spot
(`run_digits`). Bets strictly increase the blind-spot index.

`succeeds_of_resolves`: if every blind spot is eventually *resolved* by some eligible code (its
verdict on the true digits names the true digit), and only finitely many indices have an eligible
code satisfied by a wrong hypothesis, then the attacker succeeds on `Y`.
-/

@[expose] public section

namespace KLIndep.Attack

open KLBase KLGen KLGen.AffineCode KLIndep.Tower

variable (Y : ℕ → Fin 3)

/-- The state after `n` steps of the run on `Y`. -/
def runSt (n : ℕ) : St := stateOf (scan.transcript Y n)

theorem runSt_zero : runSt Y 0 = init := rfl

theorem runSt_succ (n : ℕ) :
    runSt Y (n + 1) = update (runSt Y n) (Y (queryOf (runSt Y n))) := by
  simp only [runSt, General.ScanRule.transcript, stateOf_append]
  rfl

/-- The digit table with the blind spot set to `h` is the prefix of the hypothesis. -/
def hypSeq (β : ℕ) (h : Fin 3) : ℕ → Fin 3 := Function.update Y β h

theorem update_bet {s : St} {h : ℕ} (hd : decision s = some h) (d : Fin 3) :
    update s d = (s.t + 1, s.f, s.f, s.D.set (rho s.i) d.val,
      if d.val = h then s.wins + 1 else s.wins, if d.val = h then s.losses else s.losses + 1) := by
  simp [update, hd]

theorem update_skip {s : St} (hd : decision s = none) (hfr : s.f = rho s.i) (d : Fin 3) :
    update s d = (s.t + 1, s.f + 2, s.i, s.D ++ [0, d.val], s.wins, s.losses) := by
  simp [update, hd, hfr]

theorem update_adv {s : St} (hd : decision s = none) (hfr : s.f ≠ rho s.i) (d : Fin 3) :
    update s d = (s.t + 1, s.f + 1, s.i, s.D ++ [d.val], s.wins, s.losses) := by
  simp [update, hd, hfr]

theorem queryOf_bet {s : St} {h : ℕ} (hd : decision s = some h) : queryOf s = rho s.i := by
  simp [queryOf, hd]

theorem queryOf_skip {s : St} (hd : decision s = none) (hfr : s.f = rho s.i) :
    queryOf s = s.f + 1 := by
  simp [queryOf, hd, hfr]

theorem queryOf_adv {s : St} (hd : decision s = none) (hfr : s.f ≠ rho s.i) :
    queryOf s = s.f := by
  simp [queryOf, hd, hfr]

theorem update_bet_comp {s : St} {h : ℕ} (hd : decision s = some h) (d : Fin 3) :
    (update s d).t = s.t + 1 ∧ (update s d).f = s.f ∧ (update s d).i = s.f ∧
      (update s d).D = s.D.set (rho s.i) d.val := by
  rw [update_bet hd]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem update_skip_comp {s : St} (hd : decision s = none) (hfr : s.f = rho s.i) (d : Fin 3) :
    (update s d).t = s.t + 1 ∧ (update s d).f = s.f + 2 ∧ (update s d).i = s.i ∧
      (update s d).D = s.D ++ [0, d.val] := by
  rw [update_skip hd hfr]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem update_adv_comp {s : St} (hd : decision s = none) (hfr : s.f ≠ rho s.i) (d : Fin 3) :
    (update s d).t = s.t + 1 ∧ (update s d).f = s.f + 1 ∧ (update s d).i = s.i ∧
      (update s d).D = s.D ++ [d.val] := by
  rw [update_adv hd hfr]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem run_invariants (n : ℕ) :
    (runSt Y n).t = n ∧ (runSt Y n).D.length = (runSt Y n).f ∧
      ∀ p < (runSt Y n).f, p ≠ rho (runSt Y n).i → (runSt Y n).D.getD p 0 = Y p := by
  induction n with
  | zero => simp [runSt_zero, init, St.D, St.f, St.i, St.t]
  | succ n ih =>
    obtain ⟨ht, hl, hd⟩ := ih
    rw [runSt_succ]
    set s := runSt Y n
    cases hds : decision s with
    | some h =>
      have hlt := rho_lt_of_decision hds
      obtain ⟨e1, e2, e3, e4⟩ := update_bet_comp hds (Y (queryOf s))
      rw [e1, e2, e3, e4, queryOf_bet hds]
      refine ⟨by omega, by simp [hl], ?_⟩
      intro p hp _
      rcases eq_or_ne p (rho s.i) with rfl | hne
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
        simp
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm, ← List.getD_eq_getElem?_getD]
        exact hd p hp hne
    | none =>
      by_cases hfr : s.f = rho s.i
      · obtain ⟨e1, e2, e3, e4⟩ := update_skip_comp hds hfr (Y (queryOf s))
        rw [e1, e2, e3, e4, queryOf_skip hds hfr]
        refine ⟨by omega, by simp [hl], ?_⟩
        intro p hp hpne
        rcases Nat.lt_or_ge p s.f with hps | hps
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact hd p hps hpne
        · have hp1 : p = s.f + 1 := by omega
          subst hp1
          rw [List.getD_append_right _ _ _ _ (by omega), hl]
          simp
      · obtain ⟨e1, e2, e3, e4⟩ := update_adv_comp hds hfr (Y (queryOf s))
        rw [e1, e2, e3, e4, queryOf_adv hds hfr]
        refine ⟨by omega, by simp [hl], ?_⟩
        intro p hp hpne
        rcases Nat.lt_or_ge p s.f with hps | hps
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact hd p hps hpne
        · have hp1 : p = s.f := by omega
          subst hp1
          rw [List.getD_append_right _ _ _ _ (by omega), hl]
          simp

theorem run_t (n : ℕ) : (runSt Y n).t = n := (run_invariants Y n).1

/-- The hypothesis tables of the run are the prefixes of the hypotheses. -/
theorem run_set_eq (n : ℕ) (h : Fin 3) (_hβ : rho (runSt Y n).i < (runSt Y n).f) :
    (runSt Y n).D.set (rho (runSt Y n).i) h =
      prefixList (hypSeq Y (rho (runSt Y n).i) h) (runSt Y n).f := by
  obtain ⟨_, hl, hd⟩ := run_invariants Y n
  apply List.ext_getElem
  · simp [hl, prefixList]
  · intro p h1 h2
    simp only [List.length_set] at h1
    simp only [prefixList, List.getElem_map, List.getElem_range, hypSeq]
    rcases eq_or_ne p (rho (runSt Y n).i) with rfl | hne
    · simp
    · rw [List.getElem_set_ne (Ne.symm hne), Function.update_of_ne hne]
      have := hd p (by omega) hne
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
      simpa using this

theorem run_set_eq' (n : ℕ) (h' : ℕ) :
    (runSt Y n).D.set (rho (runSt Y n).i) h' =
      (prefixList Y (runSt Y n).f).set (rho (runSt Y n).i) h' := by
  obtain ⟨_, hl, hd⟩ := run_invariants Y n
  apply List.ext_getElem
  · simp [hl, prefixList]
  · intro q h1 h2
    simp only [List.getElem_set]
    split_ifs with hq
    · rfl
    · have hq1 : q < (runSt Y n).D.length := by simpa using h1
      have := hd q (by omega) (Ne.symm hq)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq1] at this
      simp only [Option.getD_some] at this
      simp [prefixList, this]

/-! ### Dynamics of bets -/

theorem run_step (n : ℕ) :
    ((∃ h, decision (runSt Y n) = some h) ∧ (runSt Y (n + 1)).f = (runSt Y n).f ∧
        (runSt Y (n + 1)).i = (runSt Y n).f) ∨
      (decision (runSt Y n) = none ∧ (runSt Y n).f + 1 ≤ (runSt Y (n + 1)).f ∧
        (runSt Y (n + 1)).i = (runSt Y n).i) := by
  rw [runSt_succ]
  rcases update_f_i (runSt Y n) (Y (queryOf (runSt Y n))) with
    ⟨hd, h1, h2⟩ | ⟨hd, _, h1, h2⟩ | ⟨hd, _, h1, h2⟩
  · exact Or.inl ⟨hd, h1, h2⟩
  · exact Or.inr ⟨hd, by omega, h2⟩
  · exact Or.inr ⟨hd, by omega, h2⟩

/-- The blind-spot index never decreases, and strictly increases at a bet. -/
theorem run_i_mono (n : ℕ) : (runSt Y n).i ≤ (runSt Y (n + 1)).i ∧
    ((∃ h, decision (runSt Y n) = some h) → (runSt Y n).i < (runSt Y (n + 1)).i) := by
  rcases run_step Y n with ⟨⟨h, hd⟩, _, h2⟩ | ⟨hd, _, h2⟩
  · have hlt := rho_lt_of_decision hd
    have := le_rho (runSt Y n).i
    rw [h2]
    exact ⟨by omega, fun _ => by omega⟩
  · rw [h2]
    exact ⟨le_rfl, fun ⟨h, hd'⟩ => by rw [hd] at hd'; cases hd'⟩

/-- Wins and losses after one step. -/
theorem run_wins_losses (n : ℕ) :
    (decision (runSt Y n) = none ∧ (runSt Y (n + 1)).wins = (runSt Y n).wins ∧
        (runSt Y (n + 1)).losses = (runSt Y n).losses) ∨
      (∃ h, decision (runSt Y n) = some h ∧
        ((h = (Y (rho (runSt Y n).i) : ℕ) ∧ (runSt Y (n + 1)).wins = (runSt Y n).wins + 1 ∧
            (runSt Y (n + 1)).losses = (runSt Y n).losses) ∨
          (h ≠ (Y (rho (runSt Y n).i) : ℕ) ∧ (runSt Y (n + 1)).wins = (runSt Y n).wins ∧
            (runSt Y (n + 1)).losses = (runSt Y n).losses + 1))) := by
  rw [runSt_succ]
  set s := runSt Y n
  cases hds : decision s with
  | none =>
    left
    refine ⟨rfl, ?_, ?_⟩ <;>
    · unfold update
      rw [hds]
      by_cases hfr : s.f = rho s.i <;> simp [hfr]
  | some h =>
    right
    refine ⟨h, rfl, ?_⟩
    have hq : queryOf s = rho s.i := by unfold queryOf; rw [hds]
    by_cases hh : h = (Y (rho s.i) : ℕ)
    · left
      refine ⟨hh, ?_, ?_⟩ <;>
      · unfold update
        rw [hds]
        simp [hq, hh]
    · right
      refine ⟨hh, ?_, ?_⟩ <;>
      · unfold update
        rw [hds]
        simp [hq, Ne.symm hh]

/-! ### Specifications of the search -/

theorem searchUpTo_spec {t i f : ℕ} {D : List ℕ} {n h : ℕ}
    (hs : searchUpTo t i f D n = some h) : ∃ m < n, candidate t i f D m = some h := by
  induction n generalizing h with
  | zero => simp [searchUpTo] at hs
  | succ n ih =>
    simp only [searchUpTo] at hs
    cases hprev : searchUpTo t i f D n with
    | none =>
      rw [hprev] at hs
      exact ⟨n, by omega, hs⟩
    | some h' =>
      rw [hprev] at hs
      simp only [firstSome, Option.some.injEq] at hs
      obtain ⟨m, hm, hc⟩ := ih hprev
      exact ⟨m, by omega, hs ▸ hc⟩

theorem searchUpTo_ne_none {t i f : ℕ} {D : List ℕ} {n m : ℕ} (hm : m < n)
    (hc : candidate t i f D m ≠ none) : searchUpTo t i f D n ≠ none := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [searchUpTo]
    cases hprev : searchUpTo t i f D n with
    | some _ => simp [firstSome]
    | none =>
      simp only [firstSome]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact absurd hprev (ih hlt)
      · exact hc

theorem candidate_spec {t i f : ℕ} {D : List ℕ} {m h : ℕ} (hc : candidate t i f D m = some h) :
    ∃ c, codeAt t m = some c ∧ eligible c (prog m).length i = true ∧
      verdict c D f (rho i) = some h := by
  unfold candidate at hc
  cases hcode : codeAt t m with
  | none => simp [hcode] at hc
  | some c =>
    simp only [hcode] at hc
    split_ifs at hc with he
    exact ⟨c, rfl, he, hc⟩

theorem verdict_spec {c : Data} {D : List ℕ} {f β h : ℕ} (hv : verdict c D f β = some h) :
    (∀ h' < 3, decided (D.set β h') f (width c) = true) ∧ sat c (D.set β h) f = true ∧
      ∀ h' < 3, h' ≠ h → sat c (D.set β h') f = false := by
  unfold verdict at hv
  split_ifs at hv with hdec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨h0, h1⟩, h2⟩ := hdec
  refine ⟨fun h' hh' => by interval_cases h' <;> assumption, ?_⟩
  rcases hs0 : sat c (D.set β 0) f <;> rcases hs1 : sat c (D.set β 1) f <;>
    rcases hs2 : sat c (D.set β 2) f <;>
    simp only [hs0, hs1, hs2, pick3, reduceCtorEq, Option.some.injEq] at hv <;> subst hv <;>
    refine ⟨by assumption, fun h' hh' hne => ?_⟩ <;> interval_cases h' <;> simp_all

theorem codeAt_spec {t m : ℕ} {c : Data} (hc : codeAt t m = some c) :
    c ∈ AffineDescription.run (prog m) := by
  unfold codeAt at hc
  obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.mp hc
  unfold AffineDescription.run
  exact Part.mem_map _ (Nat.Partrec.Code.evaln_sound hn)

theorem prog_encode (p : List Bool) : prog (Encodable.encode p) = p := by
  simp [prog]

theorem eventually_codeAt {p : List Bool} {c : Data} (hc : c ∈ AffineDescription.run p) :
    ∃ T, ∀ t ≥ T, codeAt t (Encodable.encode p) = some c := by
  unfold AffineDescription.run at hc
  obtain ⟨n, hn, rfl⟩ := (Part.mem_map_iff _).mp hc
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hn
  refine ⟨k, fun t ht => ?_⟩
  unfold codeAt
  rw [prog_encode]
  have := Nat.Partrec.Code.evaln_mono ht hk
  rw [Option.mem_def] at this
  rw [this]
  rfl

/-! ### Success -/

/-- An eligible code resolves the blind spot `rho i` on `Y`. -/
def Resolves (i : ℕ) : Prop :=
  ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
    eligible c p.length i = true ∧ ∃ F, ∀ f ≥ F, rho i < f →
      verdict c ((prefixList Y f).set (rho i) 0) f (rho i) = some (Y (rho i) : ℕ)

/-- An eligible code for index `i` is satisfied by a wrong hypothesis. -/
def Misled (i : ℕ) : Prop :=
  ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
    eligible c p.length i = true ∧ ∃ h : Fin 3, h ≠ Y (rho i) ∧
      expansion 2 (by norm_num) (realOf 3 (hypSeq Y (rho i) h)) ∈ AffineCode.event 2 2 c

theorem set_set_eq (D : List ℕ) (β a h : ℕ) : (D.set β a).set β h = D.set β h := by
  simp

theorem verdict_set_congr {c : Data} {D D' : List ℕ} {f β : ℕ}
    (h : ∀ h' : ℕ, D.set β h' = D'.set β h') : verdict c D f β = verdict c D' f β := by
  simp only [verdict, h]

/-- The run cannot stall at a resolved blind spot. -/
theorem exists_bet_of_resolves (hres : ∀ i, Resolves Y i) (N : ℕ) :
    ∃ n ≥ N, ∃ h, decision (runSt Y n) = some h := by
  by_contra hcon
  push Not at hcon
  have hnone : ∀ n ≥ N, decision (runSt Y n) = none := by
    intro n hn
    cases hd : decision (runSt Y n) with
    | none => rfl
    | some h => exact absurd hd (hcon n hn h)
  -- the index is constant and the frontier grows
  have hconst : ∀ k, (runSt Y (N + k)).i = (runSt Y N).i ∧
      (runSt Y N).f + k ≤ (runSt Y (N + k)).f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases run_step Y (N + k) with ⟨⟨h, hd⟩, _, _⟩ | ⟨_, hf, hi⟩
      · rw [hnone (N + k) (by omega)] at hd; cases hd
      · rw [← add_assoc, hi]
        exact ⟨ih.1, by omega⟩
  set i := (runSt Y N).i
  obtain ⟨p, c, hc, helig, F, hF⟩ := hres i
  obtain ⟨T, hT⟩ := eventually_codeAt hc
  set m := Encodable.encode p
  set k := F + T + m + rho i + 1
  have hfk := (hconst k).2
  have hik := (hconst k).1
  set n := N + k
  have hβ : rho (runSt Y n).i < (runSt Y n).f := by rw [hik]; omega
  have hcand : candidate (runSt Y n).t (runSt Y n).i (runSt Y n).f (runSt Y n).D m ≠ none := by
    rw [run_t]
    unfold candidate
    rw [hT n (by omega)]
    simp only
    rw [hik, prog_encode, helig]
    simp only [ite_true]
    rw [verdict_set_congr (D' := (prefixList Y (runSt Y n).f).set (rho i) 0) (fun h' => by
      rw [set_set_eq, ← hik]
      exact run_set_eq' Y n h')]
    rw [hF (runSt Y n).f (by omega) (by rw [← hik]; exact hβ)]
    simp
  have hsearch := searchUpTo_ne_none (show m < (runSt Y n).t by rw [run_t]; omega) hcand
  have hdec : decision (runSt Y n) ≠ none := by
    unfold decision
    rw [ite_eq_left hβ]
    exact hsearch
  exact hdec (hnone n (by omega))

theorem notEventuallyTop_update {Z : ℕ → Fin 3} (hZ : NotEventuallyTop 3 Z) (β : ℕ) (h : Fin 3) :
    NotEventuallyTop 3 (Function.update Z β h) := by
  intro n
  obtain ⟨m, hm, hm'⟩ := hZ (n + β + 1)
  refine ⟨m, by omega, ?_⟩
  rw [Function.update_of_ne (by omega)]
  exact hm'

/-- A wrong bet exhibits a misleading eligible code. -/
theorem misled_of_wrong_bet (hY : NotEventuallyTop 3 Y) (n : ℕ) {h : ℕ}
    (hd : decision (runSt Y n) = some h) (hw : h ≠ (Y (rho (runSt Y n).i) : ℕ)) :
    Misled Y (runSt Y n).i := by
  have hβ := rho_lt_of_decision hd
  have h3 := decision_lt hd
  unfold decision at hd
  rw [ite_eq_left hβ] at hd
  obtain ⟨m, _, hc⟩ := searchUpTo_spec hd
  obtain ⟨c, hcode, helig, hv⟩ := candidate_spec hc
  obtain ⟨hdec, hsat, _⟩ := verdict_spec hv
  refine ⟨prog m, c, codeAt_spec hcode, helig, ⟨h, h3⟩, fun heq => hw (by rw [← heq]), ?_⟩
  have hset := run_set_eq Y n ⟨h, h3⟩ hβ
  have hdec' := hdec h h3
  rw [hset] at hdec' hsat
  exact (sat_iff (notEventuallyTop_update hY _ _) c _ hdec').mp hsat

/-- **Success of the attacker.** -/
theorem succeeds_of_resolves (hY : NotEventuallyTop 3 Y) (hres : ∀ i, Resolves Y i)
    (herr : ∃ I, ∀ i ≥ I, ¬ Misled Y i) : attacker.Succeeds Y := by
  obtain ⟨I, hI⟩ := herr
  -- losses stay below `I`
  have hloss : ∀ n, (runSt Y n).losses ≤ min (runSt Y n).i I := by
    intro n
    induction n with
    | zero => simp [runSt_zero, init, St.losses]
    | succ n ih =>
      have hmono := run_i_mono Y n
      rcases run_wins_losses Y n with ⟨_, _, hl⟩ | ⟨h, hd, ⟨_, _, hl⟩ | ⟨hw, _, hl⟩⟩
      · rw [hl]; exact ih.trans (min_le_min_right _ hmono.1)
      · rw [hl]; exact ih.trans (min_le_min_right _ hmono.1)
      · have hmis := misled_of_wrong_bet Y hY n hd hw
        have hlt : (runSt Y n).i < I := by
          by_contra hge
          exact hI _ (by omega) hmis
        have hstrict := hmono.2 ⟨h, hd⟩
        rw [hl]
        have : (runSt Y n).losses ≤ (runSt Y n).i := ih.trans (min_le_left _ _)
        exact le_min (by omega) (by omega)
  -- the number of bets is unbounded
  have hbets : ∀ K, ∃ n, K ≤ (runSt Y n).wins + (runSt Y n).losses := by
    intro K
    induction K with
    | zero => exact ⟨0, by omega⟩
    | succ K ih =>
      obtain ⟨n, hn⟩ := ih
      have hmono : ∀ a b, a ≤ b → (runSt Y a).wins + (runSt Y a).losses ≤
          (runSt Y b).wins + (runSt Y b).losses := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => exact le_rfl
        | succ b _ ihb =>
          refine ihb.trans ?_
          rcases run_wins_losses Y b with ⟨_, h1, h2⟩ | ⟨_, _, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩ <;> omega
      obtain ⟨n', hn', h, hd⟩ := exists_bet_of_resolves Y hres n
      refine ⟨n' + 1, ?_⟩
      have := hmono n n' hn'
      rcases run_wins_losses Y n' with ⟨hd', _, _⟩ | ⟨_, _, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩
      · rw [hd] at hd'; cases hd'
      · omega
      · omega
  intro bound
  rcases le_or_gt bound 0 with hb | hb
  · refine ⟨0, ?_⟩
    change bound < (capQ (runSt Y 0) : ℝ)
    simp only [capQ]
    push_cast
    have : (0 : ℝ) < 2 ^ (runSt Y 0).wins / 2 ^ (runSt Y 0).losses := by positivity
    linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt bound (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨n, hn⟩ := hbets (K + 2 * I)
  refine ⟨n, ?_⟩
  change bound < (capQ (runSt Y n) : ℝ)
  have hl := (hloss n).trans (min_le_right _ _)
  have hw : K + I ≤ (runSt Y n).wins := by omega
  simp only [capQ]
  push_cast
  rw [lt_div_iff₀ (by positivity)]
  calc bound * 2 ^ (runSt Y n).losses ≤ bound * 2 ^ I :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hl) hb.le
    _ < 2 ^ K * 2 ^ I := mul_lt_mul_of_pos_right hK (by positivity)
    _ = 2 ^ (K + I) := by rw [pow_add]
    _ ≤ 2 ^ (runSt Y n).wins := pow_le_pow_right₀ (by norm_num) hw

end KLIndep.Attack
