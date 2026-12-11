module

public import KLIndep.Gen3.Hypothesis

/-!
# The run of the base-`q` attacker

Along the run on `Y`, the state after `n` steps has `n` steps, a digit table of length equal to the
frontier, and correct digits at every position below the frontier other than the blind spot
(`run_invariants`). Bets strictly increase the blind-spot index.

`succeeds_of_resolves`: if every blind spot is eventually *resolved* by some eligible code (its
verdict on the true digits names the true digit), and only finitely many indices have an eligible
code satisfied by a wrong hypothesis, then the attacker succeeds on `Y`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.Gen3

open KLBase KLGen KLGen.AffineCode

variable (q b 𝔭 : ℕ)

/-- The state after `n` steps of the run on `Y`. -/
def runSt (Y : ℕ → Fin q) : ℕ → St
  | 0 => init
  | n + 1 => update q b 𝔭 (runSt Y n) (Y (queryOf q b 𝔭 (runSt Y n)))

/-- The digit table with the blind spot set to `h` is the prefix of the hypothesis. -/
def hypSeq (Y : ℕ → Fin q) (β : ℕ) (h : Fin q) : ℕ → Fin q := Function.update Y β h

variable {q b 𝔭} (Y : ℕ → Fin q)

theorem runSt_succ (n : ℕ) :
    runSt q b 𝔭 Y (n + 1) = update q b 𝔭 (runSt q b 𝔭 Y n) (Y (queryOf q b 𝔭 (runSt q b 𝔭 Y n))) :=
  rfl

/-- The run is the state of the attacker along its transcript. -/
theorem stateOf_transcript [Fact 𝔭.Prime] (H : Good q b) (n : ℕ) :
    stateOf q b 𝔭 ((scan q b 𝔭 H).transcript Y n) = runSt q b 𝔭 Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [General.ScanRule.transcript, stateOf_append]
    change update q b 𝔭 (stateOf q b 𝔭 ((scan q b 𝔭 H).transcript Y n))
      (Y (queryOf q b 𝔭 (stateOf q b 𝔭 ((scan q b 𝔭 H).transcript Y n)))) = _
    rw [ih]
    rfl

theorem update_bet {s : St} {h : ℕ} (hd : decision q b 𝔭 s = some h) (d : Fin q) :
    update q b 𝔭 s d = (s.t + 1, s.f, s.f, s.D.set (rho q b s.i) d.val,
      if d.val = h then s.wins + 1 else s.wins, if d.val = h then s.losses else s.losses + 1) := by
  simp [update, hd]

theorem update_skip {s : St} (hd : decision q b 𝔭 s = none) (hfr : s.f = rho q b s.i)
    (d : Fin q) :
    update q b 𝔭 s d = (s.t + 1, s.f + 2, s.i, s.D ++ [0, d.val], s.wins, s.losses) := by
  simp [update, hd, hfr]

theorem update_adv {s : St} (hd : decision q b 𝔭 s = none) (hfr : s.f ≠ rho q b s.i)
    (d : Fin q) :
    update q b 𝔭 s d = (s.t + 1, s.f + 1, s.i, s.D ++ [d.val], s.wins, s.losses) := by
  simp [update, hd, hfr]

theorem queryOf_bet {s : St} {h : ℕ} (hd : decision q b 𝔭 s = some h) :
    queryOf q b 𝔭 s = rho q b s.i := by
  simp [queryOf, hd]

theorem queryOf_skip {s : St} (hd : decision q b 𝔭 s = none) (hfr : s.f = rho q b s.i) :
    queryOf q b 𝔭 s = s.f + 1 := by
  simp [queryOf, hd, hfr]

theorem queryOf_adv {s : St} (hd : decision q b 𝔭 s = none) (hfr : s.f ≠ rho q b s.i) :
    queryOf q b 𝔭 s = s.f := by
  simp [queryOf, hd, hfr]

theorem update_bet_comp {s : St} {h : ℕ} (hd : decision q b 𝔭 s = some h) (d : Fin q) :
    (update q b 𝔭 s d).t = s.t + 1 ∧ (update q b 𝔭 s d).f = s.f ∧
      (update q b 𝔭 s d).i = s.f ∧ (update q b 𝔭 s d).D = s.D.set (rho q b s.i) d.val := by
  rw [update_bet hd]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem update_skip_comp {s : St} (hd : decision q b 𝔭 s = none) (hfr : s.f = rho q b s.i)
    (d : Fin q) :
    (update q b 𝔭 s d).t = s.t + 1 ∧ (update q b 𝔭 s d).f = s.f + 2 ∧
      (update q b 𝔭 s d).i = s.i ∧ (update q b 𝔭 s d).D = s.D ++ [0, d.val] := by
  rw [update_skip hd hfr]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem update_adv_comp {s : St} (hd : decision q b 𝔭 s = none) (hfr : s.f ≠ rho q b s.i)
    (d : Fin q) :
    (update q b 𝔭 s d).t = s.t + 1 ∧ (update q b 𝔭 s d).f = s.f + 1 ∧
      (update q b 𝔭 s d).i = s.i ∧ (update q b 𝔭 s d).D = s.D ++ [d.val] := by
  rw [update_adv hd hfr]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem run_invariants (n : ℕ) :
    (runSt q b 𝔭 Y n).t = n ∧ (runSt q b 𝔭 Y n).D.length = (runSt q b 𝔭 Y n).f ∧
      ∀ p < (runSt q b 𝔭 Y n).f, p ≠ rho q b (runSt q b 𝔭 Y n).i →
        (runSt q b 𝔭 Y n).D.getD p 0 = Y p := by
  induction n with
  | zero => simp [runSt, init, St.D, St.f, St.i, St.t]
  | succ n ih =>
    obtain ⟨ht, hl, hd⟩ := ih
    rw [runSt_succ]
    set s := runSt q b 𝔭 Y n
    cases hds : decision q b 𝔭 s with
    | some h =>
      obtain ⟨e1, e2, e3, e4⟩ := update_bet_comp hds (Y (queryOf q b 𝔭 s))
      rw [e1, e2, e3, e4, queryOf_bet hds]
      have hlt := rho_lt_of_decision hds
      refine ⟨by omega, by simp [hl], ?_⟩
      intro p hp _
      rcases eq_or_ne p (rho q b s.i) with rfl | hne
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]
        simp
      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne.symm,
          ← List.getD_eq_getElem?_getD]
        exact hd p hp hne
    | none =>
      by_cases hfr : s.f = rho q b s.i
      · obtain ⟨e1, e2, e3, e4⟩ := update_skip_comp hds hfr (Y (queryOf q b 𝔭 s))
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
      · obtain ⟨e1, e2, e3, e4⟩ := update_adv_comp hds hfr (Y (queryOf q b 𝔭 s))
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

theorem run_t (n : ℕ) : (runSt q b 𝔭 Y n).t = n := (run_invariants (b := b) (𝔭 := 𝔭) Y n).1

/-- The hypothesis tables of the run are the prefixes of the hypotheses. -/
theorem run_set_eq (n : ℕ) (h : Fin q) (_hβ : rho q b (runSt q b 𝔭 Y n).i < (runSt q b 𝔭 Y n).f) :
    (runSt q b 𝔭 Y n).D.set (rho q b (runSt q b 𝔭 Y n).i) h =
      prefixList (hypSeq q Y (rho q b (runSt q b 𝔭 Y n).i) h) (runSt q b 𝔭 Y n).f := by
  obtain ⟨_, hl, hd⟩ := run_invariants (b := b) (𝔭 := 𝔭) Y n
  apply List.ext_getElem
  · simp [hl, prefixList]
  · intro p h1 h2
    simp only [List.length_set] at h1
    simp only [prefixList, List.getElem_map, List.getElem_range, hypSeq]
    rcases eq_or_ne p (rho q b (runSt q b 𝔭 Y n).i) with rfl | hne
    · simp
    · rw [List.getElem_set_ne (Ne.symm hne), Function.update_of_ne hne]
      have := hd p (by omega) hne
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
      simpa using this

theorem run_set_eq' (n : ℕ) (h' : ℕ) :
    (runSt q b 𝔭 Y n).D.set (rho q b (runSt q b 𝔭 Y n).i) h' =
      (prefixList Y (runSt q b 𝔭 Y n).f).set (rho q b (runSt q b 𝔭 Y n).i) h' := by
  obtain ⟨_, hl, hd⟩ := run_invariants (b := b) (𝔭 := 𝔭) Y n
  apply List.ext_getElem
  · simp [hl, prefixList]
  · intro r h1 h2
    simp only [List.getElem_set]
    split_ifs with hr
    · rfl
    · have hr1 : r < (runSt q b 𝔭 Y n).D.length := by simpa using h1
      have := hd r (by omega) (Ne.symm hr)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1] at this
      simp only [Option.getD_some] at this
      simp [prefixList, this]

/-! ### Dynamics of bets -/

theorem run_step (n : ℕ) :
    ((∃ h, decision q b 𝔭 (runSt q b 𝔭 Y n) = some h) ∧
        (runSt q b 𝔭 Y (n + 1)).f = (runSt q b 𝔭 Y n).f ∧
        (runSt q b 𝔭 Y (n + 1)).i = (runSt q b 𝔭 Y n).f) ∨
      (decision q b 𝔭 (runSt q b 𝔭 Y n) = none ∧
        (runSt q b 𝔭 Y n).f + 1 ≤ (runSt q b 𝔭 Y (n + 1)).f ∧
        (runSt q b 𝔭 Y (n + 1)).i = (runSt q b 𝔭 Y n).i) := by
  rw [runSt_succ]
  rcases update_f_i (runSt q b 𝔭 Y n) (Y (queryOf q b 𝔭 (runSt q b 𝔭 Y n))) with
    ⟨hd, h1, h2⟩ | ⟨hd, _, h1, h2⟩ | ⟨hd, _, h1, h2⟩
  · exact Or.inl ⟨hd, h1, h2⟩
  · exact Or.inr ⟨hd, by omega, h2⟩
  · exact Or.inr ⟨hd, by omega, h2⟩

/-- The blind-spot index never decreases, and strictly increases at a bet. -/
theorem run_i_mono (H : Good q b) (n : ℕ) :
    (runSt q b 𝔭 Y n).i ≤ (runSt q b 𝔭 Y (n + 1)).i ∧
      ((∃ h, decision q b 𝔭 (runSt q b 𝔭 Y n) = some h) →
        (runSt q b 𝔭 Y n).i < (runSt q b 𝔭 Y (n + 1)).i) := by
  rcases run_step (b := b) (𝔭 := 𝔭) Y n with ⟨⟨h, hd⟩, _, h2⟩ | ⟨hd, _, h2⟩
  · have hlt := rho_lt_of_decision hd
    have := le_rho H (runSt q b 𝔭 Y n).i
    rw [h2]
    exact ⟨by omega, fun _ => by omega⟩
  · rw [h2]
    exact ⟨le_rfl, fun ⟨h, hd'⟩ => by rw [hd] at hd'; cases hd'⟩

/-- Wins and losses after one step. -/
theorem run_wins_losses (n : ℕ) :
    (decision q b 𝔭 (runSt q b 𝔭 Y n) = none ∧
        (runSt q b 𝔭 Y (n + 1)).wins = (runSt q b 𝔭 Y n).wins ∧
        (runSt q b 𝔭 Y (n + 1)).losses = (runSt q b 𝔭 Y n).losses) ∨
      (∃ h, decision q b 𝔭 (runSt q b 𝔭 Y n) = some h ∧
        ((h = (Y (rho q b (runSt q b 𝔭 Y n).i) : ℕ) ∧
            (runSt q b 𝔭 Y (n + 1)).wins = (runSt q b 𝔭 Y n).wins + 1 ∧
            (runSt q b 𝔭 Y (n + 1)).losses = (runSt q b 𝔭 Y n).losses) ∨
          (h ≠ (Y (rho q b (runSt q b 𝔭 Y n).i) : ℕ) ∧
            (runSt q b 𝔭 Y (n + 1)).wins = (runSt q b 𝔭 Y n).wins ∧
            (runSt q b 𝔭 Y (n + 1)).losses = (runSt q b 𝔭 Y n).losses + 1))) := by
  rw [runSt_succ]
  set s := runSt q b 𝔭 Y n
  cases hds : decision q b 𝔭 s with
  | none =>
    left
    refine ⟨rfl, ?_, ?_⟩ <;>
    · unfold update
      rw [hds]
      by_cases hfr : s.f = rho q b s.i <;> simp [hfr]
  | some h =>
    right
    refine ⟨h, rfl, ?_⟩
    have hq : queryOf q b 𝔭 s = rho q b s.i := by unfold queryOf; rw [hds]
    by_cases hh : h = (Y (rho q b s.i) : ℕ)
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
    (hs : searchUpTo q b 𝔭 t i f D n = some h) :
    ∃ m < n, candidate q b 𝔭 t i f D m = some h := by
  induction n generalizing h with
  | zero => simp [searchUpTo] at hs
  | succ n ih =>
    simp only [searchUpTo] at hs
    cases hprev : searchUpTo q b 𝔭 t i f D n with
    | none =>
      rw [hprev] at hs
      exact ⟨n, by omega, hs⟩
    | some h' =>
      rw [hprev] at hs
      simp only [firstSome, Option.some.injEq] at hs
      obtain ⟨m, hm, hc⟩ := ih hprev
      exact ⟨m, by omega, hs ▸ hc⟩

theorem searchUpTo_ne_none {t i f : ℕ} {D : List ℕ} {n m : ℕ} (hm : m < n)
    (hc : candidate q b 𝔭 t i f D m ≠ none) : searchUpTo q b 𝔭 t i f D n ≠ none := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [searchUpTo]
    cases hprev : searchUpTo q b 𝔭 t i f D n with
    | some _ => simp [firstSome]
    | none =>
      simp only [firstSome]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact absurd hprev (ih hlt)
      · exact hc

theorem candidate_spec {t i f : ℕ} {D : List ℕ} {m h : ℕ}
    (hc : candidate q b 𝔭 t i f D m = some h) :
    ∃ c, codeAt t m = some c ∧ eligible q b 𝔭 c (prog m).length i = true ∧
      verdict q b 𝔭 c D f (rho q b i) = some h := by
  unfold candidate at hc
  cases hcode : codeAt t m with
  | none => simp [hcode] at hc
  | some c =>
    simp only [hcode] at hc
    split_ifs at hc with he
    exact ⟨c, rfl, he, hc⟩

theorem verdict_spec {c : Data} {D : List ℕ} {f β h : ℕ}
    (hv : verdict q b 𝔭 c D f β = some h) :
    (∀ h' < q, decided q b (D.set β h') f (width c) = true) ∧
      sat q b 𝔭 c (D.set β h) f = true ∧
      ∀ h' < q, h' ≠ h → sat q b 𝔭 c (D.set β h') f = false := by
  unfold verdict at hv
  split_ifs at hv with hall
  obtain ⟨_, hs, huniq⟩ := unique_spec hv
  refine ⟨(Klr.EffectiveScan.boundedAll_eq_true _ _).mp hall, hs, fun h' hh' hne => ?_⟩
  cases hs' : sat q b 𝔭 c (D.set β h') f with
  | false => rfl
  | true => exact absurd (huniq h' hh' hs') hne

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

variable (b 𝔭) in
/-- An eligible code resolves the blind spot `rho q b i` on `Y`. -/
def Resolves (i : ℕ) : Prop :=
  ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
    eligible q b 𝔭 c p.length i = true ∧ ∃ F, ∀ f ≥ F, rho q b i < f →
      verdict q b 𝔭 c ((prefixList Y f).set (rho q b i) 0) f (rho q b i) = some (Y (rho q b i) : ℕ)

variable (b 𝔭) in
/-- An eligible code for index `i` is satisfied by a wrong hypothesis. -/
def Misled [NeZero b] (i : ℕ) : Prop :=
  ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
    eligible q b 𝔭 c p.length i = true ∧ ∃ h : Fin q, h ≠ Y (rho q b i) ∧
      expansion b (Nat.pos_of_ne_zero (NeZero.ne b)) (realOf q (hypSeq q Y (rho q b i) h)) ∈
        AffineCode.event b 𝔭 c

theorem set_set_eq (D : List ℕ) (β a h : ℕ) : (D.set β a).set β h = D.set β h := by
  simp

theorem verdict_set_congr {c : Data} {D D' : List ℕ} {f β : ℕ}
    (h : ∀ h' : ℕ, D.set β h' = D'.set β h') :
    verdict q b 𝔭 c D f β = verdict q b 𝔭 c D' f β := by
  simp only [verdict, h]

/-- The run cannot stall at a resolved blind spot. -/
theorem exists_bet_of_resolves (hres : ∀ i, Resolves b 𝔭 Y i) (N : ℕ) :
    ∃ n ≥ N, ∃ h, decision q b 𝔭 (runSt q b 𝔭 Y n) = some h := by
  by_contra hcon
  push Not at hcon
  have hnone : ∀ n ≥ N, decision q b 𝔭 (runSt q b 𝔭 Y n) = none := by
    intro n hn
    cases hd : decision q b 𝔭 (runSt q b 𝔭 Y n) with
    | none => rfl
    | some h => exact absurd hd (hcon n hn h)
  have hconst : ∀ k, (runSt q b 𝔭 Y (N + k)).i = (runSt q b 𝔭 Y N).i ∧
      (runSt q b 𝔭 Y N).f + k ≤ (runSt q b 𝔭 Y (N + k)).f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases run_step (b := b) (𝔭 := 𝔭) Y (N + k) with ⟨⟨h, hd⟩, _, _⟩ | ⟨_, hf, hi⟩
      · rw [hnone (N + k) (by omega)] at hd; cases hd
      · rw [← add_assoc, hi]
        exact ⟨ih.1, by omega⟩
  set i := (runSt q b 𝔭 Y N).i
  obtain ⟨p, c, hc, helig, F, hF⟩ := hres i
  obtain ⟨T, hT⟩ := eventually_codeAt hc
  set m := Encodable.encode p
  set k := F + T + m + rho q b i + 1
  have hfk := (hconst k).2
  have hik := (hconst k).1
  set n := N + k
  have hβ : rho q b (runSt q b 𝔭 Y n).i < (runSt q b 𝔭 Y n).f := by rw [hik]; omega
  have hcand : candidate q b 𝔭 (runSt q b 𝔭 Y n).t (runSt q b 𝔭 Y n).i (runSt q b 𝔭 Y n).f
      (runSt q b 𝔭 Y n).D m ≠ none := by
    rw [run_t]
    unfold candidate
    rw [hT n (by omega)]
    simp only
    rw [hik, prog_encode, helig]
    simp only [ite_true]
    rw [verdict_set_congr (D' := (prefixList Y (runSt q b 𝔭 Y n).f).set (rho q b i) 0)
      (fun h' => by
        rw [set_set_eq, ← hik]
        exact run_set_eq' Y n h')]
    rw [hF (runSt q b 𝔭 Y n).f (by omega) (by rw [← hik]; exact hβ)]
    simp
  have hsearch := searchUpTo_ne_none (show m < (runSt q b 𝔭 Y n).t by rw [run_t]; omega) hcand
  have hdec : decision q b 𝔭 (runSt q b 𝔭 Y n) ≠ none := by
    unfold decision
    rw [ite_eq_left hβ]
    exact hsearch
  exact hdec (hnone n (by omega))

theorem notEventuallyTop_update {Z : ℕ → Fin q} (hZ : NotEventuallyTop q Z) (β : ℕ) (h : Fin q) :
    NotEventuallyTop q (Function.update Z β h) := by
  intro n
  obtain ⟨m, hm, hm'⟩ := hZ (n + β + 1)
  refine ⟨m, by omega, ?_⟩
  rw [Function.update_of_ne (by omega)]
  exact hm'

/-- A wrong bet exhibits a misleading eligible code. -/
theorem misled_of_wrong_bet [NeZero b] [Fact 𝔭.Prime] (H : Good q b)
    (hY : NotEventuallyTop q Y) (n : ℕ) {h : ℕ}
    (hd : decision q b 𝔭 (runSt q b 𝔭 Y n) = some h)
    (hw : h ≠ (Y (rho q b (runSt q b 𝔭 Y n).i) : ℕ)) :
    Misled b 𝔭 Y (runSt q b 𝔭 Y n).i := by
  have hβ := rho_lt_of_decision hd
  have hq := decision_lt hd
  unfold decision at hd
  rw [ite_eq_left hβ] at hd
  obtain ⟨m, _, hc⟩ := searchUpTo_spec hd
  obtain ⟨c, hcode, helig, hv⟩ := candidate_spec hc
  obtain ⟨hdec, hsat, _⟩ := verdict_spec hv
  refine ⟨prog m, c, codeAt_spec hcode, helig, ⟨h, hq⟩, fun heq => hw (by rw [← heq]), ?_⟩
  have hset := run_set_eq Y n ⟨h, hq⟩ hβ
  have hdec' := hdec h hq
  rw [hset] at hdec' hsat
  exact (sat_iff (two_le_q H) H.hb (notEventuallyTop_update hY _ _) c _ hdec').mp hsat

/-- **Success of the attacker.** -/
theorem succeeds_of_resolves [NeZero b] [Fact 𝔭.Prime] (H : Good q b)
    (hY : NotEventuallyTop q Y) (hres : ∀ i, Resolves b 𝔭 Y i)
    (herr : ∃ I, ∀ i ≥ I, ¬ Misled b 𝔭 Y i) : (attacker q b 𝔭 H).Succeeds Y := by
  obtain ⟨I, hI⟩ := herr
  have hq2 := two_le_q H
  -- losses stay below `I`
  have hloss : ∀ n, (runSt q b 𝔭 Y n).losses ≤ min (runSt q b 𝔭 Y n).i I := by
    intro n
    induction n with
    | zero => simp [runSt, init, St.losses]
    | succ n ih =>
      have hmono := run_i_mono (𝔭 := 𝔭) Y H n
      rcases run_wins_losses (b := b) (𝔭 := 𝔭) Y n with
        ⟨_, _, hl⟩ | ⟨h, hd, ⟨_, _, hl⟩ | ⟨hw, _, hl⟩⟩
      · rw [hl]; exact ih.trans (min_le_min_right _ hmono.1)
      · rw [hl]; exact ih.trans (min_le_min_right _ hmono.1)
      · have hmis := misled_of_wrong_bet Y H hY n hd hw
        have hlt : (runSt q b 𝔭 Y n).i < I := by
          by_contra hge
          exact hI _ (by omega) hmis
        have hstrict := hmono.2 ⟨h, hd⟩
        rw [hl]
        have : (runSt q b 𝔭 Y n).losses ≤ (runSt q b 𝔭 Y n).i := ih.trans (min_le_left _ _)
        exact le_min (by omega) (by omega)
  -- the number of bets is unbounded
  have hbets : ∀ K, ∃ n, K ≤ (runSt q b 𝔭 Y n).wins + (runSt q b 𝔭 Y n).losses := by
    intro K
    induction K with
    | zero => exact ⟨0, by omega⟩
    | succ K ih =>
      obtain ⟨n, hn⟩ := ih
      have hmono : ∀ a c, a ≤ c → (runSt q b 𝔭 Y a).wins + (runSt q b 𝔭 Y a).losses ≤
          (runSt q b 𝔭 Y c).wins + (runSt q b 𝔭 Y c).losses := by
        intro a c hac
        induction c, hac using Nat.le_induction with
        | base => exact le_rfl
        | succ c _ ihc =>
          refine ihc.trans ?_
          rcases run_wins_losses (b := b) (𝔭 := 𝔭) Y c with
            ⟨_, h1, h2⟩ | ⟨_, _, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩ <;>
            omega
      obtain ⟨n', hn', h, hd⟩ := exists_bet_of_resolves Y hres n
      refine ⟨n' + 1, ?_⟩
      have := hmono n n' hn'
      rcases run_wins_losses (b := b) (𝔭 := 𝔭) Y n' with
        ⟨hd', _, _⟩ | ⟨_, _, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩
      · rw [hd] at hd'; cases hd'
      · omega
      · omega
  intro bound
  have hcap : ∀ n, (attacker q b 𝔭 H).capital.value ((attacker q b 𝔭 H).scan.transcript Y n) =
      (capQ q (runSt q b 𝔭 Y n) : ℝ) := by
    intro n
    change (capQ q (stateOf q b 𝔭 ((scan q b 𝔭 H).transcript Y n)) : ℝ) = _
    rw [stateOf_transcript]
  rcases le_or_gt bound 0 with hb | hb
  · refine ⟨0, ?_⟩
    rw [hcap]
    simp only [capQ]
    push_cast
    have : (0 : ℝ) < ((q : ℝ) + 1) ^ (runSt q b 𝔭 Y 0).wins /
        2 ^ ((runSt q b 𝔭 Y 0).wins + (runSt q b 𝔭 Y 0).losses) := by positivity
    linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (bound * 2 ^ I) (show (1 : ℝ) < 3 / 2 by norm_num)
  obtain ⟨n, hn⟩ := hbets (K + 2 * I)
  refine ⟨n, ?_⟩
  rw [hcap]
  have hl := (hloss n).trans (min_le_right _ _)
  set w := (runSt q b 𝔭 Y n).wins
  set l := (runSt q b 𝔭 Y n).losses
  have hw : K ≤ w := by omega
  simp only [capQ]
  push_cast
  rw [lt_div_iff₀ (by positivity)]
  have h1 : (3 / 2 : ℝ) ^ K ≤ (3 / 2) ^ w := pow_le_pow_right₀ (by norm_num) hw
  have h2q : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have h2 : (3 : ℝ) ^ w ≤ ((q : ℝ) + 1) ^ w := pow_le_pow_left₀ (by norm_num) (by linarith) w
  have h3 : (2 : ℝ) ^ (w + l) ≤ 2 ^ w * 2 ^ I := by
    rw [pow_add]
    gcongr
    norm_num
  calc bound * 2 ^ (w + l) ≤ bound * (2 ^ w * 2 ^ I) := by gcongr
    _ = (bound * 2 ^ I) * 2 ^ w := by ring
    _ < (3 / 2) ^ K * 2 ^ w := by gcongr
    _ ≤ (3 / 2) ^ w * 2 ^ w := by gcongr
    _ = 3 ^ w := by rw [← mul_pow]; norm_num
    _ ≤ ((q : ℝ) + 1) ^ w := h2

end KLIndep.Gen3
