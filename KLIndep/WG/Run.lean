module

public import KLIndep.WG.Strategy
public import KLIndep.WG.Prob
public import KLIndep.Gen4.AttackRun

/-!
# The run of the q-ary attacker (general pair)

Along the run on `Y`, the state after `n` steps has `n` steps and holds the first `f` binary digits
with every blind spot set to `0` (`run_invariants`). Bets strictly increase the index.

`succeeds_of_resolves`: if every index is eventually *resolved* by some eligible code (its verdict
on the digits read names the true digit of the resolved window) and only finitely many indices are
misleading (`Misled`), then the attacker succeeds on `Y`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.WG

open KLBase KLGen KLGen.AffineCode KLIndep.ShiftCode

variable (q b 𝔭 : ℕ)

/-- The state after `n` steps of the run on `Y`. -/
def runSt (Y : ℕ → Fin q) : ℕ → St
  | 0 => init
  | n + 1 => update q b 𝔭 (runSt Y n) (Y (queryOf q b 𝔭 (runSt Y n)))

variable {q b 𝔭} [hG : Fact (GoodG q b)] [NeZero q] [NeZero b] (Y : ℕ → Fin q)

theorem runSt_succ (n : ℕ) :
    runSt q b 𝔭 Y (n + 1) = update q b 𝔭 (runSt q b 𝔭 Y n) (Y (queryOf q b 𝔭 (runSt q b 𝔭 Y n))) := rfl

/-- The run is the state of the attacker along its transcript. -/
theorem stateOf_transcript [Fact 𝔭.Prime] (n : ℕ) :
    stateOf q b 𝔭 ((scan q b 𝔭).transcript Y n) = runSt q b 𝔭 Y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [General.ScanRule.transcript, stateOf_append]
    change update q b 𝔭 (stateOf q b 𝔭 ((scan q b 𝔭).transcript Y n))
      (Y (queryOf q b 𝔭 (stateOf q b 𝔭 ((scan q b 𝔭).transcript Y n)))) = _
    rw [ih]
    rfl

theorem prefixList_succ (Z : ℕ → Fin q) (f : ℕ) :
    Gen4.prefixList Z (f + 1) = Gen4.prefixList Z f ++ [(Z f : ℕ)] := by
  simp [Gen4.prefixList, List.range_succ]

theorem run_invariants (n : ℕ) :
    (runSt q b 𝔭 Y n).t = n ∧ (runSt q b 𝔭 Y n).D = Gen4.prefixList (zeroBlind q b Y) (runSt q b 𝔭 Y n).f := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨ht, hD⟩ := ih
    rw [runSt_succ]
    set s := runSt q b 𝔭 Y n
    unfold update queryOf
    cases hds : decision q b 𝔭 s with
    | some p =>
      rcases p with ⟨j, a⟩
      exact ⟨by simp [ht], hD⟩
    | none =>
      simp only
      cases hb : isBlind q b s.f
      · refine ⟨by simp [ht], ?_⟩
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [hD, prefixList_succ]
        simp [zeroBlind, hb]
      · refine ⟨by simp [ht], ?_⟩
        simp only [hb, ite_true]
        rw [hD, show s.f + 2 = s.f + 1 + 1 by ring, prefixList_succ, prefixList_succ]
        simp [zeroBlind, hb, not_isBlind_succ hb]

theorem run_t (n : ℕ) : (runSt q b 𝔭 Y n).t = n := (run_invariants Y n).1

theorem run_D (n : ℕ) : (runSt q b 𝔭 Y n).D = Gen4.prefixList (zeroBlind q b Y) (runSt q b 𝔭 Y n).f :=
  (run_invariants Y n).2

theorem run_step [Fact 𝔭.Prime] (n : ℕ) :
    (∃ j a, decision q b 𝔭 (runSt q b 𝔭 Y n) = some (j, a) ∧
        (runSt q b 𝔭 Y (n + 1)).i = j + 1 ∧ (runSt q b 𝔭 Y n).i ≤ j) ∨
      (decision q b 𝔭 (runSt q b 𝔭 Y n) = none ∧
        (runSt q b 𝔭 Y n).f + 1 ≤ (runSt q b 𝔭 Y (n + 1)).f ∧
        (runSt q b 𝔭 Y (n + 1)).i = (runSt q b 𝔭 Y n).i) := by
  rw [runSt_succ]
  rcases update_f_i q b 𝔭 (runSt q b 𝔭 Y n) (Y (queryOf q b 𝔭 (runSt q b 𝔭 Y n))) with
    ⟨j, a, hd, _, h2⟩ | ⟨hd, _, h1, h2⟩ | ⟨hd, _, h1, h2⟩
  · exact Or.inl ⟨j, a, hd, h2, (decision_window 𝔭 hd).1⟩
  · exact Or.inr ⟨hd, by omega, h2⟩
  · exact Or.inr ⟨hd, by omega, h2⟩

/-- The index never decreases, and strictly increases at a bet. -/
theorem run_i_mono [Fact 𝔭.Prime] (n : ℕ) :
    (runSt q b 𝔭 Y n).i ≤ (runSt q b 𝔭 Y (n + 1)).i ∧
      ((∃ p, decision q b 𝔭 (runSt q b 𝔭 Y n) = some p) →
        (runSt q b 𝔭 Y n).i < (runSt q b 𝔭 Y (n + 1)).i) := by
  rcases run_step (b := b) (𝔭 := 𝔭) Y n with ⟨j, a, hd, h2, hle⟩ | ⟨hd, _, h2⟩
  · rw [h2]
    exact ⟨by omega, fun _ => by omega⟩
  · rw [h2]
    exact ⟨le_rfl, fun ⟨p, hd'⟩ => by rw [hd] at hd'; cases hd'⟩

/-- Wins and losses after one step. -/
theorem run_wins_losses (n : ℕ) :
    (decision q b 𝔭 (runSt q b 𝔭 Y n) = none ∧
        (runSt q b 𝔭 Y (n + 1)).wins = (runSt q b 𝔭 Y n).wins ∧
        (runSt q b 𝔭 Y (n + 1)).losses = (runSt q b 𝔭 Y n).losses) ∨
      (∃ j a, decision q b 𝔭 (runSt q b 𝔭 Y n) = some (j, a) ∧
        ((a = (Y (be q b j) : ℕ) ∧ (runSt q b 𝔭 Y (n + 1)).wins = (runSt q b 𝔭 Y n).wins + 1 ∧
            (runSt q b 𝔭 Y (n + 1)).losses = (runSt q b 𝔭 Y n).losses) ∨
          (a ≠ (Y (be q b j) : ℕ) ∧ (runSt q b 𝔭 Y (n + 1)).wins = (runSt q b 𝔭 Y n).wins ∧
            (runSt q b 𝔭 Y (n + 1)).losses = (runSt q b 𝔭 Y n).losses + 1))) := by
  rw [runSt_succ]
  set s := runSt q b 𝔭 Y n
  cases hds : decision q b 𝔭 s with
  | none =>
    left
    refine ⟨rfl, ?_, ?_⟩ <;>
    · unfold update
      rw [hds]
      cases isBlind q b s.f <;> rfl
  | some p =>
    rcases p with ⟨j, a⟩
    right
    refine ⟨j, a, rfl, ?_⟩
    have hq : queryOf q b 𝔭 s = be q b j := by unfold queryOf; rw [hds]
    by_cases hh : a = (Y (be q b j) : ℕ)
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

/-! ### Resolution and success -/

variable (q b 𝔭) in
/-- An eligible code resolves the index `i` on `Y`. -/
def Resolves (i : ℕ) : Prop :=
  ∃ (p : List Bool) (c : Data), c ∈ AffineDescription.run p ∧
    eligible q b 𝔭 c p.length i = true ∧ ∃ F, ∀ f ≥ F, allBelow q b 𝔭 c f = true ∧
      verdict q b 𝔭 c (Gen4.prefixList (zeroBlind q b Y) f) f (jOf q b 𝔭 c p.length i) =
        some (Y (be q b (jOf q b 𝔭 c p.length i)) : ℕ)

/-- The run cannot stall at a resolved index. -/
theorem exists_bet_of_resolves [Fact 𝔭.Prime] (hres : ∀ i, Resolves q b 𝔭 Y i) (N : ℕ) :
    ∃ n ≥ N, ∃ p, decision q b 𝔭 (runSt q b 𝔭 Y n) = some p := by
  by_contra hcon
  push Not at hcon
  have hnone : ∀ n ≥ N, decision q b 𝔭 (runSt q b 𝔭 Y n) = none := by
    intro n hn
    cases hd : decision q b 𝔭 (runSt q b 𝔭 Y n) with
    | none => rfl
    | some p => exact absurd hd (hcon n hn p)
  have hconst : ∀ k, (runSt q b 𝔭 Y (N + k)).i = (runSt q b 𝔭 Y N).i ∧
      (runSt q b 𝔭 Y N).f + k ≤ (runSt q b 𝔭 Y (N + k)).f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases run_step (b := b) (𝔭 := 𝔭) Y (N + k) with ⟨j, a, hd, _, _⟩ | ⟨_, hf, hi⟩
      · rw [hnone (N + k) (by omega)] at hd; cases hd
      · rw [← add_assoc, hi]
        exact ⟨ih.1, by omega⟩
  set i := (runSt q b 𝔭 Y N).i
  obtain ⟨p, c, hc, helig, F, hF⟩ := hres i
  obtain ⟨T, hT⟩ := Gen4.eventually_codeAt hc
  set m := Encodable.encode p
  set k := F + T + m + 1
  have hfk := (hconst k).2
  have hik := (hconst k).1
  set n := N + k
  have hcand : candidate q b 𝔭 (runSt q b 𝔭 Y n).t (runSt q b 𝔭 Y n).i (runSt q b 𝔭 Y n).f
      (runSt q b 𝔭 Y n).D m ≠ none := by
    rw [run_t]
    unfold candidate
    rw [hT n (by omega)]
    simp only
    obtain ⟨hb, hv⟩ := hF (runSt q b 𝔭 Y n).f (by omega)
    rw [hik, Gen4.prog_encode, helig, hb, run_D]
    simp only [Bool.and_self, ite_true]
    rw [hv]
    simp
  have hsearch := searchUpTo_ne_none 𝔭 (show m < (runSt q b 𝔭 Y n).t by rw [run_t]; omega) hcand
  exact hsearch (hnone n (by omega))

omit hG [NeZero b] in
theorem getD_lt_of_words {h : List ℕ} {n : ℕ} (hh : h ∈ SparseSearch.words q n) (k : ℕ) :
    h.getD k 0 < q := by
  obtain ⟨hl, hlt⟩ := (SparseSearch.mem_words_iff _ _).mp hh
  rw [List.getD_eq_getElem?_getD]
  cases hk : h[k]? with
  | none => simpa using Nat.pos_of_ne_zero (NeZero.ne q)
  | some x =>
    simp only [Option.getD_some]
    exact hlt x (List.mem_of_getElem? hk)

/-- A wrong bet exhibits a misleading eligible code. -/
theorem misled_of_wrong_bet [Fact 𝔭.Prime] (hY : NotEventuallyTop q Y) (n : ℕ) {j a : ℕ}
    (hd : decision q b 𝔭 (runSt q b 𝔭 Y n) = some (j, a)) (hw : a ≠ (Y (be q b j) : ℕ)) :
    Misled q b 𝔭 Y (runSt q b 𝔭 Y n).i := by
  classical
  have : NeZero 𝔭 := ⟨(Fact.out : 𝔭.Prime).ne_zero⟩
  obtain ⟨m, _, c, hcode, helig, hbelow, rfl, hv⟩ := decision_spec 𝔭 hd
  obtain ⟨_, hdec, hsat, _⟩ := verdict_spec 𝔭 hv
  obtain ⟨_, hcols, _⟩ := eligible_spec 𝔭 helig
  obtain ⟨h, hh, hsat'⟩ := List.any_eq_true.mp hsat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsat'
  obtain ⟨hhj, hmaps⟩ := hsat'
  set s := runSt q b 𝔭 Y n
  set σ : ℕ → Fin q := fun k => ⟨h.getD k 0, getD_lt_of_words hh k⟩
  refine ⟨Gen4.prog m, c, Gen4.codeAt_spec hcode, helig, σ, ?_, ?_⟩
  · intro heq
    apply hw
    have := congrArg Fin.val heq
    simp only [σ] at this
    rw [← hhj, this]
  · have hmv := (SparseSearch.mapsTo_eq_true (𝔭 := 𝔭) c _ _).mp hmaps
    unfold HypSat
    rw [Matrix.mulVecLin_apply] at hmv
    have hsyn : SparseSearch.wordVector (𝔭 := 𝔭) (rank c) (syndrome c) = syndromeVector 𝔭 c := by
      funext r; simp [SparseSearch.wordVector, syndromeVector]
    rw [← hsyn, ← hmv]
    apply mulVec_congr_cols
    intro col hcol
    obtain ⟨k, _, hk⟩ := hcols col.val hcol
    have hwk : winOf q b col.val = k := winOf_eq hk
    have hcn : Gen4.colNonzero 𝔭 c col.val = true := ((mem_cols_iff 𝔭).mp hcol).2
    simp only [hcol, ite_true, SparseSearch.wordVector, digitWord]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range col.isLt]
    simp only [Option.map_some, Option.getD_some, hcn, ite_true]
    have hbk : be q b k < s.f := by
      have := allBelow_spec 𝔭 hbelow hcol
      rwa [hwk] at this
    have hval : h.getD (winOf q b col.val) 0 < q := getD_lt_of_words hh _
    have hdk : colDecided q b s.D s.f col.val (h.getD (winOf q b col.val) 0) = true := by
      have := (Klr.EffectiveScan.boundedAll_eq_true _ _).mp hdec col.val col.isLt
      simp only [hcn, Bool.not_true, Bool.false_or] at this
      exact (Klr.EffectiveScan.boundedAll_eq_true _ _).mp this _ hval
    rw [run_D] at hdk ⊢
    rw [colDigit_eq Y hY hk hval hbk (by rw [← hwk] at hbk; exact hdk)]
    congr 3
    simp only [σ, hwk]

/-- **Success of the attacker.** -/
theorem succeeds_of_resolves [Fact 𝔭.Prime] (hY : NotEventuallyTop q Y)
    (hres : ∀ i, Resolves q b 𝔭 Y i) (herr : ∃ I, ∀ i ≥ I, ¬ Misled q b 𝔭 Y i) :
    (attacker q b 𝔭).Succeeds Y := by
  obtain ⟨I, hI⟩ := herr
  have hloss : ∀ n, (runSt q b 𝔭 Y n).losses ≤ min (runSt q b 𝔭 Y n).i I := by
    intro n
    induction n with
    | zero => simp [runSt, init, St.losses]
    | succ n ih =>
      have hmono := run_i_mono (b := b) (𝔭 := 𝔭) Y n
      rcases run_wins_losses (b := b) (𝔭 := 𝔭) Y n with
        ⟨_, _, hl⟩ | ⟨j, a, hd, ⟨_, _, hl⟩ | ⟨hw, _, hl⟩⟩
      · rw [hl]; exact ih.trans (min_le_min_right _ hmono.1)
      · rw [hl]; exact ih.trans (min_le_min_right _ hmono.1)
      · have hmis := misled_of_wrong_bet Y hY n hd hw
        have hlt : (runSt q b 𝔭 Y n).i < I := by
          by_contra hge
          exact hI _ (by omega) hmis
        have hstrict := hmono.2 ⟨_, hd⟩
        rw [hl]
        have : (runSt q b 𝔭 Y n).losses ≤ (runSt q b 𝔭 Y n).i := ih.trans (min_le_left _ _)
        exact le_min (by omega) (by omega)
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
            ⟨_, h1, h2⟩ | ⟨_, _, _, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩ <;>
            omega
      obtain ⟨n', hn', p, hd⟩ := exists_bet_of_resolves Y hres n
      refine ⟨n' + 1, ?_⟩
      have := hmono n n' hn'
      rcases run_wins_losses (b := b) (𝔭 := 𝔭) Y n' with
        ⟨hd', _, _⟩ | ⟨_, _, _, ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩⟩
      · rw [hd] at hd'; cases hd'
      · omega
      · omega
  intro bound
  have hcap : ∀ n, (attacker q b 𝔭).capital.value ((attacker q b 𝔭).scan.transcript Y n) =
      (capQ q (runSt q b 𝔭 Y n) : ℝ) := by
    intro n
    change (capQ q (stateOf q b 𝔭 ((scan q b 𝔭).transcript Y n)) : ℝ) = _
    rw [stateOf_transcript]
  rcases le_or_gt bound 0 with hb | hb
  · refine ⟨0, ?_⟩
    rw [hcap]
    simp only [capQ]
    push_cast
    have : (0 : ℝ) < ((q : ℝ) + 1) ^ (runSt q b 𝔭 Y 0).wins /
        2 ^ ((runSt q b 𝔭 Y 0).wins + (runSt q b 𝔭 Y 0).losses) := by positivity
    linarith
  have hq2 : (2 : ℝ) ≤ q := by
    exact_mod_cast two_le_q (gd : GoodG q b)
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (bound * 2 ^ I)
    (show (1 : ℝ) < ((q : ℝ) + 1) / 2 by linarith)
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
  have h1 : (((q : ℝ) + 1) / 2) ^ K ≤ (((q : ℝ) + 1) / 2) ^ w :=
    pow_le_pow_right₀ (by linarith) hw
  have h3 : (2 : ℝ) ^ (w + l) ≤ 2 ^ w * 2 ^ I := by
    rw [pow_add]
    gcongr
    norm_num
  calc bound * 2 ^ (w + l) ≤ bound * (2 ^ w * 2 ^ I) := by gcongr
    _ = (bound * 2 ^ I) * 2 ^ w := by ring
    _ < (((q : ℝ) + 1) / 2) ^ K * 2 ^ w := by gcongr
    _ ≤ (((q : ℝ) + 1) / 2) ^ w * 2 ^ w := by gcongr
    _ = ((q : ℝ) + 1) ^ w := by rw [← mul_pow]; congr 1; ring

end KLIndep.WG
