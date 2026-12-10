module

public import KLIndep.Attack32
public import KLIndep.AttackStrategy

/-!
# The base-2 attacker as a strategy

Computability of the attacker's scan and capital, freshness of its queries (the positions read
before a history are exactly the positions below the frontier other than the blind spot), and
fairness of its capital process.
-/

@[expose] public section

namespace KLIndep.Attack32

open KLBase KLGen KLGen.AffineCode KLIndep.Tower
open KLIndep.Attack (prog codeAt firstSome St St.t St.f St.i St.D St.wins St.losses init
  computable_prog computable_codeAt computable_firstSome primrec_pow')


theorem computable_colNonzero : Computable₂ colNonzero := by
  have hr := computable_rows.comp (Computable.fst.comp (Computable.fst (α := Data × ℕ) (β := ℕ)))
  have h2 := hr.pair ((Computable.snd (α := Data × ℕ) (β := ℕ)).pair
    (Computable.snd.comp (Computable.fst (α := Data × ℕ) (β := ℕ))))
  have he := computable_entry.comp h2
  have hm := Primrec.nat_mod.to_comp.comp he (Computable.const 3)
  have hd := Primrec.eq.decide.to_comp.comp hm (Computable.const 0)
  have hp : Computable₂ (fun (a : Data × ℕ) (r : ℕ) => decide (entry (rows a.1) r a.2 % 3 = 0)) :=
    hd.of_eq fun _ => rfl
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := Data × ℕ)).pair (computable_rank.comp Computable.fst))
  have hn := Primrec.not.to_comp.comp hb
  exact hn.of_eq fun a => rfl

theorem computable_isPoint : Computable₂ isPoint := by
  have h1 := Primrec.nat_le.decide.to_comp.comp
    (Computable.fst.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ)))
    (Computable.snd (α := ℕ × ℕ) (β := ℕ))
  have h2 := Primrec.eq.decide.to_comp.comp
    (computable_apos3.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ)))
    (Computable.snd.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ)))
  have h3 := Primrec.not.to_comp.comp (Primrec.and.to_comp.comp h1 h2)
  have hp : Computable₂
      (fun (a : ℕ × ℕ) (m : ℕ) => !(decide (a.1 ≤ m) && decide (apos3 m = a.2))) :=
    h3.of_eq fun _ => rfl
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := ℕ × ℕ)).pair (Primrec.succ.to_comp.comp Computable.snd))
  have hn := Primrec.not.to_comp.comp hb
  exact hn.of_eq fun a => rfl




theorem computable_eligible :
    Computable (fun a : Data × ℕ × ℕ => eligible a.1 a.2.1 a.2.2) := by
  have hc := Computable.fst (α := Data) (β := ℕ × ℕ)
  have hl := Computable.fst.comp (Computable.snd (α := Data) (β := ℕ × ℕ))
  have hi := Computable.snd.comp (Computable.snd (α := Data) (β := ℕ × ℕ))
  have hv := (computable_valid (𝔭 := 3)).comp hc
  have hsum := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hl) hi) (Computable.const 10)
  have hr := Primrec.nat_le.decide.to_comp.comp hsum (computable_rank.comp hc)
  have hcn := computable_colNonzero.comp (hc.comp Computable.fst)
    (Computable.snd (α := Data × ℕ × ℕ) (β := ℕ))
  have hip := computable_isPoint.comp (hi.comp Computable.fst)
    (Computable.snd (α := Data × ℕ × ℕ) (β := ℕ))
  have h3 := Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hcn) hip
  have hp : Computable₂ (fun (a : Data × ℕ × ℕ) (j : ℕ) => !colNonzero a.1 j || isPoint a.2.2 j) :=
    h3.of_eq fun _ => rfl
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := Data × ℕ × ℕ)).pair (computable_width.comp hc))
  have h := Primrec.and.to_comp.comp hv (Primrec.and.to_comp.comp hr hb)
  exact h.of_eq fun _ => rfl

theorem computable_val2 : Computable val2 := by
  have h := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst (α := ℕ) (β := ℕ))) Primrec.snd
  exact Klr.computable_list_foldl (fun a d : ℕ => 2 * a + d) (h.to_comp.of_eq fun _ => rfl) 0

theorem primrec_tritsOf : Primrec₂ tritsOf := by
  have h1 := Primrec.nat_sub.comp
    (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ)))
      (Primrec.const 1)) Primrec.snd
  have h2 := primrec_pow'.comp (Primrec.const 3) h1
  have h3 := Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) h2)
      (Primrec.const 3)
  have hg : Primrec₂ (fun (a : ℕ × ℕ) (j : ℕ) => a.2 / 3 ^ (a.1 - 1 - j) % 3) :=
    h3.of_eq fun _ => rfl
  have h := Primrec.list_map (Primrec.list_range.comp (Primrec.fst (α := ℕ) (β := ℕ))) hg
  exact h.of_eq fun _ => rfl

theorem computable_lowTer :
    Computable (fun a : List ℕ × ℕ × ℕ => lowTer a.1 a.2.1 a.2.2) := by
  have hv := computable_val2.comp (Computable.fst (α := List ℕ) (β := ℕ × ℕ))
  have hw := Computable.snd.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ))
  have hf := Computable.fst.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ))
  have h2 := primrec_pow'.to_comp.comp (Computable.const 3) hw
  have h3 := primrec_pow'.to_comp.comp (Computable.const 2) hf
  have h := Primrec.nat_div.to_comp.comp (Primrec.nat_mul.to_comp.comp h2 hv) h3
  exact h.of_eq fun _ => rfl

theorem computable_decided :
    Computable (fun a : List ℕ × ℕ × ℕ => decided a.1 a.2.1 a.2.2) := by
  have hv := computable_val2.comp (Computable.fst (α := List ℕ) (β := ℕ × ℕ))
  have hw := Computable.snd.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ))
  have hf := Computable.fst.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ))
  have lhs := Primrec.nat_mul.to_comp.comp (primrec_pow'.to_comp.comp (Computable.const 3) hw)
    (Primrec.succ.to_comp.comp hv)
  have rhs := Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp computable_lowTer)
    (primrec_pow'.to_comp.comp (Computable.const 2) hf)
  have h := Primrec.nat_le.decide.to_comp.comp lhs rhs
  exact h.of_eq fun _ => rfl

theorem computable_sat : Computable (fun a : Data × List ℕ × ℕ => sat a.1 a.2.1 a.2.2) := by
  have hc := Computable.fst (α := Data) (β := List ℕ × ℕ)
  have hw := computable_width.comp hc
  have hD := Computable.fst.comp (Computable.snd (α := Data) (β := List ℕ × ℕ))
  have hf := Computable.snd.comp (Computable.snd (α := Data) (β := List ℕ × ℕ))
  have hl := computable_lowTer.comp (hD.pair (hf.pair hw))
  have hb := primrec_tritsOf.to_comp.comp hw hl
  have hm := (SparseSearch.computable_mapsTo (𝔭 := 3)).comp
    (hc.pair (hb.pair (computable_syndrome.comp hc)))
  exact hm.of_eq fun _ => rfl




theorem computable_pick2 : Computable pick2 := (Primrec.dom_finite pick2).to_comp

theorem computable_verdict :
    Computable (fun a : Data × List ℕ × ℕ × ℕ => verdict a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hc := Computable.fst (α := Data) (β := List ℕ × ℕ × ℕ)
  have hD := Computable.fst.comp (Computable.snd (α := Data) (β := List ℕ × ℕ × ℕ))
  have hf := Computable.fst.comp
    (Computable.snd.comp (Computable.snd (α := Data) (β := List ℕ × ℕ × ℕ)))
  have hβ := Computable.snd.comp
    (Computable.snd.comp (Computable.snd (α := Data) (β := List ℕ × ℕ × ℕ)))
  have hw := computable_width.comp hc
  have hset : ∀ h : ℕ, Computable (fun a : Data × List ℕ × ℕ × ℕ => a.2.1.set a.2.2.2 h) := by
    intro h
    have := Primrec.list_set.to_comp.comp hD (hβ.pair (Computable.const h))
    exact this.of_eq fun _ => rfl
  have hdec : ∀ h : ℕ, Computable (fun a : Data × List ℕ × ℕ × ℕ =>
      decided (a.2.1.set a.2.2.2 h) a.2.2.1 (width a.1)) := by
    intro h
    have := computable_decided.comp ((hset h).pair (hf.pair hw))
    exact this.of_eq fun _ => rfl
  have hsat : ∀ h : ℕ, Computable (fun a : Data × List ℕ × ℕ × ℕ =>
      sat a.1 (a.2.1.set a.2.2.2 h) a.2.2.1) := by
    intro h
    have := computable_sat.comp (hc.pair ((hset h).pair hf))
    exact this.of_eq fun _ => rfl
  have hcond := Primrec.and.to_comp.comp (hdec 0) (hdec 1)
  have hp := computable_pick2.comp ((hsat 0).pair (hsat 1))
  have h := Computable.cond hcond hp (Computable.const none)
  refine h.of_eq fun a => ?_
  unfold verdict
  cases decided (a.2.1.set a.2.2.2 0) a.2.2.1 (width a.1) &&
    decided (a.2.1.set a.2.2.2 1) a.2.2.1 (width a.1) <;> rfl

theorem computable_candidateT :
    Computable (fun a : (ℕ × ℕ × ℕ × List ℕ) × ℕ =>
      candidate a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  have ht := Computable.fst.comp (Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ))
  have hi := Computable.fst.comp
    (Computable.snd.comp (Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ)))
  have hf := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ))))
  have hD := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ))))
  have hm := Computable.snd (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ)
  have hcode := computable_codeAt.comp ht hm
  have hF := Computable.fst (α := (ℕ × ℕ × ℕ × List ℕ) × ℕ) (β := Data)
  have hS := Computable.snd (α := (ℕ × ℕ × ℕ × List ℕ) × ℕ) (β := Data)
  have he := computable_eligible.comp (hS.pair
      ((Computable.list_length.comp (computable_prog.comp (hm.comp hF))).pair (hi.comp hF)))
  have hv := computable_verdict.comp (hS.pair ((hD.comp hF).pair
      ((hf.comp hF).pair (primrec_rho2.to_comp.comp (hi.comp hF)))))
  have hc := Computable.cond he hv (Computable.const none)
  have hsome : Computable₂ (fun (a : (ℕ × ℕ × ℕ × List ℕ) × ℕ) (c : Data) =>
      cond (eligible c (prog a.2).length a.1.2.1) (verdict c a.1.2.2.2 a.1.2.2.1 (rho2 a.1.2.1))
        none) := hc.of_eq fun _ => rfl
  have h := Computable.option_casesOn hcode (Computable.const none) hsome
  refine h.of_eq fun a => ?_
  simp only [candidate]
  cases codeAt a.1.1 a.2 with
  | none => rfl
  | some c =>
    simp only
    cases eligible c (prog a.2).length a.1.2.1 <;> rfl

theorem searchUpTo_eq_rec (t i f : ℕ) (D : List ℕ) (n : ℕ) :
    (Nat.rec none (fun y IH => firstSome IH (candidate t i f D y)) n : Option ℕ) =
      searchUpTo t i f D n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [searchUpTo, ← ih]

theorem computable_search :
    Computable (fun a : ℕ × ℕ × ℕ × List ℕ => search a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hA := Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ × Option ℕ)
  have hB := Computable.snd (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ × Option ℕ)
  have h1 := computable_candidateT.comp (hA.pair (Computable.fst.comp hB))
  have h2 := computable_firstSome.comp (Computable.snd.comp hB) h1
  have hstep : Computable₂ (fun (a : ℕ × ℕ × ℕ × List ℕ) (p : ℕ × Option ℕ) =>
      firstSome p.2 (candidate a.1 a.2.1 a.2.2.1 a.2.2.2 p.1)) := h2.of_eq fun _ => rfl
  have h := Computable.nat_rec (Computable.fst (α := ℕ) (β := ℕ × ℕ × List ℕ))
    (Computable.const none) hstep
  refine h.of_eq fun a => ?_
  exact searchUpTo_eq_rec a.1 a.2.1 a.2.2.1 a.2.2.2 a.1

theorem computable_decision : Computable decision := by
  have hi : Computable St.i := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hf : Computable St.f := Computable.fst.comp Computable.snd
  have ht : Computable St.t := Computable.fst
  have hD : Computable St.D :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hc := Primrec.nat_lt.decide.to_comp.comp (primrec_rho2.to_comp.comp hi) hf
  have hs := computable_search.comp (ht.pair (hi.pair (hf.pair hD)))
  have h := Computable.cond hc hs (Computable.const none)
  refine h.of_eq fun s => ?_
  simp only [decision]
  by_cases h : rho2 s.i < s.f <;> simp [h]


theorem computable_update : Computable₂ update := by
  have hS := Computable.fst (α := St) (β := Fin 2)
  have hd := Primrec.fin_val.to_comp.comp (Computable.snd (α := St) (β := Fin 2))
  have ht := Computable.fst.comp hS
  have hf := Computable.fst.comp (Computable.snd.comp hS)
  have hi := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hS))
  have hD := Computable.fst.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hS)))
  have hw := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp hS))))
  have hl := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp hS))))
  have hr := primrec_rho2.to_comp.comp hi
  have hdec := computable_decision.comp hS
  -- bet branch, over `(a, h)`
  have hA := Computable.fst (α := St × Fin 2) (β := ℕ)
  have hH := Computable.snd (α := St × Fin 2) (β := ℕ)
  have heq := Primrec.eq.decide.to_comp.comp (hd.comp hA) hH
  have hset := Primrec.list_set.to_comp.comp (hD.comp hA) ((hr.comp hA).pair (hd.comp hA))
  have hw' := Computable.cond heq (Primrec.succ.to_comp.comp (hw.comp hA)) (hw.comp hA)
  have hl' := Computable.cond heq (hl.comp hA) (Primrec.succ.to_comp.comp (hl.comp hA))
  have hsome := (Primrec.succ.to_comp.comp (ht.comp hA)).pair ((hf.comp hA).pair
    ((hf.comp hA).pair (hset.pair (hw'.pair hl'))))
  -- frontier branches
  have hc := Primrec.eq.decide.to_comp.comp hf hr
  have happ2 := Computable.list_append.comp hD (Computable.list_cons.comp (Computable.const 0)
      (Computable.list_cons.comp hd (Computable.const [])))
  have happ1 := Computable.list_concat.comp hD hd
  have hb1 := (Primrec.succ.to_comp.comp ht).pair
    ((Primrec.nat_add.to_comp.comp hf (Computable.const 2)).pair
      (hi.pair (happ2.pair (hw.pair hl))))
  have hb2 := (Primrec.succ.to_comp.comp ht).pair
    ((Primrec.succ.to_comp.comp hf).pair (hi.pair (happ1.pair (hw.pair hl))))
  have hnone := Computable.cond hc hb1 hb2
  have h := Computable.option_casesOn hdec hnone hsome.to₂
  refine h.of_eq fun a => ?_
  rcases a with ⟨s, d⟩
  simp only [update]
  cases hds : decision s with
  | none =>
    simp only
    by_cases hfr : s.f = rho2 s.i <;> simp [hfr]
  | some h =>
    simp only
    by_cases hdh : (d : ℕ) = h <;> simp [hdh]

theorem computable_stateOf : Computable stateOf :=
  Klr.computable_list_foldl update computable_update init

theorem computable_queryOf : Computable queryOf := by
  have hi := Computable.fst.comp
    (Computable.snd.comp (Computable.snd (α := ℕ) (β := ℕ × ℕ × List ℕ × ℕ × ℕ)))
  have hf := Computable.fst.comp (Computable.snd (α := ℕ) (β := ℕ × ℕ × List ℕ × ℕ × ℕ))
  have hr := primrec_rho2.to_comp.comp hi
  have hc := Primrec.eq.decide.to_comp.comp hf hr
  have hnone := Computable.cond hc (Primrec.succ.to_comp.comp hf) hf
  have hsome := hr.comp (Computable.fst (α := St) (β := ℕ))
  have h := Computable.option_casesOn computable_decision hnone hsome.to₂
  refine h.of_eq fun s => ?_
  simp only [queryOf]
  cases decision s with
  | none =>
    simp only
    by_cases hfr : s.f = rho2 s.i <;> simp [hfr]
  | some _ => rfl

/-! ### Basic facts -/

theorem stateOf_nil : stateOf [] = init := rfl

theorem stateOf_append (v : List (Fin 2)) (d : Fin 2) :
    stateOf (v ++ [d]) = update (stateOf v) d := by
  simp [stateOf, List.foldl_append]

theorem rho_lt_of_decision {s : St} {h : ℕ} (hd : decision s = some h) : rho2 s.i < s.f := by
  unfold decision at hd
  split_ifs at hd with h1
  · exact h1

theorem pick2_lt {b : Bool × Bool} {h : ℕ} (hp : pick2 b = some h) : h < 2 := by
  rcases b with ⟨_ | _, _ | _⟩ <;> simp [pick2] at hp <;> omega

theorem verdict_lt {c : Data} {D : List ℕ} {f β h : ℕ} (hv : verdict c D f β = some h) : h < 2 := by
  unfold verdict at hv
  split_ifs at hv
  exact pick2_lt hv

theorem candidate_lt {t i f : ℕ} {D : List ℕ} {m h : ℕ} (hc : candidate t i f D m = some h) :
    h < 2 := by
  unfold candidate at hc
  cases hcode : codeAt t m with
  | none => simp [hcode] at hc
  | some c =>
    simp only [hcode] at hc
    split_ifs at hc
    exact verdict_lt hc

theorem searchUpTo_lt {t i f : ℕ} {D : List ℕ} {n h : ℕ} (hs : searchUpTo t i f D n = some h) :
    h < 2 := by
  induction n generalizing h with
  | zero => simp [searchUpTo] at hs
  | succ n ih =>
    simp only [searchUpTo] at hs
    cases hprev : searchUpTo t i f D n with
    | none =>
      rw [hprev] at hs
      exact candidate_lt hs
    | some h' =>
      rw [hprev] at hs
      simp only [firstSome, Option.some.injEq] at hs
      exact hs ▸ ih hprev

theorem decision_lt {s : St} {h : ℕ} (hd : decision s = some h) : h < 2 := by
  unfold decision at hd
  split_ifs at hd
  exact searchUpTo_lt hd

/-! ### Freshness -/

/-- The frontier and blind spot after one step. -/
theorem update_f_i (s : St) (d : Fin 2) :
    ((∃ h, decision s = some h) ∧ (update s d).f = s.f ∧ (update s d).i = s.f) ∨
      (decision s = none ∧ s.f = rho2 s.i ∧ (update s d).f = s.f + 2 ∧ (update s d).i = s.i) ∨
      (decision s = none ∧ s.f ≠ rho2 s.i ∧ (update s d).f = s.f + 1 ∧ (update s d).i = s.i) := by
  cases hds : decision s with
  | some h =>
    left
    refine ⟨⟨h, rfl⟩, ?_, ?_⟩ <;> simp [update, hds]
  | none =>
    by_cases hfr : s.f = rho2 s.i
    · right; left
      refine ⟨rfl, hfr, ?_, ?_⟩ <;> simp [update, hds, hfr]
    · right; right
      refine ⟨rfl, hfr, ?_, ?_⟩ <;> simp [update, hds, hfr]

theorem queryOf_cases (s : St) :
    ((∃ h, decision s = some h) ∧ queryOf s = rho2 s.i) ∨
      (decision s = none ∧ s.f = rho2 s.i ∧ queryOf s = s.f + 1) ∨
      (decision s = none ∧ s.f ≠ rho2 s.i ∧ queryOf s = s.f) := by
  cases hds : decision s with
  | some h =>
    left
    exact ⟨⟨h, rfl⟩, by simp [queryOf, hds]⟩
  | none =>
    by_cases hfr : s.f = rho2 s.i
    · right; left
      exact ⟨rfl, hfr, by simp [queryOf, hds, hfr]⟩
    · right; right
      exact ⟨rfl, hfr, by simp [queryOf, hds, hfr]⟩

/-- Every position read before history `v` lies below the frontier and is not the blind spot. -/
theorem queried_lt (v : List (Fin 2)) :
    ∀ n < v.length, queryOf (stateOf (v.take n)) < (stateOf v).f ∧
      queryOf (stateOf (v.take n)) ≠ rho2 (stateOf v).i := by
  induction v using List.reverseRecOn with
  | nil => intro n hn; simp at hn
  | append_singleton u d ih =>
    intro n hn
    rw [stateOf_append]
    simp only [List.length_append, List.length_singleton] at hn
    set s := stateOf u with hs
    have key : ∀ p, (p < s.f ∧ p ≠ rho2 s.i) → p < (update s d).f ∧ p ≠ rho2 (update s d).i := by
      intro p ⟨hp1, hp2⟩
      rcases update_f_i s d with ⟨_, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
      · rw [h1, h2]
        exact ⟨hp1, by have := le_rho2 s.f; omega⟩
      · rw [h1, h2]; exact ⟨by omega, hp2⟩
      · rw [h1, h2]; exact ⟨by omega, hp2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
    · rw [List.take_append_of_le_length hlt.le]
      exact key _ (ih n hlt)
    · subst heq
      rw [List.take_append_of_le_length le_rfl, List.take_length]
      rcases queryOf_cases s with ⟨⟨h, hd⟩, hq⟩ | ⟨hd, hfr, hq⟩ | ⟨hd, hfr, hq⟩
      · have hlt := rho_lt_of_decision hd
        rcases update_f_i s d with ⟨_, h1, h2⟩ | ⟨hd', _, _, _⟩ | ⟨hd', _, _, _⟩
        · rw [hq, h1, h2]
          exact ⟨hlt, by have := le_rho2 s.f; omega⟩
        · rw [hd] at hd'; cases hd'
        · rw [hd] at hd'; cases hd'
      · rcases update_f_i s d with ⟨⟨h, hd'⟩, _, _⟩ | ⟨_, _, h1, h2⟩ | ⟨_, hfr', _, _⟩
        · rw [hd] at hd'; cases hd'
        · rw [hq, h1, h2]; exact ⟨by omega, by omega⟩
        · exact absurd hfr hfr'
      · rcases update_f_i s d with ⟨⟨h, hd'⟩, _, _⟩ | ⟨_, hfr', _, _⟩ | ⟨_, _, h1, h2⟩
        · rw [hd] at hd'; cases hd'
        · exact absurd hfr' hfr
        · rw [hq, h1, h2]; exact ⟨by omega, hfr⟩

theorem query_fresh (v : List (Fin 2)) (n : ℕ) (hn : n < v.length) :
    queryOf (stateOf (v.take n)) ≠ queryOf (stateOf v) := by
  obtain ⟨h1, h2⟩ := queried_lt v n hn
  intro heq
  rw [heq] at h1 h2
  rcases queryOf_cases (stateOf v) with ⟨_, hq⟩ | ⟨_, _, hq⟩ | ⟨_, _, hq⟩
  · exact h2 hq
  · rw [hq] at h1; omega
  · rw [hq] at h1; omega

/-- The attacker's scan rule. -/
def scan : General.ScanRule 2 where
  query v := queryOf (stateOf v)
  computable_query := computable_queryOf.comp computable_stateOf
  fresh v n hn := query_fresh v n hn

/-! ### Capital -/

/-- The capital as a rational: `(3/2)^wins (1/2)^losses`. -/
def capQ (s : St) : ℚ := (3 : ℚ) ^ s.wins / 2 ^ (s.wins + s.losses)

theorem computable_capQ : Computable capQ := by
  have hw : Computable St.wins :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.snd)))
  have hl : Computable St.losses :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.snd)))
  have h := Klr.RationalComputability.primrec_rat_div.to_comp.comp
    ((computable_natPow_rat 3).comp hw)
    ((computable_natPow_rat 2).comp (Primrec.nat_add.to_comp.comp hw hl))
  exact h.of_eq fun s => by simp [capQ]

theorem capital_fair (v : List (Fin 2)) :
    ∑ d : Fin 2, (capQ (stateOf (v ++ [d])) : ℝ) = 2 * (capQ (stateOf v) : ℝ) := by
  simp only [stateOf_append]
  set s := stateOf v
  unfold update
  cases hds : decision s with
  | none =>
    simp only
    by_cases hfr : s.f = rho2 s.i
    · simp [hfr, capQ, St.wins, St.losses]
    · simp [hfr, capQ, St.wins, St.losses]
  | some h =>
    have h3 := decision_lt hds
    simp only [Fin.sum_univ_two, capQ, St.wins, St.losses]
    interval_cases h <;> simp [pow_succ, add_assoc] <;> ring

/-- The attacker's capital process. -/
def capital : General.CapitalProcess 2 where
  value v := (capQ (stateOf v) : ℝ)
  initial := by simp [stateOf_nil, init, capQ, St.wins, St.losses]
  nonneg v := by simp only [capQ]; positivity
  fair v := by exact_mod_cast capital_fair v

/-- **The attacker.** -/
def attacker : General.Strategy 2 where
  scan := scan
  capital := capital
  computable_capital := ⟨fun v _ => capQ (stateOf v),
    Klr.RationalComputability.primrec_rat_numDen.to_comp.comp
      (computable_capQ.comp (computable_stateOf.comp Computable.fst)), fun v n => by
        simp [capital]⟩

end KLIndep.Attack32
