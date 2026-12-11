module

public import KLIndep.Gen4.Attack
public import KLBase.Audit
public import Klr.ComputableRational

/-!
# The base-`q` attacker as a strategy

Computability of the attacker's scan and capital, freshness of its queries (the positions read
before a history are exactly the positions below the frontier other than the blind spot), and
fairness of its capital process. A right bet multiplies the capital by `(q + 1) / 2`, a wrong bet
by `1 / 2`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.Gen4

open KLBase KLGen KLGen.AffineCode

variable (q b 𝔭 : ℕ)

theorem computable_prog : Computable prog :=
  Computable.option_getD (Computable.decode (α := List Bool)) (Computable.const ([] : List Bool))

theorem computable_codeAt : Computable₂ codeAt := by
  have hp : Computable (fun a : ℕ × ℕ => prog a.2) := computable_prog.comp Computable.snd
  have hc := Klr.AffineDescription.computable_programCode.comp hp
  have hi := Klr.AffineDescription.computable_programInput.comp hp
  have he := (Nat.Partrec.Code.primrec_evaln.to_comp).comp ((Computable.fst.pair hc).pair hi)
  have hd : Computable₂ (fun (_ : ℕ × ℕ) (n : ℕ) => AffineDescription.decodeOutput n) :=
    (AffineDescription.computable_decodeOutput.comp Computable.snd).to₂
  have h := Computable.option_map he hd
  exact h.of_eq fun a => rfl

theorem computable_colNonzero : Computable₂ (colNonzero 𝔭) := by
  have hr := computable_rows.comp (Computable.fst.comp (Computable.fst (α := Data × ℕ) (β := ℕ)))
  have h2 := hr.pair ((Computable.snd (α := Data × ℕ) (β := ℕ)).pair
    (Computable.snd.comp (Computable.fst (α := Data × ℕ) (β := ℕ))))
  have he := computable_entry.comp h2
  have hm := Primrec.nat_mod.to_comp.comp he (Computable.const 𝔭)
  have hd := Primrec.eq.decide.to_comp.comp hm (Computable.const 0)
  have hp : Computable₂ (fun (a : Data × ℕ) (r : ℕ) => decide (entry (rows a.1) r a.2 % 𝔭 = 0)) :=
    hd.of_eq fun _ => rfl
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := Data × ℕ)).pair (computable_rank.comp Computable.fst))
  have hn := Primrec.not.to_comp.comp hb
  exact hn.of_eq fun a => rfl

theorem computable_isPoint : Computable₂ (isPoint q b) := by
  have h1 := Primrec.nat_le.decide.to_comp.comp
    (Computable.fst.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ)))
    (Computable.snd (α := ℕ × ℕ) (β := ℕ))
  have h2 := Primrec.eq.decide.to_comp.comp
    ((computable_apos q b).comp (Computable.snd (α := ℕ × ℕ) (β := ℕ)))
    (Computable.snd.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ)))
  have h3 := Primrec.not.to_comp.comp (Primrec.and.to_comp.comp h1 h2)
  have hp : Computable₂
      (fun (a : ℕ × ℕ) (m : ℕ) => !(decide (a.1 ≤ m) && decide (apos q b m = a.2))) :=
    h3.of_eq fun _ => rfl
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := ℕ × ℕ)).pair (Primrec.succ.to_comp.comp Computable.snd))
  have hn := Primrec.not.to_comp.comp hb
  exact hn.of_eq fun a => rfl

theorem computable_eligible :
    Computable (fun a : Data × ℕ × ℕ => eligible q b 𝔭 a.1 a.2.1 a.2.2) := by
  have hc := Computable.fst (α := Data) (β := ℕ × ℕ)
  have hl := Computable.fst.comp (Computable.snd (α := Data) (β := ℕ × ℕ))
  have hi := Computable.snd.comp (Computable.snd (α := Data) (β := ℕ × ℕ))
  have hv := (computable_valid (𝔭 := 𝔭)).comp hc
  have hsum := Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const (8 * Mq q b)) hl) hi) (Computable.const 10)
  have hr := Primrec.nat_le.decide.to_comp.comp hsum (computable_rank.comp hc)
  have hcn := (computable_colNonzero 𝔭).comp (hc.comp Computable.fst)
    (Computable.snd (α := Data × ℕ × ℕ) (β := ℕ))
  have hip := (computable_isPoint q b).comp (hi.comp Computable.fst)
    (Computable.snd (α := Data × ℕ × ℕ) (β := ℕ))
  have h3 := Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hcn) hip
  have hp : Computable₂
      (fun (a : Data × ℕ × ℕ) (j : ℕ) => !colNonzero 𝔭 a.1 j || isPoint q b a.2.2 j) :=
    h3.of_eq fun _ => rfl
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := Data × ℕ × ℕ)).pair (computable_width.comp hc))
  have h := Primrec.and.to_comp.comp hv (Primrec.and.to_comp.comp hr hb)
  exact h.of_eq fun _ => rfl

theorem computable_valq : Computable (valq q) := by
  have h := Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const q) (Primrec.fst (α := ℕ) (β := ℕ))) Primrec.snd
  exact Klr.computable_list_foldl (fun a d : ℕ => q * a + d) (h.to_comp.of_eq fun _ => rfl) 0

theorem primrec_digitsOf : Primrec₂ (digitsOf b) := by
  have h1 := Primrec.nat_sub.comp
    (Primrec.nat_sub.comp (Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ)))
      (Primrec.const 1)) Primrec.snd
  have h2 := primrec_pow.comp (Primrec.const b) h1
  have h3 := Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) h2)
      (Primrec.const b)
  have hg : Primrec₂ (fun (a : ℕ × ℕ) (j : ℕ) => a.2 / b ^ (a.1 - 1 - j) % b) :=
    h3.of_eq fun _ => rfl
  have h := Primrec.list_map (Primrec.list_range.comp (Primrec.fst (α := ℕ) (β := ℕ))) hg
  exact h.of_eq fun _ => rfl

theorem computable_lowB :
    Computable (fun a : List ℕ × ℕ × ℕ => lowB q b a.1 a.2.1 a.2.2) := by
  have hv := (computable_valq q).comp (Computable.fst (α := List ℕ) (β := ℕ × ℕ))
  have hw := Computable.snd.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ))
  have hf := Computable.fst.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ))
  have h2 := primrec_pow.to_comp.comp (Computable.const b) hw
  have h3 := primrec_pow.to_comp.comp (Computable.const q) hf
  have h := Primrec.nat_div.to_comp.comp (Primrec.nat_mul.to_comp.comp h2 hv) h3
  exact h.of_eq fun _ => rfl

theorem computable_decided :
    Computable (fun a : List ℕ × ℕ × ℕ => decided q b a.1 a.2.1 a.2.2) := by
  have hv := (computable_valq q).comp (Computable.fst (α := List ℕ) (β := ℕ × ℕ))
  have hw := Computable.snd.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ))
  have hf := Computable.fst.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ))
  have lhs := Primrec.nat_mul.to_comp.comp (primrec_pow.to_comp.comp (Computable.const b) hw)
    (Primrec.succ.to_comp.comp hv)
  have rhs := Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp (computable_lowB q b))
    (primrec_pow.to_comp.comp (Computable.const q) hf)
  have h := Primrec.nat_le.decide.to_comp.comp lhs rhs
  exact h.of_eq fun _ => rfl

theorem computable_sat [Fact 𝔭.Prime] :
    Computable (fun a : Data × List ℕ × ℕ => sat q b 𝔭 a.1 a.2.1 a.2.2) := by
  have hc := Computable.fst (α := Data) (β := List ℕ × ℕ)
  have hw := computable_width.comp hc
  have hD := Computable.fst.comp (Computable.snd (α := Data) (β := List ℕ × ℕ))
  have hf := Computable.snd.comp (Computable.snd (α := Data) (β := List ℕ × ℕ))
  have hl := (computable_lowB q b).comp (hD.pair (hf.pair hw))
  have hb := (primrec_digitsOf b).to_comp.comp hw hl
  have hm := (SparseSearch.computable_mapsTo (𝔭 := 𝔭)).comp
    (hc.pair (hb.pair (computable_syndrome.comp hc)))
  exact hm.of_eq fun _ => rfl

theorem countLast_eq_rec (p : ℕ → Bool) (n : ℕ) :
    (Nat.rec (0, 0) (fun y IH => if p y then (IH.1 + 1, y) else IH) n : ℕ × ℕ) =
      countLast p n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [countLast, ← ih]

theorem computable_countLast {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) : Computable (fun a : α × ℕ => countLast (p a.1) a.2) := by
  have hA := Computable.fst (α := α × ℕ) (β := ℕ × (ℕ × ℕ))
  have hB := Computable.snd (α := α × ℕ) (β := ℕ × (ℕ × ℕ))
  have hc := hp.comp (Computable.fst.comp hA) (Computable.fst.comp hB)
  have hthen := (Primrec.succ.to_comp.comp (Computable.fst.comp (Computable.snd.comp hB))).pair
    (Computable.fst.comp hB)
  have hstep := Computable.cond hc hthen (Computable.snd.comp hB)
  have hstep' : Computable₂ (fun (a : α × ℕ) (r : ℕ × (ℕ × ℕ)) =>
      if p a.1 r.1 then (r.2.1 + 1, r.1) else r.2) := by
    refine hstep.of_eq fun x => ?_
    by_cases h : p x.1.1 x.2.1 <;> simp [h]
  have h := Computable.nat_rec (Computable.snd (α := α) (β := ℕ)) (Computable.const (0, 0)) hstep'
  refine h.of_eq fun a => ?_
  exact countLast_eq_rec (p a.1) a.2

theorem computable_unique {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) : Computable (fun a : α × ℕ => unique (p a.1) a.2) := by
  have hc := computable_countLast hp
  have hcond := Primrec.eq.decide.to_comp.comp (Computable.fst.comp hc) (Computable.const 1)
  have h := Computable.cond hcond (Computable.option_some.comp (Computable.snd.comp hc))
    (Computable.const none)
  refine h.of_eq fun a => ?_
  unfold unique
  by_cases h1 : (countLast (p a.1) a.2).1 = 1 <;> simp [h1]

theorem computable_verdict [Fact 𝔭.Prime] :
    Computable (fun a : Data × List ℕ × ℕ × ℕ => verdict q b 𝔭 a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  let α := Data × List ℕ × ℕ × ℕ
  have hc := Computable.fst (α := Data) (β := List ℕ × ℕ × ℕ)
  have hD := Computable.fst.comp (Computable.snd (α := Data) (β := List ℕ × ℕ × ℕ))
  have hf := Computable.fst.comp
    (Computable.snd.comp (Computable.snd (α := Data) (β := List ℕ × ℕ × ℕ)))
  have hβ := Computable.snd.comp
    (Computable.snd.comp (Computable.snd (α := Data) (β := List ℕ × ℕ × ℕ)))
  have hset : Computable₂ (fun (a : α) (h : ℕ) => a.2.1.set a.2.2.2 h) :=
    (Primrec.list_set.to_comp.comp (hD.comp Computable.fst)
      ((hβ.comp Computable.fst).pair Computable.snd)).to₂
  have hdec : Computable₂ (fun (a : α) (h : ℕ) =>
      decided q b (a.2.1.set a.2.2.2 h) a.2.2.1 (width a.1)) := by
    have := (computable_decided q b).comp (hset.pair ((hf.comp Computable.fst).pair
      (computable_width.comp (hc.comp Computable.fst))))
    exact this.of_eq fun _ => rfl
  have hsat : Computable₂ (fun (a : α) (h : ℕ) => sat q b 𝔭 a.1 (a.2.1.set a.2.2.2 h) a.2.2.1) := by
    have := (computable_sat q b 𝔭).comp ((hc.comp Computable.fst).pair
      (hset.pair (hf.comp Computable.fst)))
    exact this.of_eq fun _ => rfl
  have hall := (Klr.EffectiveScan.computable_boundedAll hdec).comp
    ((Computable.id (α := α)).pair (Computable.const q))
  have huniq := (computable_unique hsat).comp ((Computable.id (α := α)).pair (Computable.const q))
  have h := Computable.cond hall huniq (Computable.const none)
  refine h.of_eq fun a => ?_
  simp only [verdict, id]
  cases Klr.EffectiveScan.boundedAll (fun h => decided q b (a.2.1.set a.2.2.2 h) a.2.2.1
    (width a.1)) q <;> rfl

theorem computable_candidateT [Fact 𝔭.Prime] :
    Computable (fun a : (ℕ × ℕ × ℕ × List ℕ) × ℕ =>
      candidate q b 𝔭 a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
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
  have he := (computable_eligible q b 𝔭).comp (hS.pair
      ((Computable.list_length.comp (computable_prog.comp (hm.comp hF))).pair (hi.comp hF)))
  have hv := (computable_verdict q b 𝔭).comp (hS.pair ((hD.comp hF).pair
      ((hf.comp hF).pair ((primrec_rho q b).to_comp.comp (hi.comp hF)))))
  have hc := Computable.cond he hv (Computable.const none)
  have hsome : Computable₂ (fun (a : (ℕ × ℕ × ℕ × List ℕ) × ℕ) (c : Data) =>
      cond (eligible q b 𝔭 c (prog a.2).length a.1.2.1)
        (verdict q b 𝔭 c a.1.2.2.2 a.1.2.2.1 (rho q b a.1.2.1)) none) := hc.of_eq fun _ => rfl
  have h := Computable.option_casesOn hcode (Computable.const none) hsome
  refine h.of_eq fun a => ?_
  simp only [candidate]
  cases codeAt a.1.1 a.2 with
  | none => rfl
  | some c =>
    simp only
    cases eligible q b 𝔭 c (prog a.2).length a.1.2.1 <;> rfl

theorem computable_firstSome : Computable₂ firstSome := by
  have h := Computable.option_casesOn (Computable.fst (α := Option ℕ) (β := Option ℕ))
    (Computable.snd (α := Option ℕ) (β := Option ℕ))
    (Computable.option_some.comp (Computable.snd (α := Option ℕ × Option ℕ) (β := ℕ))).to₂
  refine h.of_eq fun a => ?_
  rcases a with ⟨_ | h, o⟩ <;> rfl

theorem searchUpTo_eq_rec (t i f : ℕ) (D : List ℕ) (n : ℕ) :
    (Nat.rec none (fun y IH => firstSome IH (candidate q b 𝔭 t i f D y)) n : Option ℕ) =
      searchUpTo q b 𝔭 t i f D n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [searchUpTo, ← ih]

theorem computable_search [Fact 𝔭.Prime] :
    Computable (fun a : ℕ × ℕ × ℕ × List ℕ => search q b 𝔭 a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hA := Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ × Option ℕ)
  have hB := Computable.snd (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ × Option ℕ)
  have h1 := (computable_candidateT q b 𝔭).comp (hA.pair (Computable.fst.comp hB))
  have h2 := computable_firstSome.comp (Computable.snd.comp hB) h1
  have hstep : Computable₂ (fun (a : ℕ × ℕ × ℕ × List ℕ) (p : ℕ × Option ℕ) =>
      firstSome p.2 (candidate q b 𝔭 a.1 a.2.1 a.2.2.1 a.2.2.2 p.1)) := h2.of_eq fun _ => rfl
  have h := Computable.nat_rec (Computable.fst (α := ℕ) (β := ℕ × ℕ × List ℕ))
    (Computable.const none) hstep
  refine h.of_eq fun a => ?_
  exact searchUpTo_eq_rec q b 𝔭 a.1 a.2.1 a.2.2.1 a.2.2.2 a.1

theorem computable_decision [Fact 𝔭.Prime] : Computable (decision q b 𝔭) := by
  have hi : Computable St.i := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hf : Computable St.f := Computable.fst.comp Computable.snd
  have ht : Computable St.t := Computable.fst
  have hD : Computable St.D :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hc := Primrec.nat_lt.decide.to_comp.comp ((primrec_rho q b).to_comp.comp hi) hf
  have hs := (computable_search q b 𝔭).comp (ht.pair (hi.pair (hf.pair hD)))
  have h := Computable.cond hc hs (Computable.const none)
  refine h.of_eq fun s => ?_
  simp only [decision]
  by_cases h : rho q b s.i < s.f <;> simp [h]

theorem computable_update [Fact 𝔭.Prime] : Computable₂ (update q b 𝔭) := by
  have hS := Computable.fst (α := St) (β := Fin q)
  have hd := Primrec.fin_val.to_comp.comp (Computable.snd (α := St) (β := Fin q))
  have ht := Computable.fst.comp hS
  have hf := Computable.fst.comp (Computable.snd.comp hS)
  have hi := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hS))
  have hD := Computable.fst.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hS)))
  have hw := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp hS))))
  have hl := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      (Computable.snd.comp hS))))
  have hr := (primrec_rho q b).to_comp.comp hi
  have hdec := (computable_decision q b 𝔭).comp hS
  -- bet branch, over `(a, h)`
  have hA := Computable.fst (α := St × Fin q) (β := ℕ)
  have hH := Computable.snd (α := St × Fin q) (β := ℕ)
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
  cases hds : decision q b 𝔭 s with
  | none =>
    simp only
    by_cases hfr : s.f = rho q b s.i <;> simp [hfr]
  | some h =>
    simp only
    by_cases hdh : (d : ℕ) = h <;> simp [hdh]

theorem computable_stateOf [Fact 𝔭.Prime] : Computable (stateOf q b 𝔭) :=
  Klr.computable_list_foldl (update q b 𝔭) (computable_update q b 𝔭) init

theorem computable_queryOf [Fact 𝔭.Prime] : Computable (queryOf q b 𝔭) := by
  have hi := Computable.fst.comp
    (Computable.snd.comp (Computable.snd (α := ℕ) (β := ℕ × ℕ × List ℕ × ℕ × ℕ)))
  have hf := Computable.fst.comp (Computable.snd (α := ℕ) (β := ℕ × ℕ × List ℕ × ℕ × ℕ))
  have hr := (primrec_rho q b).to_comp.comp hi
  have hc := Primrec.eq.decide.to_comp.comp hf hr
  have hnone := Computable.cond hc (Primrec.succ.to_comp.comp hf) hf
  have hsome := hr.comp (Computable.fst (α := St) (β := ℕ))
  have h := Computable.option_casesOn (computable_decision q b 𝔭) hnone hsome.to₂
  refine h.of_eq fun s => ?_
  simp only [queryOf]
  cases decision q b 𝔭 s with
  | none =>
    simp only
    by_cases hfr : s.f = rho q b s.i <;> simp [hfr]
  | some _ => rfl

/-! ### Basic facts -/

theorem stateOf_nil : stateOf q b 𝔭 [] = init := rfl

theorem stateOf_append (v : List (Fin q)) (d : Fin q) :
    stateOf q b 𝔭 (v ++ [d]) = update q b 𝔭 (stateOf q b 𝔭 v) d := by
  simp [stateOf, List.foldl_append]

variable {q b 𝔭}

theorem rho_lt_of_decision {s : St} {h : ℕ} (hd : decision q b 𝔭 s = some h) :
    rho q b s.i < s.f := by
  unfold decision at hd
  split_ifs at hd with h1
  · exact h1

theorem verdict_lt {c : Data} {D : List ℕ} {f β h : ℕ} (hv : verdict q b 𝔭 c D f β = some h) :
    h < q := by
  unfold verdict at hv
  split_ifs at hv
  exact (unique_spec hv).1

theorem candidate_lt {t i f : ℕ} {D : List ℕ} {m h : ℕ}
    (hc : candidate q b 𝔭 t i f D m = some h) : h < q := by
  unfold candidate at hc
  cases hcode : codeAt t m with
  | none => simp [hcode] at hc
  | some c =>
    simp only [hcode] at hc
    split_ifs at hc
    exact verdict_lt hc

theorem searchUpTo_lt {t i f : ℕ} {D : List ℕ} {n h : ℕ}
    (hs : searchUpTo q b 𝔭 t i f D n = some h) : h < q := by
  induction n generalizing h with
  | zero => simp [searchUpTo] at hs
  | succ n ih =>
    simp only [searchUpTo] at hs
    cases hprev : searchUpTo q b 𝔭 t i f D n with
    | none =>
      rw [hprev] at hs
      exact candidate_lt hs
    | some h' =>
      rw [hprev] at hs
      simp only [firstSome, Option.some.injEq] at hs
      exact hs ▸ ih hprev

theorem decision_lt {s : St} {h : ℕ} (hd : decision q b 𝔭 s = some h) : h < q := by
  unfold decision at hd
  split_ifs at hd
  exact searchUpTo_lt hd

/-! ### Freshness -/

/-- The frontier and blind spot after one step. -/
theorem update_f_i (s : St) (d : Fin q) :
    ((∃ h, decision q b 𝔭 s = some h) ∧ (update q b 𝔭 s d).f = s.f ∧
        (update q b 𝔭 s d).i = s.f) ∨
      (decision q b 𝔭 s = none ∧ s.f = rho q b s.i ∧ (update q b 𝔭 s d).f = s.f + 2 ∧
        (update q b 𝔭 s d).i = s.i) ∨
      (decision q b 𝔭 s = none ∧ s.f ≠ rho q b s.i ∧ (update q b 𝔭 s d).f = s.f + 1 ∧
        (update q b 𝔭 s d).i = s.i) := by
  cases hds : decision q b 𝔭 s with
  | some h =>
    left
    refine ⟨⟨h, rfl⟩, ?_, ?_⟩ <;> simp [update, hds]
  | none =>
    by_cases hfr : s.f = rho q b s.i
    · right; left
      refine ⟨rfl, hfr, ?_, ?_⟩ <;> simp [update, hds, hfr]
    · right; right
      refine ⟨rfl, hfr, ?_, ?_⟩ <;> simp [update, hds, hfr]

theorem queryOf_cases (s : St) :
    ((∃ h, decision q b 𝔭 s = some h) ∧ queryOf q b 𝔭 s = rho q b s.i) ∨
      (decision q b 𝔭 s = none ∧ s.f = rho q b s.i ∧ queryOf q b 𝔭 s = s.f + 1) ∨
      (decision q b 𝔭 s = none ∧ s.f ≠ rho q b s.i ∧ queryOf q b 𝔭 s = s.f) := by
  cases hds : decision q b 𝔭 s with
  | some h =>
    left
    exact ⟨⟨h, rfl⟩, by simp [queryOf, hds]⟩
  | none =>
    by_cases hfr : s.f = rho q b s.i
    · right; left
      exact ⟨rfl, hfr, by simp [queryOf, hds, hfr]⟩
    · right; right
      exact ⟨rfl, hfr, by simp [queryOf, hds, hfr]⟩

variable (H : Good q b)
include H

/-- Every position read before history `v` lies below the frontier and is not the blind spot. -/
theorem queried_lt (v : List (Fin q)) :
    ∀ n < v.length, queryOf q b 𝔭 (stateOf q b 𝔭 (v.take n)) < (stateOf q b 𝔭 v).f ∧
      queryOf q b 𝔭 (stateOf q b 𝔭 (v.take n)) ≠ rho q b (stateOf q b 𝔭 v).i := by
  induction v using List.reverseRecOn with
  | nil => intro n hn; simp at hn
  | append_singleton u d ih =>
    intro n hn
    rw [stateOf_append]
    simp only [List.length_append, List.length_singleton] at hn
    set s := stateOf q b 𝔭 u with hs
    have key : ∀ p, (p < s.f ∧ p ≠ rho q b s.i) →
        p < (update q b 𝔭 s d).f ∧ p ≠ rho q b (update q b 𝔭 s d).i := by
      intro p ⟨hp1, hp2⟩
      rcases update_f_i s d with ⟨_, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
      · rw [h1, h2]
        exact ⟨hp1, by have := le_rho H s.f; omega⟩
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
          exact ⟨hlt, by have := le_rho H s.f; omega⟩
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

theorem query_fresh (v : List (Fin q)) (n : ℕ) (hn : n < v.length) :
    queryOf q b 𝔭 (stateOf q b 𝔭 (v.take n)) ≠ queryOf q b 𝔭 (stateOf q b 𝔭 v) := by
  obtain ⟨h1, h2⟩ := queried_lt H v n hn
  intro heq
  rw [heq] at h1 h2
  rcases queryOf_cases (stateOf q b 𝔭 v) with ⟨_, hq⟩ | ⟨_, _, hq⟩ | ⟨_, _, hq⟩
  · exact h2 hq
  · rw [hq] at h1; omega
  · rw [hq] at h1; omega

omit H

variable (q b 𝔭) in
/-- The attacker's scan rule. -/
def scan [Fact 𝔭.Prime] (H : Good q b) : General.ScanRule q where
  query v := queryOf q b 𝔭 (stateOf q b 𝔭 v)
  computable_query := (computable_queryOf q b 𝔭).comp (computable_stateOf q b 𝔭)
  fresh v n hn := query_fresh H v n hn

/-! ### Capital -/

variable (q) in
/-- The capital as a rational: `((q + 1) / 2)^wins / 2^losses`. -/
def capQ (s : St) : ℚ := ((q : ℚ) + 1) ^ s.wins / 2 ^ (s.wins + s.losses)

theorem computable_capQ : Computable (capQ q) := by
  have hw : Computable St.wins :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.snd)))
  have hl : Computable St.losses :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
      Computable.snd)))
  have h := Klr.RationalComputability.primrec_rat_div.to_comp.comp
    ((computable_natPow_rat (q + 1)).comp hw)
    ((computable_natPow_rat 2).comp (Primrec.nat_add.to_comp.comp hw hl))
  exact h.of_eq fun s => by simp [capQ]

theorem sum_fin_ite {h : ℕ} (hh : h < q) (A B : ℝ) :
    ∑ d : Fin q, (if (d : ℕ) = h then A else B) = A + ((q : ℝ) - 1) * B := by
  classical
  rw [Finset.sum_ite]
  have h1 : Finset.univ.filter (fun d : Fin q => (d : ℕ) = h) = {⟨h, hh⟩} := by
    ext d
    simp [Fin.ext_iff]
  have h2 : (Finset.univ.filter (fun d : Fin q => ¬(d : ℕ) = h)).card = q - 1 := by
    rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), h1]
    simp
  rw [h1, Finset.sum_singleton, Finset.sum_const, h2, nsmul_eq_mul, Nat.cast_sub (by omega)]
  simp

theorem capital_fair (v : List (Fin q)) :
    ∑ d : Fin q, (capQ q (stateOf q b 𝔭 (v ++ [d])) : ℝ) =
      q * (capQ q (stateOf q b 𝔭 v) : ℝ) := by
  simp only [stateOf_append]
  set s := stateOf q b 𝔭 v
  unfold update
  cases hds : decision q b 𝔭 s with
  | none =>
    simp only
    by_cases hfr : s.f = rho q b s.i
    · simp [hfr, capQ, St.wins, St.losses]
    · simp [hfr, capQ, St.wins, St.losses]
  | some h =>
    have hq := decision_lt hds
    simp only
    have hterm : ∀ d : Fin q, (capQ q (s.t + 1, s.f, s.f, s.D.set (rho q b s.i) d.val,
        if (d : ℕ) = h then s.wins + 1 else s.wins,
        if (d : ℕ) = h then s.losses else s.losses + 1) : ℝ) =
        if (d : ℕ) = h then ((q : ℝ) + 1) ^ (s.wins + 1) / 2 ^ (s.wins + s.losses + 1)
        else ((q : ℝ) + 1) ^ s.wins / 2 ^ (s.wins + s.losses + 1) := by
      intro d
      by_cases hd : (d : ℕ) = h
      · simp only [hd, ite_true, capQ, St.wins, St.losses]
        push_cast
        ring_nf
      · simp only [hd, ite_false, capQ, St.wins, St.losses]
        push_cast
        ring_nf
    rw [Finset.sum_congr rfl (fun d _ => hterm d), sum_fin_ite hq]
    simp only [capQ, St.wins, St.losses]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp
    ring

variable (q b 𝔭) in
/-- The attacker's capital process. -/
def capital : General.CapitalProcess q where
  value v := (capQ q (stateOf q b 𝔭 v) : ℝ)
  initial := by simp [stateOf_nil, init, capQ, St.wins, St.losses]
  nonneg v := by simp only [capQ]; positivity
  fair v := by exact_mod_cast capital_fair v

variable (q b 𝔭) in
/-- **The attacker.** -/
def attacker [Fact 𝔭.Prime] (H : Good q b) : General.Strategy q where
  scan := scan q b 𝔭 H
  capital := capital q b 𝔭
  computable_capital := ⟨fun v _ => capQ q (stateOf q b 𝔭 v),
    Klr.RationalComputability.primrec_rat_numDen.to_comp.comp
      (computable_capQ.comp ((computable_stateOf q b 𝔭).comp Computable.fst)), fun v n => by
        simp [capital]⟩

end KLIndep.Gen4
