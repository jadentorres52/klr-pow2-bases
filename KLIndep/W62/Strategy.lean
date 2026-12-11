module

public import KLIndep.W62.Attack
public import KLIndep.Gen4.AttackStrategy

/-!
# The binary attacker as a computable strategy

Computability of every test of the attacker, freshness of its queries (the positions read before
a history are non-blind positions below the frontier and blind spots of resolved windows below the
index), and fairness of its capital process (a right bet multiplies the capital by `3/2`, a wrong
bet by `1/2`).
-/

@[expose] public section

noncomputable section

namespace KLIndep.W62

open KLBase KLGen KLGen.AffineCode

/-! ### Computability -/

theorem computable_isPt : Computable₂ isPt := by
  have hb : Computable (fun x : ℕ × ℕ => bs x.1 - Nb x.1) :=
    (Primrec.nat_sub.comp (primrec_bs.comp Primrec.fst) (primrec_Nb.comp Primrec.fst)).to_comp
  have hd : Computable (fun x : ℕ × ℕ => x.2 - (bs x.1 - Nb x.1)) :=
    Primrec.nat_sub.to_comp.comp Computable.snd hb
  have hg : Computable (fun x : ℕ × ℕ => Gp x.1 + 1) :=
    Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 4))
  have hp : Computable (fun x : ℕ × ℕ => Pn x.1) :=
    Primrec.succ.to_comp.comp Computable.fst
  have h1 := Primrec.nat_le.decide.to_comp.comp hb Computable.snd
  have h2 := Primrec.eq.decide.to_comp.comp (Primrec.nat_mod.to_comp.comp hd hg)
    (Computable.const 0)
  have h3 := Primrec.nat_lt.decide.to_comp.comp (Primrec.nat_div.to_comp.comp hd hg) hp
  have h := Primrec.and.to_comp.comp h1 (Primrec.and.to_comp.comp h2 h3)
  have h' : Computable (fun x : ℕ × ℕ => isPt x.1 x.2) :=
    h.of_eq fun x => by simp only [isPt, Bool.decide_and]
  exact h'

theorem computable_countPt :
    Computable (fun s : ℕ => Gen4.countLast (fun k => isPt k s) (s + 1)) := by
  have hp : Computable₂ (fun (s k : ℕ) => isPt k s) :=
    (computable_isPt.comp Computable.snd Computable.fst).to₂
  have h := (Gen4.computable_countLast hp).comp
    ((Computable.id (α := ℕ)).pair (Primrec.succ.to_comp (α := ℕ)))
  exact h.of_eq fun _ => rfl

theorem computable_winOf : Computable winOf := Computable.snd.comp computable_countPt

theorem computable_isWinPt : Computable isWinPt :=
  Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) (Computable.fst.comp computable_countPt)

theorem computable_isBlind : Computable isBlind := by
  have hp : Computable₂ (fun (p k : ℕ) => decide (bs k = p)) :=
    (Primrec.eq.decide.to_comp.comp (primrec_bs.to_comp.comp Computable.snd) Computable.fst).to₂
  have hc := (Gen4.computable_countLast hp).comp
    ((Computable.id (α := ℕ)).pair (Primrec.succ.to_comp (α := ℕ)))
  exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0) (Computable.fst.comp hc)

variable (𝔭 : ℕ)

theorem computable_hasCol : Computable₂ (hasCol 𝔭) := by
  have hp : Computable₂ (fun (a : Data × ℕ) (s : ℕ) =>
      !(Gen4.colNonzero 𝔭 a.1 s && isWinPt s && decide (winOf s = a.2))) := by
    have h1 := (Gen4.computable_colNonzero 𝔭).comp (Computable.fst.comp Computable.fst)
      (Computable.snd (α := Data × ℕ) (β := ℕ))
    have h2 := computable_isWinPt.comp (Computable.snd (α := Data × ℕ) (β := ℕ))
    have h3 := Primrec.eq.decide.to_comp.comp (computable_winOf.comp Computable.snd)
      (Computable.snd.comp (Computable.fst (α := Data × ℕ) (β := ℕ)))
    exact (Primrec.not.to_comp.comp (Primrec.and.to_comp.comp
      (Primrec.and.to_comp.comp h1 h2) h3)).to₂
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := Data × ℕ)).pair (computable_width.comp Computable.fst))
  exact (Primrec.not.to_comp.comp hb).to₂

theorem computable_nWin : Computable (nWin 𝔭) := by
  have := (Gen4.computable_countLast (computable_hasCol 𝔭)).comp
    ((Computable.id (α := Data)).pair computable_width)
  exact Computable.fst.comp this

theorem computable_suppIn :
    Computable (fun a : ℕ × List ℕ × List ℕ => suppIn a.1 a.2.1 a.2.2) := by
  have hp : Computable₂ (fun (a : ℕ × List ℕ × List ℕ) (s : ℕ) =>
      decide (a.2.1.getD s 0 = 1) || decide (a.2.2.getD s 0 = 0)) := by
    have hA := Computable.fst (α := ℕ × List ℕ × List ℕ) (β := ℕ)
    have hs := Computable.snd (α := ℕ × List ℕ × List ℕ) (β := ℕ)
    have h1 := Primrec.eq.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
      (Computable.fst.comp (Computable.snd.comp hA)) hs) (Computable.const 1)
    have h2 := Primrec.eq.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
      (Computable.snd.comp (Computable.snd.comp hA)) hs) (Computable.const 0)
    exact (Primrec.or.to_comp.comp h1 h2).to₂
  have := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := ℕ × List ℕ × List ℕ)).pair Computable.fst)
  exact this.of_eq fun _ => rfl

theorem computable_indep [Fact 𝔭.Prime] : Computable₂ (indep 𝔭) := by
  have hw : Computable (fun a : Data × List ℕ => SparseSearch.words 𝔭 (width a.1)) :=
    SparseSearch.computable_words.comp (computable_width.comp Computable.fst)
  have hp : Computable₂ (fun (a : Data × List ℕ) (z : List ℕ) =>
      !suppIn (width a.1) a.2 z || !SparseSearch.mapsTo 𝔭 a.1 z [] ||
        Klr.EffectiveScan.boundedAll (fun s => decide (z.getD s 0 = 0)) (width a.1)) := by
    have hc := Computable.fst.comp (Computable.fst (α := Data × List ℕ) (β := List ℕ))
    have hι := Computable.snd.comp (Computable.fst (α := Data × List ℕ) (β := List ℕ))
    have hz := Computable.snd (α := Data × List ℕ) (β := List ℕ)
    have h1 := computable_suppIn.comp ((computable_width.comp hc).pair (hι.pair hz))
    have h2 := (SparseSearch.computable_mapsTo (𝔭 := 𝔭)).comp
      (hc.pair (hz.pair (Computable.const [])))
    have hq : Computable₂ (fun (z : List ℕ) (s : ℕ) => decide (z.getD s 0 = 0)) :=
      (Primrec.eq.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst
        Computable.snd) (Computable.const 0)).to₂
    have h3 := (Klr.EffectiveScan.computable_boundedAll hq).comp
      (hz.pair (computable_width.comp hc))
    exact (Primrec.or.to_comp.comp (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp h1)
      (Primrec.not.to_comp.comp h2)) h3).to₂
  exact (Klr.SparseSearch.computable_list_all hw hp).to₂

theorem computable_selCount : Computable₂ selCount := by
  have hp : Computable₂ (fun (ι : List ℕ) (s : ℕ) => decide (ι.getD s 0 = 1)) :=
    (Primrec.eq.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp Computable.fst
      Computable.snd) (Computable.const 1)).to₂
  have := (Gen4.computable_countLast hp).comp (Computable.snd.pair Computable.fst)
  exact (Computable.fst.comp this).to₂

theorem computable_selOK [Fact 𝔭.Prime] :
    Computable (fun a : (Data × ℕ × ℕ) × List ℕ => selOK 𝔭 a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  have hc := Computable.fst.comp (Computable.fst (α := Data × ℕ × ℕ) (β := List ℕ))
  have hj := Computable.fst.comp (Computable.snd.comp
    (Computable.fst (α := Data × ℕ × ℕ) (β := List ℕ)))
  have hτ := Computable.snd.comp (Computable.snd.comp
    (Computable.fst (α := Data × ℕ × ℕ) (β := List ℕ)))
  have hι := Computable.snd (α := Data × ℕ × ℕ) (β := List ℕ)
  have hp : Computable₂ (fun (a : (Data × ℕ × ℕ) × List ℕ) (s : ℕ) =>
      decide (a.2.getD s 0 ≠ 1) ||
        (Gen4.colNonzero 𝔭 a.1.1 s && isWinPt s && decide (winOf s = a.1.2.1))) := by
    have h0 := Primrec.not.to_comp.comp (Primrec.eq.decide.to_comp.comp
      ((Primrec.list_getD 0).to_comp.comp (hι.comp Computable.fst) Computable.snd)
      (Computable.const 1))
    have h1 := (Gen4.computable_colNonzero 𝔭).comp (hc.comp Computable.fst) Computable.snd
    have h2 := computable_isWinPt.comp
      (Computable.snd (α := (Data × ℕ × ℕ) × List ℕ) (β := ℕ))
    have h3 := Primrec.eq.decide.to_comp.comp (computable_winOf.comp Computable.snd)
      (hj.comp Computable.fst)
    have h' : Computable (fun x : ((Data × ℕ × ℕ) × List ℕ) × ℕ =>
        decide (x.1.2.getD x.2 0 ≠ 1) ||
          (Gen4.colNonzero 𝔭 x.1.1.1 x.2 && isWinPt x.2 && decide (winOf x.2 = x.1.1.2.1))) :=
      (Primrec.or.to_comp.comp h0 (Primrec.and.to_comp.comp
        (Primrec.and.to_comp.comp h1 h2) h3)).of_eq fun x => by simp
    exact h'
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := (Data × ℕ × ℕ) × List ℕ)).pair (computable_width.comp hc))
  have hcount := Primrec.nat_le.decide.to_comp.comp hτ
    (computable_selCount.comp (computable_width.comp hc) hι)
  have hind := (computable_indep 𝔭).comp hc hι
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hb hcount) hind

theorem computable_rankCheck [Fact 𝔭.Prime] :
    Computable (fun a : Data × ℕ × ℕ => rankCheck 𝔭 a.1 a.2.1 a.2.2) := by
  have hw : Computable (fun a : Data × ℕ × ℕ => SparseSearch.words 2 (width a.1)) :=
    SparseSearch.computable_words.comp (computable_width.comp Computable.fst)
  exact Klr.SparseSearch.computable_list_any hw (computable_selOK 𝔭).to₂

theorem computable_rankWin [Fact 𝔭.Prime] :
    Computable (fun a : Data × ℕ × ℕ => rankWin 𝔭 a.1 a.2.1 a.2.2) := by
  have hp : Computable₂ (fun (a : Data × ℕ × ℕ) (j : ℕ) =>
      rankCheck 𝔭 a.1 j (thr a.2.1 (nWin 𝔭 a.1) a.2.2)) := by
    have hc := Computable.fst.comp (Computable.fst (α := Data × ℕ × ℕ) (β := ℕ))
    have hl := Computable.fst.comp (Computable.snd.comp
      (Computable.fst (α := Data × ℕ × ℕ) (β := ℕ)))
    have hi := Computable.snd.comp (Computable.snd.comp
      (Computable.fst (α := Data × ℕ × ℕ) (β := ℕ)))
    have ht : Computable (fun x : (Data × ℕ × ℕ) × ℕ => thr x.1.2.1 (nWin 𝔭 x.1.1) x.1.2.2) := by
      unfold thr
      exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 16) hl)
        (Primrec.nat_mul.to_comp.comp (Computable.const 16) ((computable_nWin 𝔭).comp hc))) hi)
        (Computable.const 10)
    exact ((computable_rankCheck 𝔭).comp (hc.pair (Computable.snd.pair ht))).to₂
  have := (Gen4.computable_countLast hp).comp
    ((Computable.id (α := Data × ℕ × ℕ)).pair (computable_width.comp Computable.fst))
  exact this.of_eq fun _ => rfl

theorem computable_eligible [Fact 𝔭.Prime] :
    Computable (fun a : Data × ℕ × ℕ => eligible 𝔭 a.1 a.2.1 a.2.2) := by
  have hc := Computable.fst (α := Data) (β := ℕ × ℕ)
  have hi := Computable.snd.comp (Computable.snd (α := Data) (β := ℕ × ℕ))
  have hv := (computable_valid (𝔭 := 𝔭)).comp hc
  have hp : Computable₂ (fun (a : Data × ℕ × ℕ) (s : ℕ) => !Gen4.colNonzero 𝔭 a.1 s ||
      (isWinPt s && decide (a.2.2 ≤ winOf s))) := by
    have h1 := (Gen4.computable_colNonzero 𝔭).comp (hc.comp Computable.fst)
      (Computable.snd (α := Data × ℕ × ℕ) (β := ℕ))
    have h2 := computable_isWinPt.comp (Computable.snd (α := Data × ℕ × ℕ) (β := ℕ))
    have h3 := Primrec.nat_le.decide.to_comp.comp (hi.comp Computable.fst)
      (computable_winOf.comp Computable.snd)
    exact (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp h1)
      (Primrec.and.to_comp.comp h2 h3)).to₂
  have hb := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := Data × ℕ × ℕ)).pair (computable_width.comp hc))
  have hr := Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
    (Computable.fst.comp (computable_rankWin 𝔭))
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hv hb) hr

theorem computable_jOf [Fact 𝔭.Prime] :
    Computable (fun a : Data × ℕ × ℕ => jOf 𝔭 a.1 a.2.1 a.2.2) :=
  Computable.snd.comp (computable_rankWin 𝔭)

theorem computable_prec : Computable₂ prec :=
  (Primrec.nat_min.to_comp.comp Computable.fst
    (primrec_bs.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd))).to₂

theorem computable_hypPrefix :
    Computable (fun a : List ℕ × ℕ × ℕ × ℕ => hypPrefix a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hD := Computable.fst (α := List ℕ) (β := ℕ × ℕ × ℕ)
  have hf := Computable.fst.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ × ℕ))
  have hs := Computable.fst.comp (Computable.snd.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ × ℕ)))
  have ha := Computable.snd.comp (Computable.snd.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ × ℕ)))
  have hw := computable_winOf.comp hs
  have hp := computable_prec.comp hf hw
  have ht := Primrec.list_take.to_comp.comp hp hD
  have h := Primrec.list_set.to_comp.comp ht ((primrec_bs.to_comp.comp hw).pair ha)
  exact h.of_eq fun _ => rfl

theorem computable_colDecided :
    Computable (fun a : List ℕ × ℕ × ℕ × ℕ => colDecided a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hf := Computable.fst.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ × ℕ))
  have hs := Computable.fst.comp (Computable.snd.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ × ℕ)))
  have hp := computable_prec.comp hf (computable_winOf.comp hs)
  have h := (Gen4.computable_decided 2 6).comp (computable_hypPrefix.pair
    (hp.pair (Primrec.succ.to_comp.comp hs)))
  exact h.of_eq fun _ => rfl

theorem computable_colDigit :
    Computable (fun a : List ℕ × ℕ × ℕ × ℕ => colDigit a.1 a.2.1 a.2.2.1 a.2.2.2) := by
  have hf := Computable.fst.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ × ℕ))
  have hs := Computable.fst.comp (Computable.snd.comp (Computable.snd (α := List ℕ) (β := ℕ × ℕ × ℕ)))
  have hp := computable_prec.comp hf (computable_winOf.comp hs)
  have h := (Gen4.computable_lowB 2 6).comp (computable_hypPrefix.pair
    (hp.pair (Primrec.succ.to_comp.comp hs)))
  exact (Primrec.nat_mod.to_comp.comp h (Computable.const 6)).of_eq fun _ => rfl

theorem computable_allDecided :
    Computable (fun a : Data × List ℕ × ℕ => allDecided 𝔭 a.1 a.2.1 a.2.2) := by
  have hp : Computable₂ (fun (a : Data × List ℕ × ℕ) (s : ℕ) => !Gen4.colNonzero 𝔭 a.1 s ||
      (colDecided a.2.1 a.2.2 s 0 && colDecided a.2.1 a.2.2 s 1)) := by
    have hc := Computable.fst.comp (Computable.fst (α := Data × List ℕ × ℕ) (β := ℕ))
    have hD := Computable.fst.comp (Computable.snd.comp
      (Computable.fst (α := Data × List ℕ × ℕ) (β := ℕ)))
    have hf := Computable.snd.comp (Computable.snd.comp
      (Computable.fst (α := Data × List ℕ × ℕ) (β := ℕ)))
    have hs := Computable.snd (α := Data × List ℕ × ℕ) (β := ℕ)
    have h1 := (Gen4.computable_colNonzero 𝔭).comp hc hs
    have h2 := computable_colDecided.comp (hD.pair (hf.pair (hs.pair (Computable.const 0))))
    have h3 := computable_colDecided.comp (hD.pair (hf.pair (hs.pair (Computable.const 1))))
    exact (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp h1)
      (Primrec.and.to_comp.comp h2 h3)).to₂
  have := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := Data × List ℕ × ℕ)).pair (computable_width.comp Computable.fst))
  exact this.of_eq fun _ => rfl

theorem computable_allBelow : Computable₂ (allBelow 𝔭) := by
  have hp : Computable₂ (fun (a : Data × ℕ) (s : ℕ) => !Gen4.colNonzero 𝔭 a.1 s ||
      decide (bs (winOf s) < a.2)) := by
    have h1 := (Gen4.computable_colNonzero 𝔭).comp (Computable.fst.comp Computable.fst)
      (Computable.snd (α := Data × ℕ) (β := ℕ))
    have h2 := Primrec.nat_lt.decide.to_comp.comp
      (primrec_bs.to_comp.comp (computable_winOf.comp Computable.snd))
      (Computable.snd.comp (Computable.fst (α := Data × ℕ) (β := ℕ)))
    exact (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp h1) h2).to₂
  have := (Klr.EffectiveScan.computable_boundedAll hp).comp
    ((Computable.id (α := Data × ℕ)).pair (computable_width.comp Computable.fst))
  exact (this.of_eq fun _ => rfl).to₂

theorem map_range_eq_rec {σ : Type*} (g : ℕ → σ) (n : ℕ) :
    (Nat.rec [] (fun k IH => IH ++ [g k]) n : List σ) = (List.range n).map g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, ← ih]; rfl

theorem computable_map_range {α σ : Type*} [Primcodable α] [Primcodable σ] {n : α → ℕ}
    {g : α → ℕ → σ} (hn : Computable n) (hg : Computable₂ g) :
    Computable (fun a => (List.range (n a)).map (g a)) := by
  have hstep : Computable₂ (fun (a : α) (p : ℕ × List σ) => p.2 ++ [g a p.1]) :=
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂
  have h := Computable.nat_rec hn (Computable.const ([] : List σ)) hstep
  exact h.of_eq fun a => map_range_eq_rec (g a) (n a)

theorem computable_digitWord :
    Computable (fun a : (Data × List ℕ × ℕ) × List ℕ => digitWord 𝔭 a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  have hc := Computable.fst.comp (Computable.fst (α := Data × List ℕ × ℕ) (β := List ℕ))
  have hg : Computable₂ (fun (a : (Data × List ℕ × ℕ) × List ℕ) (s : ℕ) =>
      if Gen4.colNonzero 𝔭 a.1.1 s then colDigit a.1.2.1 a.1.2.2 s (a.2.getD (winOf s) 0)
      else 0) := by
    have hc' := Computable.fst.comp (Computable.fst.comp
      (Computable.fst (α := (Data × List ℕ × ℕ) × List ℕ) (β := ℕ)))
    have hD := Computable.fst.comp (Computable.snd.comp (Computable.fst.comp
      (Computable.fst (α := (Data × List ℕ × ℕ) × List ℕ) (β := ℕ))))
    have hf := Computable.snd.comp (Computable.snd.comp (Computable.fst.comp
      (Computable.fst (α := (Data × List ℕ × ℕ) × List ℕ) (β := ℕ))))
    have hh := Computable.snd.comp (Computable.fst (α := (Data × List ℕ × ℕ) × List ℕ) (β := ℕ))
    have hs := Computable.snd (α := (Data × List ℕ × ℕ) × List ℕ) (β := ℕ)
    have h1 := (Gen4.computable_colNonzero 𝔭).comp hc' hs
    have hval := (Primrec.list_getD 0).to_comp.comp hh (computable_winOf.comp hs)
    have h2 := computable_colDigit.comp (hD.pair (hf.pair (hs.pair hval)))
    have h' : Computable (fun x : ((Data × List ℕ × ℕ) × List ℕ) × ℕ =>
        if Gen4.colNonzero 𝔭 x.1.1.1 x.2 then
          colDigit x.1.1.2.1 x.1.1.2.2 x.2 (x.1.2.getD (winOf x.2) 0) else 0) :=
      (Computable.cond h1 h2 (Computable.const 0)).of_eq fun x => by
        cases Gen4.colNonzero 𝔭 x.1.1.1 x.2 <;> rfl
    exact h'
  exact (computable_map_range (computable_width.comp hc) hg).of_eq fun _ => rfl

theorem computable_satAt [Fact 𝔭.Prime] :
    Computable (fun a : (Data × List ℕ × ℕ) × ℕ × ℕ =>
      satAt 𝔭 a.1.1 a.1.2.1 a.1.2.2 a.2.1 a.2.2) := by
  have hc := Computable.fst.comp (Computable.fst (α := Data × List ℕ × ℕ) (β := ℕ × ℕ))
  have hw : Computable (fun a : (Data × List ℕ × ℕ) × ℕ × ℕ => SparseSearch.words 2 (width a.1.1)) :=
    SparseSearch.computable_words.comp (computable_width.comp hc)
  have hp : Computable₂ (fun (a : (Data × List ℕ × ℕ) × ℕ × ℕ) (h : List ℕ) =>
      decide (h.getD a.2.1 0 = a.2.2) &&
        SparseSearch.mapsTo 𝔭 a.1.1 (digitWord 𝔭 a.1.1 a.1.2.1 a.1.2.2 h) (syndrome a.1.1)) := by
    have hA := Computable.fst (α := (Data × List ℕ × ℕ) × ℕ × ℕ) (β := List ℕ)
    have hh := Computable.snd (α := (Data × List ℕ × ℕ) × ℕ × ℕ) (β := List ℕ)
    have h1 := Primrec.eq.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp hh
      (Computable.fst.comp (Computable.snd.comp hA))) (Computable.snd.comp (Computable.snd.comp hA))
    have hdw := (computable_digitWord 𝔭).comp ((Computable.fst.comp hA).pair hh)
    have h2 := (SparseSearch.computable_mapsTo (𝔭 := 𝔭)).comp ((hc.comp hA).pair
      (hdw.pair (computable_syndrome.comp (hc.comp hA))))
    exact (Primrec.and.to_comp.comp h1 h2).to₂
  exact (Klr.SparseSearch.computable_list_any hw hp).of_eq fun _ => rfl

theorem computable_verdict [Fact 𝔭.Prime] :
    Computable (fun a : (Data × List ℕ × ℕ) × ℕ => verdict 𝔭 a.1.1 a.1.2.1 a.1.2.2 a.2) := by
  have hA := Computable.fst (α := Data × List ℕ × ℕ) (β := ℕ)
  have hj := Computable.snd (α := Data × List ℕ × ℕ) (β := ℕ)
  have hd := (computable_allDecided 𝔭).comp hA
  have s0 := (computable_satAt 𝔭).comp (hA.pair (hj.pair (Computable.const 0)))
  have s1 := (computable_satAt 𝔭).comp (hA.pair (hj.pair (Computable.const 1)))
  have c0 := Primrec.and.to_comp.comp s0 (Primrec.not.to_comp.comp s1)
  have c1 := Primrec.and.to_comp.comp s1 (Primrec.not.to_comp.comp s0)
  have inner := Computable.cond c0 (Computable.const (some 0))
    (Computable.cond c1 (Computable.const (some 1)) (Computable.const none))
  have h := Computable.cond hd inner (Computable.const none)
  refine h.of_eq fun a => ?_
  simp only [verdict]
  cases allDecided 𝔭 a.1.1 a.1.2.1 a.1.2.2 <;>
    cases satAt 𝔭 a.1.1 a.1.2.1 a.1.2.2 a.2 0 <;> cases satAt 𝔭 a.1.1 a.1.2.1 a.1.2.2 a.2 1 <;> rfl

theorem computable_candidateT [Fact 𝔭.Prime] :
    Computable (fun a : (ℕ × ℕ × ℕ × List ℕ) × ℕ =>
      candidate 𝔭 a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  have ht := Computable.fst.comp (Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ))
  have hi := Computable.fst.comp
    (Computable.snd.comp (Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ)))
  have hf := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ))))
  have hD := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.fst (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ))))
  have hm := Computable.snd (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ)
  have hcode := Gen4.computable_codeAt.comp ht hm
  have hF := Computable.fst (α := (ℕ × ℕ × ℕ × List ℕ) × ℕ) (β := Data)
  have hS := Computable.snd (α := (ℕ × ℕ × ℕ × List ℕ) × ℕ) (β := Data)
  have hlen := Computable.list_length.comp (Gen4.computable_prog.comp (hm.comp hF))
  have he := (computable_eligible 𝔭).comp (hS.pair (hlen.pair (hi.comp hF)))
  have hb := (computable_allBelow 𝔭).comp hS (hf.comp hF)
  have hjj := (computable_jOf 𝔭).comp (hS.pair (hlen.pair (hi.comp hF)))
  have hv := (computable_verdict 𝔭).comp ((hS.pair ((hD.comp hF).pair (hf.comp hF))).pair hjj)
  have hmap : Computable (fun x : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × Data =>
      (verdict 𝔭 x.2 x.1.1.2.2.2 x.1.1.2.2.1 (jOf 𝔭 x.2 (Gen4.prog x.1.2).length x.1.1.2.1)).map
        (fun a => (jOf 𝔭 x.2 (Gen4.prog x.1.2).length x.1.1.2.1, a))) := by
    have hpr : Computable₂ (fun (x : ((ℕ × ℕ × ℕ × List ℕ) × ℕ) × Data) (a : ℕ) =>
        (jOf 𝔭 x.2 (Gen4.prog x.1.2).length x.1.1.2.1, a)) :=
      ((hjj.comp Computable.fst).pair Computable.snd).to₂
    exact Computable.option_map hv hpr
  have hc := Computable.cond (Primrec.and.to_comp.comp he hb) hmap (Computable.const none)
  have hsome : Computable₂ (fun (a : (ℕ × ℕ × ℕ × List ℕ) × ℕ) (c : Data) =>
      cond (eligible 𝔭 c (Gen4.prog a.2).length a.1.2.1 && allBelow 𝔭 c a.1.2.2.1)
        ((verdict 𝔭 c a.1.2.2.2 a.1.2.2.1 (jOf 𝔭 c (Gen4.prog a.2).length a.1.2.1)).map
          (fun x => (jOf 𝔭 c (Gen4.prog a.2).length a.1.2.1, x))) none) :=
    hc.of_eq fun _ => rfl
  have h := Computable.option_casesOn hcode (Computable.const none) hsome
  refine h.of_eq fun a => ?_
  simp only [candidate]
  cases Gen4.codeAt a.1.1 a.2 with
  | none => rfl
  | some c =>
    simp only
    cases eligible 𝔭 c (Gen4.prog a.2).length a.1.2.1 && allBelow 𝔭 c a.1.2.2.1 <;> rfl

theorem computable_firstSome2 : Computable₂ firstSome2 := by
  have h := Computable.option_casesOn (Computable.fst (α := Option (ℕ × ℕ)) (β := Option (ℕ × ℕ)))
    (Computable.snd (α := Option (ℕ × ℕ)) (β := Option (ℕ × ℕ)))
    (Computable.option_some.comp
      (Computable.snd (α := Option (ℕ × ℕ) × Option (ℕ × ℕ)) (β := ℕ × ℕ))).to₂
  refine h.of_eq fun a => ?_
  rcases a with ⟨_ | h, o⟩ <;> rfl

theorem searchUpTo_eq_rec (t i f : ℕ) (D : List ℕ) (n : ℕ) :
    (Nat.rec none (fun y IH => firstSome2 IH (candidate 𝔭 t i f D y)) n : Option (ℕ × ℕ)) =
      searchUpTo 𝔭 t i f D n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [searchUpTo, ← ih]

theorem computable_searchUpTo [Fact 𝔭.Prime] :
    Computable (fun a : (ℕ × ℕ × ℕ × List ℕ) × ℕ =>
      searchUpTo 𝔭 a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 a.2) := by
  have hA := Computable.fst (α := (ℕ × ℕ × ℕ × List ℕ) × ℕ) (β := ℕ × Option (ℕ × ℕ))
  have hB := Computable.snd (α := (ℕ × ℕ × ℕ × List ℕ) × ℕ) (β := ℕ × Option (ℕ × ℕ))
  have h1 := (computable_candidateT 𝔭).comp ((Computable.fst.comp hA).pair (Computable.fst.comp hB))
  have h2 := computable_firstSome2.comp (Computable.snd.comp hB) h1
  have hstep : Computable₂ (fun (a : (ℕ × ℕ × ℕ × List ℕ) × ℕ) (p : ℕ × Option (ℕ × ℕ)) =>
      firstSome2 p.2 (candidate 𝔭 a.1.1 a.1.2.1 a.1.2.2.1 a.1.2.2.2 p.1)) :=
    h2.of_eq fun _ => rfl
  have h := Computable.nat_rec (Computable.snd (α := ℕ × ℕ × ℕ × List ℕ) (β := ℕ))
    (Computable.const none) hstep
  refine h.of_eq fun a => ?_
  exact searchUpTo_eq_rec 𝔭 _ _ _ _ a.2

theorem computable_decision [Fact 𝔭.Prime] : Computable (decision 𝔭) := by
  have hi : Computable St.i := Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hf : Computable St.f := Computable.fst.comp Computable.snd
  have ht : Computable St.t := Computable.fst
  have hD : Computable St.D :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have h := (computable_searchUpTo 𝔭).comp ((ht.pair (hi.pair (hf.pair hD))).pair ht)
  exact h.of_eq fun _ => rfl

theorem computable_update [Fact 𝔭.Prime] : Computable₂ (update 𝔭) := by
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
  have hdec := (computable_decision 𝔭).comp hS
  -- bet branch, over `(a, (j, h))`
  have hA := Computable.fst (α := St × Fin 2) (β := ℕ × ℕ)
  have hJ := Computable.fst.comp (Computable.snd (α := St × Fin 2) (β := ℕ × ℕ))
  have hH := Computable.snd.comp (Computable.snd (α := St × Fin 2) (β := ℕ × ℕ))
  have heq := Primrec.eq.decide.to_comp.comp (hd.comp hA) hH
  have hw' := Computable.cond heq (Primrec.succ.to_comp.comp (hw.comp hA)) (hw.comp hA)
  have hl' := Computable.cond heq (hl.comp hA) (Primrec.succ.to_comp.comp (hl.comp hA))
  have hsome := (Primrec.succ.to_comp.comp (ht.comp hA)).pair ((hf.comp hA).pair
    ((Primrec.succ.to_comp.comp hJ).pair ((hD.comp hA).pair (hw'.pair hl'))))
  -- frontier branches
  have hc := computable_isBlind.comp hf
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
  cases hds : decision 𝔭 s with
  | none =>
    simp only
    cases isBlind s.f <;> rfl
  | some p =>
    rcases p with ⟨j, h⟩
    simp only
    by_cases hdh : (d : ℕ) = h <;> simp [hdh]

theorem computable_stateOf [Fact 𝔭.Prime] : Computable (stateOf 𝔭) :=
  Klr.computable_list_foldl (update 𝔭) (computable_update 𝔭) init

theorem computable_queryOf [Fact 𝔭.Prime] : Computable (queryOf 𝔭) := by
  have hf := Computable.fst.comp (Computable.snd (α := ℕ) (β := ℕ × ℕ × List ℕ × ℕ × ℕ))
  have hc := computable_isBlind.comp hf
  have hnone := Computable.cond hc (Primrec.succ.to_comp.comp hf) hf
  have hsome := primrec_bs.to_comp.comp (Computable.fst.comp (Computable.snd (α := St) (β := ℕ × ℕ)))
  have h := Computable.option_casesOn (computable_decision 𝔭) hnone hsome.to₂
  refine h.of_eq fun s => ?_
  simp only [queryOf]
  cases decision 𝔭 s with
  | none =>
    simp only
    cases isBlind s.f <;> rfl
  | some _ => rfl

/-! ### Freshness -/

variable [Fact 𝔭.Prime]

theorem stateOf_nil : stateOf 𝔭 [] = init := rfl

theorem stateOf_append (v : List (Fin 2)) (d : Fin 2) :
    stateOf 𝔭 (v ++ [d]) = update 𝔭 (stateOf 𝔭 v) d := by
  simp [stateOf, List.foldl_append]

/-- The frontier and index after one step. -/
theorem update_f_i (s : St) (d : Fin 2) :
    (∃ j a, decision 𝔭 s = some (j, a) ∧ (update 𝔭 s d).f = s.f ∧ (update 𝔭 s d).i = j + 1) ∨
      (decision 𝔭 s = none ∧ isBlind s.f = true ∧ (update 𝔭 s d).f = s.f + 2 ∧
        (update 𝔭 s d).i = s.i) ∨
      (decision 𝔭 s = none ∧ isBlind s.f = false ∧ (update 𝔭 s d).f = s.f + 1 ∧
        (update 𝔭 s d).i = s.i) := by
  cases hds : decision 𝔭 s with
  | some p =>
    rcases p with ⟨j, a⟩
    left
    refine ⟨j, a, rfl, ?_, ?_⟩ <;> simp [update, hds]
  | none =>
    cases hb : isBlind s.f
    · right; right
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [update, hds, hb]
    · right; left
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp [update, hds, hb]

theorem queryOf_cases (s : St) :
    (∃ j a, decision 𝔭 s = some (j, a) ∧ queryOf 𝔭 s = bs j) ∨
      (decision 𝔭 s = none ∧ isBlind s.f = true ∧ queryOf 𝔭 s = s.f + 1) ∨
      (decision 𝔭 s = none ∧ isBlind s.f = false ∧ queryOf 𝔭 s = s.f) := by
  cases hds : decision 𝔭 s with
  | some p =>
    rcases p with ⟨j, a⟩
    left
    exact ⟨j, a, rfl, by simp [queryOf, hds]⟩
  | none =>
    cases hb : isBlind s.f
    · right; right
      exact ⟨rfl, rfl, by simp [queryOf, hds, hb]⟩
    · right; left
      exact ⟨rfl, rfl, by simp [queryOf, hds, hb]⟩

/-- A position read before history `v` is a non-blind position below the frontier or the blind
spot of a window below the index. -/
def ReadOK (s : St) (p : ℕ) : Prop :=
  (p < s.f ∧ isBlind p = false) ∨ ∃ j < s.i, p = bs j

theorem queried_ok (v : List (Fin 2)) :
    ∀ n < v.length, ReadOK (stateOf 𝔭 v) (queryOf 𝔭 (stateOf 𝔭 (v.take n))) := by
  induction v using List.reverseRecOn with
  | nil => intro n hn; simp at hn
  | append_singleton u d ih =>
    intro n hn
    rw [stateOf_append]
    simp only [List.length_append, List.length_singleton] at hn
    set s := stateOf 𝔭 u with hs
    have key : ∀ p, ReadOK s p → ReadOK (update 𝔭 s d) p := by
      intro p hp
      rcases update_f_i 𝔭 s d with ⟨j, a, hd, h1, h2⟩ | ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩
      · have hw := decision_window 𝔭 hd
        rcases hp with ⟨hp1, hp2⟩ | ⟨j', hj', rfl⟩
        · exact Or.inl ⟨by rw [h1]; exact hp1, hp2⟩
        · exact Or.inr ⟨j', by rw [h2]; omega, rfl⟩
      · rcases hp with ⟨hp1, hp2⟩ | ⟨j', hj', rfl⟩
        · exact Or.inl ⟨by rw [h1]; omega, hp2⟩
        · exact Or.inr ⟨j', by rw [h2]; exact hj', rfl⟩
      · rcases hp with ⟨hp1, hp2⟩ | ⟨j', hj', rfl⟩
        · exact Or.inl ⟨by rw [h1]; omega, hp2⟩
        · exact Or.inr ⟨j', by rw [h2]; exact hj', rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
    · rw [List.take_append_of_le_length hlt.le]
      exact key _ (ih n hlt)
    · subst heq
      rw [List.take_append_of_le_length le_rfl, List.take_length]
      rcases queryOf_cases 𝔭 s with ⟨j, a, hd, hq⟩ | ⟨hd, hb, hq⟩ | ⟨hd, hb, hq⟩
      · rcases update_f_i 𝔭 s d with ⟨j', a', hd', _, h2⟩ | ⟨hd', _, _, _⟩ | ⟨hd', _, _, _⟩
        · rw [hd] at hd'
          simp only [Option.some.injEq, Prod.mk.injEq] at hd'
          obtain ⟨rfl, rfl⟩ := hd'
          rw [hq]
          exact Or.inr ⟨j, by rw [h2]; omega, rfl⟩
        · rw [hd] at hd'; cases hd'
        · rw [hd] at hd'; cases hd'
      · rcases update_f_i 𝔭 s d with ⟨_, _, hd', _, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, hb', _, _⟩
        · rw [hd] at hd'; cases hd'
        · rw [hq]
          exact Or.inl ⟨by rw [h1]; omega, not_isBlind_succ hb⟩
        · rw [hb] at hb'; cases hb'
      · rcases update_f_i 𝔭 s d with ⟨_, _, hd', _, _⟩ | ⟨_, hb', _, _⟩ | ⟨_, _, h1, _⟩
        · rw [hd] at hd'; cases hd'
        · rw [hb] at hb'; cases hb'
        · rw [hq]
          exact Or.inl ⟨by rw [h1]; omega, hb⟩

theorem query_fresh (v : List (Fin 2)) (n : ℕ) (hn : n < v.length) :
    queryOf 𝔭 (stateOf 𝔭 (v.take n)) ≠ queryOf 𝔭 (stateOf 𝔭 v) := by
  have hok := queried_ok 𝔭 v n hn
  intro heq
  rw [heq] at hok
  rcases queryOf_cases 𝔭 (stateOf 𝔭 v) with ⟨j, a, hd, hq⟩ | ⟨hd, hb, hq⟩ | ⟨hd, hb, hq⟩
  · rw [hq] at hok
    have hw := decision_window 𝔭 hd
    rcases hok with ⟨_, hbl⟩ | ⟨j', hj', hjj⟩
    · rw [isBlind_iff.mpr ⟨j, rfl⟩] at hbl; cases hbl
    · have := bs_strictMono.injective hjj
      omega
  · rw [hq] at hok
    rcases hok with ⟨h1, _⟩ | ⟨j', _, hjj⟩
    · omega
    · have := not_isBlind_succ hb
      rw [hjj, isBlind_iff.mpr ⟨j', rfl⟩] at this
      cases this
  · rw [hq] at hok
    rcases hok with ⟨h1, _⟩ | ⟨j', _, hjj⟩
    · omega
    · rw [hjj, isBlind_iff.mpr ⟨j', rfl⟩] at hb
      cases hb

/-- The attacker's scan rule. -/
def scan : General.ScanRule 2 where
  query v := queryOf 𝔭 (stateOf 𝔭 v)
  computable_query := (computable_queryOf 𝔭).comp (computable_stateOf 𝔭)
  fresh v n hn := query_fresh 𝔭 v n hn

/-! ### Capital -/

/-- The capital as a rational: `(3/2)^wins / 2^losses`. -/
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
    ∑ d : Fin 2, (capQ (stateOf 𝔭 (v ++ [d])) : ℝ) = 2 * (capQ (stateOf 𝔭 v) : ℝ) := by
  simp only [stateOf_append]
  set s := stateOf 𝔭 v
  unfold update
  rw [Fin.sum_univ_two]
  cases hds : decision 𝔭 s with
  | none =>
    simp only
    cases isBlind s.f
    · simp only [capQ, St.wins, St.losses, Bool.false_eq_true, ite_false]; ring
    · simp only [capQ, St.wins, St.losses, ite_true]; ring
  | some p =>
    rcases p with ⟨j, h⟩
    have hq := decision_lt 𝔭 hds
    simp only
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    interval_cases h
    · simp only [capQ, St.wins, St.losses, e0, e1, ite_true, one_ne_zero, ite_false]
      push_cast
      rw [show s.2.2.2.2.1 + 1 + s.2.2.2.2.2 = s.2.2.2.2.1 + s.2.2.2.2.2 + 1 by ring,
        show s.2.2.2.2.1 + (s.2.2.2.2.2 + 1) = s.2.2.2.2.1 + s.2.2.2.2.2 + 1 by ring,
        pow_succ, pow_succ]
      field_simp
      ring
    · simp only [capQ, St.wins, St.losses, e0, e1, ite_true, zero_ne_one, ite_false]
      push_cast
      rw [show s.2.2.2.2.1 + 1 + s.2.2.2.2.2 = s.2.2.2.2.1 + s.2.2.2.2.2 + 1 by ring,
        show s.2.2.2.2.1 + (s.2.2.2.2.2 + 1) = s.2.2.2.2.1 + s.2.2.2.2.2 + 1 by ring,
        pow_succ, pow_succ]
      field_simp
      ring

/-- The attacker's capital process. -/
def capital : General.CapitalProcess 2 where
  value v := (capQ (stateOf 𝔭 v) : ℝ)
  initial := by simp [stateOf_nil, init, capQ, St.wins, St.losses]
  nonneg v := by simp only [capQ]; positivity
  fair v := by exact_mod_cast capital_fair 𝔭 v

/-- **The attacker.** -/
def attacker : General.Strategy 2 where
  scan := scan 𝔭
  capital := capital 𝔭
  computable_capital := ⟨fun v _ => capQ (stateOf 𝔭 v),
    Klr.RationalComputability.primrec_rat_numDen.to_comp.comp
      (computable_capQ.comp ((computable_stateOf 𝔭).comp Computable.fst)), fun v n => by
        simp [capital]⟩

end KLIndep.W62
