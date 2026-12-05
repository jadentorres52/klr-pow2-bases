module

public import KLGen.LM.SparseListSearch
public import Klr.SparseListSearchComputable

/-!
# Computability of the sparse-list verifier modulo `𝔭`

Every loop in the finite checker has an explicit total computability proof.
The generic counting lemmas are those of `Klr.SparseListSearchComputable`.
-/

@[expose] public section

namespace KLGen.SparseListSearch

open AffineCode SparseSearch Klr.RationalComputability Klr.SparseListSearch

variable {𝔭 : ℕ}

theorem computable_universeSize : Computable (universeSize) := Computable.fst
theorem computable_supportSize : Computable supportSize := Computable.fst.comp Computable.snd
theorem computable_rowRank : Computable rowRank :=
  Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem computable_listLength : Computable listLength :=
  Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem computable_density : Computable density :=
  Computable.fst.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
theorem computable_badFraction : Computable badFraction :=
  Computable.snd.comp
    (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))

theorem computable_offSupportCheck : Computable₂ offSupportCheck := by
  have ha : Computable (fun p : ((Parameters × Entry) × ℕ) × ℕ => p.1.1.2) :=
    Computable.snd.comp (Computable.fst.comp Computable.fst)
  have hi : Computable (fun p : ((Parameters × Entry) × ℕ) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hj : Computable (fun p : ((Parameters × Entry) × ℕ) × ℕ => p.2) := Computable.snd
  have hm := (Primrec.list_getD false).to_comp.comp (Computable.fst.comp ha) hj
  have he := computable_entry.comp
    ((computable_rows.comp (Computable.snd.comp ha)).pair (hi.pair hj))
  have hb := Primrec.or.to_comp.comp hm (Primrec.eq.decide.to_comp.comp he (Computable.const 0))
  have hM : Computable (fun p : (Parameters × Entry) × ℕ => universeSize p.1.1) :=
    computable_universeSize.comp (Computable.fst.comp Computable.fst)
  have hrow := (Klr.EffectiveScan.computable_boundedAll
    (p := fun p : (Parameters × Entry) × ℕ => fun j =>
      p.1.2.1.getD j false || decide (entry (rows p.1.2.2) p.2 j = 0)) hb).comp
        (Computable.id.pair hM)
  have hr : Computable (fun p : Parameters × Entry => rowRank p.1) :=
    computable_rowRank.comp Computable.fst
  have hall := (Klr.EffectiveScan.computable_boundedAll
    (p := fun p : Parameters × Entry => fun i => Klr.EffectiveScan.boundedAll
      (fun j => p.2.1.getD j false || decide (entry (rows p.2.2) i j = 0)) (universeSize p.1))
      hrow).comp (Computable.id.pair hr)
  exact hall.of_eq fun _ => rfl

theorem computable_entryCheck [Fact 𝔭.Prime] : Computable₂ (entryCheck 𝔭) := by
  have hp : Computable (fun p : Parameters × Entry => p.1) := Computable.fst
  have hm : Computable (fun p : Parameters × Entry => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hc : Computable (fun p : Parameters × Entry => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hlen := Primrec.eq.decide.to_comp.comp
    (Computable.list_length.comp hm) (computable_universeSize.comp hp)
  have hcard := Primrec.eq.decide.to_comp.comp
    (computable_countTrue.comp hm) (computable_supportSize.comp hp)
  have hw := Primrec.eq.decide.to_comp.comp
    (computable_width.comp hc) (computable_universeSize.comp hp)
  have hr := Primrec.eq.decide.to_comp.comp
    (computable_rank.comp hc) (computable_rowRank.comp hp)
  have hfinal := Primrec.and.to_comp.comp ((computable_fullRank (𝔭 := 𝔭)).comp hc)
    computable_offSupportCheck
  have h := Primrec.and.to_comp.comp hlen (Primrec.and.to_comp.comp hcard
    (Primrec.and.to_comp.comp hw (Primrec.and.to_comp.comp hr hfinal)))
  exact h.of_eq fun _ => rfl

theorem computable_incidenceCount :
    Computable (fun p : CodeList × ℕ => p.1.countP (fun a => a.1.getD p.2 false)) := by
  have hm : Computable (fun p : (CodeList × ℕ) × Entry => p.2.1) :=
    Computable.fst.comp Computable.snd
  have hi : Computable (fun p : (CodeList × ℕ) × Entry => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hb := (Primrec.list_getD false).to_comp.comp hm hi
  exact computable_list_countP (p := fun p : CodeList × ℕ => fun a : Entry =>
    a.1.getD p.2 false) Computable.fst hb.to₂

theorem computable_incidenceCheck : Computable₂ incidenceCheck := by
  have hp : Computable (fun p : (Parameters × CodeList) × ℕ => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hL : Computable (fun p : (Parameters × CodeList) × ℕ => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hi : Computable (fun p : (Parameters × CodeList) × ℕ => p.2) := Computable.snd
  have hleft := Primrec.nat_mul.to_comp.comp (computable_universeSize.comp hp)
    (computable_incidenceCount.comp (hL.pair hi))
  have hright := Primrec.nat_mul.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (computable_supportSize.comp hp))
    (computable_listLength.comp hp)
  have hb := Primrec.nat_le.decide.to_comp.comp hleft hright
  have hM : Computable (fun p : Parameters × CodeList => universeSize p.1) :=
    computable_universeSize.comp Computable.fst
  have hall := (Klr.EffectiveScan.computable_boundedAll
    (p := fun p : Parameters × CodeList => fun i => decide
      (universeSize p.1 * p.2.countP (fun a => a.1.getD i false) ≤
        2 * supportSize p.1 * listLength p.1)) hb).comp (Computable.id.pair hM)
  exact hall.of_eq fun _ => rfl

theorem computable_failureCount [Fact 𝔭.Prime] : Computable (fun p : CodeList × List Bool =>
    p.1.countP (fun a => !maskedFullRank 𝔭 a.2 p.2)) := by
  have hc : Computable (fun p : (CodeList × List Bool) × Entry => p.2.2) :=
    Computable.snd.comp Computable.snd
  have hd : Computable (fun p : (CodeList × List Bool) × Entry => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hb := Primrec.not.to_comp.comp ((computable_maskedFullRank (𝔭 := 𝔭)).comp hc hd)
  exact computable_list_countP (p := fun p : CodeList × List Bool => fun a : Entry =>
    !maskedFullRank 𝔭 a.2 p.2) Computable.fst hb.to₂

theorem computable_restrictionCheck [Fact 𝔭.Prime] :
    Computable (fun p : (Parameters × CodeList) × List Bool =>
      restrictionCheck 𝔭 p.1.1 p.1.2 p.2) := by
  have hp : Computable (fun p : (Parameters × CodeList) × List Bool => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hL : Computable (fun p : (Parameters × CodeList) × List Bool => p.1.2) :=
    Computable.snd.comp Computable.fst
  have hd : Computable (fun p : (Parameters × CodeList) × List Bool => p.2) := Computable.snd
  have hbound := primrec_rat_mul.to_comp.comp (computable_density.comp hp)
    (primrec_rat_natCast.to_comp.comp (computable_universeSize.comp hp))
  have hcount := primrec_rat_natCast.to_comp.comp (computable_countTrue.comp hd)
  have hdense := primrec_rat_le.decide.to_comp.comp hbound hcount
  have hbad := primrec_rat_natCast.to_comp.comp
    ((computable_failureCount (𝔭 := 𝔭)).comp (hL.pair hd))
  have hbudget := primrec_rat_mul.to_comp.comp (computable_badFraction.comp hp)
    (primrec_rat_natCast.to_comp.comp (computable_listLength.comp hp))
  have hsmall := primrec_rat_le.decide.to_comp.comp hbad hbudget
  have hc := Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hdense) hsmall
  exact hc.of_eq fun _ => rfl

/-- The complete candidate-list checker is a proved total computable function. -/
theorem computable_check [Fact 𝔭.Prime] : Computable₂ (check 𝔭) := by
  have hp : Computable (fun p : Parameters × CodeList => p.1) := Computable.fst
  have hL : Computable (fun p : Parameters × CodeList => p.2) := Computable.snd
  have hlength := Primrec.eq.decide.to_comp.comp
    (Computable.list_length.comp hL) (computable_listLength.comp hp)
  have hep : Computable (fun p : (Parameters × CodeList) × Entry => p.1.1) :=
    Computable.fst.comp Computable.fst
  have hea : Computable (fun p : (Parameters × CodeList) × Entry => p.2) := Computable.snd
  have hentries := Klr.SparseSearch.computable_list_all
    (p := fun p : Parameters × CodeList => entryCheck 𝔭 p.1)
    hL ((computable_entryCheck (𝔭 := 𝔭)).comp hep hea)
  have hwords := Klr.SparseSearch.computable_words.comp (computable_universeSize.comp hp)
  have hrestrictions := Klr.SparseSearch.computable_list_all
    (p := fun p : Parameters × CodeList => restrictionCheck 𝔭 p.1 p.2)
    hwords (computable_restrictionCheck (𝔭 := 𝔭))
  have hc := Primrec.and.to_comp.comp hlength (Primrec.and.to_comp.comp hentries
    (Primrec.and.to_comp.comp computable_incidenceCheck hrestrictions))
  exact hc.of_eq fun _ => rfl

theorem computablePred_good [Fact 𝔭.Prime] : ComputablePred (fun p : Parameters × CodeList =>
    Good 𝔭 (universeSize p.1) (supportSize p.1) (rowRank p.1) (listLength p.1)
      (density p.1) (badFraction p.1) p.2) := by
  have h : ComputablePred (fun p : Parameters × CodeList => check 𝔭 p.1 p.2 = true) :=
    ComputablePred.computable_iff.mpr ⟨_, computable_check, rfl⟩
  exact h.of_eq fun p => check_eq_true p.1 p.2

end KLGen.SparseListSearch
