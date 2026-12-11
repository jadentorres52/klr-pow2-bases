module

public import KLIndep.WG.Frac

/-!
# Sparsity, computability and the window system for a general pair
-/

@[expose] public section

namespace KLIndep.WG

variable {q b : ℕ}

/-- The end of window `k`: `α Bm k`. -/
noncomputable def wEnd (q b k : ℕ) : ℕ := al q b * Bm q b k

/-- The start of window `k` (the position after the `-1`): `α Bm k - t0 k`. -/
noncomputable def wBase (q b k : ℕ) : ℕ := al q b * Bm q b k - t0 q b k

/-- The spacing of the points of window `k`. -/
noncomputable def spc (q b k : ℕ) : ℕ := mm q b * (Gp q b k + 1)

section Sparse

variable (H : GoodG q b)
include H

theorem spc_pos (k : ℕ) : Gp q b k + 1 ≤ spc q b k := by
  unfold spc
  have := one_le_m H
  nlinarith

theorem pt_add_one' (k t : ℕ) : pt q b k t + 1 = wBase q b k + spc q b k * t := by
  rw [pt_add_one H]; rfl

theorem t0_add_le_Bm (k : ℕ) : t0 q b k + k + 1 ≤ Bm q b k := by
  induction k with
  | zero => have := t0_le_Bm H 0; omega
  | succ k ih =>
    have h1 := Bm_succ_ge H k
    have h2 := gr_ge H k (Bm q b k)
    omega

theorem wBase_add (k : ℕ) : wBase q b k + t0 q b k = wEnd q b k := by
  unfold wBase wEnd
  have := one_le_al H
  have h := t0_le_Bm H k
  have : t0 q b k + 1 ≤ al q b * Bm q b k := le_trans h (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem pt_gap {k t : ℕ} (ht : t < Pn k) : pt q b k t + 1 + Gp q b k ≤ wEnd q b k := by
  rw [pt_add_one' H, ← wBase_add H]
  have h0 := spc_pos H k
  have h1 : spc q b k * t + Gp q b k + 1 ≤ spc q b k * (t + 1) := by rw [mul_add, mul_one]; omega
  have h2 : spc q b k * (t + 1) ≤ spc q b k * Pn k := Nat.mul_le_mul_left _ ht
  have h3 : spc q b k * Pn k ≤ mm q b * Lp q b k := by
    unfold spc Lp
    calc mm q b * (Gp q b k + 1) * Pn k = mm q b * (Pn k * (Gp q b k + 1)) := by ring
      _ ≤ mm q b * (Pn k * (Gp q b k + 1) + 2) := Nat.mul_le_mul_left _ (by omega)
  have h4 : mm q b * Lp q b k ≤ t0 q b k := by
    have := t0_ge H k
    have hb := two_le_b H
    have : mm q b * Lp q b k ≤ mm q b * Lp q b k * b := Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

theorem pt_next (k t : ℕ) : pt q b k t + 1 + Gp q b k ≤ pt q b k (t + 1) := by
  have h1 := pt_add_one' H k t
  have h2 := pt_add_one' H k (t + 1)
  have h3 := spc_pos H k
  rw [mul_add, mul_one] at h2
  omega

theorem pt_strictMono (k : ℕ) : StrictMono (pt q b k) := by
  intro a c hac
  have h1 := pt_add_one' H k a
  have h2 := pt_add_one' H k c
  have h3 := spc_pos H k
  have : spc q b k * a < spc q b k * c := Nat.mul_lt_mul_of_pos_left hac (by omega)
  omega

theorem wEnd_lt_succ (k t : ℕ) : wEnd q b k < pt q b (k + 1) t := by
  have h1 := pt_add_one' H (k + 1) t
  have h2 := wBase_add H (k + 1)
  have h3 := Bm_succ_ge H k
  have h4 := gr_ge H k (Bm q b k)
  have hal := one_le_al H
  unfold wEnd at h2 ⊢
  have : al q b * (Bm q b k + t0 q b (k + 1) + 1) ≤ al q b * Bm q b (k + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have : t0 q b (k + 1) + 1 ≤ al q b * (t0 q b (k + 1) + 1) := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

theorem wEnd_mono : Monotone (wEnd q b) := by
  intro a c hac
  unfold wEnd
  exact Nat.mul_le_mul_left _ ((Bm_strictMono H).monotone hac)

theorem wEnd_lt_of_lt {k k' : ℕ} (h : k < k') (t : ℕ) : wEnd q b k < pt q b k' t := by
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
  exact lt_of_le_of_lt (wEnd_mono H (by omega : k ≤ j)) (wEnd_lt_succ H j t)

theorem le_pt (k t : ℕ) : k ≤ pt q b k t := by
  have h1 := pt_add_one' H k t
  have h2 := wBase_add H k
  have h3 := t0_add_le_Bm H k
  have hal := one_le_al H
  unfold wEnd at h2
  have : Bm q b k ≤ al q b * Bm q b k := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem pt_ge_wBase (k t : ℕ) : wBase q b k ≤ pt q b k t + 1 := by
  rw [pt_add_one' H]; omega

/-- Coarser blind spots divide out. -/
theorem coarse_le {k k' t : ℕ} (h : k' < k) : c0 q b * (be q b k' + 1) ≤ pt q b k t := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := pt_ge_wBase H (j + 1) t
  have h2 := wBase_add H (j + 1)
  have h3 := Bm_succ_ge H j
  have hal := one_le_al H
  have hga := one_le_ga H
  have hb := two_le_b H
  rw [be_add_one H]
  have hmono : Bm q b k' ≤ Bm q b j := (Bm_strictMono H).monotone (by omega)
  unfold wEnd at h2
  unfold gr at h3
  have h4 : c0 q b * (ga q b * Bm q b j) + t0 q b (j + 1) + 1 ≤ Bm q b (j + 1) := by
    set X := (c0 q b + 1) * (al q b + ga q b + 1)
    have e1 : c0 q b * (ga q b * Bm q b j) ≤ X * Bm q b j := by
      calc c0 q b * (ga q b * Bm q b j) = c0 q b * ga q b * Bm q b j := by ring
        _ ≤ X * Bm q b j := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
    have e2 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e3 : X * Bm q b j + (Gp q b j + t0 q b (j + 1) + 10) ≤
        X * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) := by
      have : Gp q b j + t0 q b (j + 1) + 10 ≤ X * (Gp q b j + t0 q b (j + 1) + 10) :=
        Nat.le_mul_of_pos_left _ (by omega)
      calc X * Bm q b j + (Gp q b j + t0 q b (j + 1) + 10) ≤
            X * Bm q b j + X * (Gp q b j + t0 q b (j + 1) + 10) := by omega
        _ = X * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) := by ring
    have e4 : X * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) ≤
        b * X * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) := by
      calc X * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) =
            1 * X * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) := by ring
        _ ≤ b * X * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have e5 : b * X * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) =
        b * (c0 q b + 1) * (al q b + ga q b + 1) * (Bm q b j + Gp q b j + t0 q b (j + 1) + 10) := by
      simp only [X]; ring
    omega
  have h5 : c0 q b * (ga q b * Bm q b k') ≤ c0 q b * (ga q b * Bm q b j) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)
  have h6 : Bm q b (j + 1) ≤ al q b * Bm q b (j + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- `q^(p + 1)` divides `b^s` when `c0 (p + 1) ≤ s`. -/
theorem q_pow_dvd {p s : ℕ} (h : c0 q b * (p + 1) ≤ s) : q ^ (p + 1) ∣ b ^ s := by
  have h1 : q ^ (p + 1) ∣ b ^ (c0 q b * (p + 1)) := by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (q_dvd H) _
  exact h1.trans (Nat.pow_dvd_pow _ h)

/-- The next blind spot is beyond the precision. -/
theorem tiny {k t : ℕ} (ht : t < Pn k) : b ^ (pt q b k t + 1 + Gp q b k) ≤ q ^ be q b (k + 1) := by
  have h1 := pt_gap H ht
  have hb := two_le_b H
  have hq := two_le_q H
  have h2 : b ^ (pt q b k t + 1 + Gp q b k) ≤ b ^ wEnd q b k := Nat.pow_le_pow_right (by omega) h1
  have h3 : b ^ wEnd q b k ≤ 2 ^ (b * wEnd q b k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h4 : 2 ^ (b * wEnd q b k) ≤ q ^ (b * wEnd q b k) := Nat.pow_le_pow_left hq _
  have h5 : b * wEnd q b k ≤ be q b (k + 1) := by
    have e1 := be_add_one H (k + 1)
    have e2 := Bm_succ_ge H k
    have hga := one_le_ga H
    unfold gr at e2
    unfold wEnd
    have e3 : b * (al q b * Bm q b k) + 1 ≤ b * (c0 q b + 1) * (al q b + ga q b + 1) *
        (Bm q b k + Gp q b k + t0 q b (k + 1) + 10) := by
      set X := (c0 q b + 1) * (al q b + ga q b + 1)
      have f1 : al q b ≤ X := by
        simp only [X]
        calc al q b ≤ al q b + ga q b + 1 := by omega
          _ ≤ (c0 q b + 1) * (al q b + ga q b + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have f2 : b * (al q b * Bm q b k) ≤ b * X * Bm q b k := by
        calc b * (al q b * Bm q b k) = b * al q b * Bm q b k := by ring
          _ ≤ b * X * Bm q b k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ f1)
      have f3 : 1 ≤ b * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have f4 : b * X * Bm q b k + 1 ≤ b * X * (Bm q b k + Gp q b k + t0 q b (k + 1) + 10) := by
        have : b * X * (Bm q b k + Gp q b k + t0 q b (k + 1) + 10) =
            b * X * Bm q b k + b * X * (Gp q b k + t0 q b (k + 1) + 10) := by ring
        have : 1 ≤ b * X * (Gp q b k + t0 q b (k + 1) + 10) := Nat.one_le_iff_ne_zero.mpr
          (by positivity)
        omega
      have f5 : b * X * (Bm q b k + Gp q b k + t0 q b (k + 1) + 10) =
          b * (c0 q b + 1) * (al q b + ga q b + 1) * (Bm q b k + Gp q b k + t0 q b (k + 1) + 10) :=
        by simp only [X]; ring
      omega
    have : Bm q b (k + 1) ≤ ga q b * Bm q b (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  exact h2.trans (h3.trans (h4.trans (Nat.pow_le_pow_right (by omega) h5)))

theorem be_lt_succ (k : ℕ) : be q b k + 2 ≤ be q b (k + 1) := by
  have e1 := be_add_one H k
  have e2 := be_add_one H (k + 1)
  have hga := one_le_ga H
  have h1 := Bm_succ_ge H k
  have h2 := gr_ge H k (Bm q b k)
  have : ga q b * (Bm q b k + 2) ≤ ga q b * Bm q b (k + 1) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem be_strictMono : StrictMono (be q b) :=
  strictMono_nat_of_lt_succ fun k => by have := be_lt_succ H k; omega

theorem le_be (k : ℕ) : k ≤ be q b k := (be_strictMono H).id_le k

/-! ### Carry bounds in the form of the coupled-event lemma -/

theorem frac_pos {k t j : ℕ} (ht : t < Pn k) (hj0 : 0 < j) (hjq : j < q) :
    q ^ (be q b k + 1) ≤ 2 * BB q b * (b ^ (pt q b k t + 1) * j % q ^ (be q b k + 1)) ∧
      2 * BB q b * (b ^ (pt q b k t + 1) * j % q ^ (be q b k + 1)) + q ^ (be q b k + 1) ≤
        2 * BB q b * q ^ (be q b k + 1) := by
  obtain ⟨h1, h2⟩ := fracG H ht hj0 hjq
  have hB := four_le_BB H
  generalize b ^ (pt q b k t + 1) * j % q ^ (be q b k + 1) = F at *
  generalize q ^ (be q b k + 1) = N at *
  generalize BB q b = M at *
  constructor <;> nlinarith

theorem frac_neg {k t j : ℕ} (ht : t < Pn k) (hj0 : 0 < j) (hjq : j < q) :
    q ^ (be q b k + 1) ≤ 2 * BB q b *
        (b ^ (pt q b k t + 1) * (q ^ (be q b k + 1) - j) % q ^ (be q b k + 1)) ∧
      2 * BB q b * (b ^ (pt q b k t + 1) * (q ^ (be q b k + 1) - j) % q ^ (be q b k + 1)) +
        q ^ (be q b k + 1) ≤ 2 * BB q b * q ^ (be q b k + 1) := by
  obtain ⟨h1, h2⟩ := fracG H ht hj0 hjq
  have hB := four_le_BB H
  have hq := two_le_q H
  have hN : 0 < q ^ (be q b k + 1) := pow_pos (by omega) _
  have hjN : j ≤ q ^ (be q b k + 1) := by
    have : q ≤ q ^ (be q b k + 1) := Nat.le_self_pow (by omega) q
    omega
  have hpos : 0 < b ^ (pt q b k t + 1) * j % q ^ (be q b k + 1) := by
    by_contra h0
    push Not at h0
    have : b ^ (pt q b k t + 1) * j % q ^ (be q b k + 1) = 0 := by omega
    rw [this, mul_zero] at h1
    omega
  rw [mul_sub_mod hjN hpos]
  have hlt := Nat.mod_lt (b ^ (pt q b k t + 1) * j) hN
  generalize b ^ (pt q b k t + 1) * j % q ^ (be q b k + 1) = F at *
  generalize q ^ (be q b k + 1) = N at *
  generalize BB q b = M at *
  constructor
  · have : N ≤ 4 * (N - F) := by omega
    nlinarith
  · have e : 2 * M * (N - F) + 2 * M * F = 2 * M * N := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hlt.le]
    nlinarith

end Sparse

/-! ### Computability -/

theorem primrec_AB (q b : ℕ) : Primrec (AB q b) := by
  have h := Primrec.nat_rec₁ 0 (f := fun (_ : ℕ) (a : ℕ) => BB q b * a + 1)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.snd)).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [AB, ← ih]

theorem primrec_Gp (q b : ℕ) : Primrec (Gp q b) := by
  unfold Gp
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const q)) (Primrec.const _))
    (Primrec.const 8)

theorem primrec_Lp (q b : ℕ) : Primrec (Lp q b) := by
  unfold Lp Pn
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.succ
    (Primrec.succ.comp (primrec_Gp q b))) (Primrec.const 2)

theorem primrec_t0 (q b : ℕ) : Primrec (t0 q b) := by
  unfold t0
  exact Primrec.nat_mul.comp (Primrec.const _) (Primrec.nat_add.comp (Primrec.const _)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const _) (primrec_Lp q b))
      (Primrec.const b)))

theorem primrec_Zk (q b : ℕ) : Primrec (Zk q b) :=
  Gen4.primrec_pow.comp (Primrec.const _) (primrec_t0 q b)

theorem primrec_tgt (q b : ℕ) : Primrec (tgt q b) := by
  have hB : Primrec (fun k => BB q b ^ Lp q b k) :=
    Gen4.primrec_pow.comp (Primrec.const _) (primrec_Lp q b)
  have hc : Primrec (ceilT q b) := by
    unfold ceilT
    exact Primrec.nat_div.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp ((primrec_AB q b).comp (primrec_Lp q b)) (primrec_Zk q b)) hB)
      (Primrec.const 1)) hB
  unfold tgt
  exact Primrec.nat_add.comp hc (Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.const _)
    (Primrec.nat_mod.comp hc (Primrec.const _))) (Primrec.const _))

theorem primrec_dl (q b : ℕ) : Primrec (dl q b) := by
  rw [show dl q b = fun k => Nat.findGreatest (fun d => uu q b ^ d % Zk q b k =
    (tgt q b k * bpr q b ^ t0 q b k) % Zk q b k) (Zk q b k) from funext (dl_def q b)]
  have hp : PrimrecRel (fun (k d : ℕ) => uu q b ^ d % Zk q b k =
      (tgt q b k * bpr q b ^ t0 q b k) % Zk q b k) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Gen4.primrec_pow.comp (Primrec.const _) Primrec.snd)
      ((primrec_Zk q b).comp Primrec.fst)) (Primrec.nat_mod.comp (Primrec.nat_mul.comp
        ((primrec_tgt q b).comp Primrec.fst) (Gen4.primrec_pow.comp (Primrec.const _)
          ((primrec_t0 q b).comp Primrec.fst))) ((primrec_Zk q b).comp Primrec.fst))
  exact Primrec.nat_findGreatest (primrec_Zk q b) hp

theorem primrec_per (q b : ℕ) : Primrec (per q b) := by
  unfold per
  exact Primrec.nat_mul.comp (Primrec.const _) (Gen4.primrec_pow.comp (Primrec.const _)
    (Primrec.nat_sub.comp (primrec_t0 q b) (Primrec.const _)))

theorem primrec_Bm (q b : ℕ) : Primrec (Bm q b) := by
  have hstep : Primrec (fun x : ℕ × ℕ => n0 q b * dl q b (x.1 + 1) +
      per q b (x.1 + 1) * gr q b x.1 x.2) := by
    have hk : Primrec (fun x : ℕ × ℕ => x.1 + 1) := Primrec.succ.comp Primrec.fst
    have hg : Primrec (fun x : ℕ × ℕ => gr q b x.1 x.2) := by
      unfold gr
      exact Primrec.nat_mul.comp (Primrec.const _) (Primrec.nat_add.comp (Primrec.nat_add.comp
        (Primrec.nat_add.comp Primrec.snd ((primrec_Gp q b).comp Primrec.fst))
          ((primrec_t0 q b).comp hk)) (Primrec.const 10))
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) ((primrec_dl q b).comp hk))
      (Primrec.nat_mul.comp ((primrec_per q b).comp hk) hg)
  have h := Primrec.nat_rec₁ (Bm q b 0) (f := fun (k : ℕ) (x : ℕ) => n0 q b * dl q b (k + 1) +
      per q b (k + 1) * gr q b k x) hstep.to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [Bm, ← ih]

theorem primrec_be (q b : ℕ) : Primrec (be q b) := by
  unfold be
  exact Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const _) (primrec_Bm q b))
    (Primrec.const 1)

theorem primrec_pt (q b : ℕ) : Primrec₂ (pt q b) := by
  unfold pt
  exact Primrec.nat_sub.comp (Primrec.nat_add.comp (Primrec.nat_sub.comp (Primrec.nat_mul.comp
    (Primrec.const _) ((primrec_Bm q b).comp Primrec.fst)) ((primrec_t0 q b).comp Primrec.fst))
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const _)
      (Primrec.succ.comp ((primrec_Gp q b).comp Primrec.fst))) Primrec.snd)) (Primrec.const 1)

/-! ### The window system -/

/-- The points of window `k`. -/
noncomputable def pts (q b k : ℕ) : List ℕ := (List.range (Pn k)).map (pt q b k)

theorem mem_pts {k s : ℕ} : s ∈ pts q b k ↔ ∃ t < Pn k, pt q b k t = s := by
  simp [pts]

theorem computable_pts (q b : ℕ) : Computable (pts q b) := by
  unfold pts Pn
  exact (Primrec.list_map (Primrec.list_range.comp Primrec.succ) (primrec_pt q b)).to_comp

/-- The window system of the attack. -/
noncomputable def winG (H : GoodG q b) : Windows.WinSys where
  pts := pts q b
  computable_pts := computable_pts q b
  sorted k := by
    unfold pts
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range).imp fun h => pt_strictMono H k h
  sep k k' h a ha c hc := by
    obtain ⟨t, ht, rfl⟩ := mem_pts.mp ha
    obtain ⟨t', _, rfl⟩ := mem_pts.mp hc
    have h1 := pt_gap H ht
    have h2 := wEnd_lt_of_lt H h t'
    omega
  large L m₀ := ⟨max L m₀, le_max_right _ _, by simp [pts, Pn]; omega⟩

end KLIndep.WG
