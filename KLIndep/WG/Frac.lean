module

public import KLIndep.WG.Tower

/-!
# Carry fractions, sparsity and the window system for a general pair

* `fracG`: at the `t`-th point `s` of window `k` and for `0 < j < q`, with `N = q^(be k + 1)` and
  `F = b^(s+1) j mod N`: `N ≤ B F` and `4 F ≤ 3 N`.
* sparsity: the coarser blind spots divide out (`q^(be k' + 1) ∣ b^s` for `k' < k`), the next
  blind spot is beyond the precision (`b^(s + 1 + Gp k) ≤ q^(be (k + 1))`), the points of window
  `k` and their gaps lie below `α Bm k`, below the points of window `k + 1`.
* `winG : WinSys`.
-/

@[expose] public section

namespace KLIndep.WG

variable {q b : ℕ} (H : GoodG q b)

/-- Cross-multiplied remainders: `N X = D Y` gives `(Y mod N) D = (X mod D) N`. -/
theorem cross_mod {N D X Y : ℕ} (hN : 0 < N) (hD : 0 < D) (h : N * X = D * Y) :
    Y % N * D = X % D * N := by
  have h1 := Nat.div_add_mod Y N
  have h2 := Nat.div_add_mod X D
  have h3 := Nat.mod_lt Y hN
  have h4 := Nat.mod_lt X hD
  generalize Y % N = y at *
  generalize Y / N = a at *
  generalize X % D = x at *
  generalize X / D = c at *
  subst h1 h2
  have e : N * D * c + N * x = N * D * a + D * y := by
    have := h
    ring_nf at this ⊢
    linarith
  rcases lt_trichotomy a c with hac | rfl | hac
  · exfalso
    have h5 : N * D * (a + 1) ≤ N * D * c := Nat.mul_le_mul_left _ hac
    have h6 : N * D ≤ D * y := by nlinarith
    have h7 : D * y < D * N := Nat.mul_lt_mul_of_pos_left h3 hD
    nlinarith
  · have : N * x = D * y := by omega
    linarith
  · exfalso
    have h5 : N * D * (c + 1) ≤ N * D * a := Nat.mul_le_mul_left _ hac
    have h6 : N * D ≤ N * x := by nlinarith
    have h7 : N * x < N * D := Nat.mul_lt_mul_of_pos_left h4 hN
    omega

/-- `a (N - j) mod N = N - a j mod N` when `a j mod N ≠ 0`. -/
theorem mul_sub_mod {a N j : ℕ} (hj : j ≤ N) (h : 0 < a * j % N) :
    a * (N - j) % N = N - a * j % N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : j = 0 := by omega
    subst this
    simp at h
  have h1 : (a * (N - j) + a * j) % N = 0 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hj]
    exact Nat.mul_mod_left a N
  rw [Nat.add_mod] at h1
  have hx := Nat.mod_lt (a * (N - j)) hN
  have hy := Nat.mod_lt (a * j) hN
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h1
  rcases c with _ | _ | c
  · omega
  · omega
  · have : N * (c + 1 + 1) = N * c + 2 * N := by ring
    omega

theorem pow_le_AB_succ (hB : 1 ≤ BB q b) (n : ℕ) : BB q b ^ n ≤ AB q b (n + 1) := by
  induction n with
  | zero => simp [AB]
  | succ n ih =>
    rw [pow_succ, AB]
    calc BB q b ^ n * BB q b ≤ AB q b (n + 1) * BB q b := Nat.mul_le_mul_right _ ih
      _ = BB q b * AB q b (n + 1) := by ring
      _ ≤ BB q b * AB q b (n + 1) + 1 := by omega

include H

theorem u_le_t0 {k t : ℕ} (ht : t < Pn k) :
    mm q b * (Gp q b k + 1) * t + mm q b * 2 ≤ t0 q b k := by
  have h := t0_ge H k
  have hb := two_le_b H
  have h1 : mm q b * (Gp q b k + 1) * t + mm q b * 2 ≤ mm q b * Lp q b k := by
    unfold Lp
    have : (Gp q b k + 1) * t ≤ Pn k * (Gp q b k + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ ht.le
    nlinarith
  have h2 : mm q b * Lp q b k ≤ mm q b * Lp q b k * b := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem U_pow_Bm_mod (k : ℕ) :
    UU q b ^ Bm q b k ≡ tgt q b k * bpr q b ^ t0 q b k [MOD Zk q b k] := by
  obtain ⟨g, hg, -, -⟩ := Bm_eq H k
  have h1 : UU q b ^ Bm q b k = uu q b ^ dl q b k * (uu q b ^ bst q b ^ (t0 q b k - tt q b)) ^ g := by
    rw [hg, pow_add, per, uu, ← pow_mul, ← pow_mul, ← pow_mul]
    congr 2
    ring
  rw [h1]
  have h2 : (uu q b ^ bst q b ^ (t0 q b k - tt q b)) ^ g ≡ 1 [MOD Zk q b k] := by
    have := (uu_pow_per H k).pow g
    rwa [one_pow] at this
  have h3 : uu q b ^ dl q b k ≡ tgt q b k * bpr q b ^ t0 q b k [MOD Zk q b k] := dl_spec H k
  have := h3.mul h2
  rwa [mul_one] at this

theorem bpr_pow_dvd (k : ℕ) : bpr q b ^ t0 q b k ∣ UU q b ^ Bm q b k := by
  have h1 : bpr q b ^ t0 q b k ∣ UU q b ^ (b * t0 q b k) := by
    rw [pow_mul]; exact pow_dvd_pow_of_dvd (bpr_dvd H) _
  exact h1.trans (Nat.pow_dvd_pow _ (b_t0_le_Bm H k))

theorem a_add_two_le {k t : ℕ} (ht : t < Pn k) : (Gp q b k + 1) * t + 2 ≤ Lp q b k := by
  unfold Lp
  have h1 : (Gp q b k + 1) * (t + 1) ≤ (Gp q b k + 1) * Pn k := Nat.mul_le_mul_left _ ht
  have h2 : (Gp q b k + 1) * (t + 1) = (Gp q b k + 1) * t + (Gp q b k + 1) := by ring
  rw [mul_comm (Pn k)]
  omega

/-- **Carry fractions** at the window points. -/
theorem fracG {k t j : ℕ} (ht : t < Pn k) (hj0 : 0 < j) (hjq : j < q) :
    q ^ (be q b k + 1) ≤ BB q b * (b ^ (pt q b k t + 1) * j % q ^ (be q b k + 1)) ∧
      4 * (b ^ (pt q b k t + 1) * j % q ^ (be q b k + 1)) ≤ 3 * q ^ (be q b k + 1) := by
  have hq := two_le_q H
  have hb := two_le_b H
  have hB4 := four_le_BB H
  obtain ⟨a, ha⟩ : ∃ a, a = (Gp q b k + 1) * t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = mm q b * a := ⟨_, rfl⟩
  have hut : u + mm q b * 2 ≤ t0 q b k := by
    rw [hu, ha, ← mul_assoc]; exact u_le_t0 H ht
  obtain ⟨τ, hτ⟩ : ∃ τ, τ + u = t0 q b k := ⟨t0 q b k - u, by omega⟩
  obtain ⟨N, hNdef⟩ : ∃ N, N = q ^ (be q b k + 1) := ⟨_, rfl⟩
  rw [← hNdef]
  have hN : 0 < N := by rw [hNdef]; positivity
  have hs1 : pt q b k t + 1 + τ = al q b * Bm q b k := by
    have h1 := pt_add_one H k t
    have h2 : mm q b * (Gp q b k + 1) * t = u := by rw [hu, ha, mul_assoc]
    rw [h2] at h1
    have := one_le_al H
    have h := t0_le_Bm H k
    have : t0 q b k + 1 ≤ al q b * Bm q b k := le_trans h (Nat.le_mul_of_pos_left _ (by omega))
    omega
  -- `b^(s+1) b^τ = U^Bm N`
  have hid : b ^ (pt q b k t + 1) * b ^ τ = UU q b ^ Bm q b k * N := by
    rw [← pow_add, hs1, pow_mul, b_pow_al H, mul_pow, ← pow_mul, hNdef, be_add_one H]
  -- `U^Bm = A b'^t0`
  obtain ⟨A, hA⟩ := bpr_pow_dvd H k
  have hbp0 : 0 < bpr q b := bpr_pos H
  have hbpow : ∀ x, b ^ x = bst q b ^ x * bpr q b ^ x := fun x => by
    conv_lhs => rw [b_eq H]
    rw [mul_pow]
  have hAT : A ≡ tgt q b k [MOD Zk q b k] := by
    have h1 := U_pow_Bm_mod H k
    rw [hA, mul_comm] at h1
    have hcop : Nat.Coprime (Zk q b k) (bpr q b ^ t0 q b k) := by
      unfold Zk; exact Nat.Coprime.pow _ _ (bst_coprime_bpr H)
    exact Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one h1
  -- `b^(s+1) b*^τ = A b'^u N`
  have hcross : b ^ (pt q b k t + 1) * bst q b ^ τ = A * bpr q b ^ u * N := by
    have h2 : bpr q b ^ t0 q b k = bpr q b ^ τ * bpr q b ^ u := by rw [← pow_add, hτ]
    rw [hbpow τ, hA, h2] at hid
    have hpos : 0 < bpr q b ^ τ := by positivity
    have : (b ^ (pt q b k t + 1) * bst q b ^ τ) * bpr q b ^ τ =
        (A * bpr q b ^ u * N) * bpr q b ^ τ := by
      rw [show (b ^ (pt q b k t + 1) * bst q b ^ τ) * bpr q b ^ τ =
        b ^ (pt q b k t + 1) * (bst q b ^ τ * bpr q b ^ τ) by ring, hid]
      ring
    exact Nat.eq_of_mul_eq_mul_right hpos this
  have hbst0 : 0 < bst q b ^ τ := by have := two_le_bst H; positivity
  have hcm := cross_mod (X := j * A * bpr q b ^ u) (Y := b ^ (pt q b k t + 1) * j) hN hbst0
    (by
      calc N * (j * A * bpr q b ^ u) = j * (A * bpr q b ^ u * N) := by ring
        _ = j * (b ^ (pt q b k t + 1) * bst q b ^ τ) := by rw [hcross]
        _ = bst q b ^ τ * (b ^ (pt q b k t + 1) * j) := by ring)
  have hZsplit : Zk q b k = bst q b ^ τ * bst q b ^ u := by
    unfold Zk
    rw [← pow_add, hτ]
  have hred : j * A * bpr q b ^ u % bst q b ^ τ =
      j * tgt q b k * bpr q b ^ u % bst q b ^ τ := by
    have h1 : A ≡ tgt q b k [MOD bst q b ^ τ] := hAT.of_dvd ⟨bst q b ^ u, hZsplit⟩
    exact (h1.mul_left j).mul_right _
  have hscale : j * tgt q b k * bpr q b ^ u % bst q b ^ τ * bst q b ^ u =
      j * tgt q b k * b ^ u % Zk q b k := by
    rw [hZsplit, ← Nat.mul_mod_mul_right, show j * tgt q b k * bpr q b ^ u * bst q b ^ u =
      j * tgt q b k * b ^ u by rw [hbpow u]; ring]
  -- the base-`B` digits of the target
  obtain ⟨n, hn⟩ : ∃ n, a + n = Lp q b k := ⟨Lp q b k - a, by
    have := a_add_two_le H ht; rw [← ha] at this; omega⟩
  have hn2 : 2 ≤ n := by have := a_add_two_le H ht; rw [← ha] at this; omega
  have hbu : b ^ u = BB q b ^ a := by rw [hu, BB, ← pow_mul]
  have hZ0 : 0 < Zk q b k := by unfold Zk; have := two_le_bst H; positivity
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = BB q b ^ a * tgt q b k % Zk q b k := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = BB q b ^ a * tgt q b k / Zk q b k := ⟨_, rfl⟩
  have hdiv : BB q b ^ a * tgt q b k = Q * Zk q b k + ρ := by
    rw [hρdef, hQdef]; exact (Nat.div_add_mod' _ _).symm
  have hρ : ρ < Zk q b k := by rw [hρdef]; exact Nat.mod_lt _ hZ0
  have hlow := tgt_lower H k
  have hupp := tgt_upper H k
  rw [← hn, AB_add, pow_add] at hlow hupp
  have e1 : BB q b ^ a * BB q b ^ n * tgt q b k = BB q b ^ n * (Q * Zk q b k + ρ) := by
    rw [← hdiv]; ring
  rw [e1] at hlow hupp
  obtain ⟨hl, hu'⟩ := W62.frac_scaled (BB q b ^ n) (Zk q b k) ρ Q (AB q b a) (AB q b n)
    (AB_succ_le H n) hρ (by linarith) (by linarith)
  -- `Z ≤ B ρ`
  have hZB : Zk q b k ≤ BB q b * ρ := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h1 := pow_le_AB_succ (q := q) (b := b) (by omega) n'
    have h2 : BB q b ^ n' * Zk q b k ≤ BB q b ^ n' * (BB q b * ρ) := by
      calc BB q b ^ n' * Zk q b k ≤ AB q b (n' + 1) * Zk q b k := Nat.mul_le_mul_right _ h1
        _ ≤ BB q b ^ (n' + 1) * ρ := hl
        _ = BB q b ^ n' * (BB q b * ρ) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  -- `4 j ρ < 3 Z`
  have h4j : 4 * (j * ρ) < 3 * Zk q b k := by
    have h1 := four_q_AB_le H hn2
    have h2 : BB q b ^ n * (4 * (j * ρ)) < BB q b ^ n * (3 * Zk q b k) := by
      calc BB q b ^ n * (4 * (j * ρ)) = 4 * j * (BB q b ^ n * ρ) := by ring
        _ < 4 * j * ((AB q b n + 1) * Zk q b k) :=
            Nat.mul_lt_mul_of_pos_left hu' (by omega)
        _ ≤ 4 * (q - 1) * ((AB q b n + 1) * Zk q b k) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (4 * (q - 1) * (AB q b n + 1)) * Zk q b k := by ring
        _ ≤ (3 * BB q b ^ n) * Zk q b k := Nat.mul_le_mul_right _ h1
        _ = BB q b ^ n * (3 * Zk q b k) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2
  have hjρ : j * tgt q b k * b ^ u % Zk q b k = j * ρ := by
    have e2 : j * tgt q b k * b ^ u = j * (BB q b ^ a * tgt q b k) := by rw [hbu]; ring
    rw [e2, Nat.mul_mod, ← hρdef]
    have e3 : j % Zk q b k * ρ % Zk q b k = j * ρ % Zk q b k := by
      rw [Nat.mul_mod j ρ, Nat.mod_eq_of_lt hρ]
    rw [e3, Nat.mod_eq_of_lt (by omega)]
  -- `F Z = j ρ N`
  have hFZ : b ^ (pt q b k t + 1) * j % N * Zk q b k = j * ρ * N := by
    calc b ^ (pt q b k t + 1) * j % N * Zk q b k =
          b ^ (pt q b k t + 1) * j % N * bst q b ^ τ * bst q b ^ u := by rw [hZsplit]; ring
      _ = j * A * bpr q b ^ u % bst q b ^ τ * N * bst q b ^ u := by rw [hcm]
      _ = (j * tgt q b k * bpr q b ^ u % bst q b ^ τ * bst q b ^ u) * N := by rw [hred]; ring
      _ = j * ρ * N := by rw [hscale, hjρ]
  constructor
  · have h1 : N * Zk q b k ≤ BB q b * (b ^ (pt q b k t + 1) * j % N) * Zk q b k := by
      calc N * Zk q b k ≤ N * (BB q b * ρ) := Nat.mul_le_mul_left _ hZB
        _ ≤ N * (BB q b * (j * ρ)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.le_mul_of_pos_left _ hj0))
        _ = BB q b * (b ^ (pt q b k t + 1) * j % N * Zk q b k) := by rw [hFZ]; ring
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h1 hZ0
  · have h1 : 4 * (b ^ (pt q b k t + 1) * j % N) * Zk q b k ≤ 3 * N * Zk q b k := by
      calc 4 * (b ^ (pt q b k t + 1) * j % N) * Zk q b k = 4 * (j * ρ) * N := by
            rw [mul_assoc, hFZ]; ring
        _ ≤ 3 * Zk q b k * N := Nat.mul_le_mul_right _ h4j.le
        _ = 3 * N * Zk q b k := by ring
    exact Nat.le_of_mul_le_mul_right h1 hZ0

end KLIndep.WG
