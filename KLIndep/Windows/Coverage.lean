module

public import KLGen.LM.PoolWeighted

/-!
# Windows of positions and the interval coverage limit

A window system is a computable sequence of finite, strictly increasing lists of positions, each
lying entirely after the previous one, with windows of every size arbitrarily far out. An
interval is a run of consecutive points of one window.

For a weight `p : ℕ → [0, 1]` (later the weighted query probability of a family of scans), the
coverage of an interval is the average of `p` over it. `limCov` is the infimum over lengths `L`
of the limit superior (over windows) of the largest coverage of an interval of length `L`. Two
facts are used by the multi-window pool construction:

* `exists_interval_gt`: every length occurs arbitrarily far out with coverage above
  `limCov - ε`;
* `exists_cutoff`: beyond some window, every interval of length at least `L₁ / ε` has coverage
  below `limCov + 3 ε`.

This replaces the per-position limit superior of the Liu–Meng pool lemma: an upper bound for the
coverage of every admissible pool is what makes the finite pool test sound.
-/

@[expose] public section

namespace KLIndep.Windows

open Filter
open scoped Topology BigOperators

/-- A computable system of finite windows of positions. -/
structure WinSys where
  pts : ℕ → List ℕ
  computable_pts : Computable pts
  sorted : ∀ m, (pts m).Pairwise (· < ·)
  sep : ∀ m m', m < m' → ∀ a ∈ pts m, ∀ b ∈ pts m', a < b
  large : ∀ L m₀, ∃ m, m₀ ≤ m ∧ L ≤ (pts m).length

namespace WinSys

variable (W : WinSys)

/-- The points `o, …, o + L - 1` of window `m`. -/
def interval (m o L : ℕ) : List ℕ := ((W.pts m).drop o).take L

theorem length_interval {m o L : ℕ} (h : o + L ≤ (W.pts m).length) :
    (W.interval m o L).length = L := by
  simp only [interval, List.length_take, List.length_drop]
  omega

theorem interval_sublist (m o L : ℕ) : (W.interval m o L).Sublist (W.pts m) :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

theorem mem_pts_of_mem_interval {m o L a : ℕ} (h : a ∈ W.interval m o L) : a ∈ W.pts m :=
  (W.interval_sublist m o L).subset h

theorem pairwise_interval (m o L : ℕ) : (W.interval m o L).Pairwise (· < ·) :=
  (W.sorted m).sublist (W.interval_sublist m o L)

theorem nodup_interval (m o L : ℕ) : (W.interval m o L).Nodup :=
  (W.pairwise_interval m o L).imp (fun h => ne_of_lt h)

theorem interval_add (m o L₁ L₂ : ℕ) :
    W.interval m o (L₁ + L₂) = W.interval m o L₁ ++ W.interval m (o + L₁) L₂ := by
  simp only [interval, List.take_add, List.drop_drop]

/-- Points of different windows are different. -/
theorem disjoint_pts {m m' : ℕ} (h : m ≠ m') : List.Disjoint (W.pts m) (W.pts m') := by
  intro a ha ha'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · exact lt_irrefl a (W.sep m m' hlt a ha a ha')
  · exact lt_irrefl a (W.sep m' m hlt a ha' a ha)

/-! ### Coverage -/

variable (p : ℕ → ℝ)

/-- The sum of `p` over a list. -/
def covSum (I : List ℕ) : ℝ := (I.map p).sum

/-- The average of `p` over a list. -/
noncomputable def cov (I : List ℕ) : ℝ := covSum p I / I.length

theorem covSum_append (I J : List ℕ) : covSum p (I ++ J) = covSum p I + covSum p J := by
  simp [covSum]

theorem covSum_nonneg (hp : ∀ a, 0 ≤ p a) (I : List ℕ) : 0 ≤ covSum p I :=
  List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; exact hp a)

theorem covSum_le_length (hp1 : ∀ a, p a ≤ 1) (I : List ℕ) : covSum p I ≤ I.length := by
  induction I with
  | nil => simp [covSum]
  | cons a I ih =>
    simp only [covSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ] at ih ⊢
    linarith [hp1 a]

theorem cov_nonneg (hp : ∀ a, 0 ≤ p a) (I : List ℕ) : 0 ≤ cov p I :=
  div_nonneg (covSum_nonneg p hp I) (Nat.cast_nonneg _)

theorem cov_le_one (hp1 : ∀ a, p a ≤ 1) (I : List ℕ) : cov p I ≤ 1 := by
  unfold cov
  rcases Nat.eq_zero_or_pos I.length with h | h
  · simp [h]
  · exact (div_le_one (by exact_mod_cast h)).mpr (covSum_le_length p hp1 I)

/-- Coverages of the admissible intervals of length `L` in windows `≥ m`. -/
def coverSet (L m : ℕ) : Set ℝ :=
  {x | ∃ m' o, m ≤ m' ∧ o + L ≤ (W.pts m').length ∧ x = cov p (W.interval m' o L)}

theorem coverSet_nonempty (L m : ℕ) : (W.coverSet p L m).Nonempty := by
  obtain ⟨m', hm', hL⟩ := W.large L m
  exact ⟨_, m', 0, hm', by omega, rfl⟩

theorem coverSet_bdd (hp1 : ∀ a, p a ≤ 1) (L m : ℕ) : BddAbove (W.coverSet p L m) :=
  ⟨1, by rintro x ⟨m', o, -, -, rfl⟩; exact cov_le_one p hp1 _⟩

theorem coverSet_anti {L m m' : ℕ} (h : m ≤ m') : W.coverSet p L m' ⊆ W.coverSet p L m := by
  rintro x ⟨m'', o, hm, ho, rfl⟩
  exact ⟨m'', o, h.trans hm, ho, rfl⟩

/-- The largest coverage of an interval of length `L` beyond window `m`. -/
noncomputable def topCov (L m : ℕ) : ℝ := sSup (W.coverSet p L m)

/-- Its limit over windows. -/
noncomputable def limTop (L : ℕ) : ℝ := ⨅ m, W.topCov p L m

/-- The interval coverage limit. -/
noncomputable def limCov : ℝ := ⨅ L : ℕ, W.limTop p (L + 1)

theorem topCov_nonneg (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (L m : ℕ) :
    0 ≤ W.topCov p L m := by
  obtain ⟨x, hx⟩ := W.coverSet_nonempty p L m
  obtain ⟨m', o, hm, ho, rfl⟩ := hx
  exact (cov_nonneg p hp _).trans (le_csSup (W.coverSet_bdd p hp1 L m) ⟨m', o, hm, ho, rfl⟩)

theorem le_topCov (hp1 : ∀ a, p a ≤ 1) {L m m' o : ℕ} (hm : m ≤ m')
    (ho : o + L ≤ (W.pts m').length) : cov p (W.interval m' o L) ≤ W.topCov p L m :=
  le_csSup (W.coverSet_bdd p hp1 L m) ⟨m', o, hm, ho, rfl⟩

theorem limTop_le (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (L m : ℕ) :
    W.limTop p L ≤ W.topCov p L m :=
  ciInf_le ⟨0, by rintro x ⟨m, rfl⟩; exact W.topCov_nonneg p hp hp1 L m⟩ m

theorem limTop_nonneg (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (L : ℕ) : 0 ≤ W.limTop p L :=
  le_ciInf fun m => W.topCov_nonneg p hp hp1 L m

theorem limCov_le (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (L : ℕ) :
    W.limCov p ≤ W.limTop p (L + 1) :=
  ciInf_le ⟨0, by rintro x ⟨L, rfl⟩; exact W.limTop_nonneg p hp hp1 _⟩ L

theorem limCov_nonneg (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) : 0 ≤ W.limCov p :=
  le_ciInf fun _ => W.limTop_nonneg p hp hp1 _

theorem limCov_le_one (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) : W.limCov p ≤ 1 := by
  refine (W.limCov_le p hp hp1 0).trans ((W.limTop_le p hp hp1 1 0).trans ?_)
  exact csSup_le (W.coverSet_nonempty p 1 0)
    (by rintro x ⟨m', o, -, -, rfl⟩; exact cov_le_one p hp1 _)

/-- Every length occurs arbitrarily far out with coverage above `limCov - ε`. -/
theorem exists_interval_gt (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) {L : ℕ} (hL : 1 ≤ L)
    (m₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m o, m₀ ≤ m ∧ o + L ≤ (W.pts m).length ∧ W.limCov p - ε < cov p (W.interval m o L) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have h₁ : W.limCov p ≤ W.topCov p (L' + 1) m₀ :=
    (W.limCov_le p hp hp1 L').trans (W.limTop_le p hp hp1 _ m₀)
  obtain ⟨x, ⟨m, o, hm, ho, rfl⟩, hx⟩ :=
    exists_lt_of_lt_csSup (W.coverSet_nonempty p (L' + 1) m₀) (show W.topCov p (L' + 1) m₀ - ε <
      W.topCov p (L' + 1) m₀ by linarith)
  exact ⟨m, o, hm, ho, by linarith⟩

/-- The sum of `p` over `q` consecutive blocks of length `L₁` and a remainder. -/
theorem covSum_blocks (m o L₁ r : ℕ) : ∀ q : ℕ,
    covSum p (W.interval m o (q * L₁ + r)) =
      (∑ j ∈ Finset.range q, covSum p (W.interval m (o + j * L₁) L₁)) +
        covSum p (W.interval m (o + q * L₁) r)
  | 0 => by simp
  | q + 1 => by
    rw [show (q + 1) * L₁ + r = L₁ + (q * L₁ + r) by ring, W.interval_add, covSum_append p]
    rw [covSum_blocks m (o + L₁) L₁ r q, Finset.sum_range_succ']
    simp only [Nat.zero_mul, Nat.add_zero]
    have h₁ : ∀ j, o + L₁ + j * L₁ = o + (j + 1) * L₁ := fun j => by ring
    have h₂ : o + L₁ + q * L₁ = o + (q + 1) * L₁ := by ring
    simp only [h₂]
    rw [Finset.sum_congr rfl fun j _ => by rw [h₁ j]]
    ring

/-- Beyond some window, every long interval has coverage below `limCov + 3 ε`. -/
theorem exists_cutoff (hp : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₁ m₁ : ℕ, 1 ≤ L₁ ∧ ∀ m o L, m₁ ≤ m → o + L ≤ (W.pts m).length →
      (L₁ : ℝ) ≤ ε * L → cov p (W.interval m o L) < W.limCov p + 3 * ε := by
  obtain ⟨L', hL'⟩ : ∃ L', W.limTop p (L' + 1) < W.limCov p + ε :=
    exists_lt_of_ciInf_lt (show W.limCov p < W.limCov p + ε by linarith)
  obtain ⟨m₁, hm₁⟩ : ∃ m, W.topCov p (L' + 1) m < W.limCov p + 2 * ε :=
    exists_lt_of_ciInf_lt (show W.limTop p (L' + 1) < W.limCov p + 2 * ε by linarith)
  refine ⟨L' + 1, m₁, by omega, ?_⟩
  intro m o L hm hoL hLε
  set L₁ := L' + 1 with hL₁
  have hLpos : (0 : ℝ) < L := by
    have : (0 : ℝ) < L₁ := by positivity
    nlinarith
  have hLnat : 0 < L := by exact_mod_cast hLpos
  set q := L / L₁
  set r := L % L₁
  have hdecomp : L = q * L₁ + r := by
    have := Nat.div_add_mod L L₁
    simp only [q, r]
    linarith [Nat.mul_comm L₁ (L / L₁)]
  have hr : (r : ℝ) < L₁ := by exact_mod_cast Nat.mod_lt L (by omega)
  have hP0 : 0 ≤ W.limCov p := W.limCov_nonneg p hp hp1
  have hblock : ∀ j < q, covSum p (W.interval m (o + j * L₁) L₁) ≤
      L₁ * W.topCov p L₁ m₁ := by
    intro j hj
    have hlen : o + j * L₁ + L₁ ≤ (W.pts m).length := by
      have : (j + 1) * L₁ ≤ q * L₁ := Nat.mul_le_mul_right _ hj
      nlinarith
    have hc := W.le_topCov p hp1 hm hlen
    have hlen' := W.length_interval hlen
    unfold cov at hc
    rw [hlen'] at hc
    have hL₁pos : (0 : ℝ) < L₁ := by positivity
    rw [div_le_iff₀ hL₁pos] at hc
    linarith
  have hsum : covSum p (W.interval m o L) ≤ q * (L₁ * W.topCov p L₁ m₁) + r := by
    rw [hdecomp, W.covSum_blocks p]
    have h₁ : (∑ j ∈ Finset.range q, covSum p (W.interval m (o + j * L₁) L₁)) ≤
        q * (L₁ * W.topCov p L₁ m₁) := by
      calc _ ≤ ∑ _j ∈ Finset.range q, L₁ * W.topCov p L₁ m₁ :=
            Finset.sum_le_sum fun j hj => hblock j (Finset.mem_range.mp hj)
        _ = _ := by simp
    have h₂ : covSum p (W.interval m (o + q * L₁) r) ≤ r := by
      refine (covSum_le_length p hp1 _).trans ?_
      have : (W.interval m (o + q * L₁) r).length ≤ r := by
        simp [interval, List.length_take]
      exact_mod_cast this
    linarith
  have htop0 : 0 ≤ W.topCov p L₁ m₁ := W.topCov_nonneg p hp hp1 L₁ m₁
  have hqL : (q : ℝ) * L₁ ≤ L := by
    have : q * L₁ ≤ L := by omega
    exact_mod_cast this
  have hmain : covSum p (W.interval m o L) < L * (W.limCov p + 3 * ε) := by
    have h₁ : (q : ℝ) * (L₁ * W.topCov p L₁ m₁) ≤ L * W.topCov p L₁ m₁ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hqL htop0
    have h₂ : (L : ℝ) * W.topCov p L₁ m₁ ≤ L * (W.limCov p + 2 * ε) :=
      mul_le_mul_of_nonneg_left hm₁.le hLpos.le
    have h₃ : (r : ℝ) < L * ε := by nlinarith
    nlinarith
  unfold cov
  rw [W.length_interval hoL, div_lt_iff₀ hLpos]
  linarith

end WinSys

end KLIndep.Windows
