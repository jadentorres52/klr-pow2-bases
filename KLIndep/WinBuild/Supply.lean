module

public import KLIndep.WinBuild.Recursion
public import KLIndep.Windows.Pools

/-!
# The Liu–Meng construction with blocks in few windows

`exists_window_sequence`: for a window system `W`, a family of strategies and budget functions
`K, L`, there is a block sequence with all the stage estimates of the Liu–Meng construction (so
the block law makes almost every sequence KL-random) and the `2|p|` descriptions, such that each
block `n` lies in at most `w` windows of `W` for some `w` and has a description with
`K w · |p| + L n w + 1 ≤ rank`.
-/

@[expose] public section

noncomputable section

namespace KLIndep.Windows

open KLBase KLGen ConfinedStageConstruction

variable {𝔯 𝔭 : ℕ} [NeZero 𝔯] [Fact (1 < 𝔯)] [Fact 𝔭.Prime] [Fact (𝔭 ∣ 𝔯)]

/-- A list of positions lies in at most `w` windows. -/
def InWindows (W : WinSys) (w : ℕ) (G : List ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ w ∧ ∀ b ∈ G, ∃ m ∈ S, b ∈ W.pts m

theorem inWindows_expand (W : WinSys) {w : ℕ} {T : List (ℕ × ℕ × ℕ)} (hT : T.length = w) :
    InWindows W w (expand W T) := by
  classical
  refine ⟨(T.map Prod.fst).toFinset, ?_, ?_⟩
  · exact (List.toFinset_card_le _).trans (by simp [hT])
  · intro b hb
    simp only [expand, List.mem_flatMap] at hb
    obtain ⟨x, hx, hbx⟩ := hb
    exact ⟨x.1, List.mem_toFinset.mpr (List.mem_map_of_mem hx), W.mem_pts_of_mem_interval hbx⟩

theorem window_poolSupply (W : WinSys) (s : ℕ → Strategy 𝔯) :
    ∃ H : ℕ → Set (ℕ → Fin 𝔯), (∀ i, MeasurableSet (H i)) ∧
      PoolSupplyQ s H (fun _ w G => InWindows W w G) := by
  obtain ⟨H, hH, hpools⟩ := exists_fixed_partitions_window_pools W (fun i => (s i).normalize.scan)
  refine ⟨H, hH, ?_⟩
  intro n η hη z
  obtain ⟨τ, hτ0, hτ1, w, -, e, he⟩ := hpools (n + 1) η hη z
  refine ⟨τ, hτ0, hτ1, w, e, ?_⟩
  filter_upwards [he] with M hM
  obtain ⟨T, hTe, hgood, hTw, -, -⟩ := hM
  exact ⟨expand W T, hTe, hgood, inWindows_expand W hTw⟩

/-- The window-confined construction. -/
theorem exists_window_sequence (W : WinSys) (K : ℕ → ℕ) (L : ℕ → ℕ → ℕ)
    (s : ℕ → Strategy 𝔯) :
    ∃ (H : ℕ → Set (ℕ → Fin 𝔯)) (B : ℕ → AffineBlock 𝔯 𝔭) (V : ℕ → ℕ),
      Pairwise (fun i j => Disjoint (B i).support (B j).support) ∧
      (∀ i, StageEstimates B (s i).normalize.scan (s i).wager V (H i) i) ∧
      (∀ n : ℕ, ∃ (p : List Bool) (c : AffineCode.Data),
        c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
          2 * p.length + n + 1 ≤ AffineCode.rank c ∧ AffineCode.event 𝔯 𝔭 c = (B n).event) ∧
      ∀ n, ∃ (w : ℕ) (S : Finset ℕ), S.card ≤ w ∧
        (∀ b ∈ (B n).support, ∃ m ∈ S, b ∈ W.pts m) ∧
        ∃ (p : List Bool) (c : AffineCode.Data),
          c ∈ AffineDescription.run p ∧ AffineCode.valid 𝔭 c = true ∧
            AffineCode.rank c = (B n).rank ∧ K w * p.length + L n w + 1 ≤ AffineCode.rank c ∧
            AffineCode.event 𝔯 𝔭 c = (B n).event := by
  obtain ⟨H, hH, hpool⟩ := window_poolSupply W s
  obtain ⟨B, V, hdis, hest, hdesc, hQ⟩ :=
    exists_sequenceQ (𝔭 := 𝔭) K L s H hH (fun _ w G => InWindows W w G) hpool
  refine ⟨H, B, V, hdis, hest, hdesc, fun n => ?_⟩
  obtain ⟨w, G, ⟨S, hS, hSG⟩, hsub, p, c, hp, hv, hr, hb, he⟩ := hQ n
  exact ⟨w, S, hS, fun b hb' => hSG b (List.mem_toFinset.mp (hsub hb')), p, c, hp, hv, hr, hb, he⟩

end KLIndep.Windows
