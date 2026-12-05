module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.PursuitGame
public import Papers.arxiv_2409_16279.Configurations
public import Papers.arxiv_2409_16279.CycleStep
public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.KiteInsertion
public import Papers.arxiv_2409_16279.KiteShrink
public import Papers.arxiv_2409_16279.PathStep
public import Papers.arxiv_2409_16279.Planarisation
public import Papers.arxiv_2409_16279.ShortestPathGuard

/-!
# Main Cop-Number Bounds for 1-Planar Graphs

Assembles the final pursuit-evasion bounds of Prosenjit Bose, Jean-Lou De Carufel, Anil
Maheshwari, and Karthik Murali, *On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`),
proved under standard Lean axioms on `SimpleGraph`, `SimpleGraph.fastCopNumber`,
`Digraph.IsCopWin`, `InGHat`, `HasAtMostGammaXCrossings`, and `PlanarizedOnePlane`:

- `isCopWin_of_planarized_hasAllKiteEdges`: 21 cops capture the robber on any finite connected
  graph admitting an all-kite-edge planarised 1-plane graph, via strong induction on the
  unguarded complement `(Set.univ \ st.L).ncard` using `base_iteration_captures`,
  `path_config_step`, and `cycle_config_step`.
- `thm_main`: every finite connected graph in $\hat{\mathcal{G}}$ satisfies
  `G.fastCopNumber 1 ≤ 21`.
- `prop_gamma_add_21_cops`: every finite connected graph admitting a 1-planar drawing with at most
  $\gamma$ $\times$-crossings satisfies `G.fastCopNumber 1 ≤ γ + 21`.
- `witness_thm_main_K4`, `witness_prop_gamma_add_21_cops_oneX`: concrete non-vacuity checks
  instantiating both main theorems jointly on connected 1-planar graphs with active crossings.

## Source correspondence

- `main.tex`, Section 4, `\label{thm: main theorem}` (lines
  371–373): `isCopWin_of_planarized_hasAllKiteEdges`, `thm_main`.
- `main.tex`, Section 5, `\label{prop: gamma + 21 cops}` (lines
  651–657): `prop_gamma_add_21_cops`.
- Standing Cops-and-Robbers assumptions `[Finite V]` and `G.Connected` are explicit on the main
  theorems.
-/

public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph

universe u

section MainBounds

private lemma connected_induce_reachable {V : Type u} (G' : SimpleGraph V) (v : V) :
    (G'.induce {w : V | G'.Reachable v w}).Connected := by
  let C_v : Set V := {w : V | G'.Reachable v w}
  have hwalk : ∀ {a b : V} (p : G'.Walk a b) (ha : a ∈ C_v),
      (G'.induce C_v).Reachable ⟨a, ha⟩ ⟨b, ha.trans p.reachable⟩ := by
    intro a b p
    induction p with
    | nil =>
      intro ha
      exact SimpleGraph.Reachable.refl _
    | @cons a₁ b₁ c₁ hadj q ih =>
      intro ha₁
      have hb₁ : b₁ ∈ C_v := ha₁.trans hadj.reachable
      have hadj_ind : (G'.induce C_v).Adj ⟨a₁, ha₁⟩ ⟨b₁, hb₁⟩ := hadj
      exact hadj_ind.reachable.trans (ih hb₁)
  have hv_mem : v ∈ C_v := SimpleGraph.Reachable.refl v
  have : Nonempty ↥C_v := ⟨⟨v, hv_mem⟩⟩
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  obtain ⟨px⟩ := hx
  obtain ⟨py⟩ := hy
  exact (hwalk px hv_mem).symm.trans (hwalk py hv_mem)

/-- Any finite connected simple graph admitting an all-kite-edge planarisation
`P : PlanarizedOnePlane G` is 21-cop-win at speed `1`. -/
theorem isCopWin_of_planarized_hasAllKiteEdges {V : Type u} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges) :
    G.toDigraph.IsCopWin 1 21 := by
  classical
  have : Finite (V ⊕ P.C) := P.finite_sum
  obtain ⟨v₀⟩ := hconn.nonempty
  refine ⟨fun _ : Fin 21 ↦ v₀, fun r₀ ↦ base_iteration_captures hconn P v₀ r₀ ?_⟩
  suffices h : ∀ (n : ℕ) (st : IterationState P) (c : Fin 21 → V) (r : V),
      (Set.univ \ st.L).ncard = n → st.Active c r → G.toDigraph.CopCapturesFrom 1 c r from
    fun st c r hact ↦ h (Set.univ \ st.L).ncard st c r rfl hact
  intro n
  refine Nat.strongRecOn n fun n ih st c r hcard hact ↦ ?_
  have hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r' := by
    intro st' c' r' hssub hact'
    obtain ⟨x, hx_in, hx_not⟩ := Set.not_subset.mp hssub.2
    have hdiff_sub : Set.univ \ st'.L ⊂ Set.univ \ st.L := by
      refine ⟨Set.sdiff_subset_sdiff_right hssub.1, fun hsub ↦ hx_not ?_⟩
      by_contra hx_notin
      exact (hsub ⟨Set.mem_univ x, hx_notin⟩).2 hx_in
    have hlt : (Set.univ \ st'.L).ncard < n := by
      rw [← hcard]
      exact Set.ncard_lt_ncard hdiff_sub (Set.toFinite _)
    exact ih (Set.univ \ st'.L).ncard hlt st' c' r' rfl hact'
  cases hcfg_eq : st.cfg with
  | path t₁ T₁ p hp hcfg =>
    exact path_config_step hconn P hK st t₁ T₁ p hp hcfg hcfg_eq hact hcont
  | cycle t₁ t₂ hne T₁ T₂ D hcfg =>
    exact cycle_config_step hconn P hK st t₁ t₂ hne T₁ T₂ D hcfg hcfg_eq hact hcont

/-- Every finite connected 1-planar graph admitting a 1-planar drawing without $\times$-crossings
(`InGHat G`) has cop-number at most `21`. -/
theorem thm_main {V : Type u} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hG : InGHat G) : G.fastCopNumber 1 ≤ 21 := by
  obtain ⟨⟨P, hK⟩⟩ := exists_planarized_hasAllKiteEdges hG
  rw [SimpleGraph.fastCopNumber_def]
  exact Digraph.fastCopNumber_le_of_isCopWin
    (isCopWin_of_planarized_hasAllKiteEdges hconn P hK)

/-- Every finite connected 1-planar graph admitting a 1-planar drawing with at most `γ`
$\times$-crossings (`HasAtMostGammaXCrossings G γ`) has cop-number at most `γ + 21`. -/
theorem prop_gamma_add_21_cops {V : Type u} [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {γ : ℕ} (hG : HasAtMostGammaXCrossings G γ) : G.fastCopNumber 1 ≤ γ + 21 := by
  obtain ⟨m, hm, pin, G', hle, hpin, ⟨⟨P', hK'⟩⟩⟩ :=
    exists_pin_subgraph_planarized_hasAllKiteEdges hG
  refine (fastCopNumber_le_add_of_pin_subgraph hconn hle pin hpin fun v ↦ ?_).trans
    (Nat.add_le_add_right hm 21)
  let C_v : Set V := {w : V | G'.Reachable v w}
  have hconn_v : (G'.induce C_v).Connected := connected_induce_reachable G' v
  exact isCopWin_of_planarized_hasAllKiteEdges hconn_v (P'.induce C_v)
    (P'.induce_hasAllKiteEdges C_v hK')

end MainBounds

section NonVacuity

/-- Joint non-vacuity check for `thm_main`: `K₄` is finite and connected, belongs to
$\hat{\mathcal{G}}$ via a square drawing with a genuine crossing `s(s(0, 2), s(1, 3))`, and
satisfies `(⊤ : SimpleGraph (Fin 4)).fastCopNumber 1 ≤ 21`. -/
theorem witness_thm_main_K4 :
    (⊤ : SimpleGraph (Fin 4)).Connected ∧
      InGHat (⊤ : SimpleGraph (Fin 4)) ∧
      (⊤ : SimpleGraph (Fin 4)).EdgePairCrosses witnessK4Pos witnessK4Arc s(s(0, 2), s(1, 3)) ∧
      (⊤ : SimpleGraph (Fin 4)).fastCopNumber 1 ≤ 21 := by
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ .rfl else ((SimpleGraph.top_adj _ _).mpr h).reachable⟩
  exact ⟨hconn, inGHat_completeGraph_fin4, edgePairCrosses_witnessK4,
    thm_main hconn inGHat_completeGraph_fin4⟩

/-- Joint non-vacuity check for `prop_gamma_add_21_cops`: `witnessOneXGraph` is finite and
connected, has a 1-planar drawing with exactly `1` $\times$-crossing, and satisfies
`witnessOneXGraph.fastCopNumber 1 ≤ 1 + 21`. -/
theorem witness_prop_gamma_add_21_cops_oneX :
    witnessOneXGraph.Connected ∧
      HasAtMostGammaXCrossings witnessOneXGraph 1 ∧
      xCrossingCount witnessOneXGraph witnessOneXPos witnessOneXArc = 1 ∧
      witnessOneXGraph.fastCopNumber 1 ≤ 1 + 21 :=
  ⟨connected_witnessOneXGraph, hasAtMostGammaXCrossings_witnessOneXGraph,
    xCrossingCount_witnessOneXGraph,
    prop_gamma_add_21_cops connected_witnessOneXGraph hasAtMostGammaXCrossings_witnessOneXGraph⟩

end NonVacuity

end Papers.arxiv_2409_16279

end
