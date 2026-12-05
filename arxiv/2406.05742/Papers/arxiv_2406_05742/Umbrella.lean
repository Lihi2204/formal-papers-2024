module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyothi Krishnan, Neeldhara Misra, Saraswati
   Girish Nanoti, "A Little Aggression Goes a Long Way", arXiv:2406.05742,
   https://arxiv.org/abs/2406.05742. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05742.Defs
public import Papers.arxiv_2406_05742.CompleteAndStar
public import Papers.arxiv_2406_05742.MultiColoredClique
public import Papers.arxiv_2406_05742.OptimalResponseDefs
public import Papers.arxiv_2406_05742.OptimalResponseNP
public import Papers.arxiv_2406_05742.OptimalResponseReductionDefs
public import Papers.arxiv_2406_05742.OptimalResponseReductionProof
public import Papers.arxiv_2406_05742.OptimalResponse
public import Papers.arxiv_2406_05742.MatchingsBase
public import Papers.arxiv_2406_05742.Matchings
public import Papers.arxiv_2406_05742.MatchingsCounterexample
public import Papers.arxiv_2406_05742.CyclesBase
public import Papers.arxiv_2406_05742.Cycles
public import Papers.arxiv_2406_05742.MicroAggressionPaths
public import Papers.arxiv_2406_05742.MicroAggression

/-!
# Formalization of *A Little Aggression Goes a Long Way* (`arXiv:2406.05742`)

Root export module for the Lean 4 formalization of Jyothi Krishnan, Neeldhara Misra, and
Saraswati Girish Nanoti, *A Little Aggression Goes a Long Way* (`arXiv:2406.05742`).

All results verify under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s. See `Papers/arxiv_2406_05742/README.md` for full source attribution, theorem
mapping, Case-2 refutations, and formalization notes.
-/

namespace Papers.arxiv_2406_05742

public section

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

/-- Non-degenerate joint witness for `OptimalResponse`, `BipartiteOptimalResponse`, and
`ConnectedEqualBudgetBipartiteOptimalResponse`: exhibits a 4-vertex connected equal-budget
bipartite YES-instance (`yesInstance`) and a distinct NO-instance (`noInstance`). -/
theorem witness_optimalResponse_nondegenerate :
    yesInstance ∈ ConnectedEqualBudgetBipartiteOptimalResponse ∧
    yesInstance ∈ BipartiteOptimalResponse ∧
    yesInstance ∈ OptimalResponse ∧
    noInstance ∉ OptimalResponse ∧
    4 ≤ yesInstance.graph.vertices.length := by
  have hY := yesInstance_mem
  have hN := noInstance_props
  refine ⟨hY, ⟨hY.2.2.1, hY.2.2.2⟩, hY.2.2.2, hN.2.2.2, ?_⟩
  decide

/-- Non-degenerate joint witness for `MultiColoredClique`: a 2-color, 3-vertex-per-color instance
(6 vertices total) belonging to `MultiColoredClique` whose polynomial-time reduction lands in
`ConnectedEqualBudgetBipartiteOptimalResponse`. -/
theorem witness_multiColoredClique_nondegenerate :
    ∃ x : MultiColoredCliqueInstance,
      x.numColors = 2 ∧ x.classSize = 3 ∧
      x ∈ MultiColoredClique ∧
      mccToOR x ∈ ConnectedEqualBudgetBipartiteOptimalResponse := by
  let x : MultiColoredCliqueInstance :=
    { numColors := 2
      classSize := 3
      edges := [(0, 3)] }
  have hx : x ∈ MultiColoredClique := by
    refine ⟨fun _ => ⟨0, by decide⟩, fun i j hne => ?_⟩
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact ⟨by decide, by decide, by decide, Or.inl (by simp [x])⟩
    · exact ⟨by decide, by decide, by decide, Or.inr (by simp [x])⟩
    · exact (hne rfl).elim
  refine ⟨x, rfl, rfl, hx, ?_⟩
  rcases mccToOR_mem_iff x with ⟨hmem, _⟩ | ⟨_, hnot, _⟩
  · exact hmem
  · exact (hnot hx).elim

/-- Non-degenerate witness that `matchingGraph m` has `2 * m` vertices and that its top subgraph
is a genuine `SimpleGraph.Subgraph.IsPerfectMatching` (instantiated at `m = 6` for the Section 4.1
Theorem Part (b) refutation and `m = 4` for the matching winning/refutation theorems). -/
theorem witness_matchingGraph_isPerfectMatching (m : ℕ) :
    (⊤ : (matchingGraph m).Subgraph).IsPerfectMatching ∧
    Fintype.card (Fin m × Bool) = 2 * m := by
  refine ⟨⟨?_, fun _ => trivial⟩, ?_⟩
  · intro v _
    refine ⟨(v.1, !v.2), ⟨rfl, by cases v.2 <;> simp⟩, ?_⟩
    rintro ⟨j, b⟩ ⟨hij, hne⟩
    rcases hij with rfl
    cases hb : v.2 <;> cases b <;> simp_all
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- Non-degenerate joint witness instantiating the Section 4.1 matching refutations, Section 4.2
short-cycle repair, Section 5 Micro Aggression path/cycle theorems, and Section 1 complete/star
drawing theorems on concrete multi-vertex graphs. -/
theorem witness_game_theorems_nondegenerate :
    (¬ HasStrongWinningStrategy (matchingGraph 6) 11 12 .raj) ∧
    (¬ HasDrawingStrategy (matchingGraph 4) 2 2 .lata) ∧
    HasWinningStrategy (matchingGraph 4) 10 10 .raj ∧
    HasDrawingStrategy (SimpleGraph.cycleGraph 5) 3 3 .lata ∧
    (¬ HasDrawingStrategy (SimpleGraph.cycleGraph 5) 2 2 .lata) ∧
    HasMicroWinningStrategy (SimpleGraph.pathGraph 5) 3 3 .lata ∧
    HasMicroDrawingStrategy (SimpleGraph.cycleGraph 5) 5 5 .raj ∧
    (¬ HasMicroDrawingStrategy (SimpleGraph.cycleGraph 7) 7 7 .raj) ∧
    HasDrawingStrategy (⊤ : SimpleGraph (Fin 4)) 5 5 .lata ∧
    HasDrawingStrategy (starGraph 4) 5 5 .raj :=
  ⟨not_raj_strongWinningStrategy_six_edges_eleven_twelve,
   not_lata_drawingStrategy_matching_four_two,
   raj_winningStrategy_four_edges_ten (by decide),
   lata_drawingStrategy_cycle5_of_ne_two (by decide),
   not_lata_drawingStrategy_cycle5_two_troops,
   lata_winningStrategy_microAggression_path5 (by decide),
   raj_drawingStrategy_microAggression_cycle5 5,
   not_raj_drawingStrategy_microAggression_cycle7,
   lata_drawingStrategy_completeGraph (by decide) 5,
   raj_drawingStrategy_starGraph (by decide) 5⟩

end

end Papers.arxiv_2406_05742
