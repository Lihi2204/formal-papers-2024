# Determinism in Multi-Soliton Automata (`arXiv:2409.06969`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of Henning Bordihn and Helena Schulz, *Determinism in Multi-Soliton Automata* (`arXiv:2409.06969`, EPTCS 407, 2024). All 21 definitions, 3 propositions, and 2 theorems in the compiled source (`main.tex`) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2409_06969`, exported via `Papers/arxiv_2409_06969.lean`.

## Source & Attribution

- **Title**: *Determinism in Multi-Soliton Automata*
- **Author(s)**: Henning Bordihn, Helena Schulz
- **Copyright**: Copyright © 2024 Henning Bordihn, Helena Schulz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06969 (`arXiv:2409.06969v1`); DOI: https://doi.org/10.4204/EPTCS.407.4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Two minor formal precision points in the definitions of `arXiv:2409.06969` (`main.tex`) required explicit clarification during formalization, each accompanied by a public standard-Lean-axioms witness theorem:

1. **Potential Successor Map (`def:potSucMap`, `main.tex:280, 307-308`)**: The displayed case split in `def:potSucMap` (`main.tex:280`) puts $n \neq n_i'$ in the movement branch and $n = n_i'$ in the exit branch ($\pi'(i) = 0$). Taken literally as a disjoint case split (`IsLiteralPotentialSuccessor`), a soliton whose entry and exit exterior nodes coincide ($n_i = n_i'$, as in $(1, 1)\bot$ and $(e, e)\|_1(e, e)\bot$ used in Figure 2, Proposition 2, and Proposition 3) is forced to exit immediately to `0` at step 1, contradicting `def:configTrail` item 2(b) (`main.tex:307-308`), which requires entering solitons to move into the graph before exiting. This is witnessed by `Papers.arxiv_2409_06969.literalPotentialSuccessor_forces_immediate_exit`. Accordingly, `IsPotentialSuccessor` allows a soliton at node $v$ to either step to an adjacent node or exit to `.wait 0` when $v = n_i'$, while `IsConfigTrail` enforces immediate graph entry (`step_one` and `step_ge_two` item 2(c)(ii)) and mandatory exit upon returning to $n_i'$ (`step_ge_two` item 2(c)(iii)).
2. **Connectedness in Indecomposable Soliton Graphs (`def:indecomp`, `main.tex:638, 641-643`)**: The prose immediately preceding `def:indecomp` (`main.tex:638`, citing Dassow–Jürgensen 1990) states that soliton graphs which remain connected after removing impervious paths are called indecomposable, whereas the formal environment (`main.tex:641-643`) omits the explicit connectedness clause. Without connectedness, the disconnected soliton graph $K_2 \sqcup K_2$ (`twoDisjointEdges` on `Fin 4`) has no impervious edges (hence no impervious paths) and is strongly deterministic, yet its underlying simple graph is not a tree; this is proved in `Papers.arxiv_2409_06969.disconnected_stronglyDeterministic_not_tree`. Accordingly, `WeightedGraph.IsIndecomposable` includes `G.graph.Connected` alongside the absence of impervious paths, matching `main.tex:638` and making Theorem 5 hold faithfully.
3. **Self-contained proof of Theorem 5 and Proposition 4 generality**: In `main.tex:739-741`, the forward direction of Theorem 5 appeals to Proposition 5.4 of Dassow–Jürgensen (1990) for single-soliton automata. Here we prove the full acyclicity direction directly and unconditionally from first principles (`Papers.arxiv_2409_06969.isTree_of_connected_stronglyDeterministic`) via alternating lassos and a corner-minimization descent, with zero external axioms. Proposition 4 (`stronglyDeterministic_of_isTree`) is proved for every soliton graph whose underlying graph is acyclic (`stronglyDeterministic_of_isAcyclic`), hence holds without requiring `IsIndecomposable`. For Proposition 3 (`exists_chestnut_not_perfectlyDeterministic`), we exhibit an explicit 6-vertex chestnut soliton graph `notPerfDetChestnut` on `Fin 6` with two distinct perfect total legal configuration trails for the 3-soliton burst `chestnutBurst`.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2409_06969.lean` | Top-level umbrella exporting all 11 submodules |
| `Papers/arxiv_2409_06969/Defs.lean` | Weighted graphs, soliton graphs, bursts, position maps, configuration trails, legal/total/perfect trails, multi-soliton automata, determinism notions, degree of non-determinism, impervious paths, indecomposability, chestnuts, and semantic API |
| `Papers/arxiv_2409_06969/Invariants.lean` | Soliton-graph preservation under `result`/`states`, finiteness of reachable states, and `degreeOfNondeterminism_eq_iff` |
| `Papers/arxiv_2409_06969/SingleSoliton.lean` | Dynamic weight-flipping (`flipEdge`, `walkGraphAt`), single-soliton trail constructors (`buildSingleTrail`, `singleTrail_of_dynamicWalk`, `singleTrail_of_isAltSimplePath`), and walk extraction |
| `Papers/arxiv_2409_06969/CombGraph.lean` | 5-vertex path graph `pathGraph5` (`g = 1`) and chain-and-comb family `combGraph m` (`g = m + 2`) with `m + 2` distinct single-soliton results |
| `Papers/arxiv_2409_06969/DegreeOfNondeterminism.lean` | **Theorem 1** (`exists_solitonAutomaton_degreeOfNondeterminism`): connectedness of the degree of non-determinism |
| `Papers/arxiv_2409_06969/Lasso.lean` | `AlternatingLasso`, `HasAlternatingLasso`, and disproof of strong determinism for odd alternating lassos |
| `Papers/arxiv_2409_06969/EvenLasso.lean` | Two-soliton chasing-trail construction proving that even (and hence all) alternating lassos refute strong determinism |
| `Papers/arxiv_2409_06969/CycleAccess.lean` | `SimpleCycle`, corner counts (`cornerCount`), rotations/reversals, and directed-edge accessibility in lasso-free connected soliton graphs |
| `Papers/arxiv_2409_06969/Acyclicity.lean` | Shortcut lemma and corner-minimization descent proving `isTree_of_connected_stronglyDeterministic` |
| `Papers/arxiv_2409_06969/TreeDeterminism.lean` | **Proposition 4** (`stronglyDeterministic_of_isTree`, `stronglyDeterministic_of_isAcyclic`) |
| `Papers/arxiv_2409_06969/GraphDeterminism.lean` | **Proposition 2** (`not_stronglyDeterministic_of_isChestnut`), **Proposition 3** (`exists_chestnut_not_perfectlyDeterministic`), **Theorem 5** (`stronglyDeterministic_iff_isTree`), and public non-vacuity / formalization-note witnesses |

## Statement Correspondence

Every compiled definition, proposition, and theorem in `main.tex` maps 1:1 into `namespace Papers.arxiv_2409_06969`:

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition (`def:solGraph`, L139–154) | `WeightedGraph`, `WeightedGraph.IsSolitonGraph` |
| Definition (`def:burst`, L184–203) | `Burst`, `Burst.length`, `Burst.symbol`, `Burst.delay`, `Burst.arrivalTime`, `IsBurstFor`, `IsBurstSetFor` |
| Definition (`def:posMap`, L213–218) | `SolitonPos`, `PositionMap` |
| Definition (`def:iniPosMap`, L226–238) | `initialPosMap` |
| Definition (`def:finPosMap`, L260–263) | `IsFinalPosMap` |
| Definition (`def:potSucMap`, L269–284) | `IsPotentialSuccessor` (with literal comparison `IsLiteralPotentialSuccessor`) |
| Definition (`def:configTrail`, L289–373) | `Configuration`, `IsConfigurationFor`, `IsWeightUpdate`, `IsConfigTrail`, `IsLegalTrail`, `IsTotalTrail`, `IsPartialTrail`, `IsTotalLegalConfigTrail` |
| Definition (Soliton Path, L387–400) | `solitonPath`, `IsUsedBySolitonInTrail` |
| Definition (`def:result`, L403–410) | `result`, `resultOfSet`, `resultIter`, `states` |
| Definition (`def:MultSolAuto`, L435–444) | `SemiAutomaton`, `solitonAutomatonTrans`, `solitonAutomaton` |
| Definition (`def:det`, L454–462) | `AutomatonIsDeterministic`, `AutomatonIsStronglyDeterministic` |
| Definition (`def:sc`, L476–480) | `possibleSuccessors` |
| Definition (`def:succEquiv`, L482–488) | `SuccEquiv` |
| Definition (`def:imperfect`, L490–495) | `IsImperfectTrail`, `IsPerfectTrail` |
| Definition (`def:perfectDet`, L520–522) | `AutomatonIsPerfectlyDeterministic` |
| Definition (Degree of Non-Determinism, L530–533) | `degreeOfNondeterminism` |
| **Theorem 1** (L535–600) | `exists_solitonAutomaton_degreeOfNondeterminism` |
| Definition (`def:graphDet`, L608–617) | `WeightedGraph.IsDeterministic`, `WeightedGraph.IsStronglyDeterministic`, `WeightedGraph.IsPerfectlyDeterministic` |
| Definition (`def:usedEdge`, L628–631) | `IsUsedEdgeInTrail` |
| Definition (`def:imperv`, L633–635) | `WeightedGraph.IsImperviousEdge`, `WeightedGraph.IsImperviousPath` |
| Definition (`def:indecomp`, L641–643) | `WeightedGraph.IsIndecomposable` |
| Definition (`def:chestnut`, L645–652) | `WeightedGraph.IsChestnut` |
| **Proposition 2** (`prop:chestnut`, L656–681) | `not_stronglyDeterministic_of_isChestnut` |
| **Proposition 3** (L701–711) | `exists_chestnut_not_perfectlyDeterministic` |
| **Proposition 4** (`prop:tree`, L720–732) | `stronglyDeterministic_of_isTree`, `stronglyDeterministic_of_isAcyclic` |
| **Theorem 5** (L734–741) | `stronglyDeterministic_iff_isTree` |
| Non-vacuity & Formalization Note witnesses | `notPerfDetChestnut_isChestnut`, `pathGraph3_isTree_and_indecomposable`, `literalPotentialSuccessor_forces_immediate_exit`, `disconnected_stronglyDeterministic_not_tree` |
