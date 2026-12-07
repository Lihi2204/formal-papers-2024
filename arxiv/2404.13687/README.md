# Faster Game Solving by Fixpoint Acceleration (`arXiv:2404.13687`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Daniel Hausmann, *Faster Game Solving by Fixpoint Acceleration*
(`arXiv:2404.13687`, FICS 2024, DOI `10.4204/EPTCS.435.6`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or
megatheorem axioms.

## Source & Attribution

- **Title**: *Faster Game Solving by Fixpoint Acceleration*
- **Author(s)**: Daniel Hausmann
- **Copyright**: Copyright © 2024 Daniel Hausmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13687 (`arXiv:2404.13687v2`); DOI: https://doi.org/10.4204/EPTCS.435.6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Main Results

This package formalizes all definitions, equations, and lemmas of `arXiv:2404.13687`, reusing
canonical upstream definitions from `Mathlib`, `TauCeti`, `Cslib` (`Cslib.ωSequence`,
`Cslib.Logic.PL.Proposition`), and `CslibFrontier` (`Cslib.Logic.PL.Proposition.eval`):

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2404_13687.*`) | Module |
| :--- | :--- | :--- |
| Section 2: Arenas, plays, strategies, memory strategies, Emerson-Lei & parity games | `Player`, `Arena`, `MemoryStrategy`, `EmersonLeiGame`, `ParityGame`, `ParityGame.toEmersonLei_winningRegion` | `Games.lean` |
| Section 2, Equation (1) & Lemma 1 (parity fixpoint characterization) | `parityFixpoint`, `winningRegion_eq_parityFixpoint`, `exists_uniform_positional_winningStrategy`, `parityGame_determined` | `Fixpoints.lean` |
| Section 2, Lemma 2 (fixpoint games `G_e`) | `evalFixpoint`, `fixpointGame`, `evalFixpoint_eq_winningRegion_fixpointGame` | `Fixpoints.lean` |
| Section 3, Definition 3 (DAGs & positional DAGs) | `IsDAG`, `RealNode`, `ReachableViaDAG`, `IsPositionalDAG`, `isDAG_iff_no_infinite_play_in` | `DAGAttractor.lean` |
| Section 3, Definition 4 & Equation (2) (DAG attractor `DAttr_W`) | `CanAttractWithinDAG`, `dagAttractor`, `mem_dagAttractor_empty_iff` | `DAGAttractor.lean` |
| Section 4, Equation (3) (DAG-attractor fixpoint characterization) | `mem_winningRegion_iff_mem_evalFixpoint_dagAttractor`, `winningRegion_inter_realNodes_eq_evalFixpoint_dagAttractor`, `exists_glued_positional_winningStrategy_of_isPositionalDAG` | `DAGAttractor.lean` |
| Section 4: Universal-tree fixpoint oracle solver | `OrderedTree`, `universalTree`, `numLeaves_universalTree_le`, `exists_universalTree_embedding`, `OracleComp`, `solveNestedFixpointWithTree`, `run_solveNestedFixpointWithTree_universalTree`, `queries_solveNestedFixpointWithTree_le` | `UniversalTrees.lean` |
| Section 4, Lemma 5 (accelerated parity game solving via DAG attractors) | `parityGameDAGOracleSolver`, `solveParityGameViaDAG_eq`, `solveParityGameViaDAG_queries_exact`, `solveParityGameViaDAG_queries_quasipoly`, `solveParityGameViaDAG_queries_poly` | `AcceleratedSolver.lean` |
| Section 5, Definition 6 (economic LAR parity game `P(G)`) & linear branching | `LARPerm`, `rightmostPos`, `prefixColors`, `larUpdate`, `card_larUpdate_range_le`, `larUpdate_injective_iff`, `larParityGame` | `EmersonLeiLAR.lean` |
| Section 5, Lemma 7 (correctness of the LAR reduction) | `lar_play_parity_iff_el`, `mem_winningRegion_iff_lar`, `mem_winningRegionForall_iff_lar`, `emersonLei_determined`, `exists_memory_winningStrategy_emersonLei` | `EmersonLeiLAR.lean` |
| Section 5, Lemma 8 (DAG preservation, counterexample & repairs) & accelerated Emerson-Lei solving | `isDAG_larParityGame`, `lar_positional_dag_counterexample`, `isPositionalDAG_larParityGame`, `emersonLei_accelerated_solving` | `EmersonLeiLAR.lean` |
| Non-vacuity witnesses | `witnessParityGame_joint_nonvacuity`, `witnessELGame_joint_nonvacuity`, `larCounterexampleGame_standing_witness` | `Witnesses.lean` |

## Module Structure

- `Papers/arxiv_2404_13687.lean`: Umbrella module re-exporting all seven submodules.
- `Papers/arxiv_2404_13687/Games.lean`: Arenas, plays (`Cslib.ωSequence`), history-dependent and
  finite-memory strategies, Emerson-Lei games (`Cslib.Logic.PL.Proposition`), and parity games.
- `Papers/arxiv_2404_13687/Fixpoints.lean`: Nested fixpoints (`OrderHom.lfp`/`gfp`), transfinite
  ordinal signatures (`OrdinalApprox.lfpApprox`), fixpoint games `G_e`, Lemma 2, Lemma 1, and
  uniform positional determinacy of bounded parity games.
- `Papers/arxiv_2404_13687/DAGAttractor.lean`: Section 3 Definitions 3–4 (DAGs, positional DAGs,
  and the DAG attractor `dagAttractor`), Section 4 Equation (3) for arbitrary DAGs, and direct
  positional strategy gluing for positional DAGs.
- `Papers/arxiv_2404_13687/UniversalTrees.lean`: Ordered trees, Jurdziński–Lazić universal trees
  `universalTree`, exact leaf-count and universality theorems, black-box oracle computation model
  `OracleComp`, and the active-leaf universal-tree nested fixpoint solver.
- `Papers/arxiv_2404_13687/AcceleratedSolver.lean`: Combinatorial and real asymptotic bounds on
  universal trees and Section 4, Lemma 5: exact computation of `Win_G ∩ (V \ W)` with at most
  `2 * m ^ (Real.logb 2 k + 3) ≤ 2 * m ^ (4 * Real.logb 2 k)` queries to `DAttr_W` for `m ≥ 1`,
  `k ≥ 2`, and at most `2 * m ^ 5` queries when `k < Real.logb 2 m`.
- `Papers/arxiv_2404_13687/EmersonLeiLAR.lean`: Economic LAR permutations, Section 5 Definition 6,
  linear branching bound, Lemma 7, Emerson-Lei determinacy and `|C|!`-memory winning strategies,
  Lemma 8 disproof and repairs, and unconditional accelerated Emerson-Lei solving.
- `Papers/arxiv_2404_13687/Witnesses.lean`: Intended-domain joint non-vacuity witnesses on
  nontrivial finite parity games and Emerson-Lei games.

## Formalization Notes

### Section 5, Lemma 8 (`arXiv:2404.13687`)

The literal statement of Section 5, Lemma 8 asserts that if `W` is a **positional DAG**
in an Emerson-Lei game `G` with color set `C`, then `W × Π(C)` is a positional DAG in the LAR
parity game `P(G)`. While DAG-ness itself is preserved unconditionally (matching the cycle-projection
argument in the paper's proof), positional-DAG uniqueness and existence do not hold in
general when a node entering `W` carries a nontrivial color set `∅ ⊂ D ⊂ C`.

Specifically, `Papers.arxiv_2404_13687.larUpdate_injective_iff` proves that the economic LAR
update `π ↦ π @ D` is injective on `Π(C)` if and only if `D = ∅` or `D = C`. Whenever `∅ ⊂ D ⊂ C`,
two distinct permutations `π₁ ≠ π₂` map to the same updated permutation `πT = π₁ @ D = π₂ @ D`, so
two distinct real nodes `(v, π₁)` and `(v, π₂)` in `P(G)` both reach the same existential DAG node
`(w, πT)`.

- **Counterexample (`Papers.arxiv_2404_13687.lar_positional_dag_counterexample`)**: On the
  2-node, 2-color serial Emerson-Lei game `larCounterexampleGame` (`V = Bool`, `C = Bool`,
  `false ∈ V_∀` with color `{false}`, `true ∈ V_∃` with color `∅`, edges `false ↔ true`), `W = {true}`
  is a positional DAG in `G`, whereas `W × Π(Bool)` is not a positional DAG in `P(G)`. All standing
  hypotheses and nontriviality (`|V| = |C| = |Π(C)| = 2`, `false ∈ Win_G`) are verified in
  `Papers.arxiv_2404_13687.larCounterexampleGame_standing_witness`.
- **Repairs & Downstream Preservation**:
  1. `Papers.arxiv_2404_13687.isDAG_larParityGame` proves unconditional DAG preservation
     `IsDAG G.arena W → IsDAG (larParityGame G).arena (W ×ˢ Set.univ)` (matching the cycle-projection
     proof in Section 5).
  2. `Papers.arxiv_2404_13687.isPositionalDAG_larParityGame` proves the sharp positional-DAG
     repair: if `W` is a positional DAG in `G` and every node with an edge into `W` has empty color
     set (`G.color u = ∅`, while nodes exiting `W` may still carry arbitrary colors), then
     `W × Π(C)` is a positional DAG in `P(G)`.
  3. Because Section 4, Equation (3) (`mem_winningRegion_iff_mem_evalFixpoint_dagAttractor`) and
     Section 4, Lemma 5 (`solveParityGameViaDAG_eq`) hold for **every** DAG `W` (without requiring
     positionality), `Papers.arxiv_2404_13687.emersonLei_accelerated_solving` establishes the
     paper's full intended accelerated Emerson-Lei solving unconditionally for any DAG `W`.

## Modeling Notes

- **Fixpoint games (Section 2)**: In the table defining `G_e`, `u ∈ V_i` denotes
  `u ∈ U_i` (as written in the prose immediately following the table), and `G_e` may have deadlocks
  when a tuple slot is empty; our `Arena.IsValidFrom` handles deadlocks cleanly and coincides with
  standard serial semantics on serial arenas.
- **DAG attractor return step (Section 3, Definition 4 & Section 4, Lemma 5)**: The notation
  `v' ≠ v` in Definition 4 refers to the first positive-step return `n > 0` to `V' = V \ W` (as
  used throughout the proof of Lemma 5), allowing self-returns `v' = v` after traversing `W`.
- **Logarithm base and explicit constants in Section 4, Lemma 5**: We formalize the
  exact universal-tree query bound `m² · 2^(⌊log₂ m⌋) · choose (⌊log₂ m⌋ + ⌈k/2⌉) ⌈k/2⌉ + m`
  together with the explicit base-2 real bounds `2 * m ^ (Real.logb 2 k + 3)` and
  `2 * m ^ (4 * Real.logb 2 k)` (for `m ≥ 1`, `k ≥ 2`), as well as `2 * m ^ 5` whenever
  `k < Real.logb 2 m`.
- **Empty color sets in Section 5, Definition 6**: When `γ_C(v) = ∅`, the rightmost
  matched position is `p = 0` (`π[0] = ∅`, priority `0` if `∅ ⊨ φ_C` and `1` otherwise), giving
  priorities in `{0, ..., 2|C| + 1}`, which we shift by `+2` into `{2, ..., 2|C| + 3}` when
  invoking `dagAttractor`.
