# Breaking the Bellman-Ford Shortest-Path Bound (`arXiv:2410.23383`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Amr Elmasry, *"Breaking the Bellman-Ford Shortest-Path Bound"* (`arXiv:2410.23383`).

All sound definitions, background invariants (Sections 2.5–2.6), procedures (`Expand`, `Connect`,
`Adjust-Weights`), Lemmas 1–5, and unconditional correctness and `|V|`-iteration termination of the
Snakes Algorithm are proved in full. In addition, three key downstream claims of the preprint —
Lemma 6, the `< √(2n)` iteration bound and inductive invariant of Theorem 1,
and the iteration bound of Theorem 2 for the Improved Snakes Algorithm — are refuted by explicit
strictly acyclic counterexample families satisfying all standing and local hypotheses of the paper.
The asymptotic running-time claims strictly dependent on those refuted iteration bounds (Corollary 1
and the running-time claim of Theorem 2) are accordingly omitted.

## Source & Attribution

- **Title**: *Breaking the Bellman-Ford Shortest-Path Bound*
- **Author(s)**: Amr Elmasry
- **Copyright**: Copyright © 2024 Amr Elmasry (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.23383 (`arXiv:2410.23383`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2410_23383.lean`: root umbrella importing all four submodules.
- `Papers/arxiv_2410_23383/Defs.lean`: `WeightedDigraph` on Mathlib's `Digraph V`, reduced-cost
  graphs `reweight`, subgraphs `admissibleDigraph` (`G⁻`), `nonnegDigraph` (`G⁺`), and
  `zeroDigraph`, `DirectedWalk`, Section 2.5 potential reweighting invariance, Section 2.6
  acyclicity of `G⁻` and zero-cycle contraction lifting, finite-graph cycle elimination, and
  `Snake` / `Snake.IsMaximal`.
- `Papers/arxiv_2410_23383/Potentials.lean`: finite Bellman-Ford shortest-walk potential engine
  (`relaxStep`, `shortestDist`), artificial-source distances `deltaDist` and `capZero`, and
  Lemma 1 (`lemma1_potentials`).
- `Papers/arxiv_2410_23383/Procedures.lean`: topological ordering existence
  (`exists_topologicalOrder_of_isAcyclic`), literal `Expand` (`expandTopo`) and equivalence with
  `expandPotential`, Lemma 2 (`lemma2_extend_shortest_*`), literal Extract-Min Dijkstra `Connect`
  (`connectDijkstra`) and equivalence with `connectPotential`, Lemma 4
  (`lemma4_remains_nonnegative`), Lemma 3 (`lemma3_connect_shortest_*`), `Adjust-Weights`,
  Lemma 5 (`lemma5_change_weights`), Algorithms 7–8 (`snakesStep`, `snakesIter`,
  `snakesIterations`, `improvedSnakesStepLiteral`, `improvedSnakesStepWithAdjust`), and
  unconditional `|V|`-iteration termination (`snakes_terminates_in_card_steps`).
- `Papers/arxiv_2410_23383/Counterexamples.lean`: explicit strictly acyclic counterexamples
  refuting Lemma 6, Theorem 1 (dense and sparse families, plus the inductive distance invariant),
  and Theorem 2, together with joint standing-hypothesis non-vacuity (`standing_hypotheses_nonvacuous`).

## Formalized Positive Results

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §2.5 Potentials & reduced weights (`main.tex:195–205`) | `Papers.arxiv_2410_23383.WeightedDigraph.walkWeight_reweight`, `cycleWeight_reweight`, `walkWeight_reweight_le_iff`, `noNegativeCycle_reweight_iff` | Telescoping walk-weight identity, cycle-weight invariance, shortest-path and negative-cycle preservation |
| §2.6 Admissible subgraph & zero cycles (`main.tex:207–213`) | `Papers.arxiv_2410_23383.WeightedDigraph.admissibleDigraph_isAcyclic_of_noNonposCycle`, `admissibleDigraph_reweight_isAcyclic`, `reweight_lift_zero_cycles` | Acyclicity of `G⁻` without nonpositive cycles, invariance under reweighting, lifting potentials from zero-cycle contraction |
| Lemma 1 (`\label{potentials}`, `main.tex:275–296`) | `Papers.arxiv_2410_23383.lemma1_potentials`, `capZero_deltaDist_eq_shortestDist` | Setting `d[x] = min{δ[x], 0}` from the artificial source `s'` makes all reduced arc weights nonnegative |
| Algorithm `Expand` & Lemma 2 (`\label{extend-shortest}`, `main.tex:318–359`) | `Papers.arxiv_2410_23383.exists_topologicalOrder_of_isAcyclic`, `expandTopo_eq_expandPotential`, `lemma2_extend_shortest_admissible_nonneg`, `lemma2_extend_shortest_pos_of_zero`, `lemma2_extend_shortest_snake_growth` | Topological-sort relaxation equals `expandPotential`; arcs of `G⁻` turn nonnegative; surviving snakes grow in length by at least `1` under `Expand` |
| Algorithm `Connect` & Lemma 3 (`\label{connect-shortest}`, `main.tex:369–411`) | `Papers.arxiv_2410_23383.connectDijkstra_eq_connectPotential`, `lemma3_connect_shortest_first_snake`, `lemma3_connect_shortest_nonneg_segment`, `lemma3_connect_shortest_passive_cut` | Extract-Min Dijkstra on `G⁺` settles the first snake and following nonnegative segment on `𝒯`, connecting to the next snake or creating a passive cut |
| Lemma 4 (`\label{remains-nonnegative}`, `main.tex:414–422`) | `Papers.arxiv_2410_23383.lemma4_remains_nonnegative` | Arcs with nonnegative weight before `Connect` attain nonnegative reduced weight after `Connect` |
| `Adjust-Weights` & Lemma 5 (`\label{change-weights}`, `main.tex:432–456`) | `Papers.arxiv_2410_23383.lemma5_change_weights`, `snakesIter_nonneg_of_nonneg` | Nonnegative arcs remain nonnegative after `Expand`, `Connect`, and `Adjust-Weights` |
| Algorithm 7 termination (`main.tex:469–481`) | `Papers.arxiv_2410_23383.snakes_terminates_in_card_steps`, `snakesIterations_le_card`, `snakesIter_eq_reweight` | Unconditional correctness and termination of the Snakes Algorithm in at most `|V|` iterations on any graph without nonpositive cycles |
| Standing-hypothesis non-vacuity | `Papers.arxiv_2410_23383.standing_hypotheses_nonvacuous` | Joint inhabitation of `IsAcyclic`, `NoNonposCycle`, and `HasNegativeArc` on non-degenerate finite graphs |

## Refuted Key Results

- **Lemma 6 (`\label{j-times}`, `main.tex:483–486`, `arXiv:2410.23383`)** — refuted by
  `Papers.arxiv_2410_23383.refute_lemma6_j_times` and
  `Papers.arxiv_2410_23383.exists_counterexample_lemma6_j_times`: on the 8-vertex, 9-arc
  strictly acyclic graph `lemma6Counterexample`, after `j - 1 = 2` iterations of Algorithm 7,
  arc `(6, 7)` remains strictly negative (`-1 < 0`), yet every snake with head `(6, 7)` has
  length at most `2 < 3 = j` (its unique maximal snake is `5 → 6 → 7` of length `2`, shrinking
  from length `3` after iteration `1`). Downstream results not formalized (depend on refuted
  Lemma 6): Corollary 1 (`main.tex:524–526`) and the running-time claim of Theorem 2
  (`main.tex:555–557`).
- **Theorem 1 (`main.tex:497–522`, `arXiv:2410.23383`)** — iteration bound and inductive distance
  invariant for Algorithm 7 refuted by `Papers.arxiv_2410_23383.snakesHardGraph_iterations_eq`,
  `Papers.arxiv_2410_23383.refute_theorem1_sqrt_bound`,
  `Papers.arxiv_2410_23383.refute_theorem1_bigO_sqrt`,
  `Papers.arxiv_2410_23383.refute_theorem1_inductive_invariant`,
  `Papers.arxiv_2410_23383.snakesSparseHardGraph_iterations_eq`, and
  `Papers.arxiv_2410_23383.refute_theorem1_sparse`: on the strictly acyclic family
  `snakesHardGraph k` (`n = 2k` vertices, `m = k(k+1)/2` arcs), Algorithm 7 executes exact
  `k = n / 2` iterations (violating `j' < √(2n)` and `j'(j'+1)/2 ≤ n` for all `k ≥ 4`, and
  refuting any `O(√n)` bound); on `snakesHardGraph 6` (`n = 12`), after `j = 5` iterations arc
  `(10, 11)` remains negative while every walk has length at most `11 < 15 = j(j+1)/2`; and on
  the sparse strictly acyclic family `snakesSparseHardGraph k` (`n = 3k`, `m ≤ 4k`), Algorithm 7
  still executes exact `k = n / 3` iterations (`> √(2n)` for all `k ≥ 7`). Downstream results not
  formalized (depend on refuted Theorem 1): Corollary 1 (`main.tex:524–526`).
- **Theorem 2 (`main.tex:555–568`, `arXiv:2410.23383`)** — iteration bound for Algorithm 8 (The
  Improved Snakes Algorithm) refuted by
  `Papers.arxiv_2410_23383.improvedSnakesStepLiteral_eq_snakesStep`,
  `Papers.arxiv_2410_23383.improvedExpansionCount_snakesHardGraph_eq_one`, and
  `Papers.arxiv_2410_23383.refute_theorem2_improved_snakes`: for all `k ≥ 80`,
  `snakesHardGraph k` satisfies `n · ⌈log₂ n⌉ ≤ m` (and hence `n · log n ≤ m` for both `log₂ n`
  and `ln n`), giving repetition count `c = ⌈(n · ⌈log₂ n⌉) / m⌉ = 1`,
  so both the literal Algorithm 8 (where repeating `Expand` without intermediate `Adjust-Weights`
  is idempotent for every `c ≥ 1`) and the weight-adjusting variant coincide with Algorithm 7 and
  execute `j' = k = n / 2` iterations, refuting `c · j'(j'+1)/2 ≤ n` and `j' ≤ √(2n / c)`
  (`main.tex:563`). Downstream results not formalized (depend on refuted Theorem 2): the
  `O(√n · m + n · √(m log n))` running-time claim of Theorem 2 (`main.tex:555–557`).

## Formalization Notes

1. **Algorithmic correctness vs. iteration-count analysis (`main.tex:469–568`, `arXiv:2410.23383`):**
   Lemmas 1–5 hold faithfully under the standing assumption that zero cycles have been contracted
   (`NoNonposCycle`), and the Snakes Algorithm (Algorithm 7) is unconditionally sound and
   terminates in at most `|V|` iterations (`snakes_terminates_in_card_steps`). The discrepancy in
   the preprint arises in the analysis of snake lengths and iteration counts:
   - **Lemma 6 (`\label{j-times}`, `main.tex:483–495`)**: Although `Expand` alone extends every
     surviving snake (`lemma2_extend_shortest_snake_growth`), the subsequent `Connect` step can
     decrease the potential of the tail-endpoint of a negative arc `(4, 5)` while simultaneously
     relaxing a positive arc `(5, 6)` into `(6, 7)` and turning the previous zero-weight incoming
     arc `(1, 6)` strictly positive. Consequently, `(4, 5)` stays negative rather than becoming a
     zero-weight tail arc for `(6, 7)`, cutting the snake of `(6, 7)` down to length `2` after
     iteration `2` (`Papers.arxiv_2410_23383.refute_lemma6_j_times`,
     `Papers.arxiv_2410_23383.exists_counterexample_lemma6_j_times`).
   - **Theorem 1 (`main.tex:497–522`)**: Even when every snake maintains length `≥ j` (as happens
     on `snakesHardGraph k`, where every remaining snake after iteration `r` has length `2r + 1`),
     the proof step at `main.tex:509–519` assumes the second snake on a shortest-path tree branch
     begins strictly *after* the head of the first snake. In `snakesHardGraph k`, shortcut arcs
     `(2j+1, 2i)` (`j < i`) allow the second snake to share the prefix of the first snake and
     bypass its head, so the first snake's head advances by only `2` arcs per iteration rather
     than `j` arcs, yielding exact `k = n / 2` iterations
     (`Papers.arxiv_2410_23383.snakesHardGraph_iterations_eq`,
     `Papers.arxiv_2410_23383.refute_theorem1_sqrt_bound`,
     `Papers.arxiv_2410_23383.refute_theorem1_bigO_sqrt`,
     `Papers.arxiv_2410_23383.refute_theorem1_inductive_invariant`). Adding a zero-weight spine
     (`snakesSparseHardGraph k`) achieves the same `Ω(n)` iteration count (`k = n / 3`) on sparse
     acyclic graphs with `m ≤ 4n / 3`
     (`Papers.arxiv_2410_23383.snakesSparseHardGraph_iterations_eq`,
     `Papers.arxiv_2410_23383.refute_theorem1_sparse`).
   - **Theorem 2 (`main.tex:539–568`)**: In the literal pseudocode of Algorithm 8
     (`main.tex:546–550`), repeating `Expand` without intermediate `Adjust-Weights` is idempotent
     (`Papers.arxiv_2410_23383.improvedSnakesStepLiteral_eq_snakesStep`). Even when
     `Adjust-Weights` is performed between inner `Expand` calls, `snakesHardGraph k` (`k ≥ 80`)
     lies in the regime `n · log n ≤ m` where `c = 1`
     (`Papers.arxiv_2410_23383.improvedExpansionCount_snakesHardGraph_eq_one`), so Algorithm 8
     reduces to Algorithm 7 and still takes `n / 2` iterations
     (`Papers.arxiv_2410_23383.refute_theorem2_improved_snakes`).
2. **Scope of `Expand` adjacency (`main.tex:313–333`)**: As stated in `main.tex:313` ("operates on
   the admissible subgraph `G⁻` ... finds the shortest-path values ... within `G⁻`") and used in
   the proof of Lemma 2 (`main.tex:348–355`), `Expand` relaxes outgoing arcs in `G⁻`. This
   formalization models both the literal topological-sort scan (`expandTopo`) and its exact
   equivalence with `expandPotential` (`expandTopo_eq_expandPotential`).
