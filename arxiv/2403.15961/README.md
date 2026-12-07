# SAT Encoding of Partial Ordering Models for Graph Coloring Problems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Daniel Faber, Adalat Jabrayilov, and Petra Mutzel,
*SAT Encoding of Partial Ordering Models for Graph Coloring Problems* (`arXiv:2403.15961`).

## Source & Attribution

- **Title**: *SAT Encoding of Partial Ordering Models for Graph Coloring Problems*
- **Author(s)**: Daniel Faber, Adalat Jabrayilov, Petra Mutzel
- **Copyright**: \Copyright{CC-BY}
- **Source**: https://arxiv.org/abs/2403.15961 (`arXiv:2403.15961v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes unconditionally under standard Lean axioms every mathematical definition,
integer linear programming (ILP) formulation, CNF SAT encoding, lemma, observation, and
preprocessing reduction in Sections 1–4.1 of `main.tex`
(`arXiv:2403.15961`), built on Mathlib's `SimpleGraph`, `SimpleGraph.Coloring`, and
`SimpleGraph.chromaticNumber` and Cslib's `Cslib.Logic.PL.CNF`. Empirical solver benchmarks and
runtime plots in Sections 4.2–4.4 and the Appendix (Kissat, Gurobi, DIMACS, and GEOM benchmark
tables) are experimental evaluations outside the mathematical proof scope.

## Modules

- [`Papers/arxiv_2403_15961.lean`](Papers/arxiv_2403_15961/) — Public umbrella re-exporting all
  submodules.
- [`Papers/arxiv_2403_15961/Defs.lean`](Papers/arxiv_2403_15961/Defs.lean) — GCP and BCP definitions
  (`BandwidthColoring`, `BandwidthColorable`, `bandwidthChromaticNumber`), uniform-distance
  reduction (`d ≡ 1`), trivial upper bounds (`H = |V|` and `H = |V| * max d_e`), average edge
  distance `avgEdgeDist`, duplicate-free `directedEdgeList`, and canonical symmetry-broken
  colorings (`IsCanonicalColoring`, existence and uniqueness).
- [`Papers/arxiv_2403_15961/ILPModels.lean`](Papers/arxiv_2403_15961/ILPModels.lean) — All six ILP formulations
  (`ASS-I`, `ASS-I-B`, `POP-I`, `POPH-I`, `POP-I-B`, `POPH-I-B`), the `POP-ASS1`/`POP-ASS2`
  variable transformation, derivation of partial-ordering symmetry-breaking inequalities from the
  assignment constraints, and exactness proofs.
- [`Papers/arxiv_2403_15961/SymmetryBreaking.lean`](Papers/arxiv_2403_15961/SymmetryBreaking.lean) — The
  partial-ordering symmetry-breaking lemma (`main.tex:652-666`), elimination of color-relabeling
  symmetries on surjective colorings, and boundary analysis for excluding `v = |V|`.
- [`Papers/arxiv_2403_15961/SATEncodings.lean`](Papers/arxiv_2403_15961/SATEncodings.lean) — Sequential counter
  at-most-one encoding (literal counterexample and repaired Sinz counter) and assignment CNF SAT
  encodings (`ASS-S`, `ASS-S-B`) over `Cslib.Logic.PL.CNF`, equisatisfiability theorems, and
  clause-count decomposition.
- [`Papers/arxiv_2403_15961/PopSATEncodings.lean`](Papers/arxiv_2403_15961/PopSATEncodings.lean) — Partial-ordering and
  hybrid CNF SAT encodings (`POP-S`, `POPH-S`, `POP-S-B`, `POPH-S-B`) over `Cslib.Logic.PL.CNF`,
  exact clause counts, clause-width bounds (including 3-CNF for `POPH-S-B`), SAT symmetry breaking,
  and equisatisfiability theorems.
- [`Papers/arxiv_2403_15961/SizeAnalysis.lean`](Papers/arxiv_2403_15961/SizeAnalysis.lean) — Lemma 1
  (`lemma:ASS-ILP-Size`, `main.tex:406-428`) and Observation 1 (`main.tex:776-790`), proving the
  exact formulas, two-sided `Θ(d̄)` ratio bounds, and `Asymptotics.IsBigO` comparisons for both
  ILP and SAT formulations.
- [`Papers/arxiv_2403_15961/Preprocessing.lean`](Papers/arxiv_2403_15961/Preprocessing.lean) — GCP preprocessing rules
  (i)–(iii) (`main.tex:849-853`), ascending/descending linear search correctness
  (`main.tex:861`), BCP failure counterexamples (`main.tex:864`), and the concrete non-degenerate
  joint inhabitation witness `diamond_joint_witness`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2403_15961` |
| :--- | :--- |
| GCP & BCP definitions (L192, L320) | `SimpleGraph.Coloring`, `BandwidthColoring`, `BandwidthColorable`, `bandwidthChromaticNumber`, `bandwidthChromaticNumber_one_eq_chromaticNumber` |
| Trivial upper bounds (L341) | `colorable_card`, `bandwidthColorable_one_add_pred_mul_maxDist`, `bandwidthColorable_card_mul_maxDist` |
| `ASS-I` ILP model (L348–377) | `AssILPFeasible`, `AssILPFullFeasible`, `assILP_sound_of_noIsolated`, `assILP_complete` |
| `ASS-I-B` ILP model (L383–403) | `AssBCPILPFeasible`, `assBCPILP_iff_bandwidthColorable` |
| **Lemma 1** `lemma:ASS-ILP-Size` (L406–428) | `card_closeColorPairs`, `assBCPILP_varCount_eq`, `assBCPILP_constraintCount_eq`, `assBCPILP_constraintCount_of_bandwidthColorable` |
| `POP-I` & `POPH-I` ILP models (L443–506) | `PopILPFeasible`, `PopILPFullFeasible`, `PopHILPFeasible`, `PopAssLink`, `assSymBreak_implies_popWeakAsym`, `assSymBreak_implies_popAsym`, `popILP_iff_colorable`, `popHILP_iff_colorable` |
| Sequential counter (`eq:seq1`–`eq:seq4`, L536–544) | `seqAtMostOneLiteral`, `seqAtMostOneLiteral_not_atMostOne`, `seqAtMostOne`, `seqAtMostOne_length`, `seqAtMostOne_satisfiable_iff` |
| `ASS-S` & `ASS-S-B` SAT encodings (L523–601) | `assSAT`, `assSAT_satisfiable_iff`, `assBCPSAT`, `assBCPSAT_satisfiable_iff`, `assBCPSAT_length` |
| `POP-S` & `POPH-S` SAT encodings (L627–693) | `popSATBasic`, `popSATBasic_length`, `popSATBasicPreassigned_length`, `popSATBasic_satisfiable_iff`, `popSAT`, `popSAT_satisfiable_iff`, `popHSAT`, `popHSAT_satisfiable_iff` |
| **Lemma 2** (Symmetry breaking, L652–666) | `pop_symBreak_min_vertex_strictMono`, `pop_symBreak_isCanonical_of_surjective`, `popSAT_symBreak_min_vertex_strictMono` |
| `POP-I-B` & `POPH-I-B` ILP models (L740–805) | `PopBCPILPFeasible`, `PopHBCPILPFeasible`, `popBCPILP_iff_bandwidthColorable`, `popHBCPILP_iff_bandwidthColorable`, `popBCPILP_one_iff_popILP` |
| **Observation 1** (Size comparison, L776–790) | `assBCPILP_edgeConstraint_bounds`, `observation_ilp_size_comparison`, `observation_sat_size_comparison`, `observation_isBigO_ilp_and_sat` |
| `POP-S-B` & `POPH-S-B` SAT encodings (L808–827) | `popBCPSAT`, `popBCPSAT_length`, `popBCPSAT_clause_length_le_four`, `popBCPSAT_satisfiable_iff`, `popHBCPSAT`, `popHBCPSAT_length`, `popHBCPSAT_is_three_cnf`, `popHBCPSAT_satisfiable_iff` |
| Preprocessing (i)–(iii), linear search & BCP remarks (L849–864) | `colorable_iff_deleteVertex_of_dominated`, `colorable_iff_deleteVertex_of_degree_lt`, `chromaticNumber_eq_max_deleteVertex_of_degree_lt`, `clique_card_le_chromaticNumber`, `exists_coloring_eq_on_clique`, `chromaticNumber_eq_sInf_ge`, `bandwidthChromaticNumber_eq_sInf_le`, `bcp_color_swap_not_valid`, `bcp_clique_precolor_not_valid` |

## Formalization Notes

1. **Sequential counter clause (`eq:seq4`, `main.tex:542`, `arXiv:2403.15961`)**: The printed
   clause `¬x_{v, k} ∨ s_{v, k-1}` omits the negation on `s_{v, k-1}`. The theorem
   `Papers.arxiv_2403_15961.seqAtMostOneLiteral_not_atMostOne` gives a compiling witness for
   `k = 2` (`x_1 = x_2 = s_1 = true`) satisfying the literal clauses while assigning two distinct
   colors to the same vertex. Restoring the standard Sinz (2005) clause `¬x_{v, k} ∨ ¬s_{v, k-1}`
   in `seqAtMostOne` yields the exact at-most-one characterization (`seqAtMostOne_satisfiable_iff`)
   and exact `3k - 4` clause count (`seqAtMostOne_length`), and is used in `assSAT` and `assBCPSAT`.
2. **Upper-bound condition in Lemma 1 (`lemma:ASS-ILP-Size`, `main.tex:406-428`,
   `arXiv:2403.15961`)**: The pair-count identity `H(2d(e) - 1) - (d(e)^2 - d(e))` holds for
   `1 ≤ d(e) ≤ H + 1` (`card_closeColorPairs`, `assBCPILP_constraintCount_eq`) and fails for
   `d(e) > H + 1` (`card_closeColorPairs_sharpness`, where `H = 2, d = 4` has `4` pairs while the
   formula evaluates to `2`). Under the paper's standing convention (`main.tex:340`) that `H` is an
   upper bound on a valid BCP coloring, `d(e) < H` holds automatically on every edge
   (`dist_lt_of_bandwidthColorable`), discharging the side condition in
   `assBCPILP_constraintCount_of_bandwidthColorable`.
3. **Final vertex in (`eq:Asymm_POP2`) (`main.tex:650-666`, `arXiv:2403.15961`)**: The stated
   inequalities (`eq:weakAsym_POP`) and (`eq:Asymm_POP2`) quantify over `v ∈ V \ {1, |V|}`. The
   lemma (`main.tex:652-654`) holds as stated for all nonempty color classes `i - 1` and `i`
   (`pop_symBreak_min_vertex_strictMono`), and completely eliminates color-relabeling symmetries
   whenever all `k` colors are used (`pop_symBreak_isCanonical_of_surjective`). When `k > χ(G)`,
   omitting `v = |V|` permits an empty intermediate color class (`pop_symBreak_excl_last_allows_gap`
   on `n = 3, k = 3` with 1-based colors `(1, 1, 3)`). Including `v = |V|` in `PopAsymSimplifiedAll`
   unconditionally eliminates skipped color classes (`pop_symBreak_incl_last_isCanonical`).
4. **Isolated vertices in `ASS-I` (`main.tex:352`) and low-degree deletion (`main.tex:852`)**:
   In `ASS-I`, constraint (`ASS-ILP:b`) quantifies over edges `e ∈ E`, so on an isolated vertex
   `w_1 = 0` remains feasible (`assILP_isolated_vertex_zero_obj`); soundness is proved for graphs
   without isolated vertices (`assILP_sound_of_noIsolated`), matching standard graph-coloring
   preprocessing. For preprocessing rule (ii) (`main.tex:852`), deleting a vertex `v` with
   `deg(v) < L ≤ χ(G)` preserves `k`-colorability for all `k ≥ L` and satisfies
   `χ(G) = max(L, χ(G - v))` (`chromaticNumber_eq_max_deleteVertex_of_degree_lt`), with
   `lowDegree_deletion_drops_chromaticNumber_witness` noting on `K_3` (`L = 3`) that `v` is
   assigned an unused color from `{1, ..., L}` rather than necessarily one of the two colors used
   in an optimal coloring of `K_3 - v`.
