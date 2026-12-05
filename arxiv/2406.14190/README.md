# Extended Resolution Clause Learning via Dual Implication Points (`arXiv:2406.14190`)

Lean 4 formalization of the mathematical definitions, theorems, invariants, and worked examples from Sam Buss, Jonathan Chung, Vijay Ganesh, and Albert Oliveras, *Extended Resolution Clause Learning via Dual Implication Points* (`arXiv:2406.14190`, DOI `10.46298/lmcs-22(2:23)2026`).

All theorems are proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), built on canonical shared carriers from `Mathlib` (`Digraph`) and `CslibFrontier` (`Cslib.Logic.PL.{Literal, Clause, CNF, CNF.Derives, CNF.Satisfiable, CNF.tseitinFormula}`, `Digraph.{IsDipath, InternallyDisjoint, IsVertexCut, IsSeparator}`, `Cslib.Algorithms.Lean.MaxFlow`, and `Cslib.Algorithms.Lean.CDCL`).

## Source & Attribution

- **Title**: *Extended Resolution Clause Learning via Dual Implication Points*
- **Author(s)**: Sam Buss, Jonathan Chung, Vijay Ganesh, Albert Oliveras
- **Copyright**: Copyright © 2024 Sam Buss, Jonathan Chung, Vijay Ganesh, Albert Oliveras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14190 (`arXiv:2406.14190`); DOI: https://doi.org/10.46298/lmcs-22(2:23)2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **100%** of the mathematical definitions, graph-theoretic theorems, CDCL/ERCL soundness and resolution-derivability results, invariants, and worked examples in Sections 3–5 of `main.tex` (`\end{document}` at line 1554). Section 6 (empirical SAT Competition / benchmark runtime evaluations of `xMapleLCM`) and Section 7 (conclusions and future work) contain experimental plots and prose discussion with no formal theorems.

## Modules

- `Papers/arxiv_2406_14190.lean` — Umbrella re-exporting all five modules.
- `Papers/arxiv_2406_14190/TwoVertexDominator.lean` — Two-Vertex Dominators (TVDs), Menger's theorem dichotomy, Theorem `\ref{thm:TVDproperty}` for arbitrary (possibly cyclic) digraphs, compact linear-size interval representation, and quadratic/cyclic witnesses.
- `Papers/arxiv_2406_14190/ConflictGraph.lean` — CDCL conflict graphs, strict topological rank (acyclicity), UIP/1UIP/DIP/LBD, extended resolution definitions (`z ↔ a ∧ b`, `z ↔ a ∨ b`), and resolution derivability and soundness of 1UIP, pre-DIP, post-DIP, and implied 2-clauses.
- `Papers/arxiv_2406_14190/ERCL.lean` — Section 5.2 backjumping and asserting clause invariants on `Cslib.Algorithms.Lean.CDCL`, reused extension variable invariants, literal replacement via resolution, and extended-variable deletion soundness.
- `Papers/arxiv_2406_14190/Examples.lean` — Worked Examples 1–3, Figures `\ref{fig:imp-graph}`, `\ref{fig:allDIPsAndLearned}`, `\ref{fig:failed-naive-dip}`, and `\ref{fig:DIPalgorithm}`, and compiling witnesses for the formalization notes below.
- `Papers/arxiv_2406_14190/TseitinExample.lean` — Tseitin unsatisfiability characterization (`Cslib.Logic.PL.CNF.satisfiable_tseitinFormula_iff`) and complete verification of the `3 × 3`-grid Tseitin ERCL example (Section 5.1, Figures `\ref{fig:TseitinExample}` and `\ref{fig:TseitinConflict}`).

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Content | Lean Declaration(s) (`namespace Papers.arxiv_2406_14190`) |
| :--- | :--- | :--- |
| §3, Example `\ref{ex:conflict}`, Fig. `\ref{fig:imp-graph}` (`L190-287`) | Conflict graph, UIPs `{x₁, x₅}`, 1UIP `x₅`, LBD `= 3` | `ConflictGraph`, `ex1ConflictGraph`, `ex1_uip_characterization`, `ex1_uipClause_lbd_eq_three` |
| §3 (`L292-299`) | Resolution derivation of 1UIP clause; ER equisatisfiability | `ConflictGraph.uipClause_derives`, `ConflictGraph.uipClause_entailed`, `satisfiable_append_extAndClauses_iff`, `satisfiable_append_extOrClauses_iff` |
| §4, Fig. `\ref{fig:allDIPsAndLearned}` (`L321-381`) | DIP definition, complete 5-DIP list, implied 2-clause | `ConflictGraph.IsDIP`, `ConflictGraph.isDIP_of_isTVD_after_firstUIP`, `ex1_and_ex3_complete_tvd_table`, `ConflictGraph.postDIP_twoClause_entailed` |
| §4 (`L393-416`) | Pre-DIP and post-DIP clause learning soundness & resolution derivation | `ConflictGraph.preDIPClause_derives`, `ConflictGraph.preDIPClause_entailed`, `ConflictGraph.postDIPClause_derives`, `ConflictGraph.postDIPClause_entailed`, `ConflictGraph.resolvent_preDIP_postDIP_subset_uip` |
| §4.1, Example `\ref{ex:failed-naive-dip}`, Fig. `\ref{fig:failed-naive-dip}` (`L440-524`) | Unique DIP `{x₂, x₅}` missed by backward-trail 1UIP resolution | `ex2ConflictGraph`, `ex2_unique_dip`, `ex2_naive_backward_misses_dip` |
| §4.1 (`L533-544`) | Menger's theorem dichotomy for 2-connected terminals / TVDs | `IsTVD`, `menger_three_paths_or_tvd`, `tvd_mem_internal_paths` |
| §4.1, Fig. `\ref{fig:DIPalgorithm}` (`L566-611`) | Bypassed nodes `{a₄, b₃, b₄}`, crossing separator, all 9 TVDs | `fig4Digraph`, `fig4_complete_tvd_classification` |
| §4.1, Definitions (`L616-629`) & Theorem `\ref{thm:TVDproperty}` (`L631-636`) | Bypassed node, crossing separator, and TVD characterization (cyclic & acyclic digraphs) | `IsBypassed`, `HasCrossingSeparator`, `tvd_iff_no_crossingSeparator_and_not_bypassed`, `cyclicTvdWitness_valid` |
| §4.1 (`L644-658`) | Compact linear-size interval representation of TVDs; quadratic worst-case count | `tvdIndicesLeft`, `tvdIndicesRight`, `tvd_interval_left`, `tvd_interval_right`, `twoParallelPathsDigraph_isTVD` |
| §4.1, Example 3 (`L660-689`) | TVD decomposition on Fig. `\ref{fig:imp-graph}` and extra-edge remark | `ex1_and_ex3_complete_tvd_table`, `ex3_extraEdge_witness` |
| §5.1 (`L716-725`), Fig. `\ref{fig:TseitinExample}` (`L727-773`) | Tseitin unsatisfiability iff odd charge; `3 × 3`-grid Tseitin instance | `tseitin_unsat_iff_odd_charge`, `tseitin_unsat_of_odd_charge`, `grid3x3_tseitin_unsat`, `grid3x3_parity_equations` |
| §5.1, Fig. `\ref{fig:TseitinConflict}`(a)–(b) (`L775-938`) | Level-4 and Level-3 grid Tseitin conflicts, DIPs, pre-/post-DIP clauses, and TVD decomposition | `grid3x3_conflict1_clauses_entailed`, `tseitinConflict1_analysis`, `tseitinConflict2_analysis` |
| §5.2 (`L994-1026`) | Backjumping to `ℓ_D`, asserting pre-/post-DIP clauses, reused extension variable cases | `backjump_postDIP_step`, `unitPropagate_preDIP_after_postDIP`, `not_asserting_at_levelC_of_lt`, `both_asserting_at_max_level`, `reused_extVar_not_true_at_prev_level`, `reused_extVar_false_earlier_falsifies_def` |
| §5.2 (`L1033-1081`) | Literal replacement by extended variables; soundness of deleting extended variables | `replace_pos_derives`, `replace_pos_equiv`, `replace_neg_derives`, `replace_neg_equiv`, `deleteExtVar_equisatisfiable` |

## Formalization Notes

Three minor typographical discrepancies in the worked examples of `main.tex` (`arXiv:2406.14190`) were identified during formalization; each is documented with a compiling witness and its exact intended repair under standard Lean axioms:

1. **Example `\ref{ex:conflict}`, clause (11) (`main.tex:194`):** Clause (11) is printed as `¬x₁₁ ∨ x₁₂`, whereas Figure `\ref{fig:imp-graph}` (`main.tex:240`) and the text at `main.tex:203` record that `x₁₁` unit-propagates `¬x₁₂` and falsifies clause (13) `x₁₂ ∨ ¬x₁₃`. Under the printed clause (11), the stated previous-level assignment together with decision `x₁` extends to a total satisfying assignment of all 13 clauses without conflict (`Papers.arxiv_2406_14190.ex1_printed_formula_satisfiable_with_assignment`). Replacing clause (11) by `¬x₁₁ ∨ ¬x₁₂` (`ex1Formula`) reproduces Figure `\ref{fig:imp-graph}`, Figure `\ref{fig:allDIPsAndLearned}`, and Example 3 exactly.
2. **Section 4, third extension clause for `z ↔ ¬x₁₀ ∧ x₁₁` (`main.tex:373`):** The third defining clause is printed as `x₁₀ ∨ ¬x₁₁ ∨ ¬z` instead of `x₁₀ ∨ ¬x₁₁ ∨ z`. Together with `¬z ∨ ¬x₁₀` and `¬z ∨ x₁₁`, the printed triple forces `z = false` under every satisfying assignment (`Papers.arxiv_2406_14190.ex1_printed_extClauses_force_false`). Replacing `¬z` with `z` (`extAndClauses 200 (10, false) (11, true)`) yields the exact intended equivalence (`Papers.arxiv_2406_14190.ex1_repaired_extClauses_iff`).
3. **Section 4.1, Example 3 extra-edge illustration (`main.tex:683-688`):** The closing remark states that adding an edge `x₇ → ¬x₁₀` to Figure `\ref{fig:imp-graph}` eliminates `x₈` and `x₁₁` from all TVD pairs via the crossing-separator condition. As verified in `Papers.arxiv_2406_14190.ex3_extraEdge_witness`, every path using `x₇ → ¬x₁₀` passes through `¬x₁₀` and `x₁₃`, so `{x₁₁, ¬x₁₀}` and `{x₁₁, x₁₃}` remain valid TVDs; the two non-bypassed nodes actually eliminated solely by crossing separators are `x₈` and `¬x₉`, which still illustrates the authors' intended phenomenon.
