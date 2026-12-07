# Fractional Chromatic Numbers from Exact Decision Diagrams

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Timo Brand and Stephan Held, *"Fractional Chromatic Numbers from Exact Decision Diagrams"* (`arXiv:2411.03003v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Source & Attribution

- **Title**: *Fractional Chromatic Numbers from Exact Decision Diagrams*
- **Author(s)**: Timo Brand, Stephan Held
- **Copyright**: Copyright © 2024 Timo Brand, Stephan Held (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03003 (`arXiv:2411.03003v1`, submitted 2024-11-05; arXiv `math.CO`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content (Sections 1–3)**:
  1. **Vertex-cover formulations and Lovász ratio** (Section 1): Equivalence between the vertex-cover integer program `(VCIP)` and $\chi(G)$, equivalence between the vertex-cover linear program `(VCLP)` and the fractional chromatic number $\chi_f(G)$, attainment of optimal integer and fractional solutions, and Lovász's $\mathcal{O}(\log n)$ chromatic gap bound $\chi(G) \le (1 + \log |V|)\chi_f(G)$.
  2. **Stable set decision diagrams and constrained coloring flows** (Section 2): Layered binary decision diagrams, path evaluation, reducedness, Bergman et al.'s top-down compilation of exact reduced stable set decision diagrams, Van Hoeve's constrained integral network flow problem `(F)` computing $\chi(G)$, and a complete verification of the 4-vertex graph and 5-layer, 9-node, 12-arc exact reduced diagram from Figure 1 ($\chi(G) = (F) = (F') = 3$).
  3. **Linear relaxation of coloring flows** (Section 3): Equivalence between the linear flow relaxation `(F')` on any exact stable set decision diagram and `(VCLP)` / $\chi_f(G)$, explicit bidirectional transformations between optimal `(VCLP)` solutions and optimal `(F')` flows, optimal attainment on relaxed decision diagrams, existence of optimal fractional flows supported on at most $|V|^2$ arcs (via sparse basic feasible solutions of `(VCLP)` and path decomposition), the lower bound $(F') \le \chi_f(G)$ for relaxed decision diagrams, the $\mathcal{O}(\log n)$ integrality gap between `(F)` and `(F')`, and a concrete 5-cycle witness exhibiting a strict gap ($5/2 < 3$) and sparse optimal flow.
- **Unformalized empirical benchmarks (Section 4)**: Section 4 (*"Computational Results with Exact Arithmetic"*) reports experimental timings and solver runs (`ddcolors`, `SCIP-exact`, and `CPLEX 12.6` on 137 DIMACS graph coloring instances, including `r1000.1c` and `DSJC500.9`), which are empirical benchmarks outside the mathematical formalization.

## Section-to-Module Mapping

| Source Section / Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers.arxiv_2411_03003` (`Papers/arxiv_2411_03003.lean`) | Re-exports `Formulations` and `LinearRelaxation` |
| Section 1 (`\label{sec:introduction}`, `(VCIP)`, `(VCLP)`, Lovász ratio) | `Papers.arxiv_2411_03003.Formulations` | `vcip_opt_eq_chromaticNumber`, `exists_vcip_optimal`, `vclp_opt_eq_fractionalChromaticNumber`, `exists_vclp_optimal`, `lovasz_chromatic_ratio`, `lovasz_chromatic_ratio_bigO` |
| Section 2.1 & Figure 1 | `Papers.arxiv_2411_03003.Formulations` | `canonicalStableSetDiagram`, `canonicalStableSetDiagram_isExact`, `canonicalStableSetDiagram_isReduced`, `figureOneGraph`, `figureOneDiagram`, `figureOneDiagramIso`, `figureOneDiagram_isExact`, `figureOneDiagram_isReduced`, `figureOneGraph_chromaticNumber`, `figureOneDiagram_integralFlowVal`, `figureOneDiagram_fractionalFlowVal` |
| Section 2.2 (`\label{sec:coloring-flow-ip}`, `(F)`) | `Papers.arxiv_2411_03003.Formulations` | `integral_flow_eq_chromaticNumber`, `exists_integral_flow_optimal` |
| Section 3 (`\label{sec:linear_relax}`, `(F')`, Theorem 1, Corollaries 1–2) | `Papers.arxiv_2411_03003.LinearRelaxation` | `relaxation_characterization`, `relaxation_characterization_sol_equiv`, `exists_flowLP_optimal`, `exists_optimal_flowLP_support_le_sq`, `relaxed_diagram_flowLP_le`, `integrality_gap_exact`, `integrality_gap_bigO`, `cycleGraph_five_joint_witness` |
| Reusable decision diagram & flow infrastructure | `PaperLib.Combinatorics.DecisionDiagram.Basic`, `ChromaticGap`, `Flow`, `StableSet` | `Combinatorics.DecisionDiagram`, `IsRTFlow`, `IsIntegralColoringFlow`, `IsFractionalColoringFlow`, `SimpleGraph.IsVCIPFeasible`, `SimpleGraph.IsVCLPFeasible`, `SimpleGraph.IsExactStableSetDiagram`, `SimpleGraph.IsRelaxedStableSetDiagram`, `SimpleGraph.exactDecisionDiagram` |

## Verification

```bash
lake build --no-ansi -q PaperLib.Combinatorics.DecisionDiagram.Basic PaperLib.Combinatorics.DecisionDiagram.ChromaticGap PaperLib.Combinatorics.DecisionDiagram.Flow PaperLib.Combinatorics.DecisionDiagram.StableSet 'Papers.arxiv_2411_03003'
lake exe runLinter --no-build PaperLib.Combinatorics.DecisionDiagram.Basic PaperLib.Combinatorics.DecisionDiagram.ChromaticGap PaperLib.Combinatorics.DecisionDiagram.Flow PaperLib.Combinatorics.DecisionDiagram.StableSet 'Papers.arxiv_2411_03003'
lake exe module-system PaperLib.Combinatorics.DecisionDiagram.Basic PaperLib.Combinatorics.DecisionDiagram.ChromaticGap PaperLib.Combinatorics.DecisionDiagram.Flow PaperLib.Combinatorics.DecisionDiagram.StableSet 'Papers.arxiv_2411_03003'
lake exe axioms --module 'Papers.arxiv_2411_03003'
```
