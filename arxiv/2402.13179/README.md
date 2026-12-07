# homotopy.io: a proof assistant for finitely-presented globular $n$-categories (`arXiv:2402.13179v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All numbered results in Appendix A (Lemmas 1–4 and Theorem 5) as well as the algebraic structures, invariants, and constructions of Sections 1–4 and Subsection 5.1 are formalized directly as stated in the paper, with no divergences or source discrepancies. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *homotopy.io: a proof assistant for finitely-presented globular $n$-categories*
- **Author(s)**: Nathan Corbyn, Lukas Heidemann, Nick Hu, Chiara Sarti, Calin Tataru, Jamie Vicary
- **Copyright**: Copyright © 2024 Nathan Corbyn, Lukas Heidemann, Nick Hu, Chiara Sarti, Calin Tataru, Jamie Vicary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13179 (`arXiv:2402.13179v1`); arXiv cs.LO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers every numbered mathematical result of `arXiv:2402.13179v1` (Appendix A: Lemmas 1–4 and Theorem 5, together with their duals and the idempotent-complete freeness corollary) as well as the algebraic structures and invariants of Sections 1–4 and Subsection 5.1, with every theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Sections 1–3 (`Diagrams.lean`)**: Globularity conditions for 2-cells and higher cells connected to single-sorted 2-categories; the workspace view-control grammar and transition laws (`ViewControl`); and the Eckmann–Hilton argument on monoidal scalars (`eckmann_hilton_scalar_comm` and horizontal/vertical scalar coincidence).
- **Section 4 & Subsection 5.1 (`Diagrams.lean`)**: The recursive zigzag representation (`Frame`, `Generator`, `Rewrite`, `Cone`, `Cospan`, `Diagram`), forward/backward rewrite and cone actions, sequential cone composition, regular and singular slice reconstruction, a concrete 2-diagram multiplication model (`monoidMulDiagram`), and the frame-preserving topological collapse equivalence relation and quotient graph on exploded graphs (`ExplodedGraph.CollapseEquiv`, `ExplodedGraph.CollapseQuotient`, `ExplodedGraph.collapseGraph`, `ExplodedGraph.collapseGraph_framingData`, `ExplodedGraph.collapseGraph_collapseEquiv_iff`, `twoWireExplodedGraph`).
- **Appendix A (`HopfModules.lean` & `FundamentalTheorem.lean`)**: The braided monoidal category development of Hopf algebras, left $H$-Hopf modules (`LeftHopfModObj`, `LeftHopfMod`), free Hopf modules (`LeftHopfMod.free`), antipode compatibility lemmas and their duals (`hopf_unit_antipode`, `hopf_antipode_counit`, `hopf_comul_antipode`, `hopf_mul_antipode`), idempotency and action/coaction trivialization of the coinvariant map $\nu$ (`coinvariantMap_idem`, `coinvariantMap_coact`, `smul_coinvariantMap`), the equalizer and coequalizer universal properties of coinvariant splittings (`isLimitForkOfSplitting`, `isColimitCoforkOfSplitting`), and the Fundamental Theorem of Hopf Modules (`fundamentalTheoremOfHopfModulesIso`, `fundamental_theorem_of_hopf_modules`, `fundamental_theorem_of_hopf_modules_of_isIdempotentComplete`), together with canonical splittings of free Hopf modules and a non-free twisted diagonal Hopf module instantiation over `Multiplicative ℤ` in `Type 0` (`DiagIntCarrier`, `diagIntSplitting`, `fundamentalTheorem_nontrivial_witness`).
- **Software-architecture prose**: Subsections 5.2–5.5 and Sections 6–7 of the paper give prose descriptions of the browser proof assistant's implementation (recursive contraction/expansion heuristics, signature typechecking, HiGHS linear-programming layout, Rust/WebAssembly hash-consing memoisation, SVG/WebGL2 subdivision rendering, and future work) and contain no numbered mathematical claims.

## Section-to-Module Mapping

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1 (Introduction) | [Diagrams.lean](Papers/arxiv_2402_13179/Diagrams.lean) | `IsGlobularPair`, `isGlobularPair_of_isStreetTwoCat` |
| Sec. 2 (Using the tool) | [Diagrams.lean](Papers/arxiv_2402_13179/Diagrams.lean) | `SliceStep`, `ViewControl`, `ViewControl.buttonCount_eq`, `ViewControl.resetStar`, `ViewControl.resetPrefix`, `ViewControl.sliceDepth_resetPrefix`, `ViewControl.clickV`, `ViewControl.clickP` |
| Sec. 3 (Example: Eckmann-Hilton) | [Diagrams.lean](Papers/arxiv_2402_13179/Diagrams.lean) | `scalarHorizComp`, `scalarHorizComp_eq_end_mul`, `eckmann_hilton_contraction_left`, `eckmann_hilton_contraction_right`, `eckmann_hilton_expansion_left`, `eckmann_hilton_expansion_right`, `eckmann_hilton_scalar_comm` |
| Sec. 4 (Core data structures) | [Diagrams.lean](Papers/arxiv_2402_13179/Diagrams.lean) | `Frame`, `Generator`, `Rewrite`, `Cone`, `Cospan`, `Diagram`, `Cone.applyForward`, `Cone.applyBackward`, `Cone.applyBackward_applyForward`, `Cone.applyForward_applyBackward`, `Diagram.regularSlice`, `Diagram.singularSlice`, `Diagram.applyRewriteForward_append`, `Diagram.applyRewriteBackward_append`, `monoidMulDiagram` |
| Subsec. 5.1 (Collapse) | [Diagrams.lean](Papers/arxiv_2402_13179/Diagrams.lean) | `ExplodedGraph`, `ExplodedGraph.FramingData`, `ExplodedGraph.CollapseAdj`, `ExplodedGraph.CollapseEquiv`, `ExplodedGraph.collapseSetoid`, `ExplodedGraph.CollapseQuotient`, `ExplodedGraph.collapseGraph`, `ExplodedGraph.framingData_eq_of_collapseEquiv`, `ExplodedGraph.collapseGraph_framingData`, `ExplodedGraph.collapseGraph_collapseEquiv_iff`, `twoWireExplodedGraph` |
| Appendix A, Lemma 1 | [HopfModules.lean](Papers/arxiv_2402_13179/HopfModules.lean) | `hopf_unit_antipode`, `hopf_antipode_counit` |
| Appendix A, Lemma 2 | [HopfModules.lean](Papers/arxiv_2402_13179/HopfModules.lean) | `hopf_comul_antipode`, `hopf_mul_antipode` |
| Appendix A, Hopf modules | [HopfModules.lean](Papers/arxiv_2402_13179/HopfModules.lean) | `LeftHopfModObj`, `IsLeftHopfModHom`, `LeftHopfMod`, `freeLeftHopfModObj`, `LeftHopfMod.free` |
| Appendix A, Lemma 3 | [HopfModules.lean](Papers/arxiv_2402_13179/HopfModules.lean) | `coinvariantMap`, `coinvariantMap_coact`, `coinvariantMap_idem`, `smul_coinvariantMap` |
| Appendix A, Lemma 4 | [FundamentalTheorem.lean](Papers/arxiv_2402_13179/FundamentalTheorem.lean) | `CoinvariantSplitting`, `CoinvariantSplitting.retract`, `splitting_coact_eq`, `eq_comp_coinvariantMap_of_coact_eq`, `existsUnique_factor_of_coact_eq`, `isLimitForkOfSplitting`, `splitting_smul_eq`, `existsUnique_factor_of_smul_eq`, `isColimitCoforkOfSplitting` |
| Appendix A, Theorem 5 | [FundamentalTheorem.lean](Papers/arxiv_2402_13179/FundamentalTheorem.lean) | `comparisonFromFree`, `comparisonToFree`, `comparisonFromFree_smul`, `comparisonFromFree_coact`, `isLeftHopfModHom_comparisonFromFree`, `comparisonToFree_comp_comparisonFromFree`, `comparisonFromFree_comp_coinvariantMap`, `comparisonFromFree_comp_comparisonToFree`, `isLeftHopfModHom_comparisonToFree`, `fundamentalTheoremOfHopfModulesIso`, `fundamental_theorem_of_hopf_modules`, `nonempty_coinvariantSplitting_of_isIdempotentComplete`, `fundamental_theorem_of_hopf_modules_of_isIdempotentComplete` |
| Appendix A, concrete instantiation | [FundamentalTheorem.lean](Papers/arxiv_2402_13179/FundamentalTheorem.lean) | `freeCoinvariantSplitting`, `DiagIntCarrier`, `instLeftHopfModObjDiagInt`, `diagIntSplitting`, `fundamentalTheorem_nontrivial_witness` |
