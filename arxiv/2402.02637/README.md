# $C^*$-Algebraic Machine Learning: Moving in a New Direction (`arXiv:2402.02637`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, and propositions in
Yuka Hashimoto, Masahiro Ikeda, and Hachem Kadri, *$C^*$-Algebraic Machine Learning: Moving in a
New Direction* (ICML 2024, `arXiv:2402.02637v2`).

## Formalization Notes

All compiled definitions, propositions, and remarks in `arXiv_v2.tex` (`arXiv:2402.02637v2`) are mathematically sound as stated. Two minor typographical indexing slips in the display equation defining coordinate biases in Subsection 5.2.2 (writing $b^j : \mathcal{Z}^N \to \mathbb{R}^{d_j}$ instead of $b^j : \mathcal{Z} \to \mathbb{R}^{d_j}$ and $\alpha^j_{i,k}(z)$ instead of $\alpha^j_{i,d_{j-1}+1}(z)$) are harmless notation typos and are resolved directly in `Papers/arxiv_2402_02637/CStarNetOptimization.lean`.

## Source & Attribution

- **Title**: *$C^*$-Algebraic Machine Learning: Moving in a New Direction*
- **Author(s)**: Yuka Hashimoto, Masahiro Ikeda, Hachem Kadri
- **Copyright**: Copyright © 2024 Yuka Hashimoto, Masahiro Ikeda, Hachem Kadri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.02637 (`arXiv:2402.02637v2`, compiled from `arXiv_v2.tex`, updated 2024-06-07); ICML 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axioms**: Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- **Namespace**: All declarations live inside `namespace Papers.arxiv_2402_02637`.
- **Canonical carriers**: Built directly on Mathlib's `CStarAlgebra`, `NonUnitalCStarAlgebra`, `CommCStarAlgebra`, `CStarAlgebra.spectralOrder`, `CStarAlgebra.spectralOrderedRing`, `CFC.sqrt`, `CStarModule`, `ContinuousMap`, `ContinuousLinearMap`, `Matrix`, `MvPolynomial`, `MeasureTheory.ProbabilityMeasure`, `ConvexOn`, and `MeasureTheory.Lp`, together with `CStarAlgebra.GroupCStarAlgebra`.

## Module Overview

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2 (Definitions 2.1–2.2, Example 2.3) & Section 5.1 norm remark | `Papers/arxiv_2402_02637/CStarPrelims.lean` | `cstarAlgebra_iff_paperAxioms`, `nonUnitalCStarAlgebra_iff_paperAxioms`, `IsPositiveElem`, `positiveCone`, `isPositiveElem_iff_spectralNonneg`, `cstarAbs`, `cstarAbs_unique`, `continuousMap_isPositiveElem_iff`, `continuousLinearMap_isPositiveElem_iff`, `exists_noncomm_continuousLinearMap`, `l2_opNorm_le_frobenius`, `blockDiagStarSubalgebra`, `FinGroupConvolutionAlg`, `equivGroupCStarAlgebra`, `cstarNorm_eq_norm_equivGroupCStarAlgebra` |
| Section 4 (Definitions 4.1–4.4) | `Papers/arxiv_2402_02637/HilbertCStarModule.lean` | Right Hilbert $C^*$-module bridge (`rightAct`, `rightInner`, `modAbs`, `norm_eq_norm_modAbs`, `norm_rightInner_le`, `IsHilbertCStarModule`) |
| Section 5.1 (Definition 5.1, Figure 2) | `Papers/arxiv_2402_02637/HilbertModuleRKHM.lean` | `IsCStarPosDefKernel`, `IsCStarPosDefKernel.map_starAlgHom`, `PreRKHM`, `preRKHMInner`, `preRKHMInner_preFeature_left`, `RKHMModule`, `rkhmEval`, `rkhm_reproducing`, `rkhmMapStarAlgHom`, `rkhmMapSubalgebra` |
| Section 5.2, Subsection 5.2.1 (Proposition 5.2), Appendix B, & Subsection 5.2.3 | `Papers/arxiv_2402_02637/CStarNetExpressiveness.lean` | `CStarFeedforwardNet`, `evalCStarNet`, `evalCStarNet_pointwise`, `discretizedWeight`, `cstarNet_linear_explicit_expansion`, `cstarNetPoly`, `exists_mvPolynomial_cstarNet`, `totalDegree_cstarNetPoly_eq_of_coeff_ne_zero`, `mulOpStarAlgHom`, `diagMatrixStarAlgHom` |
| Subsection 5.2.2 & Appendix A (Propositions A.1–A.2, Remark A.3) | `Papers/arxiv_2402_02637/CStarNetOptimization.lean` | `NetParamIndex`, `card_netParamIndex`, `realizedNetAt`, `cstarNetFunctionClass_eq_scalarNetFunctionClass`, `avgCStarNet`, `probMeasureMix`, `avgCStarNet_probMeasureMix`, `convexOn_loss_avgCStarNet`, `avgCStarNet_dirac`, `not_convex_diracRealizedSet`, `not_convex_diracRealizedSet_linear_twoLayer`, `not_convex_diracAvgOperator_range`, `TiedCoordinatePartition` |
