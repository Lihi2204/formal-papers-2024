# From snapping-out Brownian motions to Walsh’s spider processes on star-like graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All 10 theorem-like statements (plus Remark 1 and the extended Walsh semigroup on $C(S_k)$) are formalized directly without substantive mathematical divergences.

## Source & Attribution

- **Title**: *From snapping-out Brownian motions to Walsh’s spider processes on star-like graphs*
- **Author(s)**: Adam Bobrowski, Elżbieta Ratajczyk
- **Copyright**: Copyright © 2025 Adam Bobrowski, Elżbieta Ratajczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16800 (`arXiv:2406.16800v1`, v1, submitted 2024-06-24); DOI: https://doi.org/10.4171/dm/1020; Documenta Mathematica (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry formalizes all definitions, lemmas, propositions, theorems, remarks, and corollaries of the compiled TeX source `fromsotows.tex` (`arXiv:2406.16800`, lines 1–833 through `\end{document}`; trailing uncompiled draft text after `\end{document}` is excluded).

- All paper declarations reside strictly inside `namespace Papers.arxiv_2406_16800` and are exported via [`Papers.arxiv_2406_16800`](Papers/arxiv_2406_16800/).
- Every theorem and lemma is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- Canonical carriers and general semigroup/Markov tools are reused directly from Mathlib, TauCeti, and PaperLib (`StarGraph k = WedgeSum (fun _ : Fin k ↦ ℝ≥0∞)`, `RayUnion k = Fin k × ℝ≥0∞`, `C(K, ℝ)`, `StronglyContinuousSemigroup`, `ContractionSemigroup`, `IsFellerGenerator`, `StronglyContinuousCosineFamily`, reversible Markov mixing and spectral gap `Matrix.markovSpectralGap`, subspace Trotter–Kato convergence, and Lerch Laplace uniqueness).

## Section-to-Module Map

| Source section / statement (`fromsotows.tex`) | Lean module(s) | Key declaration(s) |
|:--- |:--- |:--- |
| §1.1–1.2, eq. `(1.1)`: $S_k$, $K_{1,k}$, $\mathfrak{F}_k$, $\mathfrak{F}_k^0$, $A^{\mathrm{s\text{-}o}}_p$, $A^{\mathrm{sp}}_q$ | [`Spaces.lean`](Papers/arxiv_2406_16800/Spaces.lean), [`HalfLineC2.lean`](Papers/arxiv_2406_16800/HalfLineC2.lean), [`Generators.lean`](Papers/arxiv_2406_16800/Generators.lean) | `RayUnion`, `StarGraph`, `FkSpace`, `F0Submodule`, `rayContinuousEquivFk`, `starGraphContinuousEquivF0`, `snappingOutGenerator`, `snappingOutGeneratorOnRay`, `walshGenerator`, `walshGeneratorOnStarGraph` |
| §1.3, eq. `(1.2)`: limiting Walsh parameters | [`SemigroupConvergence.lean`](Papers/arxiv_2406_16800/SemigroupConvergence.lean) | `limitWalshNormConst`, `limitWalshAlpha`, `limitWalshBeta`, `limitWalshBeta_add_sum_limitWalshAlpha` |
| §2, Lemma 2.1, eqs. `(2.1)`–`(2.4)` | [`LinearSystem.lean`](Papers/arxiv_2406_16800/LinearSystem.lean) | `ResolventSystemEq`, `existsUnique_resolventSystem`, `resolventSystemSol`, `resolventSystemLimit`, `tendsto_resolventSystemSol` |
| §2, Proposition 2.2, eqs. `(2.6)`–`(2.8)` | [`HalfLineResolvent.lean`](Papers/arxiv_2406_16800/HalfLineResolvent.lean), [`Generators.lean`](Papers/arxiv_2406_16800/Generators.lean) | `halfLineResolventFun`, `snappingOutGeneratorOnRay_isFellerGenerator`, `snappingOutSemigroup`, `snappingOutFkSemigroup`, `resolvent_snappingOutGenerator_eq` |
| §2, Proposition 2.3, eqs. `(2.9)`–`(2.10)` | [`Generators.lean`](Papers/arxiv_2406_16800/Generators.lean) | `walshGeneratorOnStarGraph_isFellerGenerator`, `walshSemigroup`, `walshF0Semigroup`, `resolvent_walshGenerator_eq` |
| §3, Proposition 3.1, eqs. `(3.1)`–`(3.3)` | [`SemigroupConvergence.lean`](Papers/arxiv_2406_16800/SemigroupConvergence.lean) | `limitResolventFk`, `limitResolventOnRay`, `tendsto_resolvent_snappingOutGenerator`, `closure_range_limitResolventFk`, `closure_range_limitResolventOnRay`, `limitResolventFk_eq_resolvent_walshGenerator`, `mem_F0Submodule_iff_exists_continuous_tendsto` |
| §3, Theorem 3.2 | [`SemigroupConvergence.lean`](Papers/arxiv_2406_16800/SemigroupConvergence.lean) | `tendstoUniformlyOn_snappingOutFkSemigroup_of_isCompact`, `tendstoUniformlyOn_snappingOutSemigroup_of_isCompact` |
| §4.1–4.2, eqs. `(4.1)`–`(4.6)`, `(4.12)`–`(4.14)` | [`LinearSystem.lean`](Papers/arxiv_2406_16800/LinearSystem.lean), [`KelvinExtension.lean`](Papers/arxiv_2406_16800/KelvinExtension.lean) | `walshWeights`, `snappingIntensityMatrix`, `snappingSpectralGap`, `abs_exp_smul_snapping_sub_walshWeights_le`, `abs_exp_smul_snapping_mul_le`, `kelvinBoundConst`, `kelvinBoundConst_smul`, `nonStickySnappingOutGenerator` |
| §4.1, Theorem 4.1(a) | [`CosineConvergence.lean`](Papers/arxiv_2406_16800/CosineConvergence.lean) | `tendstoUniformlyOn_snappingOutCosineFamily_Icc`, `tendstoUniformlyOn_snappingOutCosineFamilyOnRay_Icc` |
| §4.1, Theorem 4.1(b) & $(0,\infty)$ extension | [`ExtendedWalshSemigroup.lean`](Papers/arxiv_2406_16800/ExtendedWalshSemigroup.lean), [`IrregularConvergence.lean`](Papers/arxiv_2406_16800/IrregularConvergence.lean) | `dirichletHalfLineOp`, `walshExtendedOp`, `walshExtendedSemigroupOnRay`, `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ioo`, `tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ioo`, `tendstoUniformlyOn_nonStickySnappingOutSemigroup_of_not_mem`, `laplace_walshExtendedSemigroupOnRay_eq_limitResolventOnRay`, `eqOn_walshExtendedSemigroupOnRay_of_laplace_eq_limitResolventOnRay` |
| §4.3–4.4, Lemma 4.2, eqs. `(4.7)`–`(4.11)` | [`Spaces.lean`](Papers/arxiv_2406_16800/Spaces.lean), [`KelvinExtension.lean`](Papers/arxiv_2406_16800/KelvinExtension.lean), [`KelvinCosine.lean`](Papers/arxiv_2406_16800/KelvinCosine.lean) | `basicCosineFamily`, `productCosineFamily`, `kelvinIntegralVec`, `kelvinNegBranch`, `kelvinExtensionOp`, `kelvinExtension_unique`, `existsUnique_kelvinExtension` |
| §4.4, Theorem 4.3, eqs. `(4.15)`, `(4.2)` & Remark 1 | [`KelvinCosine.lean`](Papers/arxiv_2406_16800/KelvinCosine.lean), [`KelvinConvergence.lean`](Papers/arxiv_2406_16800/KelvinConvergence.lean) | `snappingOutCosineFamily`, `snappingOutCosineFamily_scaled_hasUniformBound`, `snappingOutCosineFamily_generator_eq`, `snappingOutCosineFamily_weierstrassSemigroup_eq`, `kelvinExtensionEquivRange`, `snappingOutCosineFamilyOnRay` |
| §5, Theorem 5.1(a)–(c), eqs. `(5.1)`–`(5.2)` & §5 remark | [`WalshCosine.lean`](Papers/arxiv_2406_16800/WalshCosine.lean), [`KelvinConvergence.lean`](Papers/arxiv_2406_16800/KelvinConvergence.lean), [`CosineConvergence.lean`](Papers/arxiv_2406_16800/CosineConvergence.lean) | `walshKelvinExtensionOp`, `walshCosineFamily`, `walshStarGraphCosineFamily`, `exists_permeability_walshWeights_eq`, `tendsto_kelvinExtensionOp`, `tendstoUniformly_snappingOutCosineFamily`, `tendstoUniformly_snappingOutCosineFamilyOnRay`, `tendstoUniformlyOn_nonStickySnappingOutFkSemigroup_Ici`, `tendstoUniformlyOn_nonStickySnappingOutSemigroup_Ici` |
| §5, remark & Corollary 5.2 | [`CosineConvergence.lean`](Papers/arxiv_2406_16800/CosineConvergence.lean) | `tendstoUniformlyOn_kelvinIntegralVec_of_pos_Ici`, `kelvinIntegralVec_zero_ne_limit_of_not_mem`, `not_tendsto_snappingOutCosineFamily_of_not_mem`, `not_tendsto_snappingOutCosineFamilyOnRay_of_not_mem` |

## Non-Vacuity Witnesses

Each module ships concrete asymmetric 2-ray or 3-ray witnesses demonstrating joint hypothesis satisfiability, exact constants, and sharp boundary behaviors:

- Exact 2-ray unit-permeability constants `snappingSpectralGap = 2` and `kelvinBoundConst = 5` ([`LinearSystem.lean`](Papers/arxiv_2406_16800/LinearSystem.lean), [`KelvinCosine.lean`](Papers/arxiv_2406_16800/KelvinCosine.lean)).
- Asymmetric 3-ray sticky Feller generators and state-space collapse (`a = (0, 1, 2)`, `b = (1, 2, 1)`, `c = (1, 3, 2)`) ([`Generators.lean`](Papers/arxiv_2406_16800/Generators.lean), [`SemigroupConvergence.lean`](Papers/arxiv_2406_16800/SemigroupConvergence.lean)).
- Asymmetric 3-ray non-sticky convergence on $C(K_{1,3})$ (`c = (1, 2, 3)`), jump failure at $t = 0^+$, cosine-family non-convergence outside $C(K_{1,3})$, and uniform semigroup convergence on $(1/2, 2)$ with Laplace/Lerch identification ([`WalshCosine.lean`](Papers/arxiv_2406_16800/WalshCosine.lean), [`CosineConvergence.lean`](Papers/arxiv_2406_16800/CosineConvergence.lean), [`ExtendedWalshSemigroup.lean`](Papers/arxiv_2406_16800/ExtendedWalshSemigroup.lean), [`IrregularConvergence.lean`](Papers/arxiv_2406_16800/IrregularConvergence.lean)).
