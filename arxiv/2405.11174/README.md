# Refined Diameter Bounds under Curvature Dimension Conditions (`arXiv:2405.11174v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Yi C. Huang and Ze Yang, *Refined Diameter Bounds
under Curvature Dimension Conditions* (`arXiv:2405.11174v1`).

## Formalization Notes

1. **Missing positive-curvature hypothesis $K > 0$ in Corollary 1.11**
   - **Location**: `main.tex` (`arXiv:2405.11174v1`), Corollary 1.11 (lines 175–181; proof at lines 237–246).
   - **Note**: In Definition 1.4 (`arXiv:2405.11174v1`, lines 126–129), the curvature-dimension condition $CD(K, n)$ is defined for arbitrary $K \in \mathbb{R}$ and $n \in (0, \infty]$. While Theorem 1.8 (line 159) explicitly assumes $K > 0$, Corollary 1.11 (lines 175–181) states only "$CD(K, n)$ for $n < \infty$ and $\mathrm{Deg}_{\max} < \infty$", omitting $K > 0$ even though line 242 in its proof invokes the $K > 0$ resistance bound from Theorem 1.8. Without $K > 0$, the right-hand side $\sqrt{2 n \mathrm{Deg}_{\max} / K} \arcsin(1 / \sqrt{K n / (2 \mathrm{Deg}_{\max}) + 1})$ is either undefined ($K = 0$) or has a negative radicand ($K < 0$) and equals $0$ under real totalization, while graphs satisfying all stated hypotheses with $K \le 0$ exist and have positive or infinite diameter.
   - **Counterexamples ([Errata.lean](Papers/arxiv_2405_11174/Errata.lean))**:
     - Bi-infinite integer line $\mathbb{Z}$ with unit weights and unit vertex measure (`Papers.arxiv_2405_11174.coro1_10_false_on_intLine`, `Papers.arxiv_2405_11174.coro1_10_dist_false_on_intLine`): connected, locally finite, complete, non-degenerate measure, $\mathrm{Deg}_{\max} = 2 < \infty$, satisfies $CD(K, 2)$ for every $K \le 0$, and has $\mathrm{diam}_d(\mathbb{Z}) = \infty$.
     - Complete two-vertex graph $K_2$ (`Papers.arxiv_2405_11174.coro1_10_false_on_fin2Top`, `Papers.arxiv_2405_11174.coro1_10_false_on_fin2Top_neg_one`, `Papers.arxiv_2405_11174.coro1_10_false_on_fin2Top_zero`, `Papers.arxiv_2405_11174.coro1_10_ediam_false_on_fin2Top`): finite connected complete graph with $\mathrm{Deg}_{\max} = 1$, satisfies $CD(K, 1)$ for every $K \le 0$ (including $K = -1$ and $K = 0$), and has $\mathrm{diam}_d(K_2) = 1$, while $2 \cdot 1 \cdot \mathrm{Deg}_{\max} / K < 0$ for $K < 0$.
     - Six-vertex cycle $C_6$ (`Papers.arxiv_2405_11174.coro1_10_false_on_cycle6`, `Papers.arxiv_2405_11174.coro1_10_ediam_false_on_cycle6`): finite connected complete graph with $\mathrm{Deg}_{\max} = 2$, satisfies $CD(K, 2)$ for every $K \le 0$, and has $\mathrm{diam}_d(C_6) = 3$.
   - **Amended formalization ([DiameterBounds.lean](Papers/arxiv_2405_11174/DiameterBounds.lean))**: Adding `0 < K` (`0 < n`, `HasBoundedNormDeg w m`) yields `Papers.arxiv_2405_11174.combEDiam_le_refined_diam` and `Papers.arxiv_2405_11174.combDiam_le_refined_diam`, together with a concrete joint witness on $K_2$ at $K = 1, n = 2$ (`Papers.arxiv_2405_11174.fin2TopWeight_joint_witness_coro1_10`).

## Source & Attribution

- **Title**: Refined Diameter Bounds under Curvature Dimension Conditions
- **Authors**: Yi C. Huang, Ze Yang
- **Copyright**: Copyright © 2024 Yi C. Huang and Ze Yang (retained under the license below)
- **Source**: [arXiv:2405.11174](https://arxiv.org/abs/2405.11174) (`arXiv:2405.11174v1`, submitted 18 May 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and adapted material are provided without warranties as set out in Section 5 of CC BY 4.0 ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications & Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint `arXiv:2405.11174v1`, translating definitions, statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Exact version**: `arXiv:2405.11174v1` (`main.tex`).
- **Scope**: All formalizable definitions, cited background lemmas (Lemma 1.7, Lemma 2.1), remarks (Remark 1.9 on $CD(K, \infty)$ and degree asymptotics), the main resistance-distance bound (Theorem 1.8), and the repaired combinatorial diameter bound (Corollary 1.11) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Generalizations**:
  - `Papers.arxiv_2405_11174.resistanceDist_le_refinedArcsinBound` (Theorem 1.8) is proved without assuming uniform boundedness of normalized degree (`HasBoundedNormDeg`) or combinatorial local finiteness (`SimpleGraph.LocallyFinite`), requiring only local summability (`IsGraphWeight`), connectivity, non-degenerate vertex measure, graph completeness (`IsCompleteGraph`), $K > 0$, $0 < n < \infty$, and $CD(K, n)$.
  - The repaired diameter theorems `Papers.arxiv_2405_11174.combEDiam_le_refined_diam` and `Papers.arxiv_2405_11174.combDiam_le_refined_diam` deduce finiteness of the combinatorial diameter automatically from $K > 0$ and $\mathrm{Deg}_{\max} < \infty$.
- **Note**: As recorded in `## Formalization Notes`, the statement of Corollary 1.11 in `arXiv:2405.11174v1` (lines 175–181) omits the hypothesis $K > 0$. Unbounded-curvature counterexamples with $K \le 0$ on $\mathbb{Z}$, $K_2$, and $C_6$ are verified in [Errata.lean](Papers/arxiv_2405_11174/Errata.lean), and the amended theorems with $K > 0$ are proved in [DiameterBounds.lean](Papers/arxiv_2405_11174/DiameterBounds.lean).

## Source-to-Module Mapping

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Definitions 1.1–1.6 & completeness | [Defs.lean](Papers/arxiv_2405_11174/Defs.lean) | `Papers.arxiv_2405_11174.IsNonDegenerateMeasure`, `Papers.arxiv_2405_11174.measureLaplacian`, `Papers.arxiv_2405_11174.beGamma`, `Papers.arxiv_2405_11174.beGamma2`, `Papers.arxiv_2405_11174.SatisfiesCD`, `Papers.arxiv_2405_11174.SatisfiesCDInfty`, `Papers.arxiv_2405_11174.combDist`, `Papers.arxiv_2405_11174.combDiam`, `Papers.arxiv_2405_11174.resistanceDist`, `Papers.arxiv_2405_11174.normDeg`, `Papers.arxiv_2405_11174.IsCompleteGraph` |
| Section 1, Lemma 1.7, Remark 1.9 asymptotics | [CombinatorialBound.lean](Papers/arxiv_2405_11174/CombinatorialBound.lean) | `Papers.arxiv_2405_11174.combDist_le_sqrt_maxNormDeg_mul_resistanceDist`, `Papers.arxiv_2405_11174.combDiam_le_sqrt_maxNormDeg_mul_resistanceDiam`, `Papers.arxiv_2405_11174.refinedKernelIntegrand`, `Papers.arxiv_2405_11174.refinedArcsinBound`, `Papers.arxiv_2405_11174.intervalIntegral_refinedKernelIntegrand_le`, `Papers.arxiv_2405_11174.tendsto_arcsin_refined_add`, `Papers.arxiv_2405_11174.tendsto_refinedArcsinBound_add` |
| Section 2, Friedrichs Laplacian & $\ell^2_m$ semigroup | [FriedrichsLaplacian.lean](Papers/arxiv_2405_11174/FriedrichsLaplacian.lean) | `Papers.arxiv_2405_11174.friedrichsNegLaplacian`, `Papers.arxiv_2405_11174.heatL2Semigroup`, `Papers.arxiv_2405_11174.heatL2Semigroup_selfAdjoint`, `Papers.arxiv_2405_11174.hasDerivAt_heatL2Semigroup_realOperator`, `Papers.arxiv_2405_11174.heatL2Semigroup_friedrichsNegLaplacian_shift` |
| Section 2, sub-Markovian heat kernel $p_t$ & $\ell^\infty$ semigroup $P_t$ | [HeatSemigroup.lean](Papers/arxiv_2405_11174/HeatSemigroup.lean) | `Papers.arxiv_2405_11174.heatL2Semigroup_subMarkovian`, `Papers.arxiv_2405_11174.heatKernel`, `Papers.arxiv_2405_11174.heatSemigroup`, `Papers.arxiv_2405_11174.sq_heatSemigroup_le`, `Papers.arxiv_2405_11174.tendsto_heatSemigroup_of_bdd` |
| Section 2, completeness integration by parts | [CompletenessIBP.lean](Papers/arxiv_2405_11174/CompletenessIBP.lean) | `Papers.arxiv_2405_11174.beGammaBilinL2`, `Papers.arxiv_2405_11174.beGammaL2`, `Papers.arxiv_2405_11174.inCurvatureDomain_of_mem_domain`, `Papers.arxiv_2405_11174.inner_friedrichsNegLaplacian_beGammaL2_le` |
| Section 2, Lemma 2.1 | [BakryEmerySemigroup.lean](Papers/arxiv_2405_11174/BakryEmerySemigroup.lean) | `Papers.arxiv_2405_11174.semigroup_cd_integral_of_bdd`, `Papers.arxiv_2405_11174.semigroup_cd_of_bdd`, `Papers.arxiv_2405_11174.semigroup_cd_of_bdd_zero`, `Papers.arxiv_2405_11174.semigroup_cdInfty_of_bdd` |
| Section 1–2, Theorem 1.8, Remark 1.9 ($CD(K, \infty)$), Amended Corollary 1.11 | [DiameterBounds.lean](Papers/arxiv_2405_11174/DiameterBounds.lean) | `Papers.arxiv_2405_11174.measureLaplacian_sq_le_two_mul_normDeg_mul_beGamma`, `Papers.arxiv_2405_11174.resistanceDist_le_refinedArcsinBound`, `Papers.arxiv_2405_11174.resistanceDist_le_of_satisfiesCDInfty`, `Papers.arxiv_2405_11174.combEDiam_le_refined_diam`, `Papers.arxiv_2405_11174.combDiam_le_refined_diam`, `Papers.arxiv_2405_11174.fin2TopWeight_joint_witness_coro1_10`, `Papers.arxiv_2405_11174.fin3TopWeight_joint_witness_them1_8` |
| Section 1, Corollary 1.11 counterexamples ($K \le 0$) | [Errata.lean](Papers/arxiv_2405_11174/Errata.lean) | `Papers.arxiv_2405_11174.coro1_10_false_on_intLine`, `Papers.arxiv_2405_11174.coro1_10_false_on_fin2Top`, `Papers.arxiv_2405_11174.coro1_10_false_on_cycle6` |
