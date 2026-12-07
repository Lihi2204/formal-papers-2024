# Comparison of Gini Means with Fixed Number of Variables

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization, proved under standard Lean axioms, of Richárd Grünwald and Zsolt Páles, *Comparison of Gini means with fixed number of variables* (`arXiv:2408.07658v1`).

## Source & Attribution

- **Title**: *Comparison of Gini means with fixed number of variables*
- **Author(s)**: Richárd Grünwald, Zsolt Páles
- **Copyright**: Copyright © 2024 Richárd Grünwald, Zsolt Páles (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07658 (`arXiv:2408.07658v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, and open conjectures in Sections 1–4 of `arXiv:2408.07658v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without additional axioms:

- **Section 1 (Introduction & Basic Properties of Gini Means)**: Definition of the $n$-variable Gini mean $G_{p,q}^{[n]}(x_1, \dots, x_n)$ for $(p, q) \in \mathbb{R}^2$ and positive arguments, together with parameter symmetry, strict mean bounds, homogeneity, $C^\infty$ smoothness, permutation invariance, power-rescaling identities (Theorem 1), parameter monotonicity, and joint parameter continuity.
- **Section 2 (Preliminary Results)**: Definitions of the comparison relations $\Gamma_n(I)$ and $\Gamma_\infty(I) = \bigcap_{n \ge 1} \Gamma_n(I)$, the auxiliary functions $\lambda$, $\mu$, and $\chi_{p,q}$, the order-equivalence between $t \triangleleft G_{p,q}^{[n]}(x)$ and $0 \triangleleft \sum_{i=1}^n \chi_{p,q}(x_i / t)$ (Lemma 3), and complete explicit characterizations of both $\Gamma_2(I)$ and $\Gamma_\infty(I)$ when $\inf I = 0$ or $\sup I = \infty$, as well as when $0 < \inf I < \sup I < \infty$ (Theorem 2).
- **Section 3 (Main Results)**: Inclusion anti-monotonicity $\Gamma_m(I) \subseteq \Gamma_n(I)$ for $n \le m$ (Theorem 4); interval-ratio monotonicity, scaling and inversion invariance, power rescaling, cone vs. star-convexity structure, orthant recession, topological closedness, and relational composition $\Gamma_n(I) \circ \Gamma_m(I) \subseteq \Gamma_{\min(n,m)}(I)$ (Theorem 5); characterization of $\Gamma_n(I)$ via constrained positivity of $\sum_{i=1}^n \chi_{p,q}(u_i)$ (Theorem 6); and the Lagrange / Fritz John multiplier characterization of $\Gamma_n(I)$ on bounded positive intervals $0 < \inf I < \sup I < \infty$ (Theorem 7), proved directly via McShane's quadratic-penalty method.
- **Section 4 (Conjectures)**: Definitions of the two open problems formulated at the end of the paper (`GiniBoundedComparisonConjecture` for Conjecture 1 and `GiniUnboundedLagrangeConjecture` for Conjecture 2) as `Prop` predicates, conditional characterizations assuming those predicates, and unconditional proofs of the forward necessity implications.

## Module Structure

| Module | Source Correspondence | Main Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2408_07658.Defs`](Papers/arxiv_2408_07658/Defs.lean) | Section 1 (Def. of $G_{p,q}^{[n]}$, Theorem 1 `\label{TBPG}`), Section 2 (Defs. of $\Gamma_n, \Gamma_\infty, \lambda, \mu, \chi_{p,q}$, Lemma 3 `\label{Lpq}`), Section 3 (interval infima) | `giniMean`, `giniChi`, `giniLambda`, `giniMu`, `giniCompSet`, `giniCompSetInf`, `giniMean_symm_params`, `sInf_range_lt_giniMean_and_lt_sSup_range`, `giniMean_homog`, `contDiffOn_giniMean`, `giniMean_mul_params`, `rel_giniMean_iff_sum_giniChi`, `giniMean_mono_params`, `continuous_giniMean_params` |
| [`Papers.arxiv_2408_07658.StructuralProperties`](Papers/arxiv_2408_07658/StructuralProperties.lean) | Section 3 (Theorem 4 `\label{TCh}`, Theorem 5 `\label{Tbpg}`, Theorem 6 `\label{TCEP}`) | `giniCompSet_anti`, `giniCompSet_subset_of_sInf_mul_inv_le`, `giniCompSet_smul`, `giniCompSet_inv`, `giniCompSet_intervalRpow`, `giniCompSet_eq_neg_swap`, `giniCompSet_smul_eq_of_sInf_mul_inv_eq_zero`, `starConvex_zero_giniCompSet_of_sInf_mul_inv_pos`, `giniCompSet_add_quadrant_subset`, `isClosed_giniCompSet`, `relComp_giniCompSet_subset`, `mem_giniCompSet_iff_forall_sum_giniChi_nonneg` |
| [`Papers.arxiv_2408_07658.TwoVarHyperbolicKernel`](Papers/arxiv_2408_07658/TwoVarHyperbolicKernel.lean) | Section 2 (hyperbolic kernels supporting Theorem 2 `\label{T2,infty}`) | `phi`, `psi`, `phi_eq_integral_tanh`, `psi_eq_integral`, `tendsto_phi_scale_div_zero`, `giniMean_two_exp_neg_pos` |
| [`Papers.arxiv_2408_07658.TwoVarLevelCurveMonotonicity`](Papers/arxiv_2408_07658/TwoVarLevelCurveMonotonicity.lean) | Section 2 (level curves and double-integral identity supporting Theorem 2 `\label{T2,infty}`) | `giniCompSet_two_Icc_iff_forall_phi`, `exists_unique_phi_level`, `double_integral_symm_neg_of_pos_sum`, `double_integral_identity` |
| [`Papers.arxiv_2408_07658.TwoVarDiagonalComparison`](Papers/arxiv_2408_07658/TwoVarDiagonalComparison.lean) | Section 2 (level-curve monotonicity of $\Psi$ supporting Theorem 2 `\label{T2,infty}`) | `psi_lt_psi_of_phi_eq`, `psi_lt_psi_of_phi_eq_left_self` |
| [`Papers.arxiv_2408_07658.BoundedTwoVarComparison`](Papers/arxiv_2408_07658/BoundedTwoVarComparison.lean) | Section 2 (Theorem 2 `\label{T2,infty}`, bounded $\Gamma_2(I)$ case) | `giniCompSet_two_of_bddAbove_sInf_pos` |
| [`Papers.arxiv_2408_07658.PreliminaryComparison`](Papers/arxiv_2408_07658/PreliminaryComparison.lean) | Section 2 (Theorem 2 `\label{T2,infty}`, unbounded / zero-infimum $\Gamma_2(I)$ case) | `giniCompSet_two_of_sInf_eq_zero_or_not_bddAbove`, `giniCompSet_two_of_bddAbove_sInf_pos` |
| [`Papers.arxiv_2408_07658.InfiniteComparison`](Papers/arxiv_2408_07658/InfiniteComparison.lean) | Section 2 (Theorem 2 `\label{T2,infty}`, $\Gamma_\infty(I)$ cases) | `giniCompSetInf_of_bddAbove_sInf_pos`, `giniCompSetInf_of_sInf_eq_zero_or_not_bddAbove` |
| [`Papers.arxiv_2408_07658.LagrangeCharacterization`](Papers/arxiv_2408_07658/LagrangeCharacterization.lean) | Section 3 (Theorem 7 `\label{TM1}`) | `mem_giniCompSet_iff_lagrange`, `intended_domain_mem_giniCompSet_three_Ioo`, `intended_domain_exists_boundary_lagrange_witness_three`, `intended_domain_not_mem_giniCompSet_three_Ioo` |
| [`Papers.arxiv_2408_07658.Conjectures`](Papers/arxiv_2408_07658/Conjectures.lean) | Section 4 (Conjecture 1 `\label{Con1}`, Conjecture 2 `\label{ConM2}`) | `GiniBoundedComparisonConjecture`, `GiniUnboundedLagrangeConjecture`, `mem_giniCompSet_iff_of_boundedComparisonConjecture`, `mem_giniCompSet_iff_of_unboundedLagrangeConjecture_of_sInf_eq_zero_or_not_bddAbove`, `mem_giniCompSet_imp_bounded_conditions`, `mem_giniCompSet_imp_unbounded_lagrange` |
