# Exploring Convexity in Normed Spaces (`arXiv:2405.13463`)

## Formalization Notes

Source: Ryan Luis Acosta Babb, *Exploring Convexity in Normed Spaces* (`arXiv:2405.13463`, submitted 2024-05-22; `exploring_convexity.tex`).

### 1. Theorem 27 (`exploring_convexity.tex`, lines 577–582): Weak Metrizability and Sequential Compactness

- **Source statement**:
  > A Banach space $X$ is reflexive if, and only if, the weak and weak* topologies on $X^*$ coincide. Hence, if $X$ is reflexive, then $\operatorname{ball} X^*$ is weakly compact. Furthermore, if $X$ has a countable dense subset, then the weak topology on $\operatorname{ball} X$ is metrizable, and so bounded sets in $X^*$ are sequentially compact.
- **Note**:
  1. In the final sentence ("and so bounded sets in $X^*$ are sequentially compact"), the conclusion concerns the **weak** (equivalently **weak***) topology on $X^*$ rather than the norm topology, and refers to relative sequential compactness (every norm-bounded sequence in $X^*$ has a weakly convergent subsequence, or closed bounded subsets of $X^*$ are weakly sequentially compact). Moreover, in the preceding clause, separability of $X$ directly yields metrizability of the weak* topology on $\operatorname{ball} X^*$ (and hence of the weak topology on $\operatorname{ball} X^*$ once $X$ is reflexive, as well as the weak topology on $\operatorname{ball} X$ since $X^*$ is then separable).
  2. Taken standalone without the standing reflexivity hypothesis of the preceding sentence, separability of $X$ alone does **not** imply that the weak topology on $\operatorname{ball} X$ is metrizable.
- **Counterexample (`Papers.arxiv_2405_13463.not_metrizable_weakSpace_closedBall_lp_one`)**:
  Let $X = \ell^1(\mathbb{N}, \mathbb{R})$, which is a separable Banach space. By Schur's property, weakly convergent sequences in $\ell^1(\mathbb{N}, \mathbb{R})$ converge in norm, so the unit sphere $S = \{x \in \ell^1 : \|x\|_1 = 1\}$ is sequentially closed in the weak topology on $\operatorname{ball} X$. However, since $\ell^1(\mathbb{N}, \mathbb{R})$ is infinite-dimensional, every finite intersection of kernels of bounded linear functionals is nontrivial and therefore meets $S$, placing $0$ in the weak closure of $S$ inside $\operatorname{ball} X$. Consequently, the weak topology on $\operatorname{ball} X$ is not first-countable and hence not metrizable.
- **Formalized repair (`Papers.arxiv_2405_13463.metrizable_and_weakSeqCompact_of_isReflexive_of_separable`)**:
  Assuming both that $X$ is reflexive and that $X$ is separable (`TopologicalSpace.SeparableSpace X`), we prove that the weak topology on the closed unit ball of `StrongDual 𝕜 X` is metrizable (`MetrizableSpace`) and every norm-bounded sequence in `StrongDual 𝕜 X` admits a weakly convergent subsequence.

### 2. Proof of Theorem 29 (`exploring_convexity.tex`, lines 648–658): Weak*-Closedness of $\Psi + \varepsilon U$ in Ringrose's Proof

- **Source step**:
  In Ringrose's proof of the Milmann–Pettis Theorem, letting $U := \{\hat{x} \in X^{**} : x \in \operatorname{ball} X\}$ and $B := \operatorname{ball} X^{**}$, lines 648–650 state:
  > In other words, for a fixed $\Psi \in V \cap U$, we have $V \cap U \subset \Psi + \varepsilon U$, and the latter set is closed, and hence weak*-closed.
- **Note**:
  While $U$ is norm-closed (when $X$ is complete), $\Psi + \varepsilon U$ is **not** weak*-closed when $X$ is not reflexive. Indeed, by Goldstine's theorem, $U$ is weak*-dense in $B = \operatorname{ball} X^{**}$, so the weak*-closure of $\Psi + \varepsilon U$ is $\Psi + \varepsilon B$; equality $\Psi + \varepsilon U = \Psi + \varepsilon B$ for $\varepsilon > 0$ would imply $U = B$, contradicting non-reflexivity.
- **Counterexample (`Papers.arxiv_2405_13463.not_weakStarClosed_image_closedBall_lp_one`)**:
  For $X = \ell^1(\mathbb{N}, \mathbb{R})$, $\Psi = 0$, and $\varepsilon = 1$, the set $\Psi + \varepsilon U = U$ has weak*-closure equal to the closed unit ball $B$ of $(\ell^1)^{**}$ by Goldstine's theorem, whereas $U \subsetneq B$ since $\ell^1(\mathbb{N}, \mathbb{R})$ is not reflexive. Hence $\Psi + \varepsilon U$ is not weak*-closed in $X^{**}$.
- **Formalized repair (`Papers.arxiv_2405_13463.milmann_pettis_ringrose_real`)**:
  Since $U \subseteq B$, we have $V \cap U \subseteq \Psi + \varepsilon U \subseteq \Psi + \varepsilon B = \operatorname{closedBall}(\Psi, \varepsilon)$ in $X^{**}$. By the Banach–Alaoglu Theorem applied to $X^{**} = (X^*)^*$, $\operatorname{closedBall}(\Psi, \varepsilon)$ is weak*-compact and therefore weak*-closed, so $\Phi \in \overline{V \cap U}^{w^*} \subseteq \operatorname{closedBall}(\Psi, \varepsilon)$, yielding $\|\Phi - \Psi\|_{X^{**}} \le \varepsilon$ and completing the contradiction.

## Source & Attribution

- **Title**: *Exploring Convexity in Normed Spaces*
- **Author(s)**: Ryan Luis Acosta Babb
- **Copyright**: Copyright © 2024 Ryan Luis Acosta Babb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13463 (`arXiv:2405.13463`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a Lean 4 formalization of all definitions, propositions, lemmas, theorems,
corollaries, and mathematical examples from Ryan Luis Acosta Babb, *Exploring Convexity in Normed
Spaces* (`arXiv:2405.13463`, submitted 2024-05-22; source file
`exploring_convexity.tex`, 721 lines). Every theorem and example is
proved completely (`0` `sorry`s) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with all declarations scoped inside `namespace Papers.arxiv_2405_13463`.

Two minor statement/proof slips in the source preprint are documented in
`## Formalization Notes` together with formal counterexamples in `ℓ¹(ℕ, ℝ)` and adjusted formulations.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2405.13463.lean`](Papers/arxiv_2405_13463/) | Root export module | Re-exports all six submodules |
| [`Convexity.lean`](Papers/arxiv_2405_13463/Convexity.lean) | Sec. 1 (Prop. 1–Prop. 6) & Sec. 2 sum characterization | `subadditivity_iff_convex_unitBall`, `strictConvexSpace_iff_midpoint_sphere`, `euclideanFinTwo_uniform_convex_witness`, `uniformConvexSpace_euclideanSpace`, `uniformConvexSpace_iff_closedBall`, `uniformConvexSpace_iff_sum_gt`, `strictConvexSpace_of_uniformConvexSpace`, `innerProductSpace_uniform_convex_witness`, `uniformConvexSpace_of_innerProductSpace` |
| [`LpConvexity.lean`](Papers/arxiv_2405_13463/LpConvexity.lean) | Sec. 1 (`ℓ¹` Manhattan norm, Ex. 7–Ex. 9) | `piLp_one_not_strictConvexSpace`, `L1AddL2`, `strictConvexSpace_L1AddL2`, `not_uniformConvexSpace_L1AddL2`, `lp_uniformConvexSpace`, `measureTheoryLp_uniformConvexSpace_rclike`, `lp_infty_not_strictConvexSpace`, `measureTheoryLp_one_volume_not_strictConvexSpace`, `measureTheoryLp_infty_volume_not_strictConvexSpace` |
| [`DualityAndRiesz.lean`](Papers/arxiv_2405_13463/DualityAndRiesz.lean) | Sec. 2 (dual basics, Thm. 10, Ex. 11 ODE) | `linearMap_continuous_iff_bounded_on_closedBall`, `strongDual_norm_eq_sSup_sphere`, `inclusionInDoubleDual_isometry`, `riesz_representation`, `H01UnitInterval`, `ode_classical_implies_weak`, `ode_weak_rhs_cauchy_schwarz_bound`, `existsUnique_ode_weakSolution` |
| [`HahnBanach.lean`](Papers/arxiv_2405_13463/HahnBanach.lean) | Sec. 2 (Prop. 12–Ex. 16) | `hahnBanach_extension`, `spanSingletonNorming_exists_extension`, `exists_norming_functional`, `unique_hahnBanach_extension_of_strictConvex_dual`, `unique_hahnBanach_extension_lp`, `unique_hahnBanach_extension_measureTheoryLp`, `ellOne_nonunique_hahnBanach_extension` |
| [`WeakConvergence.lean`](Papers/arxiv_2405_13463/WeakConvergence.lean) | Sec. 2 (Ex. 17–Cor. 23) | `mini_extreme_value_theorem`, `ellTwoBasis_no_convergent_subseq`, `tendsto_weak_iff_forall_dual`, `IsRieszRadon`, `isRieszRadon_of_innerProductSpace`, `uniformConvexSpace_tendsto_sub_zero_of_tendsto_midpoint_one`, `uniformConvexSpace_cauchySeq_of_tendsto_midpoint_one`, `isRieszRadon_of_uniformConvexSpace`, `isRieszRadon_measureTheoryLp`, `isRieszRadon_lp` |
| [`ReflexivityAndBestApprox.lean`](Papers/arxiv_2405_13463/ReflexivityAndBestApprox.lean) | Sec. 2 (Def. 24–Cor. 30 & formalization notes counterexamples) | `IsReflexive`, `isReflexive_of_finiteDimensional`, `isReflexive_of_innerProductSpace`, `isReflexive_lp`, `isReflexive_measureTheoryLp`, `not_isReflexive_lp_one`, `not_isReflexive_lp_top`, `not_isReflexive_measureTheoryLp_one_volume`, `not_isReflexive_measureTheoryLp_top_volume`, `tendsto_weakStar_iff_forall_eval`, `banach_alaoglu_closedBall`, `isReflexive_iff_weak_eq_weakStar`, `metrizable_and_weakSeqCompact_of_isReflexive_of_separable`, `lp_rn_weakly_compact_and_seq_compact`, `milmann_pettis_ringrose`, `existsUnique_bestApproximation_measureTheoryLp`, `existsUnique_bestApproximation_lp` |
