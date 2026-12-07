# Differentiation Through Black-Box Quadratic Programming Solvers (`arXiv:2410.06324v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor statement discrepancies in the source archive (`arXiv:2410.06324v4`) require additional precision relative to the literal compiled text. All counterexamples and adjusted formulations below are formally verified in `Papers/arxiv_2410_06324/ExamplesAndErrata.lean` and `Papers/arxiv_2410_06324/KKT.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Dual Multiplier Uniqueness Requires LICQ (`sections/preliminaries.tex:41`)

- **Compiled claim (`sections/preliminaries.tex:41`)**: *"Under strict convexity and feasibility, the QP (1) has a unique solution $\zeta^*(\theta)$, and the KKT conditions (2) are necessary and sufficient for its optimality."* Here $\zeta^*(\theta) = (z^*(\theta), \lambda^*(\theta), \mu^*(\theta))$ is the primal-dual triple.
- **Note**: Strict convexity (`P.PosDef`) and feasibility ensure existence and uniqueness of the primal minimizer $z^*$ (`existsUnique_isMixedQPPrimalOpt_of_posDef`), and the KKT conditions are necessary and sufficient (`isMixedQPPrimalOpt_iff_exists_isMixedQPKKT`), even without constraint qualifications. However, the dual multipliers $(\lambda^*, \mu^*)$ are not uniquely determined without a constraint qualification such as active-set LICQ (`HasMixedQPActiveLICQ`), even when strict complementary slackness holds.
- **Counterexample (`erratum_preliminaries_nonunique_multipliers`)**: On $\mathbb{R}^1$ ($n = 1$, $p = 0$, $m = 2$) with $P = [1] \succ 0$, $q = [-1]$, and duplicate inequality constraints $z \le 0$ and $z \le 0$, the unique primal minimizer is $z^* = 0$, while both $\mu_1 = (1/2, 1/2)$ and $\mu_2 = (1/3, 2/3)$ satisfy the KKT conditions and strict complementarity (`0 < μ_j`) with $\mu_1 \ne \mu_2$.
- **Adjusted formulation (`IsMixedQPKKT.unique_multipliers_of_hasMixedQPActiveLICQ`, `erratum_preliminaries_sharp_repair`)**: Adding `HasMixedQPActiveLICQ` restores uniqueness of $(\lambda^*, \mu^*)$, matching the sensitivity assumptions used downstream in `sections/preliminaries.tex:50` and Theorem 1 (`thm:explicit_diff`).

### 2. Necessary Dimension Bound for Invertibility of $K_J$ (`sections/appendix.tex:204`)

- **Compiled claim (`sections/appendix.tex:204`)**: *"Additionally, the reduced KKT is non-invertible if the active dual solution is not unique and so we check a necessary condition: the total number of active constraints plus the number of equalities must be less than the dimension."*
- **Note**: Invertibility of the reduced KKT matrix $K_J$ requires linear independence of the $p + |J|$ rows of $[A; C_J]$ in $\mathbb{R}^n$, which forces the weak inequality $p + |J| \le n$, not the strict inequality $p + |J| < n$. In the boundary case $p + |J| = n$ with linearly independent rows (for example at any nondegenerate vertex of the feasible polyhedron), $K_J$ remains invertible.
- **Verified counterexamples (`erratum_appendix_reducedKKT_isUnit_card_eq`)**:
  - $n = 1$, $p = 0$, $|J| = 1$ with $P = [1]$ and $C = [1]$: $p + |J| = 1 = n$, yet $K_J$ is invertible.
  - $n = 2$, $p = 1$, $|J| = 1$ with $P = \begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$, $A = [1, 1]$, and $C_J = [1, 0]$: $p + |J| = 2 = n$, yet $K_J$ is invertible (this system also realizes the coupled nondegenerate sensitivity witness `hasDerivAt_coupledWitness`).
- **Adjusted formulation (`card_add_card_le_of_isUnit_reducedKKTMatrix`, `erratum_appendix_sharp_repair`)**: Whenever `reducedKKTMatrix P A C J` is invertible (`IsUnit`), `Fintype.card ιEq + J.card ≤ Fintype.card ι`.

## Source & Attribution

- **Title**: *Differentiation Through Black-Box Quadratic Programming Solvers*
- **Author(s)**: Connor W. Magoon, Fengyu Yang, Noam Aigerman, Shahar Z. Kovalsky
- **Copyright**: Copyright © 2025 Connor W. Magoon, Fengyu Yang, Noam Aigerman, Shahar Z. Kovalsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06324 (`arXiv:2410.06324v4`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Formalized Scope

This formalization establishes the theoretical results, explicit differentiation formulas, solver-agnostic recovery algorithm, adjoint backpropagation identities, and mathematical QP problem formulations from `arXiv:2410.06324v4`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms:

- **Mixed QP and KKT foundations** (`sections/preliminaries.tex`): existence and uniqueness of the primal minimizer under `P.PosDef`, KKT necessity and sufficiency (`eqn:KKT`), dual-multiplier uniqueness under active LICQ, symmetry and invertibility of the reduced KKT matrix `K_J`, exact characterization of full KKT Jacobian degeneracy at weakly active constraints, equivalence of the full and reduced derivative linear systems (`eqn:full_derivative` vs `eqn:active_derivative`), and residual/duality-gap optimality characterizations (`sections/appendix.tex:272-278`).
- **Parametric sensitivity and Theorem 1 (`thm:explicit_diff`)** (`sections/method.tex:20-79`, `sections/appendix.tex:61-154`): matrix-inverse vector differentiation (`eqn:explicit_diff_derivation`), Banach-space implicit function theorem on the mixed KKT map, local persistence of positive definiteness, active LICQ, strict complementarity, and the active set `J₀`, local equivalence between `eqn:QP` and `eqn:rQP`, explicit closed-form recovery `eqn:explicit_soln`, and strict Fréchet, Fréchet, $C^1$, and coordinate-partial differentiability (`eqn:explicit_diff`).
- **Algorithm 1 (`alg:qp_diff`) and Appendix C/D** (`sections/method.tex:82-162`, `sections/appendix.tex:159-224`): active-set thresholding and exact/approximate-primal recovery of `(z*, λ*, μ*)` and their derivatives from a single reduced KKT system, active-set refinement monotonicity, positive row-scaling invariance and Euclidean distance normalization, adjoint backpropagation gradients (`eqn:backpropv`–`eqn:backprop_eqs`) with symmetric `∇_P`, sparse-pattern masking, chain-rule pullback, and block-wise `HasGradientAt` formulas.
- **Problem formulations, non-vacuity, and statement notes** (`sections/experiments.tex`, `sections/appendix.tex`): concrete nondegenerate coupled mixed QP witness saturating `p + |J| = n`, probability simplex projection `P₁` (`eqn:proj_simplex`), bounded-link chain projection `P₂` (`eqn:proj_chain`), bi-level geometry optimization (`eqn:geo`), weakly active non-differentiability witness, and counterexamples/repairs for two source statement discrepancies (see `## Formalization Notes`).

Empirical solver timing benchmarks and numerical plots (`sections/experiments.tex`, `sections/appendix.tex:260-560`) are experimental evaluations outside the scope of formal proof.

## Module Structure (`Papers.arxiv_2410_06324`)

- `Papers/arxiv_2410_06324.lean`: root umbrella re-exporting all modules below.
- `Papers/arxiv_2410_06324/Defs.lean`: mixed QP feasibility, optimality, KKT conditions, active set, LICQ, strict complementarity, reduced equality QP `eqn:rQP`, reduced and full KKT block systems, and canonical `Optimization` bridges (`stackedMatrix`, `toMixedNonlinearProgram`).
- `Papers/arxiv_2410_06324/KKT.lean`: primal existence/uniqueness, KKT equivalence, LICQ dual uniqueness, `K_J` symmetry/invertibility and sharp `p + |J| ≤ n` bound, pointwise equivalence `eqn:QP` ↔ `eqn:rQP`, full-vs-reduced derivative equivalence, weakly active singularity iff failure of strict complementarity, and residuals/duality gap (`r_p`, `r_d`, `r_g`).
- `Papers/arxiv_2410_06324/Sensitivity.lean`: differentiation of `θ ↦ K(θ)⁻¹ v(θ)`, explicit differential operators `mixedQPReducedFDeriv` / `mixedQPPrimalFDeriv` / `mixedQPLamFDeriv` / `mixedQPMuFDeriv`, parametric KKT implicit function theorem, and Theorem 1 (`exists_eventually_reducedEq_equiv_and_explicit_soln`, `hasStrictFDerivAt_mixedQPMinimizer`, `contDiffAt_one_mixedQPMinimizer`, `hasDerivAt_mixedQPMinimizer_coord`).
- `Papers/arxiv_2410_06324/AlgorithmAndBackprop.lean`: Algorithm 1 thresholding and exact/approximate-primal recovery (`alg1_recovery_of_exact_primal`, `alg1_recovery_of_approx_primal`, `alg1_hasStrictFDerivAt_of_exact_primal`), active-set refinement, constraint row-scaling invariance, adjoint pairings, sparse masking, and chain-rule backpropagation (`hasFDerivAt_loss_comp_reducedSolution`, `hasGradientAt_loss_comp_mixedQP_blocks`).
- `Papers/arxiv_2410_06324/ExamplesAndErrata.lean`: coupled mixed QP sensitivity witness, `P₁` simplex and `P₂` chain projections, bi-level geometry formulation (`eqn:geo`), weakly active non-differentiability witness, and counterexamples/repairs for `## Formalization Notes`.
