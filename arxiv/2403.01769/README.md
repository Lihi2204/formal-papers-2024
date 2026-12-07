# A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector Machine

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, safe screening rules, reduced quadratic programming decompositions, Dual Coordinate Descent Method (DCDM), and One-Class SVM (OC-SVM) extensions from `arXiv:2403.01769v1`.

## Formalization Notes

All references below are to the compiled TeX source `SSR-nu_SVM.tex` of Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian Xu, Lei Shi, and Jianhua Zhao, *A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector Machine* (`arXiv:2403.01769v1`).

### 1. Integer-Boundary Index in Theorem 2 (Eq. `(20)`)

- **Compiled location**: `SSR-nu_SVM.tex`, lines 374–387, Theorem 2, Eq. `(20)`.
- **Source statement**: With sorted signed margins $d(1) > d(2) > \cdots > d(l)$ and $i^* = l - \nu l$, Eq. `(20)` states
  $$d(\lceil i^* \rceil) \le \rho^* \le d(\lfloor i^* \rfloor).$$
- **Note**: While the upper bound $\rho^* \le d(\lfloor i^* \rfloor)$ holds unconditionally (`rhoStar_le_descending_floor` in `ScreeningBounds.lean`), the lower bound $d(\lceil i^* \rceil) \le \rho^*$ does not hold in general when $i^* = l - \nu l \in \mathbb{Z}$ and $|\mathcal{S}| = \nu l$, in which case $\mathcal{R} \subseteq \mathcal{S}^c$ can satisfy $|\mathcal{R}| = l - |\mathcal{S}| = l - \nu l = \lceil i^* \rceil$. Specifically, the proof of Theorem 2 deduces $|\mathcal{R}| < l - \nu l$ from $|\mathcal{S}| \ge \nu l$, whereas $\mathcal{R} \cap \mathcal{S} = \emptyset$ and $|\mathcal{S}| \ge \nu l$ only implies the non-strict bound $|\mathcal{R}| \le l - \nu l$. When $|\mathcal{R}| = l - \nu l = \lceil i^* \rceil$, every sample of rank $1, \dots, \lceil i^* \rceil$ lies in $\mathcal{R}$, giving $d(\lceil i^* \rceil) > \rho^*$.
- **Lean counterexample**: `Papers.arxiv_2403_01769.exists_rhoBound_integer_boundary_counterexample` (`Papers/arxiv_2403_01769/ScreeningBounds.lean`) constructs a valid KKT solution on $\iota = \mathrm{Fin}\ 2$, $H = \mathbb{R}$, $\Phi(x) = (2, 1)$, $y = (1, 1)$, $\nu = 1/2$, $\alpha^* = (0, 1/2)$, $w^* = 1/2$, $\rho^* = 1/2$, where $i^* = 2 - (1/2) \cdot 2 = 1 \in \mathbb{Z}$, $\lceil i^* \rceil = 1$, and $d(\lceil i^* \rceil) = d(1) = 1 > 1/2 = \rho^*$.
- **Formalization**:
  - Unconditionally, replacing $\lceil i^* \rceil$ by $\lfloor i^* \rfloor + 1$ yields $d(\lfloor i^* \rfloor + 1) \le \rho^*$ (`descending_succ_floor_le_rhoStar` in `ScreeningBounds.lean`), because $|\mathcal{R}| \le l - \nu l < \lfloor l - \nu l \rfloor + 1$.
  - With $\lceil i^* \rceil$ preserved, $d(\lceil i^* \rceil) \le \rho^*$ holds whenever either $i^* \notin \mathbb{Z}$ or the $\nu$-property support bound is strict, $|\mathcal{S}| > \nu l$ (`descending_ceil_le_rhoStar` in `ScreeningBounds.lean`).

### 2. Lower-Bound Index in Corollary 2 (Eq. `(21)`)

- **Compiled location**: `SSR-nu_SVM.tex`, lines 391–400, Corollary 2, Eq. `(21)`.
- **Source statement**: Both $\rho_{\mathrm{upper}}$ and $\rho_{\mathrm{lower}}$ in Eq. `(21)` are written with the same sorted index $\lfloor i^* \rfloor$:
  $$\rho_{\mathrm{upper}} = \bm{Z}_{\lfloor i^* \rfloor} \bm{c} + |r|^{1/2} \|\bm{Z}_{\lfloor i^* \rfloor}\|, \qquad \rho_{\mathrm{lower}} = \bm{Z}_{\lfloor i^* \rfloor} \bm{c} - |r|^{1/2} \|\bm{Z}_{\lfloor i^* \rfloor}\|.$$
- **Note**: Since Theorem 2 gives $d(\lfloor i^* \rfloor) \ge \rho^*$ rather than $d(\lfloor i^* \rfloor) \le \rho^*$, evaluating $\rho_{\mathrm{lower}}$ at rank $\lfloor i^* \rfloor$ can violate $\rho_{\mathrm{lower}} \le \rho^*$ even when $r = 0$ and $\bm{w}_1 = \bm{c}$.
- **Lean counterexample**: `Papers.arxiv_2403_01769.exists_rhoUL_floor_lower_counterexample` (`Papers/arxiv_2403_01769/ScreeningBounds.lean`) exhibits a valid KKT solution and feasible shift $\delta = 0$ with $r = 0$, $\bm{w}^* \in \mathcal{W}$, $\rho^* = 1/2$, and $\rho_{\mathrm{lower}}(\lfloor i^* \rfloor) = 1 > 1/2 = \rho^*$.
- **Formalization**: Evaluating $\rho_{\mathrm{lower}}$ at rank $\lfloor i^* \rfloor + 1$ makes $\rho_{\mathrm{lower}} \le \rho^*$ hold unconditionally (`srboRhoLower_le_rhoStar` in `ScreeningBounds.lean`), matching `descending_succ_floor_le_rhoStar`; under the non-integrality or strict-support guard, the $\lceil i^* \rceil$ bound holds as well (`srboRhoLower_le_rhoStar_ceil`).

### 3. Screening Expressions and Index Parameter in Table 2

- **Compiled location**: `SSR-nu_SVM.tex`, lines 634–665, Table 2 (`Screening rule`).
- **Source statement**: Table 2 writes $r_k \cdot y_i \Phi(\bm{x}_i) \pm |r_k|^{1/2} \|y_i \Phi(\bm{x}_i)\|$ (for $\nu$-SVM) and $r_k \cdot \Phi(\bm{x}_i) \pm |r_k|^{1/2} \|\Phi(\bm{x}_i)\|$ (for OC-SVM) against $d_{\mathrm{upper}}(\lfloor l - \nu_k l \rfloor)$ and $d_{\mathrm{lower}}(\lceil l - \nu_k l \rceil)$.
- **Note**: The first term in the screening inequalities is the inner product with the sphere center vector $\bm{c}_k$ (rather than the scalar squared radius $r_k$), and the order-statistic indices $l - \nu l$ and $d_{\mathrm{upper}}/d_{\mathrm{lower}}$ must use the target parameter $\nu_{k+1}$ (since $\rho_{k+1}^*$ satisfies the $\nu_{k+1}$-property). Moreover, $d_{\mathrm{lower}}(\lceil l - \nu_1 l \rceil) \le \rho_1^*$ encounters the same integer-boundary condition as Theorem 2 when $l - \nu_1 l \in \mathbb{Z}$ and $|\mathcal{S}| = \nu_1 l$ (`exists_ocsvm_rhoBound_integer_boundary_counterexample` in `UnifiedAndOCSVM.lean`).
- **Formalization**: `UnifiedAndOCSVM.lean` formalizes the explicit Table 2 OC-SVM bounds `ocsvmRhoUpper` and `ocsvmRhoLower`, the unconditional screening rules `srbo_ocSVM_screen_zero_computable` (at rank $\lfloor l - \nu_1 l \rfloor$) and `srbo_ocSVM_screen_upper_computable` (at rank $\lfloor l - \nu_1 l \rfloor + 1$), and the guarded $\lceil l - \nu_1 l \rceil$ rule `srbo_ocSVM_screen_upper_computable_ceil`.

### 4. Strict Sum-Slack Condition for Single-Coordinate DCDM Fixed Points (Algorithm 2)

- **Compiled location**: `SSR-nu_SVM.tex`, lines 514–557, Algorithm 2 (`DCDM for \nu-SVM and SRBO-\nu-SVM`).
- **Note**: While every global dual optimum is a fixed point of every single-coordinate DCDM update (`isNuSVMDualOpt_imp_forall_dcdmCoordStep_eq` and `isSRBOReducedDualOpt_imp_forall_dcdmReducedCoordStep_eq` in `DCDM.lean`), the converse implication requires strict slack in the coupling sum constraint ($\nu < \sum_i \alpha_i$, or $\nu_1 - \sum_{i \in D} \alpha_D(i) < \sum_{s \in S} \alpha_S(s)$ in the reduced QPP). When $\sum_i \alpha_i = \nu$, every coordinate lower bound $\max(0, \nu - \sum_{k \ne i} \alpha_k)$ equals $\alpha_i$, so all single-coordinate updates can vanish at a non-optimal point even when $Q_{ii} > 0$ for all $i$.
- **Lean counterexample**: `Papers.arxiv_2403_01769.exists_dcdm_fixedPoint_not_dualOpt_at_sum_eq_nu` (`Papers/arxiv_2403_01769/DCDM.lean`) exhibits a 2-sample instance with $Q_{ii} > 0$, $\sum_i \alpha_i = \nu = 1/2$, and $\mathrm{dcdmCoordStep}\ Q\ \nu\ i\ \alpha = \alpha$ for all $i$, where $\alpha = (1/2, 0)$ is strictly suboptimal compared to $\alpha^* = (0, 1/2)$.

## Source & Attribution

- **Title**: *A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector Machine*
- **Author(s)**: Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian Xu, Lei Shi, Jianhua Zhao
- **Copyright**: Copyright © 2024 Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian Xu, Lei Shi, Jianhua Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01769 (`arXiv:2403.01769v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, lemmas, corollaries, and counterexamples in `Papers.arxiv_2403_01769` are proved unconditionally under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

- **Scope covered**: Sections 2–4 and Algorithms 1–2 (`arXiv:2403.01769v1`) — primal and dual homogeneous $\nu$-SVM formulations, KKT optimality and strong Lagrangian duality, dual sparsity (`\mathcal{E}`, `\mathcal{R}`, `\mathcal{L}`), the $\nu$-property (Lemma 2), the variational inequality for convex sets (Lemma 1), the spherical weight region $\mathcal{W}$ (Theorem 1), extremal margin bounds (Corollary 1), order-statistic and computable bounds on $\rho^*$ (Theorem 2 and Corollary 2, including statement repairs documented in `## Formalization Notes`), SRBO-$\nu$-SVM and sequential screening rules (Corollaries 3–4), exact equivalence with the reduced active-set dual QPP and bi-level partial-variable $\delta$-subproblem (Algorithm 1), DCDM feasibility invariance, exact 1D optimality, monotone/strict descent, and coordinate fixed-point optimality equivalence for both full $\nu$-SVM and reduced SRBO-$\nu$-SVM QPPs (Algorithm 2), plus the unified primal SVM formulation and SRBO-OC-SVM extension (Section 4 and Table 2).
- **Non-theorem empirical content**: Section 5 (`Numerical Experiments`, artificial/benchmark accuracy, runtime, speedup, and Wilcoxon signed-rank tables and plots) reports empirical MATLAB/benchmark measurements rather than mathematical theorems and is not part of the formal theorem scope.
- **Reused upstream infrastructure**: Builds directly on `Mathlib` Hilbert/inner-product spaces and `PaperLib` optimization modules (`QuadraticProgram`, `SupportVectorRegression`, and `VariationalAnalysis.PolyhedralOptimality`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_01769/Model.lean` | Signed feature map $Z_i = y_i \Phi(x_i)$, Gram matrix $Q$, primal/dual $\nu$-SVM, KKT conditions, primal–dual duality, sparsity partition $(\mathcal{E}, \mathcal{R}, \mathcal{L})$, and Lemma 2 ($\nu$-property) |
| `Papers/arxiv_2403_01769/ScreeningBounds.lean` | Basic safe screening rule, Lemma 1 (variational inequality), Theorem 1 (spherical region $\mathcal{W}$), Corollary 1 ($\inf/\sup$ bounds), Theorem 2 & Corollary 2 (order-statistic and computable $\rho_{\mathrm{upper}}, \rho_{\mathrm{lower}}$ bounds plus boundary counterexamples) |
| `Papers/arxiv_2403_01769/SRBOAlgorithm.lean` | Corollary 3 (SRBO-$\nu$-SVM), exact reduced dual QPP equivalence, Corollary 4 (sequential SRBO-$\nu$-SVM), Algorithm 1 multi-stage soundness, and bi-level partial-variable $\delta$-subproblem feasibility |
| `Papers/arxiv_2403_01769/DCDM.lean` | Algorithm 2 (DCDM) for full $\nu$-SVM and reduced SRBO-$\nu$-SVM QPPs: feasible box intervals, projected coordinate gradients, feasibility invariance, exact 1D quadratic minimization, monotone/strict descent, coordinate fixed-point KKT equivalence, and sum-slack counterexample |
| `Papers/arxiv_2403_01769/UnifiedAndOCSVM.lean` | Section 4 unified SVM objective, One-Class SVM (primal/dual, KKT, sparsity, $\nu$-property, explicit Table 2 order-statistic and computable SRBO-OC-SVM screening rules, and integer-boundary counterexample), and a joint 2-sample non-vacuity witness |
