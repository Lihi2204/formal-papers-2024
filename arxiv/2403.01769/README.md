# A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector Machine

Lean 4 formalization of the mathematical theory, safe screening rules, reduced quadratic programming decompositions, Dual Coordinate Descent Method (DCDM), and One-Class SVM (OC-SVM) extensions from `arXiv:2403.01769v1`.

## Formalization Notes

All references below are to the compiled TeX source `SSR-nu_SVM.tex` of Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian Xu, Lei Shi, and Jianhua Zhao, *A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector Machine* (`arXiv:2403.01769v1`).

### 1. Integer-Boundary Index in Theorem 2 (`\label{rhoBound}`, Eq. `(20)`)

- **Compiled location**: `SSR-nu_SVM.tex`, lines 374–387, Theorem 2, Eq. `(20)`.
- **Source statement**: With sorted signed margins $d(1) > d(2) > \cdots > d(l)$ and $i^* = l - \nu l$, Eq. `(20)` states
  $$d(\lceil i^* \rceil) \le \rho^* \le d(\lfloor i^* \rfloor).$$
- **Note**: While the upper bound $\rho^* \le d(\lfloor i^* \rfloor)$ holds unconditionally (`rhoStar_le_descending_floor` in `ScreeningBounds.lean`), the lower bound $d(\lceil i^* \rceil) \le \rho^*$ does not hold in general when $i^* = l - \nu l \in \mathbb{Z}$ and $|\mathcal{S}| = \nu l$, in which case $\mathcal{R} \subseteq \mathcal{S}^c$ can satisfy $|\mathcal{R}| = l - |\mathcal{S}| = l - \nu l = \lceil i^* \rceil$. Specifically, the proof of Theorem 2 deduces $|\mathcal{R}| < l - \nu l$ from $|\mathcal{S}| \ge \nu l$, whereas $\mathcal{R} \cap \mathcal{S} = \emptyset$ and $|\mathcal{S}| \ge \nu l$ only implies the non-strict bound $|\mathcal{R}| \le l - \nu l$. When $|\mathcal{R}| = l - \nu l = \lceil i^* \rceil$, every sample of rank $1, \dots, \lceil i^* \rceil$ lies in $\mathcal{R}$, giving $d(\lceil i^* \rceil) > \rho^*$.
- **Lean counterexample**: `Papers.arxiv_2403_01769.exists_rhoBound_integer_boundary_counterexample` (`Papers/arxiv_2403_01769/ScreeningBounds.lean`) constructs a valid KKT solution on $\iota = \mathrm{Fin}\ 2$, $H = \mathbb{R}$, $\Phi(x) = (2, 1)$, $y = (1, 1)$, $\nu = 1/2$, $\alpha^* = (0, 1/2)$, $w^* = 1/2$, $\rho^* = 1/2$, where $i^* = 2 - (1/2) \cdot 2 = 1 \in \mathbb{Z}$, $\lceil i^* \rceil = 1$, and $d(\lceil i^* \rceil) = d(1) = 1 > 1/2 = \rho^*$.
- **Formalization**:
  - Unconditionally, replacing $\lceil i^* \rceil$ by $\lfloor i^* \rfloor + 1$ yields $d(\lfloor i^* \rfloor + 1) \le \rho^*$ (`descending_succ_floor_le_rhoStar` in `ScreeningBounds.lean`), because $|\mathcal{R}| \le l - \nu l < \lfloor l - \nu l \rfloor + 1$.
  - With $\lceil i^* \rceil$ preserved, $d(\lceil i^* \rceil) \le \rho^*$ holds whenever either $i^* \notin \mathbb{Z}$ or the $\nu$-property support bound is strict, $|\mathcal{S}| > \nu l$ (`descending_ceil_le_rhoStar` in `ScreeningBounds.lean`).

### 2. Lower-Bound Index in Corollary 2 (`\label{corollary2}`, Eq. `(21)`)

- **Compiled location**: `SSR-nu_SVM.tex`, lines 391–400, Corollary 2, Eq. `(21)`.
- **Source statement**: Both $\rho_{\mathrm{upper}}$ and $\rho_{\mathrm{lower}}$ in Eq. `(21)` are written with the same sorted index $\lfloor i^* \rfloor$:
  $$\rho_{\mathrm{upper}} = \bm{Z}_{\lfloor i^* \rfloor} \bm{c} + |r|^{1/2} \|\bm{Z}_{\lfloor i^* \rfloor}\|, \qquad \rho_{\mathrm{lower}} = \bm{Z}_{\lfloor i^* \rfloor} \bm{c} - |r|^{1/2} \|\bm{Z}_{\lfloor i^* \rfloor}\|.$$
- **Note**: Since Theorem 2 gives $d(\lfloor i^* \rfloor) \ge \rho^*$ rather than $d(\lfloor i^* \rfloor) \le \rho^*$, evaluating $\rho_{\mathrm{lower}}$ at rank $\lfloor i^* \rfloor$ can violate $\rho_{\mathrm{lower}} \le \rho^*$ even when $r = 0$ and $\bm{w}_1 = \bm{c}$. (In Table 2, lines 644 and 661, the paper instead writes $d_{\mathrm{lower}}(\lceil l - \nu_k l \rceil)$ and $d_{\mathrm{upper}}(\lfloor l - \nu_k l \rfloor)$, which still encounters item 1 at integer $i^*$ and indexes $\nu_k$ rather than $\nu_{k+1}$.)
- **Lean counterexample**: `Papers.arxiv_2403_01769.exists_rhoUL_floor_lower_counterexample` (`Papers/arxiv_2403_01769/ScreeningBounds.lean`) exhibits a valid KKT solution and feasible shift $\delta = 0$ with $r = 0$, $\bm{w}^* \in \mathcal{W}$, $\rho^* = 1/2$, and $\rho_{\mathrm{lower}}(\lfloor i^* \rfloor) = 1 > 1/2 = \rho^*$.
- **Formalization**: Evaluating $\rho_{\mathrm{lower}}$ at rank $\lfloor i^* \rfloor + 1$ makes $\rho_{\mathrm{lower}} \le \rho^*$ hold unconditionally (`srboRhoLower_le_rhoStar` in `ScreeningBounds.lean`), matching `descending_succ_floor_le_rhoStar`.

## Source & Attribution

- **Title**: *A Safe Screening Rule with Bi-level Optimization of $\nu$ Support Vector Machine*
- **Author(s)**: Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian Xu, Lei Shi, Jianhua Zhao
- **Copyright**: Copyright © 2024 Zhiji Yang, Wanyi Chen, Huan Zhang, Yitian Xu, Lei Shi, Jianhua Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.01769 (`arXiv:2403.01769v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, lemmas, corollaries, and counterexamples in `Papers.arxiv_2403_01769` are proved unconditionally under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

- **Scope covered**: Sections 2–4 and Algorithms 1–2 (`arXiv:2403.01769v1`) — primal and dual homogeneous $\nu$-SVM formulations, KKT optimality and strong Lagrangian duality, dual sparsity (`\mathcal{E}`, `\mathcal{R}`, `\mathcal{L}`), the $\nu$-property (Lemma 2), the variational inequality for convex sets (Lemma 1), the spherical weight region $\mathcal{W}$ (Theorem 1), extremal margin bounds (Corollary 1), order-statistic and computable bounds on $\rho^*$ (Theorem 2 and Corollary 2, including statement repairs documented in `## Formalization Notes`), SRBO-$\nu$-SVM and sequential screening rules (Corollaries 3–4), exact equivalence with the reduced active-set dual QPP and bi-level partial-variable $\delta$-subproblem (Algorithm 1), DCDM feasibility invariance, exact 1D optimality, monotone/strict descent, and coordinate fixed-point optimality equivalence (Algorithm 2), plus the unified primal SVM formulation and SRBO-OC-SVM extension (Section 4 and Table 2).
- **Non-theorem empirical content**: Section 5 (`Numerical Experiments`, artificial/benchmark accuracy, runtime, speedup, and Wilcoxon signed-rank tables and plots) reports empirical MATLAB/benchmark measurements rather than mathematical theorems and is not part of the formal theorem scope.
- **Reused upstream infrastructure**: Builds directly on `Mathlib` Hilbert/inner-product spaces and `PaperLib` optimization modules (`QuadraticProgram`, `SupportVectorRegression.Basic`, and `VariationalAnalysis.PolyhedralOptimality`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2403_01769.lean` | Public umbrella re-exporting all modules for `arXiv:2403.01769v1` |
| `Papers/arxiv_2403_01769/Model.lean` | Signed feature map $Z_i = y_i \Phi(x_i)$, Gram matrix $Q$, primal/dual $\nu$-SVM, KKT conditions, primal–dual duality, sparsity partition $(\mathcal{E}, \mathcal{R}, \mathcal{L})$, and Lemma 2 ($\nu$-property) |
| `Papers/arxiv_2403_01769/ScreeningBounds.lean` | Basic safe screening rule, Lemma 1 (variational inequality), Theorem 1 (spherical region $\mathcal{W}$), Corollary 1 ($\inf/\sup$ bounds), Theorem 2 & Corollary 2 (order-statistic and computable $\rho_{\mathrm{upper}}, \rho_{\mathrm{lower}}$ bounds plus boundary counterexamples) |
| `Papers/arxiv_2403_01769/SRBOAlgorithm.lean` | Corollary 3 (SRBO-$\nu$-SVM), exact reduced dual QPP equivalence, Corollary 4 (sequential SRBO-$\nu$-SVM), Algorithm 1 multi-stage soundness, and bi-level partial-variable $\delta$-subproblem feasibility |
| `Papers/arxiv_2403_01769/DCDM.lean` | Algorithm 2 (DCDM): feasible box intervals, projected coordinate gradients, feasibility invariance, exact 1D quadratic minimization, monotone/strict descent, and coordinate fixed-point KKT equivalence |
| `Papers/arxiv_2403_01769/UnifiedAndOCSVM.lean` | Section 4 unified SVM objective, One-Class SVM (primal/dual, KKT, sparsity, $\nu$-property, SRBO-OC-SVM screening rules from Table 2), and a joint 2-sample non-vacuity witness |
