# Closing the Duality Gap of the Generalized Trace Ratio Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the paper **Closing the duality gap of the generalized trace ratio problem** by Meijia Yang and Yong Xia ([arXiv:2411.09187](https://arxiv.org/abs/2411.09187)).

## Formalization Notes

The notes below record the four mathematical statement discrepancies identified while formalizing Meijia Yang and Yong Xia, *Closing the duality gap of the generalized trace ratio problem* (`arXiv:2411.09187v1`, compiled LaTeX source `main.tex`, submitted 2024-11-13), together with explicit Lean 4 counterexamples on genuine carriers and proved amended statements in `namespace Papers.arxiv_2411_09187`.

### 1. Nonhomogeneous Farkas Lemma: Missing Constraint Feasibility Hypothesis

- **Source location**: Section 2, Lemma 2 (Nonhomogeneous Farkas Lemma; `main.tex`, lines 212–238).
- **Note**: For $\tilde{A} \in \mathbb{R}^{p \times q}$, $\tilde{b} \in \mathbb{R}^p$, and $\tilde{c} \in \mathbb{R}^q$, Lemma 2 asserts without further assumptions that the system $\tilde{A}^\top \tilde{y} \le \tilde{c},\ \tilde{b}^\top \tilde{y} < 0,\ \tilde{y} \ge 0$ has no solution $\tilde{y} \in \mathbb{R}^p$ if and only if there exists $\tilde{x} \in \mathbb{R}^q$ with $\tilde{x} \ge 0$, $\tilde{A}\tilde{x} + \tilde{b} \ge 0$, and $\tilde{c}^\top \tilde{x} \le 0$. In the proof (line 220), the convex Farkas lemma (Lemma 1) is invoked with $g_{p+1}(\tilde{y}) = \tilde{A}^\top \tilde{y} - \tilde{c}$ and $g_i(\tilde{y}) = -\tilde{y}_i$ ($i = 1, \dots, p$) on $\Omega = \mathbb{R}^p$ without verifying Slater's condition for these affine constraints, which requires the feasible polyhedron $\{\tilde{y} \in \mathbb{R}^p : \tilde{y} \ge 0,\ \tilde{A}^\top \tilde{y} \le \tilde{c}\}$ to be nonempty. When this polyhedron is empty, the first alternative holds vacuously while the second alternative can fail.
- **Counterexample**: Take $p = q = 2$ and
  $$\tilde{A} = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}, \qquad \tilde{b} = \begin{pmatrix} -1 \\ -1 \end{pmatrix}, \qquad \tilde{c} = \begin{pmatrix} -1 \\ -1 \end{pmatrix}.$$
  Any $\tilde{y} \in \mathbb{R}^2$ satisfying $\tilde{A}^\top \tilde{y} \le \tilde{c}$ would satisfy $y_1 - y_2 \le -1$ and $-y_1 + y_2 \le -1$, which is impossible, so the first alternative holds. However, $\tilde{A}\tilde{x} + \tilde{b} \ge 0$ requires $x_1 - x_2 \ge 1$ and $-x_1 + x_2 \ge 1$, so no $\tilde{x} \in \mathbb{R}^2$ satisfies the second alternative.
- **Formalization & Repair ([Farkas.lean](Papers/arxiv_2411_09187/Farkas.lean))**:
  - Disproved without constraint feasibility in `nonhomog_farkas_counterexample` and `not_nonhomog_farkas_unrepaired`.
  - Proved under the constraint feasibility hypothesis $\exists \tilde{y}_0 \in \mathbb{R}^p,\ 0 \le \tilde{y}_0 \wedge \tilde{A}^\top \tilde{y}_0 \le \tilde{c}$ in `nonhomog_farkas_repaired`. In the application to Theorem 1 (Matrix S-lemma; lines 504–557), this feasibility hypothesis holds automatically whenever $p \le n$ (witnessed by the first $p$ columns of $I_n$).

### 2. Spectral Sign Relaxation: Global Sign Factor vs. Entrywise Sign Choices in `(R1)`

- **Source location**: Section 2, Lemma 4, Eq. (4) (`main.tex`, lines 252–279).
- **Note**: For symmetric $H = U_h \mathrm{Diag}(\lambda) U_h^\top \in \mathbb{S}^{p \times p}$ and $Q = U_q \mathrm{Diag}(\mu) U_q^\top \in \mathbb{S}^{n \times n}$ with orthogonal $U_h, U_q$, Eq. (4) defines
  $$S_2 = \left\{\pm U_q \sqrt{Z} U_h^\top : Z \in \mathbb{R}^{n \times p},\ \sum_{i=1}^n \sum_{j=1}^p \lambda_j \mu_i Z_{ij} < 0,\ \sum_{i=1}^n Z_{ij} = 1,\ \sum_{j=1}^p Z_{ij} \le 1,\ Z_{ij} \ge 0\right\}.$$
  When $\pm$ is read literally as a single global scalar sign $s \in \{1, -1\}$ multiplying $\sqrt{Z}$, every entry of $U_q^\top X U_h = s \sqrt{Z}$ has the same sign ($s \ge 0$ or $s \le 0$). In the proof (lines 272–278), the preceding relaxation Eq. (3) sets $Z_{ij} = Y_{ij}^2$ for $Y = U_q^\top X U_h$, which permits independent entrywise signs $Y_{ij} = \pm \sqrt{Z_{ij}}$. When $p \ge 2$, a matrix $X \in S_1$ can have mixed-sign entries in $U_q^\top X U_h$, so `(R1)` ($S_1 \subseteq S_2$) fails under a global sign $s \in \{1, -1\}$, whereas `(R2)` ($S_1 = \emptyset \leftrightarrow S_2 = \emptyset$) remains true because replacing $Y_{ij}$ by $+\sqrt{Z_{ij}}$ preserves $Z_{ij} = Y_{ij}^2$.
- **Counterexample**: Take $n = p = 2$, $\lambda = \mu = (1, -2)^\top$, $H = Q = \mathrm{Diag}(1, -2)$, $U_h = U_q = I_2$, and
  $$X = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}.$$
  Then $X^\top X = I_2$ and $\mathrm{tr}(H X^\top Q X) = -4 < 0$, so $X \in S_1$, yet $X$ has entries of opposite signs ($X_{0,1} = 1 > 0$ and $X_{1,0} = -1 < 0$) and cannot equal $s \sqrt{Z}$ for any $s \in \{1, -1\}$ and $Z \ge 0$.
- **Formalization & Repair ([MatrixSLemma.lean](Papers/arxiv_2411_09187/MatrixSLemma.lean))**:
  - Disproved for the global-sign set `lemma4S2Global` in `lemma4_R1_global_counterexample` and `not_lemma4_R1_global`.
  - Proved `(R1)` for the entrywise-sign relaxation `lemma4S2Entrywise` in `lemma4_R1_entrywise`, and proved `(R2)` for both formulations in `lemma4_R2` and `lemma4_R2_entrywise`.

### 3. Zero Duality Gap Criterion for `(GTRP)` and `(GR)`: Universal vs. Existential Eigenvector Quantifier

- **Source location**: Section 3.1, Theorem 6 (`main.tex`, lines 877–923).
- **Note**: Theorem 6 states that `(GTRP)` or `(GR)` has no Lagrangian duality gap if and only if *any* (all) unit eigenvectors $\mathrm{vec}(\hat{X})$ corresponding to $\lambda_{\max}(I_p \otimes (A^{-1} B))$ satisfy $\hat{X}^\top \hat{X} = \frac{1}{p} I_p$. For any $p \ge 2$, $\lambda_{\max}(I_p \otimes (A^{-1} B)) = \lambda_{\max}(A^{-1} B)$ has eigenspace dimension at least $p \ge 2$: if $v \in \mathbb{R}^n$ is any unit eigenvector of $A^{-1} B$ for $\lambda_{\max}(A^{-1} B)$, then the matrix $\hat{X}$ with first column $v$ and remaining columns $0$ yields a unit eigenvector $\mathrm{vec}(\hat{X})$ of $I_p \otimes (A^{-1} B)$ with $\hat{X}^\top \hat{X} = \mathrm{Diag}(1, 0, \dots, 0) \neq \frac{1}{p} I_p$, regardless of whether strong duality holds. The proof in lines 917–922 in fact constructs a Stiefel-feasible matrix $\tilde{X} = \sqrt{p}\hat{X}$ from *a* unit eigenvector satisfying $\hat{X}^\top \hat{X} = \frac{1}{p} I_p$, so the true equivalence is existential rather than universal.
- **Counterexample**: Take $n = p = 2$ and $G = A = B = I_2$ (all standing assumptions $0 < p \le n$, $G \succ 0$, $A \succ 0$, $B \in \mathbb{S}^n$ hold). Both `(GTRP)` and `(GR)` have primal value $1$ and dual value $1$ (zero duality gap), and $\lambda_{\max}(I_2 \otimes (A^{-1} B)) = 1$, while $\hat{X} = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ gives a unit eigenvector $\mathrm{vec}(\hat{X})$ of $I_2 \otimes I_2 = I_4$ for eigenvalue $1$ with $\hat{X}^\top \hat{X} \neq \frac{1}{2} I_2$.
- **Formalization & Repair ([DualityGaps.lean](Papers/arxiv_2411_09187/DualityGaps.lean))**:
  - Disproved for the universal quantifier in `th6_forall_counterexample` and `not_th6_forall`.
  - Proved both directions of the existential characterization (there exists a unit eigenvector $\mathrm{vec}(\hat{X})$ corresponding to $\lambda_{\max}(I_p \otimes (A^{-1} B))$ satisfying $\hat{X}^\top \hat{X} = \frac{1}{p} I_p$) in `zero_duality_gap_iff_exists_eigenvector` (for `(GTRP)`) and `gr_zero_duality_gap_iff_exists_eigenvector` (for `(GR)`).

### 4. Non-Homogeneous `(NGTRP)` Reformulation: Extraneous Factor of `p` in Diagonal Shift

- **Source location**: Section 3.2, Remark 1 (`main.tex`, lines 1150–1174).
- **Note**: For $X \in \mathbb{R}^{n \times p}$ with $X^\top X = I_p$ and $G \in \mathbb{S}^{p \times p}$ positive definite, lines 1158–1161 write
  $$1 = \frac{1}{p}\mathrm{tr}(X^\top X) = \frac{1}{p\,\mathrm{tr}(G)}\mathrm{tr}(G X^\top X),$$
  leading to $\tilde{B} = B + \frac{\beta}{p\,\mathrm{tr}(G)} I_n$ and $\tilde{A} = A + \frac{\alpha}{p\,\mathrm{tr}(G)} I_n$. In fact, $X^\top X = I_p$ gives $\mathrm{tr}(G X^\top X) = \mathrm{tr}(G I_p) = \mathrm{tr}(G)$ directly without a factor of $p$, so $1 = \frac{1}{\mathrm{tr}(G)}\mathrm{tr}(G X^\top X)$, $\mathrm{tr}(G X^\top B X) + \beta = \mathrm{tr}\!\left(G X^\top \left(B + \frac{\beta}{\mathrm{tr}(G)} I_n\right) X\right)$, and $\mathrm{tr}(G X^\top A X) + \alpha = \mathrm{tr}\!\left(G X^\top \left(A + \frac{\alpha}{\mathrm{tr}(G)} I_n\right) X\right)$.
- **Counterexample**: Take $n = p = 2$, $G = I_2$, $A = I_2$, $B = 0$, $\alpha = 0$, and $\beta = 2$ (all standing assumptions hold). For every $X$ with $X^\top X = I_2$, $\mathrm{tr}(G X^\top A X) = \mathrm{tr}(I_2) = 2$, so `(NGTRP)` has constant objective $\frac{0 + 2}{2 + 0} = 1$ and optimal value $1$. Using $\frac{\beta}{p\,\mathrm{tr}(G)} = \frac{2}{4} = \frac{1}{2}$ gives $\tilde{B} = \frac{1}{2} I_2$ and constant objective $\frac{1}{2} \neq 1$.
- **Formalization & Repair ([Defs.lean](Papers/arxiv_2411_09187/Defs.lean), [StrongDuality.lean](Papers/arxiv_2411_09187/StrongDuality.lean))**:
  - Disproved the $1 / (p\,\mathrm{tr}(G))$ shift formula in `ngtrp_paper_shift_ne`.
  - Proved the trace identity, pointwise equivalence, optimal value equality, and zero `(GRS)` duality gap for the $1 / \mathrm{tr}(G)$ shift in `trace_mul_transpose_mul_add_smul_one`, `ngtrpObj_eq_traceRatioObj`, `ngtrpValue_eq_gtrpValue`, and `ngtrp_zero_duality_gap`.

### Minor Source Notation Notes

- In Eq. (12) (in the proof of Theorem 3; `main.tex`, line 659), the Lagrange multiplier matrix $M$ is printed as $M \in \mathbb{S}^{n \times n}$; its dimension is $p \times p$ ($M \in \mathbb{S}^{p \times p}$, matching line 612 and `grsDualValue`).
- In Section 3.2, Example 2 (`main.tex`, line 951), the dimension is printed as $m = n = 2$, where $m$ stands for $p = 2$.

## Source & Attribution

- **Title**: *Closing the duality gap of the generalized trace ratio problem*
- **Author(s)**: Meijia Yang, Yong Xia
- **Copyright**: Copyright © 2024 Meijia Yang, Yong Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.09187 (`arXiv:2411.09187v1`, submitted 2024-11-13); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, examples, and remarks in the compiled LaTeX source (`main.tex`, `arXiv:2411.09187v1`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or external axioms.

Given positive definite matrices $G \in \mathbb{S}^{p \times p}$ and $A \in \mathbb{S}^{n \times n}$ with $0 < p \le n$ and a symmetric matrix $B \in \mathbb{S}^{n \times n}$, the generalized trace ratio problem `(GTRP)` maximizes
$$\Phi(X) = \frac{\mathrm{tr}(G X^\top B X)}{\mathrm{tr}(G X^\top A X)} \quad \text{subject to} \quad X^\top X = I_p.$$
Adding the redundant inequality $X X^\top \preceq I_n$ yields `(GR)`, scaling both sides of the constraint by $\mathrm{tr}(G X^\top A X)$ yields `(GS)`, and combining both transformations yields `(GRS)`. The formalization proves:

1. **Matrix S-lemma & SDP exactness**: Under a spectral sign relaxation and Birkhoff's doubly stochastic theorem, the Stiefel quadratic system $\mathrm{tr}(H X^\top Q X) < 0,\ X^\top X = I_p$ is infeasible if and only if $H \otimes Q + M \otimes I_n + I_p \otimes W \succeq 0$ and $\mathrm{tr}(M) + \mathrm{tr}(W) \le 0$ for some $M \in \mathbb{S}^{p \times p}$ and $W \succeq 0$ (`matrix_s_lemma`, `matrix_s_lemma_kronecker`), implying exactness of the semidefinite programming relaxation (`gtrpValue_eq_sdpValue`) and zero Lagrangian duality gap for `(GRS)` (`grs_zero_duality_gap`).
2. **Duality gaps for `(GTRP)`, `(GR)`, and `(GS)`**: Both `(GTRP)` and `(GR)` have Lagrangian dual optimal value $\lambda_{\max}(A^{-1} B)$ (`gtrpDualValue_eq_maxRealEig`, `grDualValue_eq_maxRealEig`), closing the gap for $p = 1$ (`grq1_zero_duality_gap`) and in general if and only if there exists a unit eigenvector $\mathrm{vec}(\hat{X})$ of $I_p \otimes (A^{-1} B)$ for $\lambda_{\max}(I_p \otimes (A^{-1} B))$ satisfying $\hat{X}^\top \hat{X} = \frac{1}{p} I_p$ (`zero_duality_gap_iff_exists_eigenvector`). For `(GS)`, an explicit $2 \times 2$ instance achieves primal value $7/3$ and dual value $3$, leaving a positive duality gap of $2/3$ (`gs_example_primal`, `gs_example_dual`, `gs_example_positive_duality_gap`).
3. **Amended statements & counterexamples**: Four statement discrepancies in the source preprint are documented with explicit compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module & Section Correspondence

All declarations live in `namespace Papers.arxiv_2411_09187` and are re-exported by [Papers/arxiv_2411_09187.lean](Papers/arxiv_2411_09187/).

| Module | Source Section / Labels | Key Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2411_09187/Defs.lean) | Section 1 (`(GTRP)`, `(GR)`, `(GS)`, `(GRS)`, Kronecker properties (a)–(c)); Section 3.2 (Remark 1) | `stiefelSet`, `redundantStiefelSet`, `scaledStiefelSet`, `scaledRedundantStiefelSet`, `traceRatioObj`, `gtrpValue`, `grValue`, `gsValue`, `grsValue`, `ngtrpObj`, `ngtrpValue`, `gtrpDualValue`, `grDualValue`, `gsDualValue`, `grsDualValue`, `gtrpSdpFeasible`, `gtrpSdpValue`, `trace_mul_transpose_mul_eq_vec`, `trace_mul_mul_transpose_eq_vec`, `kronecker_inv_eq`, `kronecker_mul_kronecker`, `isCompact_stiefelSet`, `exists_mem_stiefelSet_traceRatioObj_eq_gtrpValue`, `grValue_eq_gtrpValue`, `gsValue_eq_gtrpValue`, `grsValue_eq_gtrpValue`, `ngtrpValue_eq_gtrpValue`, `ngtrp_paper_shift_ne`, `gtrpValue_le_gtrpSdpValue` |
| [Farkas.lean](Papers/arxiv_2411_09187/Farkas.lean) | Section 2, Lemma 1 (Convex Farkas lemma), Lemma 2 (Nonhomogeneous Farkas Lemma) | `IsAffineFun`, `convex_farkas_lemma`, `nonhomog_farkas_repaired`, `nonhomog_farkas_counterexample`, `not_nonhomog_farkas_unrepaired` |
| [MatrixSLemma.lean](Papers/arxiv_2411_09187/MatrixSLemma.lean) | Section 2, Lemma 3, Lemma 4, Theorem 1 (Matrix S-lemma) | `stiefel_mul_transpose_le_one`, `le_of_transpose_mul_eq_one`, `lemma4S1`, `lemma4S2Global`, `lemma4S2Entrywise`, `lemma4_R1_entrywise`, `lemma4_R1_global_counterexample`, `not_lemma4_R1_global`, `lemma4_R2`, `lemma4_R2_entrywise`, `matrix_s_lemma`, `matrix_s_lemma_kronecker` |
| [StrongDuality.lean](Papers/arxiv_2411_09187/StrongDuality.lean) | Section 2, Theorem 2 (Eq. (10)), Theorem 3 (Eq. (12)); Section 3.2 (Remark 1) | `gtrpSdpFeasible_gtrpValue`, `gtrpValue_eq_sdpValue`, `gtrpValue_le_grsDualValue`, `grsDualValue_eq_gtrpValue`, `grs_zero_duality_gap`, `ngtrp_zero_duality_gap`, `intended_domain_nonvacuous` |
| [SpectralBounds.lean](Papers/arxiv_2411_09187/SpectralBounds.lean) | Section 3, Lemma 5 (Rayleigh Quotient Theorem), Lemma 6 (orthogonal trace inequality), Lemma 7 | `rayleigh_le_max`, `rayleigh_min_le`, `rayleigh_eq_max_iff`, `rayleigh_eq_min_iff`, `sSup_rayleigh_eq`, `sSup_unit_rayleigh_eq`, `sInf_rayleigh_eq`, `sInf_unit_rayleigh_eq`, `trace_orth_mul_le`, `le_trace_orth_mul`, `trace_orth_mul_le_eigenvalues`, `le_trace_orth_mul_eigenvalues`, `maxRealEig`, `maxRealEig_one_kronecker`, `generalized_rayleigh_iSup_eq` |
| [DualityGaps.lean](Papers/arxiv_2411_09187/DualityGaps.lean) | Section 3.1 (Theorem 4, Theorem 5, Example 1, Theorem 6); Section 3.2 (Example 2) | `traceRatioObj_le_maxRealEig`, `exists_ne_zero_traceRatioObj_eq_maxRealEig`, `gtrpValue_le_maxRealEig`, `gtrpDualValue_eq_maxRealEig`, `grDualValue_eq_maxRealEig`, `grq1_value_eq_maxRealEig`, `grq1_zero_duality_gap`, `zero_duality_gap_iff_exists_eigenvector`, `gr_zero_duality_gap_iff_exists_eigenvector`, `th6_forall_counterexample`, `not_th6_forall`, `gsExampleG`, `gsExampleA`, `gsExampleB`, `gs_example_primal`, `gs_example_dual`, `gs_example_positive_duality_gap` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2411_09187
lake exe axioms --module Papers.arxiv_2411_09187
```
