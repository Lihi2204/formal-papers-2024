# Linear Minimum-Variance Approximants for Noisy Data (`arXiv:2412.01287`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Sergio López-Ureña and Dionisio F. Yáñez, *Linear minimum-variance
approximants for noisy data* (`arXiv:2412.01287`).

## Formalization Notes

The notes below record verified mathematical discrepancies encountered while formalizing the
compiled LaTeX manuscript `millorLPR.tex` of Sergio
López-Ureña and Dionisio F. Yáñez, *Linear minimum-variance approximants for noisy data*
(`arXiv:2412.01287`, DOI `10.1016/j.apnum.2025.12.002`). Each entry cites the exact compiled
source location, supplies a compiling Lean counterexample satisfying all standing assumptions of
the manuscript, and gives the amended theorem proved in the formalization.

---

### 1. Exponent in the $\Pi_0$-Reproduction Variance Lower Bound (`millorLPR.tex:351-357`)

* **Source location**: Section 2, Corollary 16 (`millorLPR.tex`, lines 351–357).
* **Note**: The corollary states that for any approximant with coefficients
  $\mathbf{a}$ reproducing $\Pi_0$,
  $$\|\Omega \mathbf{a}\|_2^2 \ge (\mathbf{1}^T \hat{\Omega}^{-1} \mathbf{1})^{-\frac{1}{2}}.$$
  However, the proof immediately below (`millorLPR.tex:356`) computes
  $$\|\Omega \mathbf{a}^{0,\mathbf{x}}\|_2^2 = c = (\mathbf{1}^T \hat{\Omega}^{-1} \mathbf{1})^{-1},$$
  with exponent $-1$ on the squared norm (equivalently exponent $-1/2$ on the unsquared norm
  $\|\Omega \mathbf{a}\|_2$).
* **Counterexample**: Take $N = 4$, $\hat{\Omega} = \Omega = I_4$, $\mathbf{x} = (0, 1, 2, 3)$,
  $t_0 = 0$, and $\mathbf{a} = (\frac{1}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4})$. Then
  $\mathbf{a}$ reproduces $\Pi_0$ and $\hat{\Omega} = \Omega^T \Omega$ is positive definite, yet
  $$\|\Omega \mathbf{a}\|_2^2 = \frac{1}{4} < \frac{1}{2} = (\mathbf{1}^T \hat{\Omega}^{-1} \mathbf{1})^{-1/2}.$$
  Formalized in `Papers.arxiv_2412_01287.not_cor_repro_const_literal_exponent`
  (`Papers/arxiv_2412_01287/MonotonicityAndSubdivision.lean`).
* **Formalized statement**: Both the squared-norm bound
  $\|\Omega \mathbf{a}\|_2^2 \ge (\mathbf{1}^T \hat{\Omega}^{-1} \mathbf{1})^{-1}$ and the
  unsquared-norm bound
  $\|\Omega \mathbf{a}\|_2 \ge (\mathbf{1}^T \hat{\Omega}^{-1} \mathbf{1})^{-1/2}$ hold for
  every $N \ge 1$, every positive-definite $\hat{\Omega} = \Omega^T \Omega$, and every
  $\Pi_0$-reproducing vector $\mathbf{a}$ (`Papers.arxiv_2412_01287.norm_sq_mulVec_ge_of_reproducesPoly_zero`
  and `Papers.arxiv_2412_01287.norm_mulVec_ge_rpow_of_reproducesPoly_zero`), with equality attained by
  the $d = 0$ ($\Pi_0$) minimum-variance approximant (`Papers.arxiv_2412_01287.norm_sq_mulVec_minVarCoeffs_one`
  and `Papers.arxiv_2412_01287.norm_mulVec_minVarCoeffs_one`).

---

### 2. Upper Bound $\rho^{t_0, d, \hat{\Omega}} \le 1$ in Equation (11) (`millorLPR.tex:397`)

* **Source location**: Section 3 (Numerical experiments), Equation (11)
  (`millorLPR.tex`, lines 394–399).
* **Note**: Defining the variance ratio relative to the uniform baseline
  $\mathbf{a}^0 = (\frac{1}{16}, \dots, \frac{1}{16})$ on $\mathbf{x} = (-7, \dots, 7, 8) \in \mathbb{R}^{16}$,
  the text writes $\rho^{t_0, d, \hat{\Omega}} := \|\Omega \mathbf{a}^{t_0, d, \hat{\Omega}}\|_2^2 / \|\Omega \mathbf{a}^0\|_2^2 \le 1$
  across $t_0 \in \{0, 1/4, 1/2\}$ and $d' := d - 1 \in \{0, 1, 2, 3\}$. While $\mathbf{a}^0$
  reproduces $\Pi_0$ for every $t_0$ (and $\Pi_1$ at $t_0 = 1/2$ on this symmetric-sum grid),
  $\mathbf{a}^0$ is not feasible for $\Pi_{d'}$ in general when $d' \ge 1$, so the optimal
  $\Pi_{d'}$-reproducing approximant can have strictly larger variance than $\mathbf{a}^0$.
* **Counterexample**: In the first experiment (`millorLPR.tex:402`) with $\varepsilon = 1/2$,
  $t_0 = 0$, and $d' = 2$ ($\Pi_2$ reproduction), the unique minimum-variance coefficients are
  $\mathbf{a}^* = (\hat{\Omega}^{1/2})^{-1} Q|_{\mathbf{x}}$ with
  $Q(x) = \frac{8629}{92648} + \frac{229}{92648} x - \frac{227}{92648} x^2$, giving
  $$\rho^{0, 3, \hat{\Omega}^{1/2}} = \frac{69032}{34743} > 1.$$
  Formalized in `Papers.arxiv_2412_01287.exp1_varianceRatio_witness_eq` and
  `Papers.arxiv_2412_01287.exp1_varianceRatio_gt_one_witness` (`Papers/arxiv_2412_01287/Experiments.lean`).
* **Formalized statement**: Whenever the baseline $\mathbf{a}^0$ itself reproduces $\Pi_{d-1}$ at
  $(\mathbf{x}, t_0)$, the variance ratio satisfies $\rho \le 1$
  (`Papers.arxiv_2412_01287.varianceRatio_le_one_of_reproducesPolyOrder`), specializing to $d' = 0$ for
  all $t_0$ (`Papers.arxiv_2412_01287.varianceRatio_expGrid_one_le_one`) and $d' = 1$ at $t_0 = 1/2$
  (`Papers.arxiv_2412_01287.varianceRatio_expGrid_two_half_le_one`). Moreover,
  $\lim_{\varepsilon \to 0^+} \rho^{t_0, d, \hat{\Omega}^\varepsilon} = 0$ holds unconditionally
  for all $d' \in \{0, 1, 2, 3\}$ and all $t_0 \in \mathbb{R}$ in both Experiment 1 and
  Experiment 2 (`Papers.arxiv_2412_01287.tendsto_exp1_varianceRatio_zero` and
  `Papers.arxiv_2412_01287.tendsto_exp2_varianceRatio_zero`).

---

### 3. Sign Condition in Covariance Scaling (`millorLPR.tex:306`)

* **Source location**: Section 2, prose remark immediately following Theorem 13
  (`millorLPR.tex`, line 306).
* **Note**: The manuscript states that a minimum-variance coefficient vector
  $\mathbf{a}$ for $\hat{\Omega}$ remains minimum-variance for $\lambda \hat{\Omega}$ for any
  $\lambda \in \mathbb{R} \setminus \{0\}$. For $\lambda < 0$, $\lambda \hat{\Omega}$ is negative
  definite rather than a positive-definite covariance matrix, and whenever $d < N$ the quadratic
  objective $\mathbf{b} \mapsto \mathbf{b}^T (\lambda \hat{\Omega}) \mathbf{b}$ is unbounded
  below on the affine reproducing space, admitting no minimizer.
* **Counterexample**: Take $N = 2$, $d = 1$ ($\Pi_0$), $\mathbf{x} = (0, 1)$, $t_0 = 0$,
  $\hat{\Omega} = I_2$, and $\lambda = -1$. Then $(-1)\hat{\Omega}$ is not positive definite and
  no $\mathbf{a} \in \mathbb{R}^2$ minimizes $\mathbf{b}^T (-\hat{\Omega}) \mathbf{b}$ over
  $\Pi_0$-reproducing vectors. Formalized in `Papers.arxiv_2412_01287.not_isMinVarCoeffs_neg_one_witness`
  (`Papers/arxiv_2412_01287/Annihilation.lean`).
* **Formalized statement**: Covariance scaling invariance holds for all strictly positive scalars
  $0 < \lambda$ (`Papers.arxiv_2412_01287.isMinVarCoeffs_smul_iff`).

## Source & Attribution

* **Title**: *Linear minimum-variance approximants for noisy data*
* **Authors / Creators**: Sergio López-Ureña (Sergio López Ureña) and Dionisio F. Yáñez
* **Copyright**: Copyright © 2024–2025 Sergio López-Ureña and Dionisio F. Yáñez (retained under
  the source license; no explicit copyright notice appears in the manuscript source).
* **Source & Publication**: Preprint at [https://arxiv.org/abs/2412.01287v4](https://arxiv.org/abs/2412.01287v4)
  (`arXiv:2412.01287v4`, v4 revision 2025-12-22 / updated 2025-12-23, source file `millorLPR.tex`);
  published in *Applied Numerical Mathematics* (Elsevier, publication date 2025-12-22, DOI
  `10.1016/j.apnum.2025.12.002`).
* **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Disclaimer of Warranties**: The source work and this formalization are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0).
* **Modifications / Adaptation Notice**: This Lean 4 formalization (`.lean` modules and `README.md`)
  is an AI-generated adapted work derived from the source LaTeX manuscript `millorLPR.tex`.
* **Non-Endorsement**: Neither the original authors nor the publisher endorse this formalization
  or its maintainers.

---

## Scope

This formalization covers **all** formalizable definitions, lemmas, propositions, theorems,
corollaries, remarks, and numerical-experiment claims across Sections 1–3 of
`millorLPR.tex` (Section 4 consists of prose conclusions and future
work). Every theorem is proved in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axioms. Three compiled-source statement
discrepancies discovered during formalization are documented with compiling counterexamples and
amended theorems in `## Formalization Notes`.

---

## Module Mapping

| Module | Source Section / Lines | Contents |
|:--- |:--- |:--- |
| [`Reproduction.lean`](Papers/arxiv_2412_01287/Reproduction.lean) | Sections 1–2 (`millorLPR.tex:139-238`) | Polynomial evaluation on finite grids, `Π_d` / `Π_{d-1}` reproduction, affine grid scaling invariance, Taylor `O(h^d)` approximation order (Lemma 3), zero-mean expectation and upper-triangular Cholesky variance formula for square-integrable random vectors (Lemma 4), minimum-variance optimization problem (Definition 6), Vandermonde solvability, uniqueness, affine-space dimension `N - d` (Lemma 7), and `C^∞` smoothness in `t₀` (Remark 8). |
| [`Annihilation.lean`](Papers/arxiv_2412_01287/Annihilation.lean) | Section 2 (`millorLPR.tex:240-338, 382-386`) | Annihilation matrices (`ker D = Π_{d-1}|_x`), existence on arbitrary injective grids, equispaced forward finite-difference Toeplitz matrices, affine parametrization `{a₀ + Dᵀ β}` (Proposition 9), unconstrained quadratic optimization and uniqueness (Theorem 10), canonical weighted minimum-norm representation, polynomial characterization `Ωhat a = Q|_x` (Corollary 12, Theorem 13), reduced `d × d` system, positive covariance scaling (with `λ = -1` counterexample), and orthonormal-polynomial representation (Theorem 14 and unweighted specialization). |
| [`MonotonicityAndSubdivision.lean`](Papers/arxiv_2412_01287/MonotonicityAndSubdivision.lean) | Section 2 & 2.1 (`millorLPR.tex:339-387`) | Zero-padding, monotonicity of the denoising norm across polynomial degrees and nested subgrids (Theorem 15), amended constant-reproduction variance lower bound and `-1/2` exponent counterexample (Corollary 16), linear binary subdivision operators `S^k` on strictly monotone and dyadic bi-infinite grids with polynomial reproduction, and optimality of diagonal weighted regression rules. |
| [`Experiments.lean`](Papers/arxiv_2412_01287/Experiments.lean) | Section 3 (`millorLPR.tex:388-439`) | 16-node experimental grid `(-7, ..., 8)` and uniform baseline `a⁰`, variance ratio `ρ` with sharp `ρ ≤ 1` conditions and exact rational counterexample `ρ = 69032 / 34743 > 1` (`ε = 1/2`, `t₀ = 0`, `d' = 2`), vanishing-variance limits `ρ → 0` as `ε → 0⁺` for uncorrelated varying-variance noise (Experiment 1) and correlated block-diagonal noise (Experiment 2, with positive definiteness on `(0, 1/10)`), and the moving-stencil star-shaped curve setup (Experiment 3). |
| [`../arxiv_2412_01287.lean`](Papers/arxiv_2412_01287/) | Umbrella | Re-exports all four modules cleanly. |

---

## Building and Checking

Run scoped verification from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2412_01287
lake exe module-system PaperLib Papers
```
