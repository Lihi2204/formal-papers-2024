# Sparse Optimization for Estimating the Cross-Power Spectrum in Linear Inverse Models (`arXiv:2411.19225v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laura Carini, Isabella Furci, and Sara Sommariva, *Sparse optimization for estimating the cross-power spectrum in linear inverse models: from theory to the application in brain connectivity* (`arXiv:2411.19225v1`).

## Formalization Notes

All citations below refer to the compiled LaTeX source (`template.tex` prior to `\end{document}`) of Laura Carini, Isabella Furci, and Sara Sommariva, *Sparse optimization for estimating the cross-power spectrum in linear inverse models: from theory to the application in brain connectivity*, `arXiv:2411.19225v1`.

### 1. Column Permutation Matrix Transpose in Proof of Proposition 4.1

- **Source location**: Section 4, Proof of Proposition 4.1, Eqs. (17) and (20), `arXiv:2411.19225v1` (`template.tex`, lines 541–604).
- **Note**: In the proof of Proposition 4.1, the permutation matrix $\mathbf{P}_{nm} \in \mathbb{R}^{nm \times nm}$ is defined to have columns $\mathbf{e}_{\xi_c(j)}$ for
  $$\xi_c(j) = \mathrm{mod}(j - 1, n)\,m + \left\lfloor \frac{j - 1}{n} \right\rfloor + 1, \quad j = 1, \dots, nm,$$
  and Eq. (17) writes $\mathbf{G} \otimes \mathbf{I}_m = \mathbf{P}_{m^2}(\mathbf{I}_m \otimes \mathbf{G})\mathbf{P}_{nm}$. Right-multiplying $(\mathbf{I}_m \otimes \mathbf{G})$ by $\mathbf{P}_{nm}$ places column $\xi_c(j)$ of $(\mathbf{I}_m \otimes \mathbf{G})$ into output column $j$, whereas matching $(\mathbf{G} \otimes \mathbf{I}_m)$ requires placing column $\xi_c^{-1}(j)$ into output column $j$, i.e., right-multiplying by $\mathbf{P}_{nm}^\top$ instead of $\mathbf{P}_{nm}$ (while $\xi_r$ is an involution on $\{1, \dots, m^2\}$ so $\mathbf{P}_{m^2}^\top = \mathbf{P}_{m^2}$, $\xi_c$ is not an involution when $m \neq n$).
- **Lean counterexample and amended statement**:
  - Counterexample: [`Papers.arxiv_2411_19225.prop_permutation_proof_counterexample`](Papers/arxiv_2411_19225/SmartKronecker.lean) constructs a $2 \times 3$ real matrix $G$ for which `paperPRow 2 * ... * paperPCol 2 3` evaluates to $3$ at entry `(0, 1)`, whereas `flatKron (G ⊗ₖ 1)` evaluates to $0$ at entry `(0, 1)`.
  - Amended statement: [`Papers.arxiv_2411_19225.prop_permutation_explicit`](Papers/arxiv_2411_19225/SmartKronecker.lean) and [`Papers.arxiv_2411_19225.prop_permutation`](Papers/arxiv_2411_19225/SmartKronecker.lean) establish the exact factorization using `(paperPCol m n)ᵀ`.

### 2. Upper-Bound Formula $\lambda^*$ for Non-Null LASSO Solutions in Subsection 5.2

- **Source location**: Section 5, Subsection 5.2, `arXiv:2411.19225v1` (`template.tex`, lines 838–841).
- **Note**: Subsection 5.2 defines
  $$\lambda^* = 2\,\left\|\boldsymbol{\mathcal{G}} \begin{pmatrix} \mathrm{Re}(\mathrm{vec}(\mathbf{S}^{\mathbf{y}})) \\ \mathrm{Im}(\mathrm{vec}(\mathbf{S}^{\mathbf{y}})) \end{pmatrix}\right\|_\infty^2$$
  and states that $\lambda^*$ is an upper bound for the $\ell_1$-regularized least-squares problem (10) to admit a non-null solution. Two issues arise in the printed expression:
  1. $\boldsymbol{\mathcal{G}}$ has size $2m^2 \times 2n^2$ while $\bigl(\mathrm{Re}(\mathrm{vec}(\mathbf{S}^{\mathbf{y}})), \mathrm{Im}(\mathrm{vec}(\mathbf{S}^{\mathbf{y}}))\bigr)^\top \in \mathbb{R}^{2m^2}$, so when $m \neq n$ (including the experimental dimensions $m = 102$ and $n = 644$) the matrix-vector product requires the transpose $\boldsymbol{\mathcal{G}}^\top \in \mathbb{R}^{2n^2 \times 2m^2}$.
  2. The $\ell_\infty$ norm in the zero-solution optimality condition for $\min_s \|\boldsymbol{\mathcal{G}} s - b\|_2^2 + \lambda \|s\|_1$ enters linearly rather than squared: $s = 0$ is a global minimizer if and only if $\lambda \ge \lambda_{\mathrm{null}} := 2\,\|\boldsymbol{\mathcal{G}}^\top b\|_\infty$ (and is the unique global minimizer when $\lambda > \lambda_{\mathrm{null}}$).
- **Lean counterexamples and amended statement**:
  - Counterexamples: [`Papers.arxiv_2411_19225.paperPrintedLambdaStar_counterexample_nonnull_minimizer`](Papers/arxiv_2411_19225/ValidationAndLassoThreshold.lean) constructs a $1 \times 1$ real forward matrix $G = I_1$ and Hermitian $S^y = [1/4]$ for which the printed formula yields $\lambda^* = 1/8 < 1/2 = \lambda_{\mathrm{null}}$ and a nonzero vector $s \neq 0$ achieves a strictly lower objective value than $s = 0$ at $\lambda = \lambda^*$; [`Papers.arxiv_2411_19225.paperPrintedLambdaStar_counterexample_transpose`](Papers/arxiv_2411_19225/ValidationAndLassoThreshold.lean) gives a $2 \times 2$ real matrix $G$ and Hermitian $S^y$ with $\|\boldsymbol{\mathcal{G}} b\|_\infty = 1 \neq 4 = \|\boldsymbol{\mathcal{G}}^\top b\|_\infty$.
  - Amended statement: [`Papers.arxiv_2411_19225.oneStepLassoObj_zero_le_iff`](Papers/arxiv_2411_19225/ValidationAndLassoThreshold.lean) and [`Papers.arxiv_2411_19225.oneStepLassoObj_zero_lt_of_gt`](Papers/arxiv_2411_19225/ValidationAndLassoThreshold.lean) establish that $\lambda_{\mathrm{null}} = 2\,\|\boldsymbol{\mathcal{G}}^\top b\|_\infty$ is the exact sharp null-solution threshold.

### 3. Algorithm 1 Initialization and Loop Guard vs. Standard FISTA Convergence

- **Source location**: Section 3, Subsection 3.2, Algorithm 1 and Theorem 3.1, `arXiv:2411.19225v1` (`template.tex`, lines 391–471).
- **Note**: Algorithm 1 initializes $t_0 = 0$ (yielding first-step extrapolation weight $(t_0 - 1)/t_1 = -1$) and prints the `while` loop guard as $k \le K \land e \le \varepsilon$ (rather than $e > \varepsilon$). In [`TwoStepAndFista.lean`](Papers/arxiv_2411_19225/TwoStepAndFista.lean), `Papers.arxiv_2411_19225.alg1Seq` and `Papers.arxiv_2411_19225.alg1Run` transcribe the printed Algorithm 1 verbatim, and Theorem 3.1's symmetry/antisymmetry invariance (`Papers.arxiv_2411_19225.alg1Seq_isSymm_antisymm`, `Papers.arxiv_2411_19225.alg1Run_isSymm_antisymm`) holds verbatim because the inductive preservation holds for any real extrapolation scalar. Separately, the Beck–Teboulle $O(1/k^2)$ objective convergence theorem (`Papers.arxiv_2411_19225.fista_oneStepLasso_convergence`) is proved for standard FISTA initialized at $t_0 = 1$ using `TauCeti.nesterovWeight`.

### 4. Complexity Specialization in Remark 4.1

- **Source location**: Section 4, Remark 4.1, `arXiv:2411.19225v1` (`template.tex`, lines 656–659).
- **Note**: Remark 4.1 observes that Algorithm 2 applies equally to $(\mathbf{G}^\top \otimes \mathbf{G}^\top)\mathbf{x}$ (formalized in [`Papers.arxiv_2411_19225.smartKronMulVec_transpose_eq_transpose_mulVec`](Papers/arxiv_2411_19225/SmartKronecker.lean)). It then notes that in M/EEG connectivity studies $m \propto 10^2$ (sensors) and $n \propto 10^3$ (cortical locations), but prints the reversed inequality $n \ll m$ and the corresponding specialization $O(m^2 n)$ from Theorem 4.1's $O(\max(m, n)\, m n)$ bound. Under $m \le n$ (matching $m \propto 10^2, n \propto 10^3$), the bound specializes to $O(m n^2)$, whereas under $n \le m$ it specializes to $O(m^2 n)$. [`SmartKronecker.lean`](Papers/arxiv_2411_19225/SmartKronecker.lean) establishes the general `2 * max m n * (m * n)` and `4 * max m n * (m * n)` operation bounds (`Papers.arxiv_2411_19225.smartKronMulOps_le_two_mul_max`, `Papers.arxiv_2411_19225.smartKronTotalOps_le_four_mul_max`) along with both the $m \le n$ and $n \le m$ specializations.

### 5. Null-Interaction Guard for Supra-Threshold Edges and Localization Error

- **Source location**: Section 5, Subsection 5.2, Eq. (24) and Subsection 5.3, Table 1, `arXiv:2411.19225v1` (`template.tex`, lines 846–860).
- **Note**: Eq. (24) defines $\mathcal{E}^{rec} = \{(\mathbf{w}_i, \mathbf{w}_j) \mid i < j,\ |\widehat{S}_{ij}| \ge \tau\}$ with $\tau = 0.5 \max_{i < j} |\widehat{S}_{ij}|$ and normalizes each edge weight by $\max_{i < j} |\widehat{S}_{ij}|$, implicitly assuming at least one non-null strict upper-triangular entry (as explicitly filtered in Table 1). In [`ValidationAndLassoThreshold.lean`](Papers/arxiv_2411_19225/ValidationAndLassoThreshold.lean), `Papers.arxiv_2411_19225.supraThresholdEdges` additionally enforces $0 < |M_{ij}|$ (so `supraThresholdEdges M = ∅` when $\max_{i < j} |M_{ij}| = 0$) and `Papers.arxiv_2411_19225.localizationErrMatrix` is guarded by `0 < maxStrictUpperAbs M` (evaluating to $0$ when no non-null edge exists, avoiding $0 / 0$ totalization), while agreeing identically with Eq. (24) whenever $\max_{i < j} |M_{ij}| > 0$.

## Source & Attribution

- **Title**: *Sparse optimization for estimating the cross-power spectrum in linear inverse models : from theory to the application in brain connectivity*
- **Author(s)**: Laura Carini, Isabella Furci, Sara Sommariva
- **Copyright**: Copyright © 2024 Laura Carini, Isabella Furci, Sara Sommariva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.19225 (`arXiv:2411.19225v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This formalization covers the mathematical definitions, algorithms, spectral bounds, structural invariants, convergence guarantees, and validation functionals of `arXiv:2411.19225v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Forward Spectral Modeling (Section 2)**: Continuous-time stationary zero-mean multivariate stochastic processes, lag-$\tau$ cross- and auto-covariance matrices, componentwise Fourier transforms defining cross- and auto-power spectra $S^{XE}(f)$ and $S^X(f)$, Hermitian symmetry of $S^X(f)$, the linear mixture forward model $Y(t) = G X(t) + E(t)$ with independent additive noise ($S^Y(f) = G S^X(f) G^\top + S^E(f)$), Kronecker vectorization $\mathrm{vec}(S^Y(f)) = (G \otimes G)\mathrm{vec}(S^X(f)) + \mathrm{vec}(S^E(f))$, real/imaginary block-diagonal splitting, symmetry/antisymmetry of real and imaginary spectral blocks, and an explicit joint non-vacuity witness built from phase-randomized Rademacher processes.
- **Two-Step Benchmark and FISTA One-Step Estimator (Section 3)**: The classical two-step benchmark combining Tikhonov regularization $\arg\min_x (\|G x - y(t)\|_2^2 + \lambda \|x\|_2^2)$ with Hamming-windowed Welch cross-power spectral estimation (including Hermitian and positive-semidefinite guarantees), the one-step $\ell_1$-regularized least-squares problem, coordinatewise soft thresholding $\mathcal{T}_{\lambda/L}$, the exact smallest gradient Lipschitz constant $L = 2[\lambda_{\max}(G^\top G)]^2$ and its sharpness, FISTA Algorithm 1, symmetry and antisymmetry invariance across every iteration when initialized at a Hermitian matrix, and $O(1/k^2)$ Beck–Teboulle objective convergence.
- **Matrix-Free Smart Kronecker Product (Section 4)**: Mixed-product factorization $G \otimes G = (G \otimes I_m)(I_n \otimes G)$, row and column permutation matrices $\mathbf{P}_{m^2}$ and $\mathbf{P}_{nm}$, the four-step matrix-free product algorithm for $(G \otimes G)x$ and $(G^\top \otimes G^\top)x$, exact scalar multiplication and addition counts, $O(\max(m, n)\, m n)$ complexity upper bounds, and strict speedup over naive $O(m^2 n^2)$ multiplication.
- **Validation Models, LASSO Null Threshold, and Localization Metrics (Section 5)**: $\mathrm{MVAR}(P)$ three-source connectivity configurations (Configurations 1 and 2), block companion-matrix stability, signal $\ell_2$-norm balance and $[8, 12]\,\mathrm{Hz}$ $\alpha$-band concentration criteria, the sharp LASSO zero-solution threshold $\lambda_{\mathrm{null}} = 2\|\mathcal{G}^\top b\|_\infty$ (with FISTA sparsity collapse for $\lambda \ge \lambda_{\mathrm{null}}$), the pairwise Wasserstein $2$-distance on $\mathbb{R}^3$ (including its triangle inequality), and the normalized localization error functionals $\mathrm{Err}^{\mathrm{Re}}$ and $\mathrm{Err}^{\mathrm{Im}}$ (with nonnegativity, exact-recovery vanishing, and positive-scaling invariance). Empirical Monte Carlo simulations on MNE-Python MEG datasets (Table 1 and Figures 1–2) are represented via their formal generative models, threshold characterizations, and evaluation metrics rather than empirical sensor-data runs.

## File Map

| Source section (`arXiv:2411.19225v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2 | [`CrossPowerSpectrum.lean`](Papers/arxiv_2411_19225/CrossPowerSpectrum.lean) | `IsStationaryZeroMean`, `crossPowerSpectrum`, `autoPowerSpectrum_isHermitian`, `autoPowerSpectrum_linearForwardProcess`, `fwdBlockMatrix_mulVec_realImagVec_add`, `exists_joint_nonvacuity_witness` |
| Section 3 | [`TwoStepAndFista.lean`](Papers/arxiv_2411_19225/TwoStepAndFista.lean) | `tikhonovEstimate`, `isUniqueMin_tikhonovObj`, `twoStepWelchEstimator`, `oneStepLassoObj`, `shrinkageOp`, `oneStepLipschitz`, `hasLipschitzGrad_oneStepSmoothObj`, `oneStepLipschitz_sharp`, `alg1Seq_isSymm_antisymm`, `fista_oneStepLasso_convergence` |
| Section 4 | [`SmartKronecker.lean`](Papers/arxiv_2411_19225/SmartKronecker.lean) | `kronecker_self_eq_mul`, `paperPRow`, `paperPCol`, `prop_permutation_explicit`, `prop_permutation`, `smartKronMulVec_eq_mulVec`, `smartKronMulOps_le_two_mul_max`, `smartKronMulOps_lt_sq` |
| Section 5 | [`ValidationAndLassoThreshold.lean`](Papers/arxiv_2411_19225/ValidationAndLassoThreshold.lean) | `IsStableMVAR`, `IsConfig1Coeff`, `IsConfig2Coeff`, `lassoNullThreshold`, `oneStepLassoObj_zero_le_iff`, `alg1Seq_eq_zero_of_ge_threshold`, `pairWasserstein2Dist_triangle`, `localizationErrRe`, `localizationErrIm` |
| Source notes | `## Formalization Notes` | Formal verification of source formula discrepancies and clarifications (`prop_permutation_proof_counterexample`, `paperPrintedLambdaStar_counterexample_nonnull_minimizer`, Algorithm 1 vs. standard FISTA, Remark 4.1, null-interaction guard) |
