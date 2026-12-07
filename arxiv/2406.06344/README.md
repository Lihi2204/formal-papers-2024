# Formalization of `arXiv:2406.06344`: Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical theory in Abraham Khan and Arvind K. Saibaba, *Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition* (`arXiv:2406.06344v2`, 2024; published in SIAM Journal on Matrix Analysis and Applications, 2025, DOI `10.1137/24m1663879`).

## Scope

- Every mathematical definition, algebraic identity, lemma, proposition, and proof in Sections 1–3 and Appendix A of `draft_simax.tex` is formalized in `namespace Papers.arxiv_2406_06344` on canonical `Mathlib` and `PaperLib` carriers (`NumericalAnalysis.AxisBox`, `NumericalAnalysis.tensorChebyshevInterp`, `Lagrange.lebesgueConstant`, `TensorTrain.TTDecomposition`, `Matrix.khatriRao`, `Matrix.PosSemidef`).
- All proofs — including the multivariate analytic-derivative Chebyshev interpolation error bound (Börm 2010, Corollary 4.21, proved in `PaperLib.NumericalAnalysis.Approximation.AnalyticTensorChebyshev`), the logarithmic Chebyshev Lebesgue constant bound (Trefethen 2020, Theorem 15.2), and the constructive Shi–Townsend tensor-train rank bound — are proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- A minor indexing/notation typo in the statement of Proposition 3.2 (`prop:compress`) is documented in [Formalization Notes](#formalization-notes) together with a formal counterexample (`Papers.arxiv_2406_06344.counterexample_compress_literal_r1_eq_one`) and a complete proof of the sharp repaired statement matching the paper's proof (`Papers.arxiv_2406_06344.proposition_compress`).
- Section 4 (Numerical Experiments), Section 5 (Conclusions), Appendix B (greedy-cross initialization heuristic), and Appendix C (Tucker benchmark comparison) report empirical Python/cluster timings and qualitative discussion without formal theorems to prove.

## Module Structure

| Module | Contents |
| --- | --- |
| `PaperLib.NumericalAnalysis.Approximation.AnalyticTensorChebyshev` | Reusable textbook proof of Börm (2010) Corollary 4.21: 1D real-analytic continuation to Bernstein ellipses (`exists_holomorphic_bernsteinEllipse_of_iteratedDerivWithin`) and multivariate tensor-product Chebyshev interpolation error bound (`abs_sub_tensorChebyshevInterp_le_of_iteratedDeriv`, `abs_sub_tensorChebyshevInterp_le_of_contDiffOn`). |
| `Papers.arxiv_2406_06344.Defs` | Core definitions: parametric kernel matrix, lifted function $f_\kappa$, concatenated hypercube $\Xi$, face-splitting product, Chebyshev norms, little-endian flattenings, tensor/core unfoldings, twist tensors, affine Chebyshev maps and basis polynomials, factor matrices $\boldsymbol{U}_i, \boldsymbol{V}_i, \boldsymbol{F}_s, \boldsymbol{F}_t$, parametric tensor $\boldsymbol{\mathcal{M}}_F(\boldsymbol{\theta})$, PTTK offline/online constructions, and storage count. |
| `Papers.arxiv_2406_06344.MatrixTensorAlgebra` | Mixed-product properties (Eq. `eqn:mixedprod`), TT unfolding formula (Eq. `eq:flattening_core_j`), recursive correctness of PTTK Offline Phase 3 ($\boldsymbol{S} = \boldsymbol{F}_s \boldsymbol{L}$, $\boldsymbol{T} = \boldsymbol{F}_t \boldsymbol{R}$, $\boldsymbol{S}\boldsymbol{H}(\boldsymbol{\theta})\boldsymbol{T}^\top = \boldsymbol{F}_s \widehat{\boldsymbol{M}}_F^{\{d\}}(\boldsymbol{\theta})\boldsymbol{F}_t^\top$), and Phase 4 TT representation and storage cost. |
| `Papers.arxiv_2406_06344.ChebyshevAndError` | Chebyshev-Lagrange basis identity, Lemma 2.1 (`lemma_cheb_bound`), multivariate Chebyshev interpolation bridge, Proposition 3.1 (`proposition_error`), Proposition 3.2 (`proposition_compress`), literal $r_1 = 1$ counterexample (`counterexample_compress_literal_r1_eq_one`), and joint non-vacuity witness (`witness_prop_error_and_compress`). |
| `Papers.arxiv_2406_06344.GlobalAndCross` | Admissibility and kernel smoothness (Section 3.4), PTTK-Global symmetric-part optimality (Bhatia Thm. IX.7.1), block factorization (Eq. `eqn:pttk1`), QR/spectral identities, PSD preservation for PTTK-Global-1 & PTTK-Global-2, uncompressed form (Eq. `eqn:uncompressed_form`), Frobenius truncation error (Section 3.5), matrix skeleton exactness, and TT-cross exact interpolation (Appendix A). |
| `Papers.arxiv_2406_06344` | Public umbrella exporting all four paper modules. |

## Paper-to-Lean Correspondence

| Paper Reference (`draft_simax.tex`) | Lean Declaration (`Papers.arxiv_2406_06344.*`) |
| --- | --- |
| Eq. `eqn:mixedprod` (Sec. 2.1) | `kronecker_transpose_mul_khatriRao`, `faceSplitting_transpose_mul_kronecker` |
| Eq. `eq:flattening_core_j` (Sec. 2.3) | `tensorUnfolding_tt_eval` |
| Lemma 2.1 (`lem:cheb_bound`, Sec. 2.4) | `lemma_cheb_bound`, `sSup_sum_abs_chebBasisPoly_eq_lebesgueConst`, `lebesgueConst_le_log_bound` |
| Eq. `eqn:paramkernelmatrix` (Sec. 2.4) | `source_paramTensor_target_apply`, `chebInterpMulti_eq_tensorChebyshevInterp` |
| Alg. 2 Phase 3 & Alg. 3 (Sec. 3.1) | `pttkSourceFactor_eq_sourceMatrix_mul_L`, `pttkTargetFactor_eq_targetMatrix_mul_R`, `pttkApprox_eq_source_paramTensor_target`, `pttkApprox_entry_eq_sum` |
| Phase 4 TT & Storage Cost (Sec. 3.1–3.2) | `phase4TTDecomposition_contract_eq_pttkApprox`, `phase4TTDecomposition_storageCount_eq` |
| Proposition 3.1 (`prop:error`, Sec. 3.3) | `proposition_error`, `proposition_error_pointwise` |
| Proposition 3.2 (`prop:compress`, Sec. 3.3) | `proposition_compress`, `exists_ttDecomposition_multilinearContract`, `counterexample_compress_literal_r1_eq_one` |
| Admissibility & Smoothness (Sec. 3.4) | `contDiffOn_fKappa_isotropicKernel`, `contDiffOn_fKappa_squaredExponential`, `contDiffOn_fKappa_multiquadric` |
| PTTK-Global & Eq. `eqn:pttk1`, `eqn:uncompressed_form` (Sec. 3.5) | `frobNorm_sub_symmPart_le`, `matrixChebNorm_sub_symmPart_le`, `symmPart_pttk_eq_block`, `pttkGlobal_qr_eig_identity`, `exists_pttkGlobal_eigendecomp`, `pttkGlobal1_posSemidef`, `pttkGlobal2_posSemidef`, `pttkGlobal2_eq_uncompressed`, `pttkGlobal_frobNorm_truncation_error` |
| Matrix Cross & TT-Cross (Appendix A) | `matrix_skeleton_exact`, `ttCrossInterp_eq_of_tt` |

## Source & Attribution

- **Title**: *Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition*
- **Author(s)**: Abraham Khan, Arvind K. Saibaba
- **Copyright**: Copyright © 2024–2025 Abraham Khan, Arvind K. Saibaba (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06344 (`arXiv:2406.06344v2`, 2024); DOI: https://doi.org/10.1137/24m1663879; SIAM Journal on Matrix Analysis and Applications (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Abraham Khan and Arvind K. Saibaba, *Parametric Kernel Low-Rank Approximations Using Tensor Train Decomposition*, `arXiv:2406.06344v2` (2024, `draft_simax.tex`; published in SIAM Journal on Matrix Analysis and Applications, 2025, DOI `10.1137/24m1663879`).

### 1. Proposition 3.2 (`prop:compress`, `draft_simax.tex:599-605`) — Indexing Typo in TT-Rank Statement and `E(p, n)` Notation

- **Compiled source claim (`draft_simax.tex:599-605`, `arXiv:2406.06344`)**:
  The statement of Proposition `prop:compress` asserts that for $1 \le p \le n$ there exists a TT decomposition $\widehat{\boldsymbol{\mathcal{M}}}$ of $\boldsymbol{\mathcal{M}}$ with TT ranks
  $$r_{k+1} \le \min\{p^k, p^{D-k}\} \quad \text{for } 1 \le k < D - 1 \quad (r_1 = r_D = 1),$$
  satisfying $\|\boldsymbol{\mathcal{M}} - \widehat{\boldsymbol{\mathcal{M}}}\|_C \le E(p, n)$ whenever $p < n$ and $\|\boldsymbol{\mathcal{M}} - \widehat{\boldsymbol{\mathcal{M}}}\|_C = 0$ if $p = n$.
- **Discrepancy**:
  1. Under the paper's 0-based TT-rank convention established in Section 2.3 (`draft_simax.tex:222`, $r_0 = r_D = 1$ with core $\boldsymbol{\mathcal{G}}_j \in \mathbb{R}^{r_{j-1} \times n_j \times r_j}$ for $1 \le j \le D$), requiring $r_1 = 1$ forces the first unfolding matrix $\widehat{\boldsymbol{M}}^{\{1\}}$ to have rank at most $1$. For $D = 2$, $p = n = 2$, $\Xi = [-1, 1]^2$, and $f_\kappa(x_1, x_2) = 1 + x_1 x_2$, all standing regularity hypotheses of Section 3.3 hold (with $C_f = 2$, $\gamma_f = 1$, $\sigma = 2$), yet the $2 \times 2$ Chebyshev node evaluation matrix has nonzero determinant $2 \ne 0$, so no TT decomposition with $r_0 = r_1 = r_2 = 1$ can satisfy $\|\boldsymbol{\mathcal{M}} - \widehat{\boldsymbol{\mathcal{M}}}\|_C = 0$.
  2. The two-argument symbol $E(p, n)$ is undefined in Section 3.3 (`draft_simax.tex:543` defines the single-argument bound $E(k)$), and the paper's own proof of Proposition `prop:compress` (`draft_simax.tex:614-615`) uses the 0-based bond-rank bound $r_k \le \min\{p^k, p^{D-k}\}$ ($1 \le k < D$, with $r_0 = r_D = 1$) and the single-argument error bound $E(p)$.
- **Formal counterexample (under standard Lean axioms)**:
  `Papers.arxiv_2406_06344.counterexample_compress_literal_r1_eq_one` (`Papers/arxiv-2406.06344/ChebyshevAndError.lean`) formally verifies both that $f(x_1, x_2) = 1 + x_1 x_2$ on $[-1, 1]^2$ satisfies all standing assumptions (`HasAnalyticDerivBound` and `0 < diamInf`) and that no TT decomposition with $r_0 = r_1 = r_2 = 1$ achieves $\|\boldsymbol{\mathcal{M}} - \widehat{\boldsymbol{\mathcal{M}}}\|_C = 0$.
- **Sharp repair (proved in full)**:
  `Papers.arxiv_2406_06344.proposition_compress` (`Papers/arxiv-2406.06344/ChebyshevAndError.lean`) proves the intended statement matching the paper's proof (`draft_simax.tex:612-617`): for all $1 \le p \le n$, there exists a TT decomposition $\widehat{\boldsymbol{\mathcal{M}}}$ with $r_0 = r_D = 1$ and $r_k \le \min\{p^k, p^{D-k}\}$ for all $0 \le k \le D$ satisfying $\|\boldsymbol{\mathcal{M}} - \widehat{\boldsymbol{\mathcal{M}}}\|_C \le E(p)$ when $p < n$ and $\|\boldsymbol{\mathcal{M}} - \widehat{\boldsymbol{\mathcal{M}}}\|_C = 0$ when $p = n$.
