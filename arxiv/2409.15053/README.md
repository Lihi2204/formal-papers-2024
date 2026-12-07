# `arxiv-2409.15053`: Cucheb — Polynomial Spectral Filtering and the Filtered Block Lanczos Procedure

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical theory in:

> **Jared L. Aurentz, Vassilis Kalantzis, and Yousef Saad**, *Cucheb: a GPU implementation of the filtered Lanczos procedure*, *Computer Physics Communications* **220**, 332–340 (2017), DOI `10.1016/j.cpc.2017.06.016` (`arXiv:2409.15053v1`, staged source `intro_paper.tex`).

---

## Formalization Notes

Source audited: **Jared L. Aurentz, Vassilis Kalantzis, and Yousef Saad**, *Cucheb: a GPU implementation of the filtered Lanczos procedure*, *Computer Physics Communications* **220**, 332–340 (2017), DOI `10.1016/j.cpc.2017.06.016`, `arXiv:2409.15053v1` (staged compiled source `intro_paper.tex`).

---

### 1. Scalar Rayleigh-Quotient Recovery Under Polynomial Spectral Folding (`intro_paper.tex`, Section 2.3, lines 478–484, Eq. (17))

#### Source Statement (`arXiv:2409.15053v1`)

In Section 2.3 (`intro_paper.tex`, lines 478–484), after introducing the Rayleigh–Ritz approximation on $p(A)$, the text writes:

> "We can recover these eigenvalues by using the fact that $p(A)$ has the same eigenvectors as $A$. Assuming that an eigenvector $v$ of $p(A)$ has been computed accurately we can recover the corresponding eigenvalue $\lambda$ of $A$ from the Rayleigh quotient of $v$:
> $$\lambda = \frac{v^T A v}{v^T v}."$$

#### Mathematical Explanation

While every eigenvector $v \neq 0$ of a real symmetric matrix $A$ with $A v = \lambda v$ is also an eigenvector of $p(A)$ with $p(A) v = p(\lambda) v$ and satisfies $(v^T A v)/(v^T v) = \lambda$ (and every orthonormal eigenbasis of $A$ diagonalizes $p(A)$ simultaneously), the converse need not hold when the filter polynomial $p$ is not injective on $\sigma(A)$. Because polynomial spectral filters approximating an interior indicator $\phi = \mathbf{1}_{[\alpha, \beta]}$ are typically bell-shaped and non-monotone on $[-1, 1]$, two distinct eigenvalues $\lambda_1 \neq \lambda_2$ of $A$ can satisfy $p(\lambda_1) = p(\lambda_2) = \mu$. Whenever such spectral folding occurs, the $\mu$-eigenspace of $p(A)$ is the direct sum
$$\ker(p(A) - \mu I) = \bigoplus_{\substack{\lambda \in \sigma(A) \\ p(\lambda) = \mu}} \ker(A - \lambda I),$$
so any nonzero superposition $v = v_1 + v_2$ with $0 \neq v_i \in \ker(A - \lambda_i I)$ is an exact eigenvector of $p(A)$ that is not an eigenvector of $A$, and its scalar Rayleigh quotient $(v^T A v)/(v^T v)$ is a strict convex combination of $\lambda_1$ and $\lambda_2$ that need not belong to $\sigma(A)$.

In particular, for any symmetric target interval $[-\beta, \beta] \subseteq [-1, 1]$, all odd Chebyshev coefficients $b_{2k+1}(-\beta, \beta)$ in Eq. (11) vanish (`Papers.arxiv_2409_15053.chebyshevFilterCoeff_symm_odd`), making the paper's truncated Chebyshev filter $p_m(z) = \sum_{i=0}^m b_i T_i(z)$ an even polynomial (`Papers.arxiv_2409_15053.chebyshevFilterPoly_eval_neg_symm`). Thus $p_m(-\lambda_0) = p_m(\lambda_0)$ for every degree $m \ge 0$.

#### Compiling Counterexamples on Genuine Carriers

In `Papers/arxiv_2409_15053/FilteredLanczosProcedure.lean`:

1. **`Papers.arxiv_2409_15053.spectral_folding_rayleigh_counterexample_all_deg`**: On the $2 \times 2$ real symmetric matrix $A = \mathrm{diag}(-1/4, 1/4)$ (`Papers.arxiv_2409_15053.foldingSymmMatrix2`), whose spectrum $\{-1/4, 1/4\}$ lies strictly inside both $[-1, 1]$ and the target passband $[\alpha, \beta] = [-1/2, 1/2]$, for every filter degree $m \in \mathbb{N}$ the vector $v = (1, 1)^T \neq 0$ (`Papers.arxiv_2409_15053.foldingVec2`) is an exact eigenvector of $p_m(A)$ with eigenvalue $p_m(1/4)$, yet $(v^T A v)/(v^T v) = 0 \notin \sigma(A)$ and $v$ is not an eigenvector of $A$.
2. **`Papers.arxiv_2409_15053.spectral_folding_exterior_separating_counterexample`**: On the $3 \times 3$ real symmetric matrix $A = \mathrm{diag}(-1/4, 1/4, 1)$ (`Papers.arxiv_2409_15053.foldingSymmMatrix3`) with $\sigma(A) \subseteq [-1, 1]$, passband $[\alpha, \beta] = [-1/2, 1/2]$, and degree $m = 2$, the paper's filter polynomial $p_2$ simultaneously satisfies the exterior magnitude-separation requirement $|p_2(\mu)| < |p_2(\lambda)|$ for all $\lambda \in \sigma(A) \cap [-1/2, 1/2]$ and $\mu \in \sigma(A) \setminus [-1/2, 1/2]$ (`Papers.arxiv_2409_15053.IsExteriorSeparatingFilter`), while $v = (1, 1, 0)^T \neq 0$ is an exact eigenvector of $p_2(A)$ for its strictly dominant eigenvalue $p_2(1/4)$ whose scalar Rayleigh quotient is $(v^T A v)/(v^T v) = 0 \notin \sigma(A)$.

#### Amended Theorems

Both the forward direction and two exact recovery formulations are proved in `Papers/arxiv_2409_15053/BlockLanczos.lean` and `Papers/arxiv_2409_15053/FilteredLanczosProcedure.lean`:

1. **Forward eigenpair preservation** (`Papers.arxiv_2409_15053.aeval_mulVec_eq_smul_of_mulVec_eq_smul`, `Papers.arxiv_2409_15053.rayleighQuotient_eq_of_mulVec_eq_smul`): Every nonzero eigenvector $v$ of $A$ with $A v = \lambda v$ is an eigenvector of $p(A)$ with $p(A) v = p(\lambda) v$ and satisfies $(v^T A v)/(v^T v) = \lambda$.
2. **Non-folding scalar Rayleigh recovery** (`Papers.arxiv_2409_15053.rayleighQuotient_mem_spectrum_and_eigenvector_of_subsingleton_preimage`, `Papers.arxiv_2409_15053.rayleighQuotient_mem_spectrum_and_eigenvector_of_injOn`): For any real symmetric $A$, polynomial $p \in \mathbb{R}[X]$, and nonzero eigenvector $v$ of $p(A)$ with $p(A) v = \mu v$, if $\{\lambda \in \sigma(A) \mid p(\lambda) = \mu\}$ has at most one element (in particular whenever $p$ is injective on $\sigma(A)$), then $\lambda := (v^T A v)/(v^T v) \in \sigma(A)$, $A v = \lambda v$, and $p(\lambda) = \mu$.
3. **Unrestricted subspace Rayleigh–Ritz recovery** (`Papers.arxiv_2409_15053.eigenspace_aeval_eq_pointSpectralSubspace`, `Papers.arxiv_2409_15053.subspace_rayleighRitz_recovery`): Without any injectivity or non-folding hypothesis on $p$, $\ker(p(A) - \mu I)$ equals the $A$-invariant point-spectral subspace $\bigoplus_{p(\lambda) = \mu} \ker(A - \lambda I)$, and for any orthonormal basis matrix $U$ spanning $\ker(p(A) - \mu I)$, the compressed symmetric matrix $U^T A U$ satisfies $A U = U (U^T A U)$ and $\sigma(U^T A U) = \{\lambda \in \sigma(A) \mid p(\lambda) = \mu\}$.

## Source & Attribution

- **Title**: *Cucheb: A GPU implementation of the filtered Lanczos procedure*
- **Author(s)**: Jared L. Aurentz, Vassilis Kalantzis, Yousef Saad
- **Copyright**: Copyright © 2024 Jared L. Aurentz, Vassilis Kalantzis, Yousef Saad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.15053 (`arXiv:2409.15053`); DOI: https://doi.org/10.1016/j.cpc.2017.06.016
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**: All mathematical definitions, differential/spectral operators, orthogonal polynomial expansions, Chebyshev filter approximations, Clenshaw recurrences, block Krylov subspaces, symmetric block Lanczos banded projections, Rayleigh–Ritz eigenpair identities, optimal filter-degree selection (Eq. (19)), and exact matrix-vector multiplication counts (`MV = r m × iters`) across Sections 1, 2, 3.2.2–3.2.3, and 4.1 of compiled `intro_paper.tex`.
- **Software and benchmark boundary**: Low-level CUDA C/C++ software architecture and memory management in Sections 3.1 and 3.2.1–3.2.2 (`cuchebmatrix`, `cucheblanczos`, and `cuchebpoly` host/device pointer structures, CSR storage, CUSPARSE/CUBLAS library calls, and Matrix Market file parsing) together with empirical Nvidia K40 GPU versus Intel Xeon CPU wall-clock timings on PARSEC test Hamiltonians in Section 4 (Tables 1–3, Figure 4) are hardware/software engineering artifacts outside mathematical formalization scope.

---

## Module Overview

| Module | Lines | Mathematical Content |
|:--- | ---: |:--- |
| `Papers/arxiv-2409.15053.lean` | 91 | Umbrella re-export and mathematical scope overview |
| `Papers/arxiv-2409.15053/KohnShamOperators.lean` | 945 | Section 1 real-space Kohn–Sham charge density Eq. (2), unitary orbital invariance, total valence charge `2 * n_occ`, $O(3)$-invariant Euclidean Laplacian `Δ` and Hartree–Poisson equation `Δ V_H = -4π ρ` with cocompact decay, uniqueness (`IsHartreePotential.unique`), global `hartreeSolver`, and coupled self-consistent Kohn–Sham eigenproblem Eq. (1) with smooth $L^2(\mathbb{R}^3)$ Plummer SCF witness |
| `Papers/arxiv-2409.15053/SpectralTransformations.lean` | 957 | Section 2.1 & Section 2.2a orthogonal spectral decompositions `A = V Λ Vᵀ`, frame-independent real and complex spectral transformations `f(A) = V f(Λ) Vᵀ`, shift-and-invert and power examples, polynomial filters and exterior magnitude separation, affine spectral rescaling Eq. (5) to `[-1, 1]`, and ideal indicator filter `φ = 1_{[α, β]}` invariant-subspace identity |
| `Papers/arxiv-2409.15053/ChebyshevFilters.lean` | 917 | Section 2.2b & Section 3.2.3 first-kind Chebyshev recurrence Eq. (7), weighted `L²_μ([-1, 1])` orthogonality and Hilbert-basis completeness, integral vs closed-form analytical Jackson coefficients `b_i(α, β)`, `L²_μ` series convergence, Parseval error identity, best polynomial `L²_μ` optimality, failure of uniform convergence on `[-1, 1]`, and optimal filter degree Eq. (19) |
| `Papers/arxiv-2409.15053/ClenshawAlgorithm.lean` | 994 | Section 2.2 & Section 4.1 downward Clenshaw Chebyshev recurrence in real arithmetic for scalars, algebras, vectors, and parallel column blocks, plus instrumented `MV = r * m * iters` matrix-vector product count |
| `Papers/arxiv-2409.15053/BlockKrylov.lean` | 527 | Section 2.3a block Krylov subspaces Eq. (13), standard `r = 1` Krylov reduction, polynomial characterization, downward full-rank inheritance, block-tridiagonal `T_k` and `\tilde{T}_k`, and scalar semi-bandwidth `r` with upper-triangular sharpness |
| `Papers/arxiv-2409.15053/BlockLanczos.lean` | 996 | Section 2.3b & Section 3.2.2 symmetric block Lanczos relation Eq. (14), constructive thin-QR existence theorem, Rayleigh–Ritz projection `Q_kᵀ p(A) Q_k = T_k`, projected eigendecomposition Eq. (18), Ritz vectors `\hat{V}_k = Q_k W_k`, Poincaré interlacing, and `r`-dimensional Ritz residual norm identity |
| `Papers/arxiv-2409.15053/FilteredLanczosProcedure.lean` | 986 | Cross-module filter/Clenshaw bridges, affine Rayleigh unscaling, minimal-residual optimality of Rayleigh quotients, Parlett `sin θ` Ritz-vector bounds, spectral-folding counterexamples and sharp scalar/subspace recovery theorems for Eq. (17), end-to-end filtered block Lanczos pipeline, and non-degenerate `Fin 4` witness |

---

## Compiled Source Correspondence (`intro_paper.tex`)

All declarations reside in `namespace Papers.arxiv_2409_15053`.

| Compiled Source Location (`intro_paper.tex`) | Mathematical Content | Key Lean Declarations | Module |
|:--- |:--- |:--- |:--- |
| Section 1, Eq. (1) (lines 157–162) | Kohn–Sham nonlinear Hamiltonian eigenproblem $[-\frac{1}{2}\Delta + V_{\mathrm{ion}} + V_H + V_{XC}]\Psi_i = E_i \Psi_i$ on $C^2(\mathbb{R}^3) \cap L^2(\mathbb{R}^3)$ | `totalEffectivePotential`, `kohnShamHamiltonianApply`, `IsKohnShamEigenstate`, `IsSelfConsistentKohnShamState`, `isKohnShamEigenstate_gaussian_harmonic`, `isSelfConsistentKohnShamState_plummer` | `KohnShamOperators` |
| Section 1, Eq. (2) & lines 166–187 | Occupied-orbital charge density $\rho(r) = 2\sum_{i=1}^{n_{\mathrm{occ}}} \lvert\Psi_i(r)\rvert^2$, Hartree–Poisson equation $\Delta V_H = -4\pi\rho$ with decay at infinity, uniqueness, and SCF potential update | `chargeDensity`, `chargeDensity_unitary_mix`, `integral_chargeDensity_of_normalized`, `IsHartreePotential`, `IsHartreePotential.unique`, `hartreeSolver`, `isHartreePotential_plummer`, `scfPotentialUpdate` | `KohnShamOperators` |
| Section 2.1, Eqs. (3)–(4) & lines 254–268 | Orthogonal spectral decomposition $A = V\Lambda V^T$, real/complex $f(A) = V f(\Lambda) V^T$, shift-and-invert $(A - \rho I)^{-1}$, and power $A^k$ | `IsOrthogonalSpectralDecomp`, `exists_isOrthogonalSpectralDecomp`, `IsOrthogonalSpectralDecomp.diagonal_comp_eq_cfc`, `spectralTransformComplex`, `cfc_sub_inv_eq_inv`, `cfc_pow_eq_pow` | `SpectralTransformations` |
| Section 2.1, lines 270–283 | Polynomial spectral transformations $p(A)$ and exterior magnitude separation | `cfc_eval_polynomial`, `isHermitian_aeval`, `spectrum_aeval_eq_image`, `IsExteriorSeparatingFilter`, `IsExteriorSeparatingFilter.abs_lt_of_mem_image` | `SpectralTransformations` |
| Section 2.2, Eq. (5) (lines 287–298) | Affine spectral rescaling $\tilde{A} = (A - c I)/e$ mapping $[\lambda_{\min}, \lambda_{\max}]$ to $[-1, 1]$ | `spectralCenter`, `spectralHalfWidth`, `affineRescaleMatrix`, `minEigenvalue`, `maxEigenvalue`, `spectrum_subset_Icc_iff_spectrum_affineRescaleMatrix_subset` | `SpectralTransformations` |
| Section 2.2, Eq. (6) & lines 304–327 | Ideal indicator filter $\phi = \mathbf{1}_{[\alpha, \beta]}$, orthogonal projection $\phi(A)$, and invariant-subspace identity $\ker(\phi(A) - I) = \bigoplus_{\lambda \in [\alpha, \beta]} \ker(A - \lambda I)$ | `idealFilter`, `idealFilterMatrix`, `idealFilterMatrix_mul_self`, `spectrum_idealFilterMatrix_subset`, `eigenspace_toEuclideanLin_idealFilterMatrix_one`, `range_toEuclideanLin_idealFilterMatrix` | `SpectralTransformations` |
| Section 2.2, Eq. (7) & Eq. (8) (lines 344–362) | First-kind Chebyshev three-term recurrence, orthogonality under $(1 - z^2)^{-1/2}\,dz$, and completeness in $L^2_\mu([-1, 1])$ | `chebyshevT_three_term_nat`, `integral_Icc_chebyshevT_mul_div_sqrt`, `topologicalClosure_span_chebyshevT_lp_eq_top` | `ChebyshevFilters` |
| Section 2.2, Eqs. (9)–(12) & lines 363–397 | Convergent Chebyshev expansion of $\phi$ in $L^2_\mu([-1, 1])$, closed-form Jackson coefficients $b_i(\alpha, \beta)$, truncated filter $p_m$, Parseval error, and lack of uniform convergence on $[-1, 1]$ | `idealFilterLp`, `chebyshevFilterIntegralCoeff`, `chebyshevFilterCoeff`, `chebyshevFilterIntegralCoeff_eq_chebyshevFilterCoeff`, `chebyshevFilterPoly`, `hasSum_chebyshevFilterLp`, `norm_sq_sub_chebyshevFilterLp`, `norm_sub_chebyshevFilterLp_le_of_natDegree_le`, `not_tendstoUniformlyOn_chebyshevFilterPoly` | `ChebyshevFilters`, `FilteredLanczosProcedure` |
| Section 2.2, lines 417–421 & Section 4.1, line 850 | Vectorized Clenshaw recurrence in real arithmetic and exact matrix-vector product count $\mathrm{MV} = r m \times \mathrm{iters}$ | `clenshawEval`, `clenshawEval_eq_aeval_sum_chebyshevT`, `vecClenshaw`, `blockClenshaw`, `col_blockClenshaw`, `blockClenshaw_chebyshevFilterCoeff`, `blockClenshawWithCount_snd`, `flpTotalMatVecs`, `flpIteratedWithCount_snd` | `ClenshawAlgorithm`, `FilteredLanczosProcedure` |
| Section 2.3, Eq. (13) (lines 431–439) | Block Krylov subspace $\mathcal{K}_k(p(A), Q)$ and $r = 1$ reduction to standard Krylov subspace | `blockKrylovSubspace`, `mem_blockKrylovSubspace_iff_exists_degreeLT`, `blockKrylovSubspace_fin_one_eq_krylovSubspace`, `finrank_blockKrylovSubspace_eq_of_le` | `BlockKrylov` |
| Section 2.3, Eq. (14) & Eqs. (15)–(16) (lines 441–474) | Symmetric block Lanczos relation $p(A) Q_k = Q_{k+1}\tilde{T}_k$, Rayleigh–Ritz compression $Q_k^T p(A) Q_k = T_k$, scalar semi-bandwidth $r$, and constructive existence | `blockLanczosTridiag`, `blockLanczosExtTridiag`, `isBanded_blockLanczosTridiag`, `not_isBanded_blockLanczosTridiag_of_subdiag_corner`, `IsBlockLanczosDecomp`, `IsBlockLanczosDecomp.rayleighRitz_eq`, `exists_isBlockLanczosDecomp` | `BlockKrylov`, `BlockLanczos` |
| Section 2.3, Eq. (17) (lines 478–484) | Eigenvalue recovery via Rayleigh quotient, spectral-folding counterexamples, and non-folding scalar / general subspace Rayleigh–Ritz recovery | `rayleighQuotient_eq_of_mulVec_eq_smul`, `affineUnscaleScalar_rayleighQuotient`, `norm_mulVec_sub_rayleighQuotient_smul_le`, `spectral_folding_rayleigh_counterexample_all_deg`, `spectral_folding_exterior_separating_counterexample`, `rayleighQuotient_mem_spectrum_and_eigenvector_of_subsingleton_preimage`, `subspace_rayleighRitz_recovery` | `BlockLanczos`, `FilteredLanczosProcedure` |
| Section 2.3, Eq. (18) (lines 486–497) & Section 3.2.2 (lines 610–614) | Projected eigendecomposition $T_k W_k = W_k \Lambda_k$, Ritz vectors $\hat{V}_k = Q_k W_k$, Poincaré interlacing, $r$-dimensional residual norm, and Parlett $\sin\theta$ bound | `ritzVectorMatrix`, `IsBlockLanczosDecomp.exists_projected_eigendecomp`, `IsBlockLanczosDecomp.rayleighRitz_ritzVectorMatrix`, `IsBlockLanczosDecomp.interlaces_tridiag`, `IsBlockLanczosDecomp.norm_ritz_residual_col_eq`, `eigengap_mul_sin_vecAngle_filtered_ritzVector_le` | `BlockLanczos`, `FilteredLanczosProcedure` |
| Section 3.2.3, Eq. (19) (lines 711–719) | Optimal Chebyshev filter degree $m = \min\{m > 0 : \lVert p_m - \phi\rVert < \epsilon \lVert\phi\rVert\}$, well-posedness, threshold monotonicity, and end-to-end pipeline | `admissibleFilterDegrees`, `admissibleFilterDegrees_nonempty`, `optimalFilterDegree`, `optimalFilterDegree_pos`, `norm_sub_chebyshevFilterLp_lt_of_ge_optimalFilterDegree`, `optimalFilterDegree_antitone_eps`, `exists_filteredBlockLanczos_pipeline`, `exists_nondegenerate_filteredBlockLanczos_fin_four` | `ChebyshevFilters`, `FilteredLanczosProcedure` |

---
