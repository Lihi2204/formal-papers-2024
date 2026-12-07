# Formalization of `arXiv:2408.00212v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Koya Sakakibara, *"Well-conditioned dipole-type method of fundamental solutions: derivation and its mathematical analysis"* (`arXiv:2408.00212v1`, 2024-07-31).

## Source & Attribution

- **Title**: *Well-conditioned dipole-type method of fundamental solutions: derivation and its mathematical analysis*
- **Author(s)**: Koya Sakakibara
- **Copyright**: Copyright © 2024 Koya Sakakibara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.00212 (`arXiv:2408.00212v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical theorems, lemmas, definitions, and analytical examples in Sections 1–5 of `arXiv:2408.00212v1` (`2024-07-31`) are formalized in Lean 4 and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s:

- **Sections 1–3**: Planar Newtonian fundamental solution (`TauCeti.planarNewtonianKernel`), directional-derivative (dipole) basis kernels, polar Laurent series expansion, and asymptotic rank-1 degeneracy (`R → ∞`) of the unconditioned dipole MFS collocation matrix.
- **Section 4.1 (Lemma 4.1)**: Discrete trigonometric orthogonality on uniform collocation nodes, explicit thin QR decomposition $B = Q R$ of the truncation matrix, and derivation of the well-conditioned DSM-QR basis functions $\phi_j^{(N)}$.
- **Section 4.2 (Lemma 4.2, Theorems 1.1 & 1.2)**: Exact diagonal structure of the Gram matrix $G^* G$, invertibility and unique solvability of the DSM-QR collocation ($M = N$) and least-squares ($M \ge N$) linear systems (Theorem 1.1), and the exact $\ell^2$ condition number formula and asymptotic bound $\operatorname{cond}_2(G) \to 1$ as $R \to \infty$ or $N \to \infty$ (Theorem 1.2).
- **Section 4.3 (Lemmas 4.3 & 4.4, Theorem 1.3)**: Frequency-response amplification factor $\Phi_n$, conjugate symmetry $\Phi_{-n} = \overline{\Phi_n}$ (Lemma 4.3), mode error factor $g_n^{(N)} \le 2(\rho/R)^{N - 2|n|}$ for $1 \le |n| < N/2$ (Lemma 4.4), and uniform $L^\infty(\mathbb{D}_\rho)$ convergence rates under absolute Fourier convergence, algebraic decay $O(N^{-\alpha + 1})$, and exponential decay $O(a^{N/2})$, $O(N(\rho/R)^N)$, and $O((\rho/R)^N)$ (Theorem 1.3).
- **Section 5 (Analytical Benchmarks & Jordan Domains)**:
  - Section 5.1: Joint intended-domain verification of Theorems 1.1–1.3 on the unit disk $\mathbb{D}_1$ with boundary data $f(x, y) = x^2 y^3$ and pseudo-boundary radius $R = 1.1$.
  - Section 5.2: Conformal-mapping extension of DSM-QR to general Jordan domains (`TauCeti.IsJordanDomain`), kernel singularity cancellation, outward unit normal formulas, and rigorous verification that the conformal maps of Examples 1 and 2 define Jordan domains disjoint from the exterior singular points.

Floating-point numerical plots and empirical condition-number/error tables in Section 5 are not formalized.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2408_00212.Basic` | Sections 1–3 | `dsmBasisKernel`, `harmonicOnNhd_dsmBasisKernel`, `hasSum_dsmBasisKernel_polar`, `dsmBMatrix`, `dsmDMatrix`, `tendsto_dsmBMatrix_mul_dsmDMatrix_mulVec_dsmFVec` |
| `Papers.arxiv_2408_00212.QRDecomposition` | Section 4.1 | `dsmQMatrix`, `dsmRMatrix`, `dsmBMatrix_eq_dsmQMatrix_mul_dsmRMatrix`, `eq_dsmQMatrix_and_dsmRMatrix_of_qr`, `dsmBasisPolar`, `dsmBasisComplex`, `dsmApprox`, `harmonicContOnCl_dsmApprox` |
| `Papers.arxiv_2408_00212.DiskHarmonicFourier` | Section 4.2 | `circleBoundaryMap`, `diskBoundaryFourierCoeff`, `diskHarmonicSeries`, `eq_diskHarmonicSeries_of_dirichlet`, `diskSupNorm`, `diskSupNorm_le_of_harmonicContOnCl`, `eLpNorm_restrict_ball_eq_diskSupNorm` |
| `Papers.arxiv_2408_00212.ConformalJordan` | Section 5.2 (Examples 1 & 2) | `jordanDipolePerturb`, `jordanDipoleBasis`, `fderiv_planarNewtonianKernel_perturb`, `conformalOutwardNormal`, `isJordanDomain_jordanExample1`, `isJordanDomain_jordanExample2` |
| `Papers.arxiv_2408_00212.ConditionNumber` | Section 4.2 (`\label{lem:G^*G}`, Theorems 1.1 & 1.2) | `dsmCollocMatrix`, `dsmGramMatrix_eq_diagonal`, `existsUnique_dsmCollocCoeffs`, `existsUnique_dsmLeastSquaresCoeffs`, `l2CondNumber_dsmCollocMatrix`, `one_lt_l2CondNumber_dsmCollocMatrix`, `l2CondNumber_dsmCollocMatrix_lt_two`, `tendsto_l2CondNumber_dsmCollocMatrix`, `isBigO_l2CondNumber_dsmCollocMatrix` |
| `Papers.arxiv_2408_00212.FrequencyResponse` | Section 4.3 | `dsmPhi`, `dsmPhi_neg`, `hasSum_dsmApprox_fourier`, `dsmModeError`, `dsmModeError_le_two_mul_pow`, `diskSupNorm_sub_dsmApprox_le_tsum` |
| `Papers.arxiv_2408_00212.ErrorEstimate` | Section 4.3 (Theorem 1.3) & Section 5.1 | `tendsto_diskSupNorm_sub_dsmApprox`, `diskSupNorm_sub_dsmApprox_le_rpow`, `diskSupNorm_sub_dsmApprox_le_exp`, `diskBenchmarkBoundary`, `diskBenchmark_wellConditioned_and_expConvergent` |
| `Papers.arxiv_2408_00212` | All | Public umbrella module re-exporting all formalization leaves |
