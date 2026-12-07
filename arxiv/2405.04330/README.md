# Formalization of "How to reveal the rank of a matrix?" (arXiv:2405.04330)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified between the compiled LaTeX source (`sufficient_necessary_maxvol.tex`, lines 1–1683 prior to `\end{document}`, preprint `arXiv:2405.04330` submitted `2024-05-07`) and the formalized Lean 4 theorems, together with compiling witnesses and amended statements.

1. **Block dimension in the partial LU factorization (`§1.2.3`, `eq.rankkLU`, line 315 of `sufficient_necessary_maxvol.tex`, `arXiv:2405.04330`)**
   - *Discrepancy*: Equation `eq.rankkLU` writes
     $P_1 A P_2 = \begin{bmatrix} I_{k,k} & 0 \\ A_{21} A_{11}^{-1} & I_{m-k,n-k} \end{bmatrix} \begin{bmatrix} A_{11} & A_{12} \\ 0 & S(A_{11}) \end{bmatrix}$
     where $S(A_{11}) \in \mathbb{R}^{(m-k)\times(n-k)}$. When $m \neq n$, the $(2,2)$ identity block in the unit lower-triangular factor $L \in \mathbb{R}^{m \times m}$ multiplying $S(A_{11})$ has dimensions $(m - k) \times (m - k)$, rather than $(m - k) \times (n - k)$ (which is not conformable with $S(A_{11})$ on the left unless $m = n$).
   - *Repaired formalization*: `PartialLU.blockLU_eq` (`Papers/arxiv_2405_04330/Factorizations.lean`) formalizes the conformable factorization using the $(m - k) \times (m - k)$ identity block via `packBlocks F.hk_m F.hk_m 1 0 (F.A21 * F.A11⁻¹) 1`.

2. **Missing outer exponent $k$ in the GECP volume lower bound and path-length bound (`§5.1`, `lem:GECPvolume`, line 737; `Tab:RRLU`, line 510; `§5.1.2`, lines 788–790 of `sufficient_necessary_maxvol.tex`, `arXiv:2405.04330`)**
   - *Discrepancy*: Lemma `lem:GECPvolume` displays
     $\operatorname{vol}(A_{11}) \ge \frac{1}{4^{k+1}(k + \rho_{k+1})\sqrt{(m-k)(n-k)}} \prod_{j=1}^k \sigma_j(A)$,
     leaving $k < \min(m, n)$ implicit and omitting the outer exponent $k$ on the denominator factor $(4^{k+1}(k + \rho_{k+1})\sqrt{(m-k)(n-k)})^k$ arising from multiplying the per-singular-value lower bounds over $1 \le j \le k$. The same omitted exponent propagates to the log path-length bound in Section 5.1.2 (lines 788–790) and to the `Complete` entry $\mathcal{O}(4^k(k+\rho_k)\sqrt{mn})$ referencing `lem:GECPvolume` in `Tab:RRLU` (line 510).
   - *Compiling counterexample*: `gecp_volume_literal_counterexample` (`Papers/arxiv_2405_04330/GECPComplexity.lean`) constructs the $2000 \times 2000$ block-diagonal matrix $\operatorname{diag}(\mathbf{1}_{1000}, \mathbf{1}_{1000})$ with $k = 2$ and an explicit `IsGECPPivot` partial factorization selecting $A_{11} = I_2$ ($\operatorname{vol}(A_{11}) = 1$), proving $\operatorname{vol}(A_{11}) < \frac{1}{4^3(2+\rho_3)\sqrt{1998^2}} \sigma_1(A)\sigma_2(A)$.
   - *Repaired formalization*: `gecp_volume_lower_bound_repaired` (`Papers/arxiv_2405_04330/GreedyPivoting.lean`) proves the sharp bound with denominator $\bigl(4^{k+1}(k + \rho_{k+1})\sqrt{(m-k)(n-k)}\bigr)^k$ under $k < \min(m, n)$, and `gecp_nearMaxVol_pathLength_le` (`Papers/arxiv_2405_04330/PathLengths.lean`) proves the resulting path-length bound with the outer factor $k$.

3. **Leading rational coefficient in the GECP operation count (`§5.1.1`, line 780 of `sufficient_necessary_maxvol.tex`, `arXiv:2405.04330`)**
   - *Discrepancy*: Section 5.1.1 displays
     $3 \sum_{j=1}^k (m - j + 1)(n - j + 1) = \frac{1}{6} k \bigl(2k^2 - 3k(m + n + 1) + m(6n + 3) + 3n + 1\bigr)$.
     The polynomial $\frac{1}{6}k(\cdots)$ equals $\sum_{j=1}^k (m - j + 1)(n - j + 1)$ without the leading factor of $3$; multiplying by $3$ yields leading coefficient $\frac{1}{2}$ instead of $\frac{1}{6}$.
   - *Compiling counterexample*: `gecp_flop_count_literal_one_sixth_ne` (`Papers/arxiv_2405_04330/GECPComplexity.lean`) evaluates $m = n = k = 1$, where the left-hand side is $3$ and the printed right-hand side is $1$.
   - *Repaired formalization*: `gecp_flop_sum_closed_form` and `gecp_flop_count_le_formula` (`Papers/arxiv_2405_04330/GECPComplexity.lean`) prove the closed form with coefficient $\frac{1}{2}$ and the corresponding operation-count upper bound.

4. **Missing exponent $k$ in the CPQR volume lower bound and path-length bound (`§5.2`, lines 919 and 925 of `sufficient_necessary_maxvol.tex`, `arXiv:2405.04330`)**
   - *Discrepancy*: Section 5.2 writes
     $\operatorname{vol}(B) \ge \frac{1}{2^k\sqrt{n-k}} \prod_{j=1}^k \sigma_j(A)$
     and deduces $\ell \le \log_\gamma(2^k \sqrt{n - k}) = k \log_\gamma(2) + \log_\gamma(n - k)/2$ (line 925), omitting the outer exponent $k$ on $(2^k\sqrt{n-k})^k$ (and the corresponding outer factor $k$ in the path-length bound), and leaving $k < n$ implicit.
   - *Compiling counterexample*: `cpqr_volume_literal_counterexample` (`Papers/arxiv_2405_04330/GECPComplexity.lean`) exhibits the $2 \times 2000$ matrix with columns $[e_0, e_1, 0.99 e_0^{\times 999}, 0.99 e_1^{\times 999}]$, $k = 2$, and `IsCPQRPivot F` selecting $B = I_2$ ($\operatorname{vol}(B) = 1$), proving $\operatorname{vol}(B) < \frac{1}{2^2\sqrt{1998}}\sigma_1(A)\sigma_2(A)$.
   - *Repaired formalization*: `cpqr_volume_lower_bound_repaired` (`Papers/arxiv_2405_04330/GECPComplexity.lean`) proves the bound with $(2^k\sqrt{n-k})^k$ under $k < n$, and `cpqr_nearMaxVol_pathLength_le` (`Papers/arxiv_2405_04330/PathLengths.lean`) proves the corresponding path-length bound $k\bigl(k\log_\gamma(2) + \log_\gamma(n - k)/2\bigr)$.

5. **Schur complement in Example `ex:AnotherOne` (`§6.1`, line 1017 of `sufficient_necessary_maxvol.tex`, `arXiv:2405.04330`)**
   - *Discrepancy*: For the $5 \times 5$ matrix $A$ in `ex:AnotherOne` ($k = 3$, $A_{11} = I_3$), the text at line 1017 states that $S(A_{11})$ is the $2 \times 2$ identity $I_2$. Direct computation gives $A_{21} A_{11}^{-1} A_{12} = 0$ and $A_{22} = \operatorname{diag}(0, 1)$, so $S(A_{11}) = \operatorname{diag}(0, 1) \neq I_2$.
   - *Compiling counterexample and verified example*: `necessaryLU_nu_sharp_witness` (`Papers/arxiv_2405_04330/NecessarySharpness.lean`) proves `F.schur = Matrix.diagonal ![0, 1]` (whose $(0,0)$ entry is $0 \neq 1$), while confirming $\|S(A_{11})\|_2 = 1$ and every remaining claim of `ex:AnotherOne`.

6. **Diagonal swap volume ratio in `sec:AppendixSharpness` (Appendix A, line 1641 of `sufficient_necessary_maxvol.tex`, `arXiv:2405.04330`)**
   - *Discrepancy*: For the sharpness matrix `geSharpMat` ($k \ge 2$), the display at line 1641 computes $\lvert\operatorname{vol}(\hat{A}_{11})/\operatorname{vol}(A_{11})\rvert = \lvert 1 - 3/2\rvert = 1/2 < 1$ for a rank-one swap affecting one diagonal entry. For simultaneous row/column swaps at matching index $s = i$ (interchanging row $i$ with $k + j$ and column $i$ with $k + t$), applying `eq.volinterpreiterate` gives $(A_{11}^{-1}A_{12})_{it} = -1/2$, $(A_{21}A_{11}^{-1})_{ji} = -1/2$, $(A_{11}^{-1})_{ii} = 3/(2(k+2))$, and $S(A_{11})_{jt} = (k+2)/2$, so the exact volume ratio is $\lvert (-1/2)(-1/2) + \frac{3}{2(k+2)}\cdot\frac{k+2}{2}\rvert = \lvert 1/4 + 3/4\rvert = 1 \le 1$ rather than $1/2$.
   - *Compiling witness and verified theorem*: `geSharpMat_diag_swap_vol_ratio_eq_one` (`Papers/arxiv_2405_04330/GESharpness.lean`) proves that this ratio equals $1$ (and hence differs from $1/2$) for any $k < \min(m, n)$, while `geSharpMat_leading_factor` and `ge_sharpness_witness` confirm that `IsLocalMaxVolSubmatrix` and the sharpness lower bound remain intact.

## Source & Attribution

- **Title**: *How to reveal the rank of a matrix?*
- **Author(s)**: Anil Damle, Silke Glas, Alex Townsend, Annan Yu
- **Copyright**: Copyright © 2024 Anil Damle, Silke Glas, Alex Townsend, Annan Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.04330 (`arXiv:2405.04330v2`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This directory formalizes the compiled LaTeX body (`sufficient_necessary_maxvol.tex`, lines 1–1683, preprint `arXiv:2405.04330` submitted `2024-05-07`) of Damle, Glas, Townsend, and Yu, *"How to reveal the rank of a matrix?"*, entirely inside `namespace Papers.arxiv_2405_04330` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero external megatheorems.

### Formalized Scope

All mathematical definitions, structural factorizations, sufficient and necessary conditions, algorithmic termination and path-length bounds, algebraic sharpness witnesses, GECP/CPQR counterexamples, pivot assessment criteria, and theoretical application bounds in Sections 1–8 and Appendix A are formalized:

- **Section 1** (`Defs.lean`, `Factorizations.lean`): rank-revealing approximations (`IsRankRevealerApprox`, `eq:GoodLeadingSV`–`eq:GoodTrailingSV`), Eckart–Young trivial lower bound (`eq:EckartYoung`), optimality of truncated SVD (`μ = 1`), partial QR (`eq.rankkQR`, `def:InterpolativeBoundsQR`) and partial LU (`eq.rankkLU`, `eq.approxLU`, `def:InterpolativeBoundsGE`) with unconditional existence.
- **Section 2** (`VolumeGraph.lean`, `PathLengths.lean`): matrix volume (`def:volume`), local and near-local maximum volume submatrices (`dfn:maxvolgeneral`, `eq:NearLocalMaxVol`), the volume submatrix graph (`volumeSubmatrixGraph`), exact vertex count and degree, the `4 × 4` two-local-maxima witness (`example.simplemat`), and finite termination of greedy volume-improving algorithms (`alg:localMaxVol`, `alg:NearLocalMaxVol`).
- **Section 3 & Appendix A** (`SchurAndSwap.lean`, `MiranianGu.lean`, `GaussianElimination.lean`, `GESharpness.lean`): residual Schur-complement singular values (`eq:schurcomplement`), rank-two determinant/volume swap ratio (`eq.volinterpreiterate`), GE interpolative bounds (`eq:InterpolativeBounds`), GE sufficiency with `μ = 1 + 5 k √(mn)` (`thm.sufficientLU`), and the sharpness family `geSharpMat` (`ex:sharpness`, `sec:AppendixSharpness`).
- **Section 4** (`QRFactorization.lean`, `QRSharpness.lean`): partial Cholesky connection (`eq:PartialCholesky`), Gram-matrix local max-volume transfer, single-column QR swap ratio (`eq:UpdateQR`), QR sufficiency with `μ = √(1 + 5 k n)` (`thm.sufficientQR`), and the `(k + 1) × n` sharpness family `qrSharpMat` (`§4.1`).
- **Section 5** (`GECPStructure.lean`, `GECPLDU.lean`, `GreedyPivoting.lean`, `GECPComplexity.lean`, `PathLengths.lean`, `GaussianElimination.lean`, `QRFactorization.lean`): complete-pivoting predicates `IsGECPPivot` and `IsCPQRPivot`, LDU and Faddeev–Faddeeva Frobenius bounds (`eq.interpbdrightcomplete`), GECP growth factor `gecpGrowth` (`ρ_p ≤ 2^(p-1)`), repaired GECP/CPQR volume lower bounds (`lem:GECPvolume`, `§5.2`) and path-length bounds (`§5.1.2`, `§5.2`), explicit literal counterexamples (`gecp_volume_literal_counterexample`, `cpqr_volume_literal_counterexample`), repaired GECP operation count (`§5.1.1`), and near-local max-volume sufficiency (`thm.sufficientLUnear`, `thm.sufficientQRnear`).
- **Section 6** (`NecessaryConditions.lean`, `NecessarySharpness.lean`): GE and QR necessity theorems (`thm.necessaryLU`, `cor:GEfinal`, `thm.necessaryQR2`, `cor:QRfinal`) and the two sharpness witnesses `ex:FirstOne` and `ex:AnotherOne`.
- **Section 7** (`VolumeGraph.lean`, `Assessment.lean`): pivot volume metric `pivotVolumeMetric` (`eq:metric`), a posteriori assessment (`assessment_ge`, `assessment_qr`) and converse large-metric obstructions, Kahan matrices (`eq.kahanmat`), unpivoted CPQR/GECP certificates, exponential metric lower bounds (`eq:BoundonFB`), and singular-value interlacing (`§7.2` Remark).
- **Section 8** (`Applications.lean`): pseudoskeleton approximation equivalence and rank-revealing guarantees plus Runge-like (`eq:RungeLikeFunctions`) and Wendland RBF (`eq:WendlandFunctions`) kernels (`§8.1`), QDEIM error analysis (`eqn:srrqr_bound_qdeim`, `§8.2`), and SCDM Orthogonal Procrustes uniqueness and singular-value lower/upper bounds (`§8.3`).

Empirical/floating-point benchmark experiments and plots on random Gaussian, Airy, discretized PDE, alkane, and water test matrices (`fig:pathlengths`, `fig:LUexperiments`, `fig:LUexperimentsmetric`, `fig:SkeletonAiry`, `fig:Skeleton`, `fig:QDEIM`, `fig:alkane`, and empirical complexity summaries in `Tab:RRLU` / `Tab:RRQR`) lie outside the scope of the formal theorem list; statement discrepancies found in the compiled preprint are documented with compiling witnesses and amended theorems in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Source Reference (`sufficient_necessary_maxvol.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| `§1.1`, `eq:EckartYoung`, `eq:GoodLeadingSV`–`eq:GoodTrailingSV` | `IsRankRevealerApprox`, `trailing_sv_lower_bound_of_rank_le` | `Defs.lean` |
| `§1.2.1` | `isRankRevealerApprox_truncatedSVD` | `Defs.lean` |
| `§1.2.2`, `eq.rankkQR`, `def:InterpolativeBoundsQR` | `PartialQR`, `InterpolativeBoundsQR`, `exists_partialQR_of_rank_cols` | `Factorizations.lean` |
| `§1.2.3`, `eq.rankkLU`, `eq.approxLU`, `def:InterpolativeBoundsGE` | `PartialLU`, `PartialLU.blockLU_eq`, `PartialLU.approx_eq_lowRank`, `InterpolativeBoundsGE`, `exists_partialLU_of_isUnit_submatrix` | `Factorizations.lean` |
| `§2`, `def:volume`, `dfn:maxvolgeneral` | `Matrix.matrixVolume` (`PaperLib`), `IsLocalMaxVolSubmatrix`, `isLocalMaxVolSubmatrix_iff` | `VolumeGraph.lean` |
| `§2.1`, `example.simplemat` | `volumeSubmatrixGraph`, `volumeSubmatrixGraph_card`, `volumeSubmatrixGraph_degree`, `simpleMat_localMaxVol_witness` | `VolumeGraph.lean` |
| `§2.2`, `alg:localMaxVol`, `alg:NearLocalMaxVol` | `IsVolumeImprovingStep`, `exists_localMaxVol_path`, `exists_nearLocalMaxVol_path` | `PathLengths.lean` |
| `§3`, `eq:schurcomplement` | `schurComplement_sv_eq_sub_approx`, `l2OpNorm_sub_approx_eq_schur` | `SchurAndSwap.lean` |
| `§3`, `eq:InterpolativeBounds` | `interpolativeBoundsGE_of_isNearLocalMaxVol`, `interpolativeBoundsGE_of_isLocalMaxVol` | `SchurAndSwap.lean` |
| `§3.1`, `eq.volinterpreiterate` | `vol_swap_row_col_ratio_eq` | `SchurAndSwap.lean` |
| `§3.1`, `eq:FirstInequality`–`eq:eq2`, `thm.sufficientLU` | `miranianGu_leading_sv_le`, `miranianGu_trailing_sv_le`, `sufficientLU` | `MiranianGu.lean`, `GaussianElimination.lean` |
| `§3.1`, `ex:sharpness`, `sec:AppendixSharpness` | `geSharpMat`, `geSharpMat_leading_factor`, `geSharpMat_diag_swap_vol_ratio_eq_one`, `ge_sharpness_witness` | `GESharpness.lean` |
| `§4`, `eq:PartialCholesky`, `eq:UpdateQR`, `thm.sufficientQR` | `PartialQR.partialCholesky_eq`, `isLocalMaxVol_gram_of_cols`, `vol_swap_col_ratio_qr_eq`, `sufficientQR` | `QRFactorization.lean` |
| `§4.1` sharpness example | `qrSharpMat`, `qr_sharpness_witness` | `QRSharpness.lean` |
| `§5`, `eq:NearLocalMaxVol` | `IsNearLocalMaxVolSubmatrix`, `isNearLocalMaxVolSubmatrix_iff_adj` | `VolumeGraph.lean` |
| `§5.1`, `eq.interpbdrightcomplete`, `lem:GECPvolume` | `IsGECPPivot`, `schur_step_eq`, `partialLU_gecp_ldu_bounds`, `gecpGrowth`, `gecp_volume_lower_bound_repaired`, `gecp_volume_literal_counterexample` | `GECPStructure.lean`, `GECPLDU.lean`, `GreedyPivoting.lean`, `GECPComplexity.lean` |
| `§5.1.1` flop count | `gecp_flop_sum_closed_form`, `gecp_flop_count_le_formula`, `gecp_flop_count_literal_one_sixth_ne` | `GECPComplexity.lean` |
| `§5.1.2` GE path lengths | `gecp_nearMaxVol_pathLength_le` | `PathLengths.lean` |
| `§5.1.3`, `thm.sufficientLUnear`, `eq:FirstInequalitynear`, `eq:eq2near` | `sufficientLUnear` | `GaussianElimination.lean` |
| `§5.2` CPQR bounds & path lengths | `IsCPQRPivot`, `cpqr_volume_lower_bound_repaired`, `cpqr_volume_literal_counterexample`, `columnGraph_degree_eq`, `cpqr_nearMaxVol_pathLength_le` | `GECPComplexity.lean`, `PathLengths.lean` |
| `§5.2`, `thm.sufficientQRnear` | `sufficientQRnear` | `QRFactorization.lean` |
| `§6.1`, `thm.necessaryLU`, `cor:GEfinal` | `necessaryLU`, `necessaryLU_rankRevealer` | `NecessaryConditions.lean` |
| `§6.1`, `ex:FirstOne`, `ex:AnotherOne` | `necessaryLU_mu_sharp_witness`, `necessaryLU_nu_sharp_witness` | `NecessarySharpness.lean` |
| `§6.2`, `thm.necessaryQR2`, `cor:QRfinal` | `necessaryQR`, `necessaryQR_rankRevealer` | `NecessaryConditions.lean` |
| `§7`, `eq:metric` | `pivotVolumeMetric`, `assessment_ge`, `assessment_qr`, `not_rankRevealer_or_large_interp_{ge,qr}_of_metric` | `VolumeGraph.lean`, `Assessment.lean` |
| `§7.1`–`§7.2`, `eq.kahanmat`, `eq:BoundonFB`, `§7.2` Remark | `kahanMat`, `kahanMat_partialQR`, `kahanMat_transpose_mul_partialLU`, `kahanMat_cpqr_metric_ge`, `kahanMat_gecp_metric_ge`, `kahanMat_singularValue_interlace_remark` | `Assessment.lean` |
| `§8.1`, `eq:RungeLikeFunctions`, `eq:WendlandFunctions` | `pseudoskeletonApprox_eq_partialLU_approx`, `pseudoskeletonApprox_rankRevealer`, `rungeLikeKernel`, `wendlandRBF` | `Applications.lean` |
| `§8.2`, `eqn:srrqr_bound_qdeim` | `qdeimApprox`, `qdeim_error_bound_of_deim`, `srrqr_qdeim_inv_bound`, `qdeim_nearLocalMaxVol_error_bound` | `Applications.lean` |
| `§8.3`, `sec:QCapplication` | `scdmProcrustesObj`, `scdm_procrustes_isLeast`, `scdm_procrustes_unique_of_det_ne_zero`, `scdm_partialQR_properties` | `Applications.lean` |

## Module Breakdown

All 18 Lean modules sit under `Papers/arxiv_2405_04330/` (built via `globs = ["Papers.arxiv_2405_04330.+"]`), building on canonical upstream carriers in `Mathlib`, `TauCeti`, and `PaperLib` (`PaperLib.NumericalAnalysis.LinearAlgebra.MatrixVolume`, `PaperLib.Analysis.Matrix.{OperatorNormFrobenius,OrthogonalProcrustes}`, `PaperLib.LinearAlgebra.Matrix.SubmatrixCramer`, `PaperLib.NumericalAnalysis.ModelReduction.Deim`, and related modules):

| File | Mathematical Role |
|:--- |:--- |
| `Defs.lean` | `l2OpNorm`/`frobNorm` bridges, block helpers, `IsRankRevealerApprox`, truncated SVD optimality |
| `Factorizations.lean` | `PartialQR`, `PartialLU`, interpolative bounds, and unconditional existence theorems |
| `VolumeGraph.lean` | `volumeSubmatrixGraph`, `IsNearLocalMaxVolSubmatrix`, `IsLocalMaxVolSubmatrix`, `pivotVolumeMetric`, `simpleMat` |
| `SchurAndSwap.lean` | Schur-complement residual singular values, GE swap ratio `eq.volinterpreiterate`, GE interpolative bounds |
| `MiranianGu.lean` | Shared Miranian–Gu block-Schur leading and trailing singular-value inequalities |
| `GaussianElimination.lean` | GE sufficiency theorems `sufficientLUnear` and `sufficientLU` |
| `GESharpness.lean` | `geSharpMat` local maximum volume sharpness construction (`ex:sharpness`, Appendix A) |
| `QRFactorization.lean` | Partial Cholesky transfer, `vol_swap_col_ratio_qr_eq`, QR interpolative bounds, `sufficientQRnear`, `sufficientQR` |
| `QRSharpness.lean` | `(k + 1) × n` QR sharpness matrix `qrSharpMat` (`Aᵀ A = geSharpMat`) and witness |
| `GECPStructure.lean` | `IsGECPPivot` predicate, prefix factorizations, and Schur-complement step recurrence |
| `GECPLDU.lean` | GECP LDU bounds and Faddeev–Faddeeva Frobenius bounds |
| `GreedyPivoting.lean` | GECP growth factor `gecpGrowth` (`1 ≤ ρ_p ≤ 2^(p-1)`) and repaired `gecp_volume_lower_bound_repaired` |
| `GECPComplexity.lean` | Literal `lem:GECPvolume` counterexample, GECP flop count, `IsCPQRPivot`, repaired CPQR bound & counterexample |
| `NecessaryConditions.lean` | GE and QR necessity theorems (`necessaryLU`, `necessaryLU_rankRevealer`, `necessaryQR`, `necessaryQR_rankRevealer`) |
| `NecessarySharpness.lean` | GE necessity sharpness witnesses (`ex:FirstOne` and `ex:AnotherOne`) |
| `PathLengths.lean` | Volume-improving path termination and GECP/CPQR path-length upper bounds |
| `Assessment.lean` | A posteriori pivot metric assessment, large-metric obstructions, Kahan matrices, and interlacing |
| `Applications.lean` | Pseudoskeleton kernels, QDEIM error bounds, and SCDM Orthogonal Procrustes guarantees |
