# Eigenvalue Decomposition of Normal Matrices by the Skew-Symmetric Part (`arXiv:2410.12421v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Simon Mataigne and Kyle A. Gallivan, *The eigenvalue decomposition of normal matrices by the skew-symmetric part* (`ELA9957.tex`, `arXiv:2410.12421v1`).

## Source & Attribution

- **Title**: *The eigenvalue decomposition of normal matrices by the skew-symmetric part*
- **Author(s)**: Simon Mataigne, Kyle A. Gallivan
- **Copyright**: Copyright © 2026 Simon Mataigne, Kyle A. Gallivan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12421 (`arXiv:2410.12421v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Real normal Schur block decompositions and characteristic polynomial / root factorizations live in `PaperLib/Analysis/Matrix/RealNormalSchur.lean`, building on `Mathlib` orthogonal/unitary groups and spectrum (`Mathlib.Analysis.Matrix.Spectrum`, `Mathlib.LinearAlgebra.UnitaryGroup`), `TauCeti` symplectic/Frobenius/Hoffman–Wielandt/matrix-exponential infrastructure, and `PaperLib` compact SVD, orthogonal Procrustes, Householder thin QR, bidiagonalization, Krylov subspaces, and rank/determinant modules.
- **Mathematical coverage & empirical sections**: All definitions, structural lemmas, theorems, corollaries, exact algorithms (`alg:schur_decomposition`, `alg:symplectic_lanczos`), step-by-step stability invariants (`alg:schur_decomposition_floating`, `§4.1–§4.5`, Appendix C), complexity analysis and low-rank remark (`§6.1–§6.3`, `rem:low_rank`), and Riemannian barycenter / Karcher mean gradient-step results (`§7`, `eq:karcher_mean`, `eq:gradient_step`) from `ELA9957.tex` are formalized. Sections reporting Julia/LAPACK floating-point runtime benchmarks and Monte Carlo accuracy tables/plots (`§5` `tab:accuracy`/`fig:evolution_accuracy`, `§6` `fig:benchmark`/`fig:alpha_figure`/`fig:worst_benchmark`, `§7` `tab:karcher`) and prose remarks (`§8`) carry no formal mathematical claims; the mathematical claims referenced in those sections are proved in the modules below.
- **Verified source discrepancies**: Documented with formal counterexamples and repaired theorems in [Formalization Notes](#formalization-notes) (`lem:Invariance_lambda`, `eq:structure_M`, `cor:generalized_accuracy`, `thm:accuracy_repeated`, and minor typos in `thm:accuracy_real` / `eq:best_cost`).

## Module Map

| Module | Sections / Labels | Key Declarations |
| :--- | :--- | :--- |
| [`PaperLib/Analysis/Matrix/RealNormalSchur.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/RealNormalSchur.lean) | Canonical real normal Schur decomposition (Horn & Johnson Thm. 2.5.8) | `Matrix.realNormalSchurBlock`, `Matrix.realNormalSchurBlock_charpoly`, `Matrix.exists_mem_orthogonalGroup_realNormalSchurBlock` |
| [`Papers/arxiv_2410_12421.lean`](Papers/arxiv_2410_12421/) | Paper root export | Re-exports all 14 `Papers.arxiv_2410_12421` modules |
| [`Defs.lean`](Papers/arxiv_2410_12421/Defs.lean) | `§2`, Appendix A (`eq:RSDtoEVD`, `def:oic`, `lem:Invariance_lambda`, `lem:invariance_Im`, `lem:ortho_measures`, `prop:even_odd_T`) | `planarRotScaleBlock_eq_evd`, `invarianceGroup`, `invarianceGroup_signed_diag_counterexample`, `mem_invarianceGroup_skewDiagBlock_iff`, `mem_invarianceGroup_symplecticJ_iff`, `distToOrthogonal`, `evenOddPerm_conj_skewTridiagonal` |
| [`SkewHamiltonian.lean`](Papers/arxiv_2410_12421/SkewHamiltonian.lean) | Appendix B (`lem:symplectic_vectors`, `eq:even_multiplicity`) | `IsSymmSkewHamiltonian`, `isSymmSkewHamiltonian_iff_exists_mem_symplecticGroup_evd`, `IsSymmSkewHamiltonian.exists_charpoly_eq_sq`, `IsSymmSkewHamiltonian.even_roots_count_and_two_le` |
| [`SymplecticLanczos.lean`](Papers/arxiv_2410_12421/SymplecticLanczos.lean) | Appendix B (`eq:symplectic_orthogonality`, `eq:biorthogonality`, `alg:symplectic_lanczos`, `thm:symplectic_tridiag`) | `krylovCols`, `symplecticPairCols`, `IsSymmSkewHamiltonian.krylov_symplectic_orthogonality`, `exists_orthoSymplectic_lanczos_tridiag`, `exists_orthoSymplectic_evd_of_block_tridiag`, `exists_symmSkewHamiltonian_lanczos_witness_fin_two` |
| [`InvariantSubspaces.lean`](Papers/arxiv_2410_12421/InvariantSubspaces.lean) | `§3.1–§3.2` (`eq:tridiagonalization`, `eq:skew_schur1`, `eq:skew_schur2`, `lem:nullspace`, `eq:structure_M`, `lem:eigenspace_identified`) | `exists_skew_schur_via_tridiagonal_and_bidiagonal`, `skewPart_mul_eq_zero_of_mul_diagonal`, `block_structure_of_skewPart_mul_eq`, `exists_mem_orthogonalGroup_mul_of_skewPart_mul_subset` |
| [`DistinctAndRepeatedSubspaces.lean`](Papers/arxiv_2410_12421/DistinctAndRepeatedSubspaces.lean) | `§3.3–§3.5` (`thm:distinct_singular_values`, `fig:venn_diagram`, `thm:equal_singular_values`, `eq:subproblem_of_multiplicity`, `thm:real_eigenvalues`) | `rsd_of_skewPart_mul_distinct_full`, `invarianceGroup_smul_symplecticJ_subset_const_diag`, `exists_symmSkewHamiltonian_of_skewPart_mul_const_symplectic`, `solve_multiplicity_subproblem_of_lanczos_tridiag`, `mul_symm_of_skewPart_mul_eq_zero` |
| [`NormalSchurAssembly.lean`](Papers/arxiv_2410_12421/NormalSchurAssembly.lean) | `§3.6` (`alg:schur_decomposition`) | `threeBlockOrthoTransform`, `rsd_from_skewPart_and_block_structure`, `alg_schur_decomposition` |
| [`SymmetricPartDrawbacks.lean`](Papers/arxiv_2410_12421/SymmetricPartDrawbacks.lean) | `§3.7` (Drawbacks 1–4) | `symPart_charpoly_of_realNormalSchur`, `symPart_multiplicity_one_is_real_eigenvector`, `symPart_drawback_witness_fin4`, `invarianceGroup_planarRotScaleBlock_ssubset_symPart` |
| [`SensitivityAndClusters.lean`](Papers/arxiv_2410_12421/SensitivityAndClusters.lean) | `§3.8`, `§4` (`sec:sensitivity`, `def:cluster`) | `matrixCos`, `matrixSin`, `sensitivityMatrix`, `l2_opNorm_skewPart_sensitivityMatrix_sub_zero`, `clusterImagMultiset`, `IsDeltaCluster`, `isDeltaCluster_singleton_of_skewSchur` |
| [`FrobeniusEstimates.lean`](Papers/arxiv_2410_12421/FrobeniusEstimates.lean) | Shared `§4.1–§4.5` Frobenius/Stiefel/Procrustes/Sylvester/Hoffman–Wielandt helpers | `svd_procrustes_sub_one_le`, `two_by_two_skew_sylvester_sq`, `two_by_one_skew_sylvester_sq`, `frobenius_norm_skewDiagBlock_sub_le` |
| [`StepsOneToFour.lean`](Papers/arxiv_2410_12421/StepsOneToFour.lean) | `§4.1` (`eq:skew_computation`, `eq:matrix_accuracy`, `eq:matrix_set`, `eq:backward_stability`, `eq:stable_skew_EVP`) | `skewPart_entry_relError_le`, `frobenius_norm_skewPart_sub_div_le`, `exp_skewTransposeBlock_mem_orthogonalGroup`, `distToOrthogonal_step4_le`, `step4_skew_residual_norm_le` |
| [`StabilityDistinct.lean`](Papers/arxiv_2410_12421/StabilityDistinct.lean) | `§4.2` (`lem:approx_backward`, `thm:accuracy`, `eq:final_result`, `eq:tangent`, `cor:generalized_accuracy`) | `approx_backward_skew_rsd`, `distinctImagGapConst`, `accuracy_distinct_imag`, `distinctImagGapConst_orthogonal_eq_tan`, `generalized_accuracy_distinct_imag`, `generalized_accuracy_of_perturbed_skew` |
| [`StabilityRepeated.lean`](Papers/arxiv_2410_12421/StabilityRepeated.lean) | `§4.3` (`thm:accuracy_repeated`, `eq:master_equation`, `eq:slave1`–`eq:slave3`) | `accuracy_repeated_svd_choice_counterexample`, `accuracy_repeated_of_commute`, `accuracy_repeated_const_realPart`, `accuracy_repeated_svd_repair`, `sInf_accuracy_repeated_le` |
| [`StabilityRealAndSteps.lean`](Papers/arxiv_2410_12421/StabilityRealAndSteps.lean) | `§4.4–§4.5`, Appendix C (`thm:accuracy_real`, `app:theorem_proof`, Steps 5–8) | `accuracy_real_zero_complex`, `accuracy_real`, `sInf_accuracy_real_le`, `step5_cluster_residual_bound`, `step6_rayleigh_of_sqrt_eps`, `step7_real_eigenspace_residual`, `step8_orthogonal_combined_residual_le` |
| [`ComplexityAndKarcher.lean`](Papers/arxiv_2410_12421/ComplexityAndKarcher.lean) | `§6.1–§6.3` (`eq:best_cost`, `eq:cost_alpha`, `eq:alpha_polynomial`, `rem:low_rank`, `eq:worst_cost`), `§7` (`eq:karcher_mean`, `eq:gradient_step`) | `best_case_flop_count`, `tendsto_best_case_flop_ratio`, `alphaCostPoly_alphaOptimal_le`, `worst_case_flop_count`, `card_subdiagSupport_skewPart_tridiag_le`, `karcherObjective`, `karcher_gradient_step_of_orthogonalSchur` |

## Verification

```bash
lake build 'PaperLib.Analysis.Matrix.RealNormalSchur'
lake exe runLinter --no-build 'PaperLib.Analysis.Matrix.RealNormalSchur'
lake exe module-system 'Papers.arxiv_2410_12421' 'PaperLib.Analysis.Matrix.RealNormalSchur'
lake exe axioms --module 'Papers.arxiv_2410_12421'
lake exe axioms --module 'PaperLib.Analysis.Matrix.RealNormalSchur'
```

## Formalization Notes

Source: Simon Mataigne and Kyle A. Gallivan, *The eigenvalue decomposition of normal matrices by the skew-symmetric part* (`ELA9957.tex`, `arXiv:2410.12421v1`, CC BY 4.0).

All declarations below are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2410_12421`.

---

### 1. `lem:Invariance_lambda` (`ELA9957.tex:1455–1528`, `eq:invariance_sigma`)

- **Statement discrepancy**: The literal statement of `lem:Invariance_lambda` assumes only that the diagonal entries of $\Sigma \in \mathbb{R}^{p \times p}$ are nonzero and pairwise distinct ($\sigma_i \neq \sigma_j$ for $i \neq j$), whereas the invariance characterization
  $$Q \in \mathrm{ig}\!\left(\begin{bmatrix}0 & -\Sigma \\ \Sigma & 0\end{bmatrix}\right) \iff Q = \begin{bmatrix}\cos(\Phi) & -\sin(\Phi) \\ \sin(\Phi) & \cos(\Phi)\end{bmatrix}$$
  requires pairwise distinct *absolute values* ($|\sigma_i| \neq |\sigma_j|$ for $i \neq j$). In the proof (`ELA9957.tex:1514–1516`), the squared Sylvester equations $Q_{31}\Sigma^2 = \sigma^2 Q_{31}$ and $Q_{32}\Sigma^2 = \sigma^2 Q_{32}$ force $Q_3 = 0$ only when $\sigma^2 \neq \Sigma_{ii}^2$, i.e., $|\sigma| \neq |\Sigma_{ii}|$.
- **Counterexample (`Papers.arxiv_2410_12421.invarianceGroup_signed_diag_counterexample`, `Defs.lean`)**: For $p = 2$ and $\Sigma = \mathrm{diag}(1, -1)$ (nonzero and injective), the orthogonal block matrix
  $$Q = \begin{bmatrix} A & 0 \\ 0 & -A \end{bmatrix}, \quad A = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$$
  lies in $\mathrm{ig}(\mathrm{skewDiagBlock}\,[1, -1])$ yet is not of the form $\mathrm{rotDiagBlock}\,\Phi$.
- **Sharp repair (`Papers.arxiv_2410_12421.mem_invarianceGroup_skewDiagBlock_iff`, `Defs.lean`)**: Replacing `Function.Injective σ` with `Function.Injective (fun i ↦ |σ i|)` recovers the exact equivalence.

### 2. `eq:structure_M` (`ELA9957.tex:423–431`)

- **Typographical discrepancy**: Equation `eq:structure_M` (`ELA9957.tex:427`) prints $R_b$ in the $(3,3)$ block of $R = \widehat{Q}^\top Q$, whereas $R_d$ is intended (matching the accompanying text $[R_a\ R_b;\ R_c\ R_d] \in \mathrm{O}(2p)$ at `ELA9957.tex:430`).
- **Resolution (`Papers.arxiv_2410_12421.block_structure_of_skewPart_mul_eq`, `InvariantSubspaces.lean`)**: Formalized with the intended `Rd` block in the $(3,3)$ position.

### 3. `cor:generalized_accuracy` (`ELA9957.tex:1083–1099`)

- **Proof discrepancy**: In the second inequality (`ELA9957.tex:1095–1097`), the proof writes
  $$\|\Omega \widehat{Q}_* - \widehat{Q}_* \mathrm{skew}(S)\|_\mathrm{F} \le \|\widehat{\Omega}(\widehat{Q}_* - \widehat{Q}) - (\widehat{Q}_* - \widehat{Q})\mathrm{skew}(S)\|_\mathrm{F} + \|\widehat{\Omega}\widehat{Q} - \widehat{Q}\mathrm{skew}(S)\|_\mathrm{F},$$
  substituting the perturbed skew-symmetric matrix $\widehat{\Omega}$ for $\Omega = \mathrm{skew}(A)$ without accounting for $\|\Omega - \widehat{\Omega}\|_\mathrm{F}$ in the triangle inequality, and then bounds the operator factor using $\|\Omega\|_\mathrm{F}$ (`ELA9957.tex:1096`). (Moreover, the hypotheses of `thm:accuracy` referenced by `cor:generalized_accuracy` use $\Omega$, whereas `ELA9957.tex:1012–1013` considers $\widehat{\Omega}$.)
- **Resolution (`StabilityDistinct.lean`)**:
  - `Papers.arxiv_2410_12421.generalized_accuracy_distinct_imag` proves the literal bound $(2\kappa + \tau)\varepsilon_\mathrm{m}\|A\|_\mathrm{F}$ when the residual hypothesis uses $\Omega = \mathrm{skewPart}\,A$.
  - `Papers.arxiv_2410_12421.generalized_accuracy_of_perturbed_skew` proves the exact perturbed-$\widehat{\Omega}$ bound adding the missing $(1 + \kappa\varepsilon_\mathrm{m})\|\mathrm{skewPart}\,A - \widehat{\Omega}\|_\mathrm{F}$ term.

### 4. `thm:accuracy_repeated` (`ELA9957.tex:1117–1184`)

- **Statement and proof discrepancy**: In `ELA9957.tex:1151`, the inequality
  $$\|A \widehat{V} R - \widehat{V} R \widetilde{S}_{2m}\|_\mathrm{F} \le \|\mathrm{sym}(S) X R - X R\,\mathrm{sym}(\widetilde{S}_{2m})\|_\mathrm{F} + \|E\|_\mathrm{F}$$
  omits the commutator contribution $X(\mathrm{skew}(\widetilde{S}_{2m}) R - R\,\mathrm{skew}(\widetilde{S}_{2m}))$ arising from
  $$\mathrm{skew}(S) X R - X R\,\mathrm{skew}(\widetilde{S}_{2m}) = \widetilde{E} R + X\big(\mathrm{skew}(\widetilde{S}_{2m}) R - R\,\mathrm{skew}(\widetilde{S}_{2m})\big).$$
  An arbitrary $R \in \mathrm{O}(2m)$—in particular, the SVD Procrustes choice $R_0 = V_X U_X^\top$ selected at `ELA9957.tex:1179`—need not commute with $\mathrm{skew}(\widetilde{S}_{2m}) = \sigma J_{2m}$. Consequently, both line `1151` and the `thm:accuracy_repeated` bound evaluated at $R_0$ fail in general.
- **Counterexample (`Papers.arxiv_2410_12421.accuracy_repeated_svd_choice_counterexample`, `StabilityRepeated.lean`)**: For $p = 2$, $k = 1$, $m = 1$, $\lambda = [10, 1]$, $\theta = [\pi/2, \pi/2]$ (giving $a = 0$, so $M_{\mathcal{I},\mathcal{J}} = M_{\mathcal{J},\mathcal{J}} = 0$), $\sigma = 1$, $X_{\mathcal{I},\mathcal{J}} = \frac{3}{5} I_2$, and $X_{\mathcal{J},\mathcal{J}} = \mathrm{diag}(\frac{4}{5}, -\frac{4}{5})$, the SVD Procrustes choice $R_0 = V_X U_X^\top = \mathrm{diag}(1, -1) \in \mathrm{O}(2)$ satisfies $\|X_{\mathcal{J},\mathcal{J}} R_0 - I_2\|_\mathrm{F} \le \|X_{\mathcal{I},\mathcal{J}}\|_\mathrm{F}^2$, yet
  $$\|E\|_\mathrm{F} = \sqrt{\tfrac{1586}{25}} < \sqrt{\tfrac{2178}{25}} = \|S \widehat{V} R_0 - \widehat{V} R_0 S_{\mathcal{J}}\|_\mathrm{F},$$
  refuting both `ELA9957.tex:1151` and the literal `thm:accuracy_repeated` inequality at $R_0$.
- **Resolution (`StabilityRepeated.lean`)**:
  - Exact literal special cases: `accuracy_repeated_empty_I` ($k = 0$), `accuracy_repeated_of_commute` (when $R$ commutes with $J_{2m}$), and `accuracy_repeated_const_realPart` (constant $\mathcal{J}$-block real parts, in particular $m \le 1$, attained at $R = I_{2m}$).
  - Sharp general SVD Procrustes repair (`accuracy_repeated_svd_repair`, `sInf_accuracy_repeated_le`): proves existence of $R \in \mathrm{O}(2m)$ (and the $\min_{R \in \mathrm{O}(2m)}$ bound) satisfying
    $$\|A(\widehat{V}R) - (\widehat{V}R)S_{\mathcal{J}}\|_\mathrm{F} \le \mathrm{err}\left(1 + \frac{M_{\mathcal{I},\mathcal{J}}}{\mathrm{sep}} + \frac{\mathrm{err}\,(M_{\mathcal{J},\mathcal{J}} + 2\sigma)}{\mathrm{sep}^2} + \frac{\mathrm{err}}{2\,\mathrm{sep}} + \frac{2\sigma\,\mathrm{err}^2}{\mathrm{sep}^3}\right),$$
    where $\mathrm{err} = \tau\varepsilon_\mathrm{m}\|A\|_\mathrm{F}$ and $\mathrm{sep} = \min_{i \in \mathcal{I}} |\lambda_i s_i - \sigma|$.

### 5. Minor Typographical Notes (`thm:accuracy_real` and `§6.1` `eq:best_cost`)

- **`thm:accuracy_real` (`ELA9957.tex:1190–1195`, `app:theorem_proof` `1818–1837`)**: Line `1191` writes $\Omega\widehat{V} = \widehat{E}$ before bounding $\|E\|_\mathrm{F}$ (`L1818` writes $E$); line `1192` prints $\min_{\breve{R}\in\mathrm{O}(2m)}$ as a typo for $\mathrm{O}(r)$ (Appendix C, line `1834` uses $\breve{R}\in\mathrm{O}(r)$); and line `1837` prints $X R$ for $X\breve{R}$. Because $\mathrm{skew}(\breve{\Lambda}) = 0$, every $\breve{R} \in \mathrm{O}(r)$ commutes with $\mathrm{skew}(\breve{\Lambda})$, so the corrected $\mathrm{O}(r)$ theorem holds literally (`Papers.arxiv_2410_12421.accuracy_real`, `sInf_accuracy_real_le` in `StabilityRealAndSteps.lean`).
- **`eq:best_cost` (`ELA9957.tex:1322–1325`)**: The expression $\frac{8}{3}n^3 + 4 n p^2 + 2 n^2 p$ equals $\frac{14}{3}n^3$ identically for even $n = 2p$ ($r = 0$, `best_case_flop_count`) and $\frac{14}{3}n^3 - 3n^2 + n$ for odd $n = 2p + 1$ ($r = 1$, `best_case_flop_count_odd`), matching the paper's asymptotic statement $\sim \frac{14}{3}n^3$ (`tendsto_best_case_flop_ratio` in `ComplexityAndKarcher.lean`).
