# Eigenvectors in terms of reduced complements of minor determinants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. I. Krivoruchenko, *Eigenvectors in terms of reduced complements of minor determinants* (`arXiv:2406.16340v1`).

## Source & Attribution

- **Title**: *Eigenvectors in terms of reduced complements of minor determinants*
- **Author(s)**: M. I. Krivoruchenko
- **Copyright**: Copyright © 2024 M. I. Krivoruchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16340 (`arXiv:2406.16340v1`); arXiv math-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable compiled definitions, constructions, lemmas, propositions, theorems, corollaries, remarks, and worked examples in `main.tex` (`arXiv:2406.16340v1`, compiled lines 1–1518 up to `\end{document}`) are formalized inside `namespace Papers.arxiv_2406_16340` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or conjectures.

Five minor statement discrepancies observed in `arXiv:2406.16340v1` are resolved with compiling counterexamples, sharp repaired statements, and all downstream proofs under [`## Formalization Notes`](#formalization-notes) below.

For Example 1 (`twoLevelChi` in [`TwoLevelSystem.lean`](Papers/arxiv_2406_16340/TwoLevelSystem.lean)), the square-root phase factors $(V_{21}^*/|V_{21}|)^{1/2}$ and $(V_{21}/|V_{21}|)^{1/2}$ require a coherent unit-modulus branch choice $u$ satisfying $u^2 = V_{12}/|V_{12}|$, whose existence for all $V_{12} \ne 0$ is proved in `Papers.arxiv_2406_16340.exists_unit_phase_sq_eq`.

## Formalization Notes

1. **Vanishing columns of $\psi(1, \lambda_{\mathfrak{d}})$ in Theorem 1 (`main.tex:373, 379–388`, `arXiv:2406.16340v1`)**:
   The text states that the Hermitian norm for $\mathfrak{b} = \mathfrak{d}$ is positive (line 373) and that each of the $n$ columns $\psi_i^j(1, \lambda_{\mathfrak{d}})$ ($i \in \Sigma_n$) can be selected as a nonzero eigenvector and normalized to unity (lines 385–387). From Eq. (3.1) (`Papers.arxiv_2406_16340.psiMat_one_eq`), however,
   $$\psi_i^j(1, \lambda_{\mathfrak{d}}) = U_{\mathfrak{d}}^j U_i^{\mathfrak{d}} \prod_{\mathfrak{c} \ne \mathfrak{d}} (\lambda_{\mathfrak{d}} - \lambda_{\mathfrak{c}}),$$
   so column $i$ vanishes identically whenever $U_{\mathfrak{d}}^i = 0$ and cannot be normalized to unit norm.
   - **Counterexample**: `Papers.arxiv_2406_16340.theorem1_vanishing_column_counterexample` (`NonDegenerateSpectrum.lean`) on $H = \mathrm{diag}(1, 2)$ at the non-degenerate eigenvalue $\lambda = 1$, where column $i = 1$ of $\psi(1, 1) = \mathrm{adj}(\mathbf{I} - H)$ vanishes identically while column $i = 0$ is `![-1, 0] ≠ 0`.
   - **Sharp repaired formulation**: `Papers.arxiv_2406_16340.theorem1_nondegenerate_eigenvectors` characterizes non-vanishing columns sharply by `U i d ≠ 0`, proves that at least one such column always exists (from $\sum_i |U_{\mathfrak{d}}^i|^2 = 1$), and restricts normalizability and pairwise proportionality up to a unit-modulus phase to columns with `U i d ≠ 0`.

2. **Full eigenspace condition in Theorem 2 (`main.tex:603–609, 641–645`, `arXiv:2406.16340v1`)**:
   Theorem 2 characterizes non-vanishing components of $\psi_{\mathfrak{b}_1\dots\mathfrak{b}_s}^{\mathfrak{a}_1\dots\mathfrak{a}_s}(s, \lambda_{\mathfrak{d}})$ in the diagonal coordinate system by requiring $(\mathfrak{a}_1, \dots, \mathfrak{a}_s)$ and $(\mathfrak{b}_1, \dots, \mathfrak{b}_s)$ to coincide up to permutation with $\mathfrak{d} \in (\mathfrak{b}_1, \dots, \mathfrak{b}_s)$. When $s = \mu_{\mathbf{H}}(\lambda_{\mathfrak{d}}) > 1$, merely containing $\mathfrak{d}$ allows another index $\mathfrak{c}$ with $\lambda_{\mathfrak{c}} = \lambda_{\mathfrak{d}}$ to fall outside $(\mathfrak{b}_1, \dots, \mathfrak{b}_s)$, introducing a zero factor $\lambda_{\mathfrak{d}} - \lambda_{\mathfrak{c}} = 0$ in Eq. (4.2).
   - **Counterexample**: `Papers.arxiv_2406_16340.theorem2_partial_index_set_counterexample` (`DegenerateSpectrum.lean`) on $H = \mathrm{diag}(1, 1, 2)$ ($n = 3$, $\mu_{\mathbf{H}}(1) = 2$) with injective tuples `j = i = ![0, 2]`, which coincide and contain `0` yet satisfy `psiTensor H 2 1 ![0, 2] ![0, 2] = 0`.
   - **Sharp repaired formulation**: `Papers.arxiv_2406_16340.theorem2_degenerate_complements` replaces $\mathfrak{d} \in (\mathfrak{b}_1, \dots, \mathfrak{b}_s)$ with injectivity of both index tuples and set equality `Set.range i = {c | hH.eigenvalues c = hH.eigenvalues d}` (matching the eigenspace index-set assumption at `main.tex:584`).

3. **Prefactor in the reduced order-one complement formulas (`main.tex:848, 867, 890`, `arXiv:2406.16340v1`)**:
   Contracting $s - 1$ index pairs in Eq. (4.2) is printed with a prefactor $(s - 1)!$ on lines 848 and 890 (Eq. (4.11)) and $(s - 1)!(p - 1)!$ in the Hermitian product on line 867. Under Definition 4 (`reducedComplement`) and Remark 1 (`main.tex:267`, Eq. (2.7)), contracting $s - r$ index pairs divides by $(s - r)!$; for $r = 1$, this factor $1 / (s - 1)!$ cancels the $(s - 1)!$ permutations of the contracted indices, giving an exact prefactor of $1$.
   - **Counterexample**: `Papers.arxiv_2406_16340.theorem3_spurious_factorial_counterexample` (`DegenerateSpectrum.lean`) on $H = \mathrm{diag}(1, 1, 1, -1)$ ($n = 4$, $\mu_{\mathbf{H}}(1) = 3$), where `psiMat H 3 1 0 0 = 2 ≠ (3 - 1)! * 2 = 4` and the squared Hermitian norm of column `0` is `4 ≠ 16`.
   - **Sharp repaired formulation**: `Papers.arxiv_2406_16340.psiMat_diagonal_eigenvalues_apply`, `Papers.arxiv_2406_16340.psiMat_eq_sum_eigenspace`, `Papers.arxiv_2406_16340.psiMat_diagonal_sum_star_mul`, `Papers.arxiv_2406_16340.sum_star_psiMat_mul_psiMat`, and `Papers.arxiv_2406_16340.theorem3_degenerate_eigenvectors` establish the exact formulas with prefactor $1$.

4. **Dirac bispinor normalization factor in Section 4.4, Example 3 (`main.tex:1168–1169`, `arXiv:2406.16340v1`)**:
   With the energy projection operator $\Pi_{\mathbf{p}} = \frac{\hat{p} + m}{2m}$ (`main.tex:1154`) and unit-norm rest spinors $u(\mathbf{0}, \pm e_z)$, $v(\mathbf{0}, \pm e_z)$, the printed factor $N_{\mathbf{p}} = \sqrt{m / (E_{\mathbf{p}} + m)}$ yields $\bar{u}u = 1/2$ and $\bar{v}v = -1/2$ rather than $\bar{u}u = -\bar{v}v = 1$.
   - **Counterexample**: `Papers.arxiv_2406_16340.diracPrintedNorm_counterexample` (`DiracEquation.lean`) at $\mathbf{p} = 0$, $m = 1$ ($E_0 = 1$), showing `diracBarInner uPrint uPrint = 2⁻¹ ≠ 1` and `diracBarInner vPrint vPrint = -2⁻¹ ≠ -1`, while the repaired factor gives `1` and `-1`.
   - **Sharp repaired formulation**: `Papers.arxiv_2406_16340.diracNormFactor` defines $N_{\mathbf{p}} = \sqrt{2m / (E_{\mathbf{p}} + m)}$, and `Papers.arxiv_2406_16340.diracSpinorU_barInner` and `Papers.arxiv_2406_16340.diracSpinorV_barInner` prove $\bar{u}(\mathbf{p}, s_1) u(\mathbf{p}, s_2) = \delta_{s_1 s_2}$ and $\bar{v}(\mathbf{p}, s_1) v(\mathbf{p}, s_2) = -\delta_{s_1 s_2}$ for all $\mathbf{p} \in \mathbb{R}^3$ and $m > 0$.

5. **Unitary diagonalizer relation $\mathbf{V} = \mathbf{U}\Phi$ in degenerate spectra (`main.tex:940–944`, `arXiv:2406.16340v1`)**:
   Immediately after Theorem 3 ($s > 1$), the text states that a unitary matrix $\mathbf{V}$ of normalized eigenvectors obtained from the reduced complements differs from $\mathbf{U}$ by right multiplication by a diagonal matrix of phase factors $\Phi = \mathrm{diag}(e^{i\phi_1}, \ldots, e^{i\phi_n})$. When eigenvalues are degenerate ($s > 1$), orthonormal bases of an $s$-dimensional eigenspace can mix by an $s \times s$ unitary transformation, so in general $\mathbf{V} = \mathbf{U}\mathbf{W}$ for an eigenspace-block-diagonal unitary $\mathbf{W}$, reducing to a diagonal phase matrix $\Phi$ when eigenvalues are pairwise distinct.
   - **Counterexample**: `Papers.arxiv_2406_16340.unitary_diag_phase_matrix_counterexample` (`DegenerateSpectrum.lean`) on $H = \mathbf{I}_2$ ($\mu_{\mathbf{H}}(1) = 2 > 1$), where $\mathbf{U} = \mathbf{I}_2$ and $\mathbf{V} = \bigl(\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\bigr)$ both diagonalize $H$ unitarily yet no diagonal matrix $\Phi$ satisfies $\mathbf{V} = \mathbf{U}\Phi$.
   - **Sharp repaired formulation**: `Papers.arxiv_2406_16340.unitary_diag_eq_mul_block_diagonal` and `Papers.arxiv_2406_16340.exists_unitary_diag_eq_mul_block_diagonal` prove $\mathbf{V} = \mathbf{U}\mathbf{W}$ for an eigenspace-block-diagonal unitary $\mathbf{W}$ in full generality, while `Papers.arxiv_2406_16340.unitary_diag_eq_mul_diagonal_of_pairwise_distinct` and `Papers.arxiv_2406_16340.exists_unitary_diag_eq_mul_diagonal_of_pairwise_distinct` recover $\mathbf{V} = \mathbf{U}\Phi$ when eigenvalues are pairwise distinct.

## Module Map

Root import module: [`Papers/arxiv_2406_16340.lean`](Papers/arxiv_2406_16340/).

| Module | Source correspondence (`main.tex`) | Main Lean declarations (`Papers.arxiv_2406_16340`) |
| :--- | :--- | :--- |
| [`KroneckerSymbol.lean`](Papers/arxiv_2406_16340/KroneckerSymbol.lean) | Sec. 2 Def. 2; App. A Defs. 5–6, Remarks 5–7, Thm. 5, Cor. 3 | `leviCivita`, `genKronecker`, `antisymmetrize`, `minorDet`, `sum_genKronecker_append`, `generalized_cauchy_binet`, `cauchy_binet` |
| [`ReducedComplement.lean`](Papers/arxiv_2406_16340/ReducedComplement.lean) | Sec. 2 Defs. 1 & 4, Remark 1; App. B L1374–1379 | `reducedComplement`, `sum_reducedComplement_append`, `reducedComplement_zero_eq_principalMinorSum`, `reducedComplement_one_eq_faddeevMatrix`, `reducedComplement_one_one_eq_adjugate`, `reducedComplement_diagonal`, `reducedComplement_conj_unit` |
| [`ContractionIdentities.lean`](Papers/arxiv_2406_16340/ContractionIdentities.lean) | Sec. 4.2 Lemma 1, Cor. 1, Remarks 2–4 | `sum_mul_reducedComplement_eq_sum_minorDet`, `sum_mul_reducedComplement_eq_sum_reducedComplement_pred`, `sum_minorDet_mul_reducedComplement`, `reducedComplement_eq_minorDet_inv_mul_det`, `minorDet_eq_zero_of_rank_lt`, `sum_mul_reducedComplement_one_eq_zero_of_rank_le` |
| [`TraceIdentities.lean`](Papers/arxiv_2406_16340/TraceIdentities.lean) | Sec. 4.4 Thm. 4, Cor. 2, Ex. 2; App. B Thm. 6, Cor. 4, Ex. 4 | `partitionsSet`, `traceBellArg`, `principalMinorSum_eq_completeBellPoly`, `principalMinorSum_eq_sum_partitions`, `reducedComplement_one_eq_completeBellPoly`, `reducedComplement_one_eq_sum_partitions`, `adjugate_eq_completeBellPoly` |
| [`NonDegenerateSpectrum.lean`](Papers/arxiv_2406_16340/NonDegenerateSpectrum.lean) | Sec. 3 L313–388, Thm. 1 | `charMat`, `algMult`, `psiTensor`, `psiMat`, `adjugate_rank_le_one_of_det_eq_zero`, `psiMat_one_rank_eq_one`, `psiMat_one_eq`, `sum_star_psiMat_one_mul_psiMat_one`, `theorem1_nondegenerate_eigenvectors`, `theorem1_vanishing_column_counterexample` |
| [`TwoLevelSystem.lean`](Papers/arxiv_2406_16340/TwoLevelSystem.lean) | Sec. 3 Ex. 1 Parts (a) & (b), L393–553 | `twoLevelPauliHam`, `twoLevelProj`, `twoLevelHam`, `twoLevelChi`, `exists_unit_phase_sq_eq`, `adjugate_fin_two_eq_trace_smul_one_sub`, `psiMat_twoLevelHam_normalized_col_eq_phase_smul_chi`, `twoLevelSystem_nondegenerate_witness` |
| [`DegenerateSpectrum.lean`](Papers/arxiv_2406_16340/DegenerateSpectrum.lean) | Sec. 4.1 Thm. 2; Sec. 4.3 Thm. 3, L560–945 | `theorem2_degenerate_complements`, `theorem2_partial_index_set_counterexample`, `psiMat_eq_sum_eigenspace`, `sum_star_psiMat_mul_psiMat`, `exists_unitary_diag_eq_mul_block_diagonal`, `exists_unitary_diag_eq_mul_diagonal_of_pairwise_distinct`, `unitary_diag_phase_matrix_counterexample`, `theorem3_degenerate_eigenvectors`, `theorem3_spurious_factorial_counterexample` |
| [`DiracEquation.lean`](Papers/arxiv_2406_16340/DiracEquation.lean) | Sec. 4.4 Ex. 3, L1099–1178 | `diracGammaStd`, `diracWeylToStdUnitary`, `diracHam`, `diracHam_charpoly`, `psiMat_diracHam_two`, `charMat_diracHam_inv`, `diracProj`, `diracNormFactor`, `diracSpinorU`, `diracSpinorV`, `diracChargeConjMatrix`, `diracPrintedNorm_counterexample`, `diracHam_theorem2_instantiation`, `diracHam_theorem3_instantiation` |

## Upstream Libraries Reused

Built on canonical `Matrix`, `Matrix.adjugate`, `Matrix.charpoly`, `Matrix.IsHermitian`, and `Matrix.IsHermitian.eigenvectorUnitary` from `Mathlib`; `TauCeti.pauli`, `TauCeti.diracGamma`, `Matrix.principalMinor`, and `Matrix.mul_coeff_charpolyRev_eq_neg_sum` from `TauCeti`; and `Matrix.det_mul_eq_sum_orderEmb`, `Matrix.rank_adjugate`, `Matrix.faddeevMatrix`, `Matrix.principalMinorSum`, and `Combinatorics.completeBellPoly` from `PaperLib`.

## Build Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2406_16340
```
