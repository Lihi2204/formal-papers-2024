# The Graph Fractional Fourier Transform in Hilbert Space (`arXiv:2403.10527v1`)

Machine-checked Lean 4 formalization of Yu Zhang and Bing-Zhao Li, *"The Graph Fractional Fourier
Transform in Hilbert Space"* (`arXiv:2403.10527v1`, compiled source
`bare_jrnl_new_sample4.tex`), built under standard Lean axioms over
`Mathlib`, `TauCeti`, and `PaperLib`.

All sound definitions, algebraic properties, reduction theorems, concrete examples, Appendices A & B,
and Section V sampling and noisy-recovery theorems are formalized in full (`0` `sorry`s), alongside
sharp positive repairs and formal counterexamples under standard Lean axioms for four unconditioned
claims in Section IV (detailed in `## Refuted Key Results` and `## Formalization Notes` below).

---

## Refuted Key Results

Four unconditioned claims in Section IV of `bare_jrnl_new_sample4.tex`
(`arXiv:2403.10527v1`) are false under the paper's standing hypotheses and are formally refuted under
standard Lean axioms in `Papers/arxiv_2403_10527/Disproofs.lean` on a unified infinite-dimensional
separable intended-domain witness (`H = ℓ²(ℕ)` with compact, self-adjoint, injective operator `B`
and the `6`-cycle graph `C₆`, verified jointly in
`Papers.arxiv_2403_10527.exists_intended_domain_witness`), with sharp positive repairs proved in
`Papers/arxiv_2403_10527/Filtering.lean`:

1. **Theorem 1, Part 1** (Section IV.1, `bare_jrnl_new_sample4.tex:560`, `arXiv:2403.10527v1`):
   disproved in `Papers.arxiv_2403_10527.not_thm2_part1_shiftInvariant_of_signalBasis_eigenvectors`
   (false for $(\alpha, \beta) \neq (1, 1)$ when $\mathbf{A}$ or $\mathbf{B}$ does not commute with
   $\mathbf{F}_{\mathcal{G}}^{\beta}$ or $\mathbf{F}_{\mathcal{H}}^{\alpha}$; repaired for rotated
   shifts $(\mathbf{B}_{\alpha}, \mathbf{A}_{\beta})$ in
   `Papers.arxiv_2403_10527.fractionalShiftInvariant_of_signalBasis_eigenvectors`).
2. **Theorem 1, Part 2** (Section IV.1, `bare_jrnl_new_sample4.tex:561`, `arXiv:2403.10527v1`):
   disproved in
   `Papers.arxiv_2403_10527.not_thm2_part2_selfAdjoint_weaklyShiftInvariant_iff_shiftInvariant`
   (false when the product spectrum $(i, j) \mapsto \lambda_{\mathbf{B},i}\lambda_{\mathbf{A},j}$
   has repeated values, e.g., on `ℓ²(ℕ)` and $C_6$; repaired under product-spectrum injectivity in
   `Papers.arxiv_2403_10527.isShiftInvariant_of_isWeaklyShiftInvariant_of_injective_prod`).
3. **Section IV.2 Convolution Shift-Invariance** (`bare_jrnl_new_sample4.tex:586`,
   `arXiv:2403.10527v1`): disproved in `Papers.arxiv_2403_10527.not_convOp_shiftInvariant` (false
   for general $(\alpha, \beta) \neq (1, 1)$; repaired at $(\alpha, \beta) = (1, 1)$ in
   `Papers.arxiv_2403_10527.isSignalShiftInvariant_convOp_one_one`).
4. **Theorem 2 (Section IV.3 Bandpass Filter Theorem)** (`bare_jrnl_new_sample4.tex:628-630`,
   `arXiv:2403.10527v1`): disproved jointly in
   `Papers.arxiv_2403_10527.not_bandpass_thm_shiftInvariant_and_convOp_iff_bounded` and
   clause-by-clause in `Papers.arxiv_2403_10527.not_bandpass_thm_shiftInvariant`,
   `Papers.arxiv_2403_10527.not_bandpass_thm_convOp_iff_bounded`, and
   `Papers.arxiv_2403_10527.not_bandpass_thm_convOp_iff_bounded_one_one` (false both for
   shift-invariance at $(\alpha, \beta) \neq (1, 1)$ and for equating convolution representability
   with ambient boundedness of $K \subset \mathbb{R} \times \mathbb{R}$; repaired in
   `Papers.arxiv_2403_10527.isSignalShiftInvariant_bandpassOp_one_one` and
   `Papers.arxiv_2403_10527.isConvOp_bandpassOp_iff_finite_inter`).

All downstream results in Section V (Sampling Theorem 3 and noisy recovery bounds) are independent of
the refuted Section IV claims and are formalized in full.

---

## Formalization Notes

All four counterexamples below are established on a single infinite-dimensional separable
intended-domain witness (`Papers.arxiv_2403_10527.exists_intended_domain_witness`):
$\mathcal{H} = \ell^2(\mathbb{N})$ with a Hadamard-rotated eigenbasis $\Psi$ for the compact,
self-adjoint, injective operator $\mathbf{B}$ having eigenvalues
$\lambda_{\mathbf{B},n} = 2^{-(n+1)}$, paired with the undirected $6$-cycle graph $C_6$ on
$\mathrm{Fin}\,6$ whose adjacency operator $\mathbf{A}$ has DFT eigenbasis $\Phi$ and eigenvalues
$\lambda_{\mathbf{A},k} = 2\cos(2\pi k / 6) \in \{2, 1, -1, -2, -1, 1\}$.

1. **Theorem 1, Part 1** (Section IV.1, `bare_jrnl_new_sample4.tex:560`, `arXiv:2403.10527v1`):
   The paper claims that if $\Psi^{\alpha} \otimes \Phi^{\beta}$ consists of eigenvectors of a
   linear filter $\mathbf{L}$, then $\mathbf{L}$ commutes with $\mathbf{I} \otimes \mathbf{A}$ and
   $\mathbf{B} \otimes \mathbf{I}$. However, the rotated basis elements
   $\psi_i^{\alpha} = \mathbf{F}_{\mathcal{H}}^{1-\alpha}\psi_i$ and
   $\varphi_j^{\beta} = \mathbf{F}_{\mathcal{G}}^{1-\beta}\varphi_j$ are eigenvectors of the rotated
   shifts $\mathbf{B}_{\alpha} = \mathbf{F}_{\mathcal{H}}^{1-\alpha}\mathbf{B}\mathbf{F}_{\mathcal{H}}^{\alpha-1}$
   and $\mathbf{A}_{\beta} = \mathbf{F}_{\mathcal{G}}^{1-\beta}\mathbf{A}\mathbf{F}_{\mathcal{G}}^{\beta-1}$,
   not of $\mathbf{B}$ and $\mathbf{A}$. At $(\alpha, \beta) = (0, 0)$, the rank-one self-adjoint
   projection onto $\psi_0^0 \otimes \varphi_0^0$ is diagonal in $\Psi^0 \otimes \Phi^0$ yet does
   not commute with $\mathbf{I} \otimes \mathbf{A}$
   (`Papers.arxiv_2403_10527.not_thm2_part1_shiftInvariant_of_signalBasis_eigenvectors`). The
   sharp positive statement holds for the rotated shift pair $(\mathbf{B}_{\alpha}, \mathbf{A}_{\beta})$
   and specializes to $(\mathbf{B}, \mathbf{A})$ at $(\alpha, \beta) = (1, 1)$
   (`Papers.arxiv_2403_10527.fractionalShiftInvariant_of_signalBasis_eigenvectors`).

2. **Theorem 1, Part 2** (Section IV.1, `bare_jrnl_new_sample4.tex:561`, `arXiv:2403.10527v1`):
   The paper claims that a self-adjoint filter $\mathbf{L}$ is shift-invariant if and only if it is
   weakly shift-invariant (commutes with $\mathbf{B} \otimes \mathbf{A}$). While shift-invariance
   always implies weak shift-invariance (`Papers.arxiv_2403_10527.IsShiftInvariant.isWeaklyShiftInvariant`),
   the converse fails whenever the product spectrum $(i, j) \mapsto \lambda_{\mathbf{B},i}\lambda_{\mathbf{A},j}$
   has repeated values. On $\ell^2(\mathbb{N})$ and $C_6$, the modes $(0, 1)$ and $(1, 0)$ share the
   joint eigenvalue $\frac{1}{2} \cdot 1 = \frac{1}{4} \cdot 2 = \frac{1}{2}$; the self-adjoint
   rank-one operator onto $\psi_0 \otimes \varphi_1 + \psi_1 \otimes \varphi_0$ commutes with
   $\mathbf{B} \otimes \mathbf{A}$ but not with $\mathbf{I} \otimes \mathbf{A}$
   (`Papers.arxiv_2403_10527.not_thm2_part2_selfAdjoint_weaklyShiftInvariant_iff_shiftInvariant`).
   The converse holds under injectivity of $(i, j) \mapsto \lambda_{\mathbf{B},i}\lambda_{\mathbf{A},j}$
   (`Papers.arxiv_2403_10527.isShiftInvariant_of_isWeaklyShiftInvariant_of_injective_prod`).

3. **Section IV.2 Convolution Shift-Invariance** (`bare_jrnl_new_sample4.tex:586`,
   `arXiv:2403.10527v1`): Applying Theorem 1, Part 1, the paper claims that fractional convolution
   $g \ast \cdot$ is shift-invariant with respect to $(\mathbf{B}, \mathbf{A})$ for arbitrary orders
   $(\alpha, \beta)$. Although $\Psi^{\alpha} \otimes \Phi^{\beta}$ are eigenvectors of $g \ast \cdot$
   (`Papers.arxiv_2403_10527.convOp_apply_signalBasis`), at $(\alpha, \beta) = (0, 0)$ the
   convolution filter with kernel $g = \psi_0^0 \otimes \varphi_0^0$ fails to commute with
   $\mathbf{I} \otimes \mathbf{A}$ (`Papers.arxiv_2403_10527.not_convOp_shiftInvariant`). At
   $(\alpha, \beta) = (1, 1)$, every convolution filter is shift-invariant with respect to
   $(\mathbf{B}, \mathbf{A})$ (`Papers.arxiv_2403_10527.isSignalShiftInvariant_convOp_one_one`).

4. **Theorem 2 (Section IV.3 Bandpass Filter Theorem)** (`bare_jrnl_new_sample4.tex:628-630`,
   `arXiv:2403.10527v1`): The paper claims for any $K \subset \mathbb{R} \times \mathbb{R}$ that the
   bandpass filter $\mathbf{P}_K$ is shift-invariant and is a convolution filter if and only if $K$
   is bounded. First, $\mathbf{P}_K$ is diagonal in $\Psi^{\alpha} \otimes \Phi^{\beta}$ and fails
   to commute with $\mathbf{I} \otimes \mathbf{A}$ at $(\alpha, \beta) = (0, 0)$
   (`Papers.arxiv_2403_10527.not_bandpass_thm_shiftInvariant`). Second, convolution
   representability depends on finiteness of the intersection
   $K \cap \{(\lambda_{\mathbf{B},i}^{-1}, \lambda_{\mathbf{A},j})\}$, not on ambient boundedness
   of $K \subset \mathbb{R} \times \mathbb{R}$: for the unbounded passband
   $K_0 = \{(2, 2)\} \cup \{(x, 100) : x \in \mathbb{R}\}$, $K_0$ meets the joint spectrum solely at
   $(2, 2)$, so $\mathbf{P}_{K_0}$ is a nonzero fractional convolution filter even at
   $(\alpha, \beta) = (1, 1)$ (`Papers.arxiv_2403_10527.not_bandpass_thm_convOp_iff_bounded_one_one`,
   `Papers.arxiv_2403_10527.not_bandpass_thm_convOp_iff_bounded`,
   `Papers.arxiv_2403_10527.not_bandpass_thm_shiftInvariant_and_convOp_iff_bounded`). The sharp
   positive characterizations are proved in
   `Papers.arxiv_2403_10527.isSignalShiftInvariant_bandpassOp_one_one` and
   `Papers.arxiv_2403_10527.isConvOp_bandpassOp_iff_finite_inter`.

---

## Module Overview

- **`Papers/arxiv_2403_10527.lean`**: Top-level umbrella module re-exporting all submodules.
- **`Papers/arxiv_2403_10527/Defs.lean`**: Hilbert-space graph signal carrier `SignalSpace H V`
  (`PiLp 2`), tensor product space `SignalTen H V` (`HilbertTensorProduct`), unitary equivalence
  `signalToTensorEquiv`, DFRFT/GFRFT/HGFRFT operators and rotated bases (`hilbertTransformOp`,
  `dfrftOp`, `psiRot`, `gftGOp`, `gfrftOp`, `phiRot`, `tenBasis`, `signalBasis`, `hgfrftOp`,
  `hgfrftCoeff`), partial transforms (`partialDFRFTOp`, `partialDFRFTVec`, `partialGFRFTOp`,
  `partialGFRFTVec`), Kronecker product matrix representation (`signalProductEquiv`,
  `toEuclideanCLM_kronecker_eq_hgfrftOp`), and shift-invariance predicates (`shiftH`, `shiftG`,
  `jointShift`, `IsShiftInvariant`, `IsWeaklyShiftInvariant`, `IsSignalShiftInvariant`,
  `IsSignalWeaklyShiftInvariant`).
- **`Papers/arxiv_2403_10527/Properties.lean`**: Properties 1–9 (nestability/Parseval energy
  conservation, associativity, zero-rotation identity, additivity, commutativity, invertibility,
  separability, reducibility, unitarity, and Plancherel expansion), Remark 3 on cyclic graph
  DFT/DFRFT (`cyclicShiftMatrix`, `dftOrthonormalBasis`), Proposition 1, Corollary 1, Examples 1–4
  (traditional GFRFT, finite-interval $L^2([a, b])$ JFRFT, Cartesian product graph $G' \square G$,
  and Gaussian signal on $L^2(\mathbb{C})$), and Appendices A & B (principal-branch fractional
  matrix/operator powers and spectral outer-product expansions).
- **`Papers/arxiv_2403_10527/Filtering.lean`**: Lemma 1 (`IsShiftInvariant.isWeaklyShiftInvariant`),
  compactness of `jointShift` (`isCompactOperator_jointShift`), fractional-order convolution
  operators (`convOp`, norm bounds, linearity, compactness, non-representability of the identity in
  infinite dimensions), bandlimited signals and subspaces (`freqRange`, `IsBandlimited`,
  `bandlimitedSubspace`), Lemma 2 (`isBandlimited_iff_finite_freqRange`,
  `finiteDimensional_bandlimitedSubspace`), bandpass filter `bandpassOp`, and sharp positive
  repairs for Theorem 1, convolution shift-invariance, and Theorem 2 (bandpass filters).
- **`Papers/arxiv_2403_10527/Sampling.lean`**: Bandlimited synthesis `bandSynthesisOp`, rectangular
  matrix rank characterization `toRectMatrix`, left Moore–Penrose pseudoinverse
  `leftPseudoinverse`, Theorem 3 (`thm3_exact_recovery`, `thm3_exact_recovery_of_rank`,
  `thm3_exact_recovery_of_square_rank`, `thm3_projection`, `thm3_cardinality_necessary`),
  coordinate-selection sampling matrix `samplingMatrix`, $L^2(\Omega, \mu)$ kernel and pointwise
  sampling (`l2KernelSamplingOp`, `l2PointwiseBandEval`, `exists_thm3_l2_witness`), and noisy
  recovery error bounds via the minimum singular value `sigmaMin` (`noisy_recovery_error_eq`,
  `noisy_recovery_error_le`, `norm_leftPseudoinverse_eq_inv_sigmaMin`,
  `noisy_recovery_error_le_inv_sigmaMin`).
- **`Papers/arxiv_2403_10527/Disproofs.lean`**: Standing-hypothesis non-vacuity witness
  (`exists_intended_domain_witness`) and machine-checked counterexamples refuting the four
  unconditioned claims in Section IV under standard Lean axioms.

---

## Source-to-Lean Correspondence

| Source Reference (`bare_jrnl_new_sample4.tex`) | Lean Declaration(s) in `Papers.arxiv_2403_10527` |
| :--- | :--- |
| Section II.1 (Eqs. (2)–(4)) | `SignalSpace`, `SignalTen`, `signalToTensorEquiv`, `inner_signalToTensorEquiv`, `separableSpace_signalSpace` |
| Section II.2–II.3 (Eqs. (7), (11)–(13)) | `gftG`, `gftGOp`, `gftGOp_mem_unitary`, `gfrftOp`, `gfrftEquiv`, `phiRot`, `inner_phiRot_eq_gfrftOp` |
| Section III.1 (Eq. (15) DFRFT; Definition 1 & Eq. (16) HGFRFT; Remark 1 & Eq. (17); Eqs. (18)–(19)) | `hilbertTransformOp`, `dfrftOp`, `psiRot`, `tenBasis`, `signalBasis`, `hgfrftOp`, `hgfrftCoeff`, `partialDFRFTOp`, `partialDFRFTVec`, `partialGFRFTOp`, `partialGFRFTVec`, `toEuclideanCLM_kronecker_eq_hgfrftOp` |
| Section III.2, Property 1 (Nestability) | `tsum_norm_sq_partialDFRFTVec_coord`, `sum_norm_sq_partialDFRFTVec`, `sum_norm_sq_partialGFRFTVec`, `norm_partialGFRFTVec_le`, `partialGFRFTVec_L2_integrable_and_integral_norm_sq_le` |
| Section III.2, Property 2 (Associativity, Eq. (20)) | `hgfrftCoeff_eq_inner_partialDFRFTVec`, `hgfrftCoeff_eq_inner_partialGFRFTVec`, `hgfrftOp_eq_partialGFRFTOp_comp_partialDFRFTOp`, `hgfrftOp_eq_partialDFRFTOp_comp_partialGFRFTOp` |
| Section III.2, Properties 3–6 & Remark 2 (Eqs. (21)–(25)) | `hgfrftOp_zero_zero`, `hgfrftCoeff_zero_zero`, `hgfrftOp_add`, `hgfrftOp_commute`, `hgfrftOp_cross_commute`, `hgfrftOp_inv_left`, `hgfrftOp_inv_right`, `hgfrftOp_symm_eq_inverse`, `hasSum_hgfrftCoeff_smul_signalBasis` |
| Section III.2, Properties 7–9 (Eqs. (26)–(28)) | `hgfrftOp_alpha_zero_eq_partialDFRFTOp`, `hgfrftOp_zero_beta_eq_partialGFRFTOp`, `hgfrftOp_separable_left`, `hgfrftOp_separable_right`, `hgfrftOp_one_one`, `hgfrftCoeff_one_one`, `inner_hgfrftOp_map_map`, `norm_hgfrftOp_apply`, `hgfrftOp_mem_unitary`, `hasSum_inner_hgfrftCoeff` |
| Section III.2, Remark 3 (Cyclic graph DFT/DFRFT, lines 466–476) | `cyclicShiftMatrix`, `cyclicShiftMatrix_mem_unitary`, `dftOrthonormalBasis`, `cyclicShiftMatrix_mulVec_dftVector`, `gftGOp_dftOrthonormalBasis_apply`, `gfrftOp_dftOrthonormalBasis_eq_dfrftOp` |
| Section III.2, Proposition 1 & Corollary 1 | `proposition1_hgfrftOp_eq_twoDimDFRFT`, `proposition1_hgfrftCoeff_eq_twoDimDFRFT`, `corollary1_hgfrftOp_eq_twoDimGFRFT`, `corollary1_hgfrftCoeff_eq_twoDimGFRFT` |
| Section III.3, Examples 1–4 | `example1_traditional_gfrft`, `example2_interval_hgfrft_separable`, `cartesianProductMatrix`, `productGraphBasis`, `example3_cartesianProduct_eigenvector`, `example3_hgftOp_eq_productGraph_gftGOp`, `example3_signalProductEquiv_signalBasis`, `gaussianComplexLp`, `example4_gaussianSignal_norm_preserving` |
| Section IV.1, Lemma 1 & compactness of `B ⊗ A` | `IsShiftInvariant`, `IsWeaklyShiftInvariant`, `IsShiftInvariant.isWeaklyShiftInvariant`, `IsSignalShiftInvariant.isSignalWeaklyShiftInvariant`, `isCompactOperator_jointShift` |
| Section IV.1, Theorem 1 (lines 560–561) | Refuted by `not_thm2_part1_shiftInvariant_of_signalBasis_eigenvectors` and `not_thm2_part2_selfAdjoint_weaklyShiftInvariant_iff_shiftInvariant`; repaired by `fractionalShiftInvariant_of_signalBasis_eigenvectors` and `isShiftInvariant_of_isWeaklyShiftInvariant_of_injective_prod` |
| Section IV.2, Fractional convolution (Eqs. (29)–(30), lines 573–588) | `convOp`, `hgfrftCoeff_convOp`, `convOp_apply_signalBasis`, `norm_convOp_le_sup`, `norm_convOp_le_norm`, `convOp_apply_add_smul`, `isCompactOperator_convOp`, `not_isConvOp_id_of_infiniteDimensional`; shift-invariance refuted by `not_convOp_shiftInvariant` and repaired at `(1, 1)` by `isSignalShiftInvariant_convOp_one_one` |
| Section IV.3, Definition 2 & Lemma 2 | `freqRange`, `IsBandlimited`, `bandlimitedSubspace`, `isBandlimited_iff_finite_freqRange`, `finiteDimensional_bandlimitedSubspace` |
| Section IV.3, Bandpass filter (Eqs. (31)–(32)) & Theorem 2 (lines 617–630) | `bandpassOp`, `hgfrftCoeff_bandpassOp`, `hasSum_bandpassOp`, `bandpassOp_idempotent`, `adjoint_bandpassOp`; Theorem 2 refuted by `not_bandpass_thm_shiftInvariant`, `not_bandpass_thm_convOp_iff_bounded`, `not_bandpass_thm_convOp_iff_bounded_one_one`, `not_bandpass_thm_shiftInvariant_and_convOp_iff_bounded` and repaired by `isSignalShiftInvariant_bandpassOp_one_one` and `isConvOp_bandpassOp_iff_finite_inter` |
| Section V.1, Sampling (Eq. (33)) & Theorem 3 (lines 640–664) | `bandSynthesisOp`, `toRectMatrix`, `leftPseudoinverse`, `recoveryOp`, `thm3_exact_recovery`, `thm3_exact_recovery_of_rank`, `thm3_exact_recovery_of_square_rank`, `thm3_projection`, `thm3_cardinality_necessary`, `samplingMatrix`, `coordSamplingOp`, `l2KernelSamplingOp`, `l2PointwiseBandEval`, `exists_thm3_l2_witness` |
| Section V.2, Noisy recovery error bounds (Eq. (34)) | `noisy_recovery_error_eq`, `noisy_recovery_error_le`, `noisy_recovery_error_le_pseudoinverse`, `sigmaMin`, `sigmaMin_pos`, `norm_leftPseudoinverse_eq_inv_sigmaMin`, `noisy_recovery_error_le_inv_sigmaMin` |
| Appendix A (principal-branch fractional powers) | `principalLog_eq`, `principalCpow_eq_exp`, `principalLog_neg_real`, `diagMatrixPow`, `diagMatrixPow_eq_exp`, `diagMatrixPow_add`, `circlePow_eigenvalue_principal_branch` |
| Appendix B (spectral outer-product series) | `rankOneOp`, `eigenvalue_ne_zero_of_injective`, `hasSum_spectral_expansion`, `hasSum_dfrftOp_spectral_expansion` |

*Note on non-theorem material*: Section V.2 Algorithms 1 and 2 are greedy/heuristic numerical
sampling-set selection procedures without theorem statements, and Section VI presents empirical
MATLAB/GSPBOX numerical simulations; neither contains mathematical theorems to formalize.

---

## Source & Attribution

- **Title**: *The Graph Fractional Fourier Transform in Hilbert Space*
- **Author(s)**: Yu Zhang, Bing-Zhao Li
- **Copyright**: © 2024 IEEE
- **Source**: https://arxiv.org/abs/2403.10527 (`arXiv:2403.10527v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
