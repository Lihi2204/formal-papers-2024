# The Restricted Discrete Fourier Transform (`arXiv:2407.20379`)

Lean 4 formalization of W. Riley Casper and Milen Yakimov, *"The restricted Discrete Fourier Transform"* (`arXiv:2407.20379`).

## Formalization Notes

The following discrepancies between printed statements in W. Riley Casper and Milen Yakimov, *"The restricted Discrete Fourier Transform"* (`arXiv:2407.20379`, `restricted-dft.tex`), and the mathematical identities established in the text were identified and repaired during formalization:

### 1. Off-diagonal orientation in Lemma 4.1 (Equation (4.1))

- **Source location**: `restricted-dft.tex`, Section 4, Lemma 4.1, Equation (4.1).
- **Note**: In the proof of Lemma 4.1, the operator action on the extremal basis $\{e_k\}_{k=0}^{r-1}$ with $e_k(x) = \xi^{-kx}\psi_a(x)$ is derived as
  $$J e_k = \widetilde{A}(k) e_{k+1} + \widetilde{B}(k) e_k + \widetilde{C}(k) e_{k-1},$$
  so the coordinate matrix of $J|_{\mathcal{C}_a}$ in the basis $\{e_0, \dots, e_{r-1}\}$ has $\widetilde{A}(k)$ on the subdiagonal (row $k+1$, column $k$) and $\widetilde{C}(k)$ on the superdiagonal (row $k-1$, column $k$). Equation (4.1) displays the transpose, placing $\widetilde{A}(k)$ on the superdiagonal and $\widetilde{C}(k)$ on the subdiagonal.
- **Counterexample**: For $N = 6$ and $a = 2$ ($r = 4a + 2 - N = 4$), the actual $(1, 0)$-entry of $J|_{\mathcal{C}_2}$ is $\widetilde{A}(0) = \sqrt{3}$, whereas the printed $(1, 0)$-entry is $\widetilde{C}(1) = \sqrt{3}/2$. Formalized in `jRestrictedExtremalMatrix_erratum_counterexample` (`Papers/arxiv-2407.20379/SpectralSeparation.lean`).
- **Formalization**: Defining `jRestrictedExtremalMatrix N a` with $(i, k)$-entry $\widetilde{A}(k)$ when $i = k + 1$, $\widetilde{B}(k)$ when $i = k$, and $\widetilde{C}(k)$ when $i + 1 = k$, the exact matrix representation `LinearMap.toMatrix (extremalBasis N a ha hr) (extremalBasis N a ha hr) (jRestrictedEnd N a ha) = (jRestrictedExtremalMatrix N a).map Complex.ofReal` holds unconditionally (`jRestrictedExtremalMatrix_repr` in `Papers/arxiv-2407.20379/SpectralSeparation.lean`). Notice that the symmetrized matrix in Proposition 4.2 depends only on the products $\widetilde{A}(k)\widetilde{C}(k+1)$, so Proposition 4.2 and Spectral Theorem (e) are unaffected.

### 2. Linear dependence of symmetric Wronskian columns in Interpolation Theorem (d) for $a \ge 1$

- **Source location**: `restricted-dft.tex`, Section 1, Interpolation Theorem, part (d), and Section 7, proof of part (d) of the Interpolation Theorem.
- **Note**: Substituting $f(y) = \theta(y, \tau)$ into the interpolation formula gives the theta-function interpolation identity
  $$\theta(x, \tau) = \sum_{y \in [-a, a]} \left(v_y(x)\theta(y, \tau) + w_y(x)\vartheta(-y/N, \tau/N)\right),$$
  which holds for all $a \ge 0$ (`theta_interpolation_identity` in `Papers/arxiv-2407.20379/InterpolationAndTheta.lean`). However, because $\theta(-y, \tau) = \theta(y, \tau)$ and $\vartheta(-(-y)/N, \tau/N) = \vartheta(-y/N, \tau/N)$ identically in $\tau$, whenever $a \ge 1$ the columns indexed by $y$ and $-y$ ($1 \le y \le a$) in the $(4a + 2) \times (4a + 2)$ Wronskian matrix coincide. Consequently, for every $a \ge 1$, both the denominator Wronskian and all numerator Wronskians in the Wronskian formulas of Interpolation Theorem (d) vanish identically for all $\tau \in \mathbb{H}$.
- **Counterexample**: For $N = 4$ and $a = 1$ ($x = 2 \in [-1, 1]'$), the true interpolation coefficients at $y = 0$ are $v_0(2) = 1/3$ and $w_0(2) = 1/3$, while the $6 \times 6$ denominator Wronskian and all $6 \times 6$ numerator Wronskians vanish identically for every $\tau \in \mathbb{C}$. Formalized in `interpolation_wronskian_unfolded_vanishes_of_pos` and `interpolation_wronskian_counterexample_N4_a1` (`Papers/arxiv-2407.20379/InterpolationAndTheta.lean`).
- **Formalization**: For $a = 0$ (such as Example 7.2 with $N = 2, a = 0$), $[-a, a] = \{0\}$ has no nontrivial $\pm y$ pairs and the $2 \times 2$ Wronskian ratio holds as stated (`example_N2_a0_wronskian_identities`). For general $a \ge 0$, grouping the symmetric terms $y$ and $-y$ ($1 \le y \le a$) in the theta-function interpolation identity reduces the linear system to the $(2a + 2)$ functions $(\theta(0, \tau), \dots, \theta(a, \tau), \vartheta(0, \tau/N), \dots, \vartheta(-a/N, \tau/N))$, expressing $v_0(x), w_0(x)$ and the symmetric sums $v_y(x) + v_{-y}(x), w_y(x) + w_{-y}(x)$ ($1 \le y \le a$) as $(2a + 2) \times (2a + 2)$ Wronskian ratios wherever the folded Wronskian denominator is nonzero (`interpolation_wronskian_folded` in `Papers/arxiv-2407.20379/InterpolationAndTheta.lean`).

### 3. Theta-function Wronskian identities in Example 7.2

- **Source location**: `restricted-dft.tex`, Section 7, Example 7.2.
- **Note**: For $N = 2, a = 0$, the source writes $\frac{W(\theta_3(2\tau), \theta_2(\tau/2))}{W(\theta_3(2\tau), \theta_3(\tau/2))} = 1$ (a typo for $\theta_2(2\tau)$ in the numerator, since $w_0(1) = 1$ corresponds to replacing the second column $\theta_3(\tau/2)$ by $\theta(1, \tau) = \theta_2(2\tau)$), states the Wronskian ratios unconditionally, and also states a second differential identity derived from $\theta_3(2\tau) = \theta_2(\tau/2) - \theta_3(\tau/2)$.
- **Formalization**: `example_N2_a0_wronskian_identities` (`Papers/arxiv-2407.20379/InterpolationAndTheta.lean`) proves $\vartheta(0, \tau/2) = \theta_2(0, \tau) + \theta_2(1, \tau)$, replaces the typo $\theta_2(\tau/2)$ by $\theta_2(2\tau)$ (`thetaN 2 1 τ'`) in the second Wronskian numerator, conditions both Wronskian ratios on the nonvanishing hypothesis `wronskian ![fun τ' ↦ thetaN 2 0 τ', fun τ' ↦ jacobiTheta₂ 0 (τ' / 2)] τ ≠ 0` (without exhibiting a concrete $\tau$ where the denominator is nonzero), and proves the first differential identity while omitting the second.

## Source & Attribution

- **Title**: *The restricted discrete Fourier transform*
- **Author(s)**: W. Riley Casper, Milen Yakimov
- **Copyright**: Copyright © 2024 W. Riley Casper, Milen Yakimov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20379 (`arXiv:2407.20379`); arXiv math.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, and examples in the paper are formalized `sorry`-free inside `namespace Papers.arxiv_2407_20379` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Spectral Theorem & Interpolation Theorem)**: All parts (a)–(f) of the Spectral Theorem and parts (a)–(d) of the Interpolation Theorem are proved, incorporating adjusted formulations for two minor matrix/Wronskian presentation issues in the source (detailed in `## Formalization Notes`).
- **Section 2 (Spectra of the restricted Fourier transform)**: Propositions 2.1, 2.2, 2.3, 2.4, 2.5, and 2.6 (including the Figure 1 multiplicity table via the twisted shift operator $J_0^{(\lambda)}$).
- **Section 3 (An extremal basis for $\mathcal{C}_a$)**: Theorem 3.1, Definition 3.2, and Theorem 3.3.
- **Section 4 (Eigenvalue inequalities and strict separation of spectra)**: Amended Lemma 4.1 (Equation (4.1)) and Propositions 4.2 and 4.3.
- **Section 5 (The cases of $\mathcal{C}_a$ of dimensions $1$, $2$, $3$ and $4$)**: Explicit eigenfunctions of $F_N|_{\mathcal{C}_m}$ in Cases 1–4 ($N = 4m + 2 - d$, $1 \le d \le 4$).
- **Section 6 (Reconstruction for Fourier uniqueness pairs)**: Fourier uniqueness pair property of $([-a, a], [-a, a])$, Proposition 6.1, and the interpolation formula (Interpolation Theorem (a)–(c)).
- **Section 7 (Relation to theta functions)**: Lemma 7.1, the folded Wronskian representation for theta-function interpolation coefficients (repaired Interpolation Theorem (d)), and Example 7.2 ($N = 2, a = 0$).

## Module Map

| Module | Paper Sections | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv-2407.20379/Defs.lean`](Papers/arxiv_2407_20379/Defs.lean) | §§1–3, §6 | `discreteInterval`, `discreteIntervalCompl`, `supportSubspace`, `l2SupportSubspace`, `restrictedDFTSubspace`, `restrictedDFT`, `timeBandLimitedDFT`, `timeBandLimitingOp`, `j0Op`, `j1Op`, `jOp`, `jMatrix`, `isFourierUniquenessPair`, `hasExtremalSupport`, `xiRoot`, `psiFunc`, `extremalBasisVec` |
| [`Papers/arxiv-2407.20379/CommutingOperators.lean`](Papers/arxiv_2407_20379/CommutingOperators.lean) | §2 | `det_dft_interval_submatrix_ne_zero`, `no_nonzero_compl_dft_compl`, `finrank_restrictedDFTSubspace`, `restrictedDFTSubspace_nontrivial_iff` (Prop. 2.1), `j0Op_comm_dft`, `j1Op_comm_dft`, `jOp_comm_dft`, `jOp_comm_reflectOp` (Prop. 2.2) |
| [`Papers/arxiv-2407.20379/SpectralDecomposition.lean`](Papers/arxiv_2407_20379/SpectralDecomposition.lean) | §1 (Spectral Thm (b)–(d)), §2 | `IsJacobiMatrix`, `jIntervalMatrix_isJacobi`, `jIntervalComplMatrix_isJacobi`, `jOp_simple_on_interval`, `jOp_simple_on_intervalCompl`, `jOp_simple_on_restrictedDFTSubspace` (Prop. 2.3), `eigenspace_jOp_finrank_le_two` (Prop. 2.4), `jOp_eigenspace_finrank_two_iff` (Prop. 2.5), `JOrthonormalEigenbasis`, `exists_jOrthonormalEigenbasis` |
| [`Papers/arxiv-2407.20379/ExtremalBasis.lean`](Papers/arxiv_2407_20379/ExtremalBasis.lean) | §1 (Spectral Thm (a)), §3 | `qPochhammer`, `qBinomial`, `qBinomial_expansion`, `dft_qBinomial_term`, `psiFunc_eq_qPochhammer`, `psiFunc_support_eq`, `dft_extremalBasisVec_eq`, `support_dft_extremalBasisVec`, `extremalBasis` (Thm. 3.1), `extremalBasisVec_hasExtremalSupport` (Thm. 3.3) |
| [`Papers/arxiv-2407.20379/SpectralSeparation.lean`](Papers/arxiv_2407_20379/SpectralSeparation.lean) | §1 (Spectral Thm (e)), §4 | `jOp_extremalBasisVec`, `jRestrictedExtremalMatrix_repr` (repaired Lem. 4.1), `jRestrictedExtremalMatrix_erratum_counterexample`, `simple_eigenvalue_bounds` (Prop. 4.2), `double_eigenvalue_bounds` (Prop. 4.3), `spectral_separation` (Spectral Thm (e)) |
| [`Papers/arxiv-2407.20379/LowDimAndMultiplicities.lean`](Papers/arxiv_2407_20379/LowDimAndMultiplicities.lean) | §1 (Spectral Thm (f)), §2, §5 | `twistedShiftOp`, `dft_twistedShiftOp`, `twistedShiftOp_mem_restrictedDFTSubspace`, `case1_eigenfunc`, `case2EvenFunc_eigenfunc`, `case2OddFunc_eigenfunc`, `case3OddFunc_eigenfunc`, `case3EvenFuncPlus_eigenfunc`, `case3EvenFuncMinus_eigenfunc`, `case4EvenFuncPlus_eigenfunc`, `case4EvenFuncMinus_eigenfunc`, `case4OddFuncPlus_eigenfunc`, `case4OddFuncMinus_eigenfunc`, `restrictedDFT_eigenspace_finrank`, `restrictedDFT_figure1_multiplicities` (Prop. 2.6 / Fig. 1) |
| [`Papers/arxiv-2407.20379/InterpolationAndTheta.lean`](Papers/arxiv_2407_20379/InterpolationAndTheta.lean) | §1 (Interpolation Thm (a)–(d)), §§6–7 | `interval_isFourierUniquenessPair`, `exists_jDoubleEigenspaceDFTData` (Prop. 6.1 / Interpolation Thm (a)), `joint_eigenbasis_timeBandLimited` (Interpolation Thm (b)), `fourier_interpolation_formula` (Interpolation Thm (c)), `dft_thetaN` (Lem. 7.1), `theta_interpolation_identity`, `interpolation_wronskian_unfolded_vanishes_of_pos`, `interpolation_wronskian_counterexample_N4_a1`, `interpolation_wronskian_folded` (repaired Interpolation Thm (d)), `example_N2_a0_coeffs`, `example_N2_a0_wronskian_identities` (Ex. 7.2) |
| [`Papers/arxiv-2407.20379.lean`](Papers/arxiv_2407_20379/) | All | Root module re-exporting all seven modules |
