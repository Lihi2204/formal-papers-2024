# Formalization of `arXiv:2402.09287v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical discrepancies found in the compiled source `paper_v4.tex` (`arXiv:2402.09287v1`, Thomas Ransford and Dashdondog Tsedenbayar, *"On the real and imaginary parts of powers of the Volterra operator"*), together with formal counterexamples and amended statements proved in `Papers.arxiv_2402_09287`.

### 1. Sign Exponent in the Integral Kernel of $\operatorname{Im} V^n$ (Equation (3))

- **Source location**: `paper_v4.tex`, Section 1, Equation (3) (lines 113–115), repeated in Section 3, proof of Theorem 3.1 (line 416).
- **Source statement**: For $n \ge 1$ and $f \in L^2[0, 1]$, the paper writes
  $$\operatorname{Im} V^n f(x) = \frac{1}{2i} \int_0^1 \frac{|x - t|^{n - 1} \operatorname{sign}(x - t)^{n - 1}}{(n - 1)!} f(t)\,dt.$$
- **Mathematical issue**: By definition, $V^n f(x) = \int_0^x \frac{(x - t)^{n - 1}}{(n - 1)!} f(t)\,dt$ and $V^{*n} f(x) = \int_x^1 \frac{(t - x)^{n - 1}}{(n - 1)!} f(t)\,dt$. Subtracting gives $(x - t)^{n - 1} = |x - t|^{n - 1} \operatorname{sign}(x - t)$ for $t < x$ and $-(t - x)^{n - 1} = |x - t|^{n - 1} \operatorname{sign}(x - t)$ for $t > x$. Thus, when written with $|x - t|^{n - 1}$, the sign factor is $\operatorname{sign}(x - t)$ (independent of $n$), not $\operatorname{sign}(x - t)^{n - 1}$ (equivalently, $\operatorname{sign}(x - t)^n$ only applies if $|x - t|^{n - 1}$ is replaced by $(x - t)^{n - 1}$ without absolute value). When $n$ is odd, $\operatorname{sign}(x - t)^{n - 1} = 1$ for all $x \ne t$, which would make the kernel symmetric rather than skew-symmetric.
- **Formal counterexample**: `Papers.arxiv_2402_09287.errata_imPowers_odd_counterexample` in [VolterraPowers.lean](Papers/arxiv_2402_09287/VolterraPowers.lean) proves that at $n = 1$ and $f \equiv 1$, the printed right-hand side is identically $1 / (2i)$, whereas $\operatorname{Im}(V^1) f(x) = (2x - 1) / (2i)$ a.e. on $[0, 1]$.
- **Amended formalization**: `volterraImaginaryPartKernelL2` and `coeFn_imaginaryPart_volterraL2CLM_pow` in [VolterraPowers.lean](Papers/arxiv_2402_09287/VolterraPowers.lean) use $|x - t|^{n - 1} \operatorname{sign}(x - t) / (2i(n - 1)!)$, which matches $\operatorname{Im}(V^n)$ for every $n \ge 1$ and preserves the Hilbert–Schmidt norm in Theorem 3.1.

### 2. Factor of $1/2$ in the Lower Bound for $\|(\operatorname{Re} V^n)^2\|_{\mathrm{HS}}$ (Lemma 3.3)

- **Source location**: `paper_v4.tex`, Section 3, Lemma 3.3 (lines 489–523), propagating to Lemma 3.5 (lines 550–570) and Theorem 3.2 (lines 458–471).
- **Source statement**: Lemma 3.3 states that for all $n \ge 1$,
  $$\|(\operatorname{Re} V^n)^2\|_{\mathrm{HS}} \ge \frac{1}{2(n - 1)!^2} \frac{1}{(2n - 1)\sqrt{2n(2n + 1)}}.$$
- **Mathematical issue**: In the proof of Lemma 3.3 (lines 508–509), for $0 \le x \le y \le 1$, the paper writes
  $$\int_0^1 |x - t|^{n - 1} |t - y|^{n - 1}\,dt \ge \Bigl(\int_0^x + \int_y^1\Bigr) |x - t|^{n - 1} |t - y|^{n - 1}\,dt = 2 \int_0^x (x - t)^{n - 1} (y - t)^{n - 1}\,dt.$$
  Under the substitution $u = 1 - t$, $\int_y^1 (t - x)^{n - 1}(t - y)^{n - 1}\,dt = \int_0^{1 - y} (1 - y - u)^{n - 1}(1 - x - u)^{n - 1}\,du$, which equals $\int_0^x (x - t)^{n - 1}(y - t)^{n - 1}\,dt$ only along the diagonal $x + y = 1$ (and is strictly larger whenever $x < 1 - y$, e.g., $x = 0$, $y = 1/2$). Since both integrals are nonnegative, dropping $\int_y^1$ yields the valid lower bound $\int_0^x (x - t)^{n - 1}(y - t)^{n - 1}\,dt \ge \frac{x^n y^{n - 1}}{2n - 1}$ (with coefficient $1$ instead of $2$). Integrating over $[0, 1]^2$ multiplies the lower bound on $\|(\operatorname{Re} V^n)^2\|_{\mathrm{HS}}$ by $1/2$:
  $$\|(\operatorname{Re} V^n)^2\|_{\mathrm{HS}} \ge \frac{1}{4(n - 1)!^2} \frac{1}{(2n - 1)\sqrt{2n(2n + 1)}}.$$
  Consequently, in Lemma 3.5 the lower-bound prefactor is $\frac{1}{4(n - 1)!^2(2n - 1)\sqrt{2n(2n + 1)}}$ (in place of $\frac{1}{2(n - 1)!^2(2n - 1)\sqrt{2n(2n + 1)}}$), in Theorem 3.2 the lower-bound prefactor is $\frac{1}{2\sqrt{2}(n - 1)!\sqrt{2n(2n + 1)}}$ (in place of $\frac{1}{\sqrt{2}(n - 1)!\sqrt{2n(2n + 1)}}$), and in both Lemma 3.5 and Theorem 3.2 the binomial correction factor for $\operatorname{Im} V^n$ is $1 - 2\binom{2n - 2}{n - 1}^{-1}$.
- **Formal counterexamples**:
  1. `Papers.arxiv_2402_09287.errata_sq_kernel_split_counterexample` in [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean) proves that at $n = 1$, $x = 0$, $y = 1/2$, $(\int_0^x + \int_y^1) |x - t|^{n - 1} |t - y|^{n - 1}\,dt = 1/2 \ne 0 = 2 \int_0^x (x - t)^{n - 1}(y - t)^{n - 1}\,dt$.
  2. `Papers.arxiv_2402_09287.errata_sq_n_two_counterexample` in [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean) proves that at $n = 2$, the printed inequality in Lemma 3.3 fails for $\operatorname{Re}(V^2)$, since $\|(\operatorname{Re} V^2)^2\|_{\mathrm{HS}}^2 \le 41/40320 < 1/720$.
- **Amended formalization**:
  - Lemma 3.3: `le_hilbertSchmidtNorm_realPart_volterraPow_sq` in [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean).
  - Lemma 3.5: `le_hilbertSchmidtNorm_imaginaryPart_volterraPow_sq` in [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean).
  - Theorem 3.2: `opNorm_realPart_volterraPow_bounds` and `opNorm_imaginaryPart_volterraPow_bounds` in [OperatorNorms.lean](Papers/arxiv_2402_09287/OperatorNorms.lean).

## Source & Attribution

- **Title**: *On the real and imaginary parts of powers of the Volterra operator*
- **Author(s)**: Thomas Ransford, Dashdondog Tsedenbayar
- **Copyright**: Copyright © 2024 Thomas Ransford, Dashdondog Tsedenbayar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09287 (`arXiv:2402.09287v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical results and proofs of Thomas Ransford and Dashdondog Tsedenbayar, *"On the real and imaginary parts of powers of the Volterra operator"* (`arXiv:2402.09287v1`), concerning the Volterra integration operator $V f(x) = \int_0^x f(t)\,dt$ on $L^2([0, 1]; \mathbb{C})$, its Cartesian decomposition $V^n = \mathrm{Re}(V^n) + i\,\mathrm{Im}(V^n)$, eigenvalues, Hilbert–Schmidt and operator norms, numerical ranges, and accretivity of quadratic polynomials $aV + bV^2$.

All declarations live inside `namespace Papers.arxiv_2402_09287` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. Two minor algebraic/sign slips in the source preprint are amended in the main statements and documented with formalized counterexamples in `## Formalization Notes`.

## Module Map

- [Papers/arxiv-2402.09287.lean](Papers/arxiv_2402_09287/): Public umbrella importing all nine modules below.
- [Defs.lean](Papers/arxiv_2402_09287/Defs.lean): Accretive and dissipative operators on Hilbert spaces, Cartesian decomposition (`ℜ` and `ℑ`), general Hilbert–Schmidt/operator norm inequalities (Equation (14)), and spectral characterization of numerical ranges of compact self-adjoint operators.
- [VolterraPowers.lean](Papers/arxiv_2402_09287/VolterraPowers.lean): Integral kernel representations for $V^n$, $V^{*n}$, $\mathrm{Re}(V^n)$, and repaired $\mathrm{Im}(V^n)$ (Equations (1)–(3)), counterexample to the un-repaired odd-$n$ sign exponent, compactness, non-triviality, and absence of nonzero eigenvalues of $V^n$.
- [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean): Exact Hilbert–Schmidt norms $\|\mathrm{Re}(V^n)\|_{\mathrm{HS}} = \|\mathrm{Im}(V^n)\|_{\mathrm{HS}}$ (Theorem 3.1), parallelogram relation (Equation (13)), repaired lower bound on $\|(\mathrm{Re}(V^n))^2\|_{\mathrm{HS}}$ (Lemma 3.3) with counterexamples, exact evaluation of $\|(\mathrm{Re}(V^n))^2 - (\mathrm{Im}(V^n))^2\|_{\mathrm{HS}}$ (Lemma 3.4), and repaired lower bound on $\|(\mathrm{Im}(V^n))^2\|_{\mathrm{HS}}$ (Lemma 3.5).
- [SpectralProperties.lean](Papers/arxiv_2402_09287/SpectralProperties.lean): Exact eigenvalue characterizations of $\mathrm{Im}(V)$ (Theorem 2.4) and $\mathrm{Re}(V^2)$ (Theorem 2.5), spectral symmetry of $\mathrm{Im}(V^n)$ (Theorem 2.6), and positivity/simplicity of the dominant eigenvalue of $\mathrm{Re}(V^n)$ (Theorem 2.7).
- [FiniteEigenvalues.lean](Papers/arxiv_2402_09287/FiniteEigenvalues.lean): Finite-rank boundary-value determinant characterization of eigenvalues of $\mathrm{Re}(i^{n-1} V^n)$ (Lemma 2.2) and finiteness bounds on nonzero eigenvalues of $\mathrm{Re}(V^n)$ for odd $n$ and $\mathrm{Im}(V^n)$ for even $n$ (Theorem 2.1).
- [SmallPowerEigenvalues.lean](Papers/arxiv_2402_09287/SmallPowerEigenvalues.lean): Exact nonzero eigenvalues of $\mathrm{Re}(V)$, $\mathrm{Im}(V^2)$, $\mathrm{Re}(V^3)$, and $\mathrm{Im}(V^4)$ (Theorem 2.3).
- [OperatorNorms.lean](Papers/arxiv_2402_09287/OperatorNorms.lean): Existence and uniqueness of the positive solution to $\coth \rho = \rho$, exact operator norms for small $n$ (Table 1), repaired two-sided bounds on $\|\mathrm{Re}(V^n)\|$ and $\|\mathrm{Im}(V^n)\|$ (Theorem 3.2), and asymptotic scaling (Remarks (i)–(ii)).
- [NumericalRanges.lean](Papers/arxiv_2402_09287/NumericalRanges.lean): Exact numerical ranges $W(\mathrm{Re}(V^n))$ and $W(\mathrm{Im}(V^n))$ for small $n$ (Table 2), general numerical range inclusions and equality (Theorem 4.1), accretivity of $V$, and non-accretivity/non-dissipativity of $V^n$ for $n \ge 2$ (Corollary 4.2).
- [Accretivity.lean](Papers/arxiv_2402_09287/Accretivity.lean): Quadratic inner-product identities for $\mathrm{Re}\langle Vf, f\rangle$ and $\mathrm{Re}\langle V^2 f, f\rangle$, accretivity characterization of $aV + bV^2$ (Theorem 4.3), and resolvent norm bound $\|(I + aV + bV^2)^{-1}\| \le 1$ for $a \ge -b/2 \ge 0$ (Corollary 4.4).

## Paper-to-Lean Correspondence

| Paper Reference (`arXiv:2402.09287v1`) | Lean Declaration (`Papers.arxiv_2402_09287`) | Module |
|:--- |:--- |:--- |
| Section 1, Equation (1) | `coeFn_volterraL2CLM_pow` | [VolterraPowers.lean](Papers/arxiv_2402_09287/VolterraPowers.lean) |
| Section 1, Equation (2) | `coeFn_realPart_volterraL2CLM_pow` | [VolterraPowers.lean](Papers/arxiv_2402_09287/VolterraPowers.lean) |
| Section 1, Equation (3) (repaired) | `coeFn_imaginaryPart_volterraL2CLM_pow` | [VolterraPowers.lean](Papers/arxiv_2402_09287/VolterraPowers.lean) |
| Section 2, Lemma 2.2 | `hasEigenvalue_realPart_I_pow_mul_volterraPow_iff` | [FiniteEigenvalues.lean](Papers/arxiv_2402_09287/FiniteEigenvalues.lean) |
| Section 2, Theorem 2.1 | `finite_nonZero_eigenvalues_realPart_volterraPow_of_odd`, `ncard_nonZero_eigenvalues_realPart_volterraPow_le_of_odd`, `finite_nonZero_eigenvalues_imaginaryPart_volterraPow_of_even`, `ncard_nonZero_eigenvalues_imaginaryPart_volterraPow_le_of_even` | [FiniteEigenvalues.lean](Papers/arxiv_2402_09287/FiniteEigenvalues.lean) |
| Section 2, Theorem 2.3 | `nonZero_eigenvalues_realPart_volterra`, `nonZero_eigenvalues_imaginaryPart_volterraSq`, `nonZero_eigenvalues_realPart_volterraCube`, `nonZero_eigenvalues_imaginaryPart_volterraPowFour` | [SmallPowerEigenvalues.lean](Papers/arxiv_2402_09287/SmallPowerEigenvalues.lean) |
| Section 2, Theorem 2.4 | `hasEigenvalue_imaginaryPart_volterra_iff`, `eigenvalues_imaginaryPart_volterra` | [SpectralProperties.lean](Papers/arxiv_2402_09287/SpectralProperties.lean) |
| Section 2, Theorem 2.5 | `hasEigenvalue_realPart_volterraSq_iff`, `eigenvalues_realPart_volterraSq` | [SpectralProperties.lean](Papers/arxiv_2402_09287/SpectralProperties.lean) |
| Section 2, Theorem 2.6 | `hasEigenvalue_imaginaryPart_volterraPow_neg_iff` | [SpectralProperties.lean](Papers/arxiv_2402_09287/SpectralProperties.lean) |
| Section 2, Theorem 2.7 | `pos_opNorm_realPart_volterraPow`, `hasEigenvalue_opNorm_realPart_volterraPow`, `eq_opNorm_of_hasEigenvalue_norm_eq_opNorm_realPart_volterraPow` | [SpectralProperties.lean](Papers/arxiv_2402_09287/SpectralProperties.lean) |
| Section 3, Table 1 | `existsUnique_pos_coth_eq_self`, `opNorm_realPart_volterra`, `opNorm_imaginaryPart_volterra`, `opNorm_realPart_volterraSq`, `opNorm_imaginaryPart_volterraSq`, `opNorm_realPart_volterraCube`, `opNorm_imaginaryPart_volterraPowFour` | [OperatorNorms.lean](Papers/arxiv_2402_09287/OperatorNorms.lean) |
| Section 3, Theorem 3.1 & Equation (12) | `hilbertSchmidtNorm_realPart_volterraPow`, `hilbertSchmidtNorm_imaginaryPart_volterraPow` | [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean) |
| Section 3, Remark, Equation (13) | `hilbertSchmidtNorm_realPart_eq_div_sqrt_two_volterraPow`, `hilbertSchmidtNorm_imaginaryPart_eq_div_sqrt_two_volterraPow` | [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean) |
| Section 3, Theorem 3.2 (repaired) | `opNorm_realPart_volterraPow_bounds`, `opNorm_imaginaryPart_volterraPow_bounds` | [OperatorNorms.lean](Papers/arxiv_2402_09287/OperatorNorms.lean) |
| Section 3, Equation (14) | `hilbertSchmidtNorm_sq_div_hilbertSchmidtNorm_le_opNorm`, `norm_le_hilbertSchmidtNorm_of_energy_ne_top` | [Defs.lean](Papers/arxiv_2402_09287/Defs.lean) |
| Section 3, Lemma 3.3 (repaired) | `le_hilbertSchmidtNorm_realPart_volterraPow_sq` | [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean) |
| Section 3, Lemma 3.4 | `realPart_volterraPow_sq_sub_imaginaryPart_volterraPow_sq`, `hilbertSchmidtNorm_realPart_sq_sub_imaginaryPart_sq` | [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean) |
| Section 3, Lemma 3.5 (repaired) | `le_hilbertSchmidtNorm_imaginaryPart_volterraPow_sq` | [HilbertSchmidtNorms.lean](Papers/arxiv_2402_09287/HilbertSchmidtNorms.lean) |
| Section 3, Remarks (i)–(ii) | `factorial_mul_opNorm_realPart_volterraPow_asymptotic`, `tendsto_centralBinom_inv_zero` | [OperatorNorms.lean](Papers/arxiv_2402_09287/OperatorNorms.lean) |
| Section 4, Table 2 | `numericalRange_realPart_volterra`, `numericalRange_imaginaryPart_volterra`, `numericalRange_realPart_volterraSq`, `numericalRange_imaginaryPart_volterraSq`, `numericalRange_realPart_volterraCube`, `numericalRange_imaginaryPart_volterraPowFour` | [NumericalRanges.lean](Papers/arxiv_2402_09287/NumericalRanges.lean) |
| Section 4, Theorem 4.1 | `numericalRange_realPart_volterraPow_bounds`, `numericalRange_imaginaryPart_volterraPow` | [NumericalRanges.lean](Papers/arxiv_2402_09287/NumericalRanges.lean) |
| Section 4, Accretivity & Corollary 4.2 | `isAccretive_volterraL2CLM`, `not_isAccretive_volterraL2CLM_pow`, `not_isDissipative_volterraL2CLM_pow` | [NumericalRanges.lean](Papers/arxiv_2402_09287/NumericalRanges.lean) |
| Section 4, Theorem 4.3 & Equation (15) | `re_inner_volterra_eq_two_mul_norm_realPart_sq`, `re_inner_volterraSq_eq_norm_realPart_sq_sub_norm_imaginaryPart_sq`, `re_inner_linear_comb_volterra_eq`, `isAccretive_linear_comb_volterra_iff` | [Accretivity.lean](Papers/arxiv_2402_09287/Accretivity.lean) |
| Section 4, Corollary 4.4 (resolvent bound) | `isUnit_one_add_linear_comb_volterra`, `norm_one_add_linear_comb_volterra_inv_le_one` | [Accretivity.lean](Papers/arxiv_2402_09287/Accretivity.lean) |
