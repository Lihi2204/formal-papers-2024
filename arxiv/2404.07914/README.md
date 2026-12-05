# Convergence, Divergence, and Inherent Oscillations in MFS Solutions of Two-Dimensional Laplace-Neumann Problems (`arXiv:2404.07914`)

Lean 4 formalization of Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis, *Convergence, divergence, and inherent oscillations in MFS solutions of two-dimensional Laplace-Neumann problems* (`arXiv:2404.07914v1`, submitted 2024-04-11).

## Formalization Notes

Source: Georgios D. Kolezas, George Fikioris, and John A. Roumeliotis, *Convergence, divergence, and inherent oscillations in MFS solutions of two-dimensional Laplace-Neumann problems* (`arXiv:2404.07914v1`, `ex_article.tex`).

### Asymptotic Prefactor Notes

#### 1. Non-uniformity of the oscillatory current prefactor in Section 5 (eq. (47))

- **Source statement**: In the unphysical regime $\rho_{\mathrm{aux}} < \rho_{\mathrm{cri}}$ ($t = \rho_{\mathrm{cri}}/\rho_{\mathrm{aux}} > 1$) for odd $N = 2K + 1$, Section 5, eq. (47) states
  $$I'_\ell \sim \frac{2I}{N} \frac{(-1)^\ell t^{\frac{N+1}{2}}(t - 1)\cos\frac{\pi\ell}{N}}{t^2 - 2t\cos\frac{2\pi\ell}{N} + 1} \quad \text{as } N \to \infty.$$
- **Note**: Substituting the fixed-$m$ asymptotic $I^{(m)} \sim (I/N) t^m$ across all $m = 1, \dots, (N-1)/2$ is not uniform near $m \approx (N-1)/2$, where $I^{((N-1)/2)}$ receives an extra factor $(1 + a)/(1 + b)$ with $a = \rho_{\mathrm{cyl}}/\rho_{\mathrm{fil}}$ and $b = \rho_{\mathrm{aux}}/\rho_{\mathrm{cyl}}$ ($b < a < 1$). Consequently, the leading oscillatory amplitude differs by an explicit $(a, b)$-dependent constant factor strictly greater than $1$.
- **Formalized bound**: In `Papers/arxiv_2404_07914/ExteriorMASTraditionalAsymptotics.lean`, theorem `Papers.arxiv_2404_07914.extTradCurrent_unphysical_erratum_lower` proves that for every $I > 0$ and $0 < \rho_{\mathrm{aux}} < \rho_{\mathrm{cri}} < \rho_{\mathrm{cyl}} < \rho_{\mathrm{fil}}$, for all sufficiently large $K$ ($N = 2K + 1$),
  $$I'_0 \ge \left(1 + \frac{t - 1}{2t}\frac{a - b}{1 + b}\right) \frac{2I}{N}\frac{t^{K+1}(t - 1)}{t^2 - 2t + 1},$$
  so the ratio of $I'_0$ to the stated expression remains strictly bounded above $1$ as $K \to \infty$.

#### 2. Odd-$N$ prefactor in the traditional-MAS condition number in Section 5 (eq. (49))

- **Source statement**: Section 5, eq. (49) states for the $\ell_2$ condition number $\kappa'$ of the traditional-FS circulant system matrix:
  $$\kappa' \sim \left(\frac{\rho_{\mathrm{cyl}}}{\rho_{\mathrm{aux}}}\right)^{\frac{N}{2}} \quad \text{as } N \to \infty.$$
- **Note**: For even $N = 2K$, the minimum singular value is $N B^{(K)} = \frac{N b^K}{1 - b^{2K}}$ ($b = \rho_{\mathrm{aux}}/\rho_{\mathrm{cyl}}$) and the maximum singular value is $N B'^{(0)} = \frac{N}{1 - b^{2K}}$, so $\kappa' = b^{-K} = (\rho_{\mathrm{cyl}}/\rho_{\mathrm{aux}})^{N/2}$ has prefactor $1$. For odd $N = 2K + 1$, the minimum singular value occurs at $m = K$ with $N B^{(K)} = \frac{N}{2}\frac{b^{K+1} + b^K}{1 - b^{2K+1}}$, yielding
  $$\kappa' = \frac{2}{b^K (1 + b)} = \frac{2\sqrt{b}}{1 + b}\left(\frac{\rho_{\mathrm{cyl}}}{\rho_{\mathrm{aux}}}\right)^{\frac{N}{2}},$$
  whose prefactor $2\sqrt{b}/(1 + b)$ is strictly less than $1$ for every $0 < b < 1$.
- **Formalized exact formulas**: In `Papers/arxiv_2404_07914/ExteriorMASTraditionalAsymptotics.lean`, `l2CondNumber_extTradSys_eq_even` and `l2CondNumber_extTradSys_eq_odd` give the exact finite-$N$ condition numbers for even and odd $N$, and `l2CondNumber_extTradSys_odd_ratio_lt_one` proves that for all $K \ge 1$ and $0 < \rho_{\mathrm{aux}} < \rho_{\mathrm{cyl}}$,
  $$\frac{\kappa'}{(\rho_{\mathrm{cyl}}/\rho_{\mathrm{aux}})^{N/2}} = \frac{2\sqrt{b}}{1 + b} < 1.$$

### Domain, Convention, and Notation Adjustments

- **Section 2, eqs. (3)–(4) (`x ≠ 0` reflection domain)**: The reflection identity $J(m, x, 1) + J(m, 1/x, 1) = 2\pi$ (for $m = 0$) or $0$ (for $m \ge 1$) used to derive the $0 \le x < 1$ cases of eqs. (3)–(4) from the $x > 1$ cases requires $x \ne 0$. In `Papers/arxiv_2404_07914/PoissonIntegrals.lean`, `mfsIntegral_one_add_inv` states this $x \ne 0$ hypothesis explicitly, while the $x = 0$ endpoint of eqs. (3)–(4) is integrated directly (`poissonKernelIntegral_zero_of_lt_one`, `poissonKernelIntegral_pos_of_lt_one`, and their $[0, 2\pi]$ counterparts).
- **Section 2, eq. (5) ($\rho_1 = 0$ endpoint)**: The side condition is stated as $0 \le \rho_1 < \rho_2$ with prefactor $-1/(2\rho_1)$ outside the sum, which is indeterminate at $\rho_1 = 0$. Cancelling one factor of $\rho_1/\rho_2$ gives the pole-free series $-\frac{1}{2\rho_2}\sum_{n \ne 0}(\rho_1/\rho_2)^{|n|-1}e^{in\theta}$ (`hasSum_poissonRatio_lt_of_nonneg` in `PoissonIntegrals.lean`), valid for all $0 \le \rho_1 < \rho_2$, while the uncancelled form (`hasSum_poissonRatio_lt`) holds for $0 < \rho_1 < \rho_2$.
- **Section 4.2, eq. (33) (centered-oscillation non-uniformity)**: In the unphysical regime $\rho_{\mathrm{aux}} < \rho_{\mathrm{cri}}$ ($t = \rho_{\mathrm{cri}}/\rho_{\mathrm{aux}} > 1$), the dominant mean asymptotic $I_\ell \sim (I/N)t^N$ holds rigorously (`tendsto_extBoundedCurrent_unphysical_mean` in `ExteriorMASBoundedAsymptotics.lean`), whereas the subdominant oscillatory prefactor in eq. (33) inherits the same non-uniformity near $m \approx (N-1)/2$ as in Section 5, eq. (47). In `ExteriorMASBoundedAsymptotics.lean`, `extBoundedCurrent_unphysical_oscillation_lower` establishes an unconditional exponential lower bound on the centered oscillation $|I_0 - I^{(0)}|$ without asserting the non-uniform subdominant prefactor.
- **Section 4.4 and Section 2, eq. (8) (eigenvalue scaling)**: With the $1/N$ DFT normalization of eq. (8), the eigenvalues of the symmetric circulant matrix with first row $B$ are $N B^{(m)}$ (`circEigenvalue` in `CirculantDFT.lean`) rather than $B^{(m)}$, and in general the singular values are $|N B^{(m)}|$; the factor $N$ cancels in the condition-number ratio $B^{(1)}/B^{(0)}$.
- **Section 7.2, Figure 3 caption (rounded confocal axes)**: The parameter values $a/d_{\mathrm{ref}} = 6$, $b/d_{\mathrm{ref}} = 3$, $a_{\mathrm{aux}}/d_{\mathrm{ref}} = 5.2222$, $b_{\mathrm{aux}}/d_{\mathrm{ref}} = 0.5205$ are 4-decimal rounded values ($5.2222^2 - 0.5205^2 \approx 27.0005$ vs. $6^2 - 3^2 = 27$). In `EllipticCylinder.lean` (`ellipticCylinder_witness`), the auxiliary ellipse is parameterized directly by its exact confocal elliptic coordinate $\xi_{\mathrm{aux}} = \frac{1}{2}\xi_{\mathrm{sing}} > 0$ so that $a_{\mathrm{aux}}^2 - b_{\mathrm{aux}}^2 = a^2 - b^2 = 27$ holds identically.
- **Section 7.3 (source/collocation upper-index typo)**: In the prose introducing eq. (56), both the $N$ auxiliary source indices $\ell$ and the $N$ collocation indices $p$ are listed as $0, 1, \dots, N$ rather than $0, 1, \dots, N - 1$ (whereas the sum in eq. (56) runs over $\ell = 0, \dots, N - 1$). In `InteriorCircularProblem.lean`, both sets of $N$ points are indexed by `Fin N` ($0, 1, \dots, N - 1$).
- **Section 7.3, Case 2 (interior centered-oscillation non-uniformity)**: In the unphysical interior regime $\rho_{\mathrm{aux}} > \rho_{\mathrm{cri}}$, the source refers back to eq. (33) with $t = \rho_{\mathrm{aux}}/\rho_{\mathrm{cri}} > 1$, which is subject to the same non-uniformity near $m \approx (N-1)/2$ for the subdominant oscillatory term. In `InteriorCircularProblem.lean`, `tendsto_intCurrent_unphysical_mean` proves the dominant mean asymptotic $(I/N)t^N$ and `intCurrent_unphysical_oscillation_lower` proves an unconditional exponential lower bound on the centered oscillation $|I_0 - I^{(0)}|$.

## Source & Attribution

- **Title**: *Convergence, divergence, and inherent oscillations in MFS solutions of two-dimensional Laplace-Neumann problems*
- **Author(s)**: Georgios D. Kolezas, George Fikioris, John A. Roumeliotis
- **Copyright**: Copyright © 2024 Georgios D. Kolezas, George Fikioris, John A. Roumeliotis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.07914 (`arXiv:2404.07914v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, exact linear-algebraic and Fourier-series formulas, boundary-value problems, large-$N$ asymptotic regimes, condition-number formulas, and convergence/divergence theorems in Sections 2–7 and Appendices A–C of `ex_article.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical MATLAB solver plots and floating-point wordlength remarks in Sections 6 and 7.1 are represented by exact parameter witnesses and spectral conditioning bounds rather than floating-point simulations. Two asymptotic prefactor discrepancies in Section 5 of `arXiv:2404.07914v1` are documented with compiling Lean counterexamples and exact sharp formulas in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2404_07914.lean`: Top-level umbrella module re-exporting all formalization modules under `namespace Papers.arxiv_2404_07914`.
- `Papers/arxiv_2404_07914/PoissonIntegrals.lean`: Preliminary elliptic-Neumann definite integral $J(m, x, y)$, contour evaluation (Appendix A), Poisson-kernel integrals, and logarithmic and Poisson Fourier series (Section 2, Appendix C).
- `Papers/arxiv_2404_07914/CirculantDFT.lean`: Discrete Fourier transform (DFT), inverse DFT, root-of-unity orthogonality, symmetric circulant diagonalization (Section 2, Appendix B), and exact $\ell_2$ matrix condition number formulas (Sections 4.4 and 5).
- `Papers/arxiv_2404_07914/ExteriorProblem.lean`: Exterior circular magnetostatic Laplace-Neumann problem formulation, Neumann self-consistency condition, critical image radius $\rho_{\mathrm{cri}} = \rho_{\mathrm{cyl}}^2 / \rho_{\mathrm{fil}}$, and exact image-series solution (Section 3).
- `Papers/arxiv_2404_07914/ExteriorMASBounded.lean`: Exterior circular Method of Auxiliary Sources (MAS) with bounded fundamental solutions $\ln(R_\ell/\rho)$, finite-$N$ circulant system and exact DFT solution (Section 4.1, Appendix B), critical-radius exact reduction $\rho_{\mathrm{aux}} = \rho_{\mathrm{cri}}$ (Section 4.2 Case 3), condition number $\kappa$ (Section 4.4), and Section 6 parameter witness ($N = 81$).
- `Papers/arxiv_2404_07914/ExteriorMASBoundedAsymptotics.lean`: Large-$N$ current asymptotics in the physical ($\rho_{\mathrm{aux}} > \rho_{\mathrm{cri}}$) and unphysical/oscillating ($\rho_{\mathrm{aux}} < \rho_{\mathrm{cri}}$) regimes (Section 4.2 Cases 1–2) and convergence of the scattered potential $A_{z,N}^{\mathrm{sc}} \to A_z^{\mathrm{sc}}$ in all regimes (Section 4.3).
- `Papers/arxiv_2404_07914/ExteriorMASTraditional.lean`: Exterior circular MAS with traditional logarithmic fundamental solutions $\ln(R_\ell/d_{\mathrm{ref}})$, shifted circulant system, exact DFT coefficients, and current shift relation (Section 5).
- `Papers/arxiv_2404_07914/ExteriorMASTraditionalAsymptotics.lean`: Large-$N$ current asymptotics, potential convergence, exact $\ell_2$ condition number $\kappa'$ for even and odd $N$ (Section 5), low-pass filter insensitivity bound (Section 4.5), and adjusted formulations for the two Section 5 asymptotic prefactor discrepancies.
- `Papers/arxiv_2404_07914/EllipticCylinder.lean`: Exterior elliptic cylinder Laplace-Neumann problem in elliptic coordinates $(\xi, \eta)$, self-consistency condition, Fourier-cosine series and closed-form exact scattered potential, 2D harmonicity, and confocal elliptic MAS setup (Section 7.2, Appendix C).
- `Papers/arxiv_2404_07914/InteriorCircularProblem.lean`: Interior circular cavity Laplace-Neumann problem, exact image potential, traditional-FS MAS circulant system and Kelvin-inversion duality, Case 1 convergence to the continuous surface current density $K_z(\phi)$ (including the exterior analogues in Sections 4.2 and 5) and to the exact potential, and Case 2 exponential potential divergence vs. spatial gradient / magnetic-field convergence (Section 7.3).
