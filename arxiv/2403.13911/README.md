# A Particle-in-Fourier Method with Semi-Discrete Energy Conservation for Non-Periodic Boundary Conditions (`arXiv:2403.13911`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, conservation laws, error estimates, and analytical benchmarks in Changxiao Nigel Shen, Antoine Cerfon, and Sriramkrishnan Muralikrishnan, *"A particle-in-Fourier method with semi-discrete energy conservation for non-periodic boundary conditions"* (`arXiv:2403.13911v3`).

## Formalization Notes

The following minor sign and normalization discrepancies appear in the compiled LaTeX source (`FSPIF.tex`, `arXiv:2403.13911v3`). Each discrepancy is documented with a compiling Lean counterexample on the paper's actual function spaces and proved in its amended form.

### 1. Sign in the Manufactured 2D Gaussian Poisson Potential (§4.1, Eq. (109))

* **Source statement**: For the 2D Gaussian charge density $\rho(\mathbf{x}) = \frac{q}{2\pi\sigma^2}\sum_j \exp(-\|\mathbf{X}_j - \mathbf{x}\|^2 / (2\sigma^2))$ (Eq. (108)), Eq. (109) writes
  $$\varphi(\mathbf{x}) = \frac{q}{4\pi}\sum_j -\left(\mathrm{Ei}\!\left(\frac{\|\mathbf{X}_j - \mathbf{x}\|^2}{2\sigma^2}\right) - \log(\|\mathbf{X}_j - \mathbf{x}\|^2)\right)$$
  with a positive argument inside $\mathrm{Ei}$ and an outer minus sign.
* **Mathematical resolution**: With $+\|\mathbf{X}_j - \mathbf{x}\|^2/(2\sigma^2)$ inside $\mathrm{Ei}$, differentiating gives $-\Delta \varphi_{\mathrm{printed}}(\mathbf{x}) = \frac{q}{2\pi\sigma^2}\exp(+\|\mathbf{X}_0 - \mathbf{x}\|^2/(2\sigma^2)) \neq \rho(\mathbf{x})$ for $q \neq 0$, which grows exponentially rather than decaying at infinity. Using the negative argument $-\|\mathbf{X}_j - \mathbf{x}\|^2/(2\sigma^2)$ without the outer minus sign,
  $$\varphi(\mathbf{x}) = \frac{q}{4\pi}\sum_j \left(\mathrm{Ei}\!\left(-\frac{\|\mathbf{X}_j - \mathbf{x}\|^2}{2\sigma^2}\right) - \log(\|\mathbf{X}_j - \mathbf{x}\|^2)\right),$$
  extends real-analytically across $\mathbf{x} = \mathbf{X}_j$ and solves $-\Delta \varphi = \rho$ on all of $\mathbb{R}^2$.
* **Formalized verification** (`Papers/arxiv_2403_13911/ShapeFunctions.lean`):
  * Counterexamples: `Papers.arxiv_2403_13911.neg_laplacian_gaussianPotential2DPrinted_single` and `Papers.arxiv_2403_13911.neg_laplacian_gaussianPotential2DPrinted_ne_charge`.
  * Repaired regularity and PDE solution: `Papers.arxiv_2403_13911.contDiff_gaussianPotential2D` and `Papers.arxiv_2403_13911.neg_laplacian_gaussianPotential2D`.

### 2. Fourier Spectrum of the $l$-th Order 2D Radial B-Spline (Appendix A, Eq. (119))

* **Source statement**: For $S_0(\mathbf{x}) = \frac{4}{\pi}\mathbf{1}_{\|\mathbf{x}\| < 1/2}$ on $\mathbb{R}^2$ (Eq. (117)) and $S_l = S_0 * S_{l-1}$ for $l \ge 1$ (Eq. (118)), Eq. (119) states $\hat{S}_l(\mathbf{k}) = (J_1(k)/k)^l$ where $k = \|\mathbf{k}\|$.
* **Mathematical resolution**: Because $S_0$ is supported on the disk of radius $1/2$ and satisfies $\int_{\mathbb{R}^2} S_0(\mathbf{x})\,d\mathbf{x} = 1$, its 2D Fourier transform is $\hat{S}_0(\mathbf{k}) = \frac{2 J_1(k/2)}{k/2}$ (with $\hat{S}_0(\mathbf{0}) = 1$), and $l$-fold convolution with $S_0$ yields
  $$\hat{S}_l(\mathbf{k}) = \left(\frac{2 J_1(k/2)}{k/2}\right)^{l+1}.$$
  By contrast, $(J_1(k)/k)^l \to (1/2)^l \neq 1$ as $k \to 0$ for $l \ge 1$, and $(J_1(k)/k)^0 = 1 \neq \hat{S}_0(\mathbf{k})$ for $l = 0$.
* **Formalized verification** (`Papers/arxiv_2403_13911/ShapeFunctions.lean`):
  * Counterexamples: `Papers.arxiv_2403_13911.tendsto_besselJ_one_div_pow`, `Papers.arxiv_2403_13911.exists_fourierPhys_radialBSpline2D_one_ne_printed`, and `Papers.arxiv_2403_13911.exists_fourierPhys_radialBSpline2D_zero_ne_printed`.
  * Repaired spectrum: `Papers.arxiv_2403_13911.fourierPhys_radialBSpline2D`.

### 3. Prefactor and Fourier Transform of the Spatially Truncated Gaussian Shape Function (Appendix A, Eqs. (120)–(121))

* **Source statement**: On $\mathbb{R}^2$, Eq. (120) writes $S^R(\mathbf{x}; \sigma) = (2\pi\sigma^2)^{-1/2} \exp(-\|\mathbf{x}\|^2 / (2\sigma^2))$ for $\|\mathbf{x}\| < R$, and Eq. (121) writes $\hat{S}^R(\mathbf{k}; \sigma) = \exp(-\sigma^2 k^2 / 2)\,\mathrm{Re}\,\mathrm{erf}(R/(\sqrt{2}\sigma) + i\mathbf{k}\sigma/\sqrt{2})$.
* **Mathematical resolution**: The factor $(2\pi\sigma^2)^{-1/2}$ is the 1D Gaussian normalization (the 2D normalization is $(2\pi\sigma^2)^{-1}$), and $\exp(-\sigma^2 k^2 / 2)\,\mathrm{Re}\,\mathrm{erf}(R/(\sqrt{2}\sigma) + ik\sigma/\sqrt{2})$ is the 1D Fourier transform on $[-R, R]$, whereas the 2D radial Fourier transform on $\|\mathbf{x}\| < R$ is given by the Hankel integral $\frac{1}{\sigma^2}\int_0^R r \exp(-r^2/(2\sigma^2)) J_0(kr)\,dr$. At $\sigma = 1$, $R = \sqrt{2}$, and $\mathbf{k} = \mathbf{0}$, the 2D radial integral equals $1 - e^{-1}$, whereas Eq. (121) evaluates to $\mathrm{erf}(1) > 1 - e^{-1}$.
* **Formalized verification** (`Papers/arxiv_2403_13911/ShapeFunctions.lean`):
  * Counterexamples: `Papers.arxiv_2403_13911.truncGaussian2D_zero_lt_erf_one_lt_truncGaussian2DPaper` and `Papers.arxiv_2403_13911.exists_fourierPhys_truncGaussian2D_ne_erf_formula`.
  * Repaired 1D and 2D transforms: `Papers.arxiv_2403_13911.fourierPhys_truncGaussian1D`, `Papers.arxiv_2403_13911.fourierPhys_truncGaussian2D`, and `Papers.arxiv_2403_13911.fourierPhys_truncGaussian2DPaper`.

## Source & Attribution

- **Title**: *A particle-in-Fourier method with semi-discrete energy conservation for non-periodic boundary conditions*
- **Author(s)**: Changxiao Nigel Shen, Antoine Cerfon, Sriramkrishnan Muralikrishnan
- **Copyright**: Copyright © 2024 Changxiao Nigel Shen, Antoine Cerfon, Sriramkrishnan Muralikrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13911 (`arXiv:2403.13911`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2403_13911` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The formalization covers all analytical definitions, identities, conservation laws, second-order convergence theorems, and manufactured analytical test formulas in `arXiv:2403.13911v3`, §§2–4 and Appendix A; empirical numerical timing plots and simulation figures in §4 are outside the scope of formal proof. Three minor sign and normalization discrepancies in the source formulas are documented with compiling counterexamples and proved repairs in `## Formalization Notes`.

## Module Map

* [`Papers/arxiv_2403_13911.lean`](Papers/arxiv_2403_13911/): root export module re-exporting all six formalization components.
* [`VicoGreen.lean`](Papers/arxiv_2403_13911/VicoGreen.lean) (§2.3, §3.1, §3.2):
  * Vico–Greengard–Ferrando spatially truncated free-space Poisson kernels `vicoGreen3D` and `vicoGreen2D` (`Eqs. (17)–(18)`), exact physical-space agreement with the 3D/2D Newtonian potentials on `[-1/2, 1/2]^d` for `L > √d` (`Eq. (19)`), and closed-form Lebesgue Fourier transforms `vicoFourier3D` and `vicoFourier2D` (`Eq. (20)`) with continuity at `k = 0`.
  * Gridless free-space particle-in-Fourier (FSPIF) mollified support geometry (`expandedUnitBox d (2 * R) ⊆ Metric.ball x₀ L` whenever `√d + 2R ≤ L`, `Eq. (31)`), support radius bounds `L + R ≥ √d + 3R` and `L + 2R ≥ √d + 4R`, exact invariance of the mollified potential `ψ` and electric field `ℰ = -∇ψ` on `[-1/2, 1/2]^d`, and Fourier convolution multipliers `ĝ^L(k) Ŝ(k)` and `ĝ^L(k) Ŝ(k)²`.
  * Alias-free evaluation of the precomputed 2D grid convolution (`Eq. (32)`) via doubly extended `(2Ng) × (2Ng)` zero-padding (`precompCircularConv2D_eq_aperiodicConv2D`).
* [`VlasovPoisson.lean`](Papers/arxiv_2403_13911/VlasovPoisson.lean) (§2, §2.1, §2.2, §3.1, §3.4, §3.5):
  * Continuous Vlasov–Poisson system in a uniform external magnetic field `B₀` (`Eqs. (1)–(3)`), Newton–Lorentz characteristics, and kinetic power balance.
  * Particle-in-cell (PIC) charge spreading (`Eq. (4)`), continuous and discrete charge conservation, grid DFT (`Eq. (5)`), spectral Poisson potential and electric field solvers (`Eqs. (6)–(7)`), and spreading–interpolation adjointness (`Eq. (9)`).
  * Type-1 and Type-2 non-uniform Fourier transforms (`Eqs. (13)–(14)`), Hermitian NUFFT duality, periodic and full-space PIF Fourier charge deposition (`Eqs. (10)–(12)`), and exact continuous-time PIF momentum and Hamiltonian energy conservation (`Eqs. (60)–(75)`, `Eqs. (99)–(107)`).
* [`ShapeFunctions.lean`](Papers/arxiv_2403_13911/ShapeFunctions.lean) (§4.1, §4.2, Appendix A):
  * Two-dimensional radially symmetric B-splines `radialBSpline2D` (`Eqs. (117)–(118)`), unit mass, continuity for `l + 1 ≥ 1`, and exact Fourier–Bessel spectrum `(2 J₁(k/2) / (k/2))^{l+1}` (`Eq. (119)`).
  * 1D and 2D spatially truncated Gaussian Fourier transforms via `Complex.erf` (`Eqs. (120)–(121)`), manufactured 2D Gaussian Poisson charge density and real-analytic exponential-integral potential (`Eqs. (108)–(110)`), and the initial magnetized beam phase-space distribution (`Eqs. (111)–(112)`).
* [`DirichletPotential.lean`](Papers/arxiv_2403_13911/DirichletPotential.lean) (§3.3, §4.4):
  * General and unit-disk potential-theoretic Dirichlet splitting `φ = φ^P + φ^H` (`Eqs. (33)–(36)`), explicit unit-disk Poisson integral and electric-field boundary integrals (`Eqs. (37)–(39)`), and $N_B$-point periodic trapezoidal quadrature (`Eqs. (40)–(42)`) with convergence for continuous data and $O(N_B^{-2})$ error bounds for $C^2$ data.
  * Harmonic mean-value boundary reduction for radially symmetric shape functions (`Eqs. (43)–(51)`), mollified harmonic electric field `ℰ^H`, harmonic electrostatic energy identity `U_E^H = (q/2) ∑_j ψ^H(X_j)` (`Eqs. (52)–(55)`), manufactured harmonic test `u(x, y) = x² - y² + 2` (`Eqs. (113)–(114)`), and conducting-cylinder Dirichlet benchmarks (`Eqs. (115)–(116)`).
* [`BorisIntegration.lean`](Papers/arxiv_2403_13911/BorisIntegration.lean) (§3.1, §3.3, §3.4, §3.5, §4.2, §4.4):
  * Physical-space mollified potential and electric-field convolution identities (`Eqs. (21)–(28)`), upscaled FSPIF wavevectors and NUFFT acceleration synthesis (`Eqs. (56)–(59)`), 3D Boris magnetized particle pusher with Cayley isometric rotation and exact `E = 0` kinetic energy conservation, and instantiation of the mollified Dirichlet boundary reduction on rescaled 2D radial B-splines at `R = 1 / Nm`.
* [`LeapfrogEnergy.lean`](Papers/arxiv_2403_13911/LeapfrogEnergy.lean) (§3.5.1):
  * Staggered and midpoint-rule leapfrog time-stepping operators (`Eqs. (76)–(83)`, `Eqs. (89)–(95)`), second-order potential and kinetic energy expansions (`Eqs. (84)–(88)`, `Eqs. (96)–(97)`), and second-order single-step total energy conservation `U_K^{n+1} + U_E^{n+1} = U_K^n + U_E^n + O(Δt²)` (`Eq. (98)`) for general, periodic, and Vico–Greengard–Ferrando free-space spectral kernels.
