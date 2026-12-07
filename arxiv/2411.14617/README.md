# Data assimilation in 2D incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog finite difference scheme run backward in time (`arXiv:2411.14617`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the analytical, spectral-stability, data-assimilation, and time-filtering results of Alfred S. Carasso, *Data assimilation in 2D incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog finite difference scheme run backward in time* (`arXiv:2411.14617`, 2024 NIST Technical Note 2299, DOI `10.6028/NIST.TN.2299`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following three numerical constant discrepancies occur in the printed formulas of Section 5 of Alfred S. Carasso, *Data assimilation in 2D incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog finite difference scheme run backward in time* (`arXiv:2411.14617`, `CarassoSubmit.tex`). Each printed inequality is shown not to hold as stated via counterexample on a smooth single-mode solution in [LinearErrata.lean](Papers/arxiv_2411_14617/LinearErrata.lean), and the sharp corrected bounds are proved in [LinearStability.lean](Papers/arxiv_2411_14617/LinearStability.lean) and [DataAssimilation.lean](Papers/arxiv_2411_14617/DataAssimilation.lean).

### 1. Centered Leapfrog Truncation Error Constant (`1/6` vs. `1/3`)

- **Source locations**:
  - Section 5, Eq. `(25)` (`CarassoSubmit.tex:329`).
  - Section 5, first inequality of Eq. `(43)` (in Lemma 2; `CarassoSubmit.tex:449`).
- **Printed statement**:
  $$\|\tau^n\|_2 \le \frac{1}{6} |\Delta t|^3 |||\omega_{ttt}|||_{2,\infty}, \qquad 1 \le n \le N.$$
- **Mathematical analysis**: Expanding $\omega(\cdot, (n \pm 1)\Delta t)$ to third order around $t_n = n \Delta t$ gives
  $$\tau^n = \omega(\cdot, (n+1)\Delta t) - \omega(\cdot, (n-1)\Delta t) - 2\Delta t\,\omega_t(\cdot, n\Delta t) = \frac{1}{2} \int_0^{\Delta t} (\Delta t - s)^2 \bigl(\omega_{ttt}(\cdot, n\Delta t + s) + \omega_{ttt}(\cdot, n\Delta t - s)\bigr)\,ds.$$
  Each of the forward and backward Taylor remainders contributes $\frac{1}{6} |\Delta t|^3 |||\omega_{ttt}|||_{2,\infty}$, so the triangle inequality yields the sharp bound
  $$\|\tau^n\|_2 \le \frac{1}{3} |\Delta t|^3 |||\omega_{ttt}|||_{2,\infty}$$
  (`Papers.arxiv_2411_14617.norm_truncError_le` in [LinearStability.lean](Papers/arxiv_2411_14617/LinearStability.lean)).
- **Counterexample**: `Papers.arxiv_2411_14617.erratum_truncError_one_sixth_false` in [LinearErrata.lean](Papers/arxiv_2411_14617/LinearErrata.lean) exhibits the smooth single-mode solution $\omega(x, y, t) = e^{-8\pi^2 t} e^{2\pi i (x - y)}$ with $\nu = a = b = T = 1$, $p = 2$, $J = 1$, $\Delta t = 1/200$, $N = 199$, and $n = 1$, where $\|\tau^1\|_2 > 0.012 > 0.011 > \frac{1}{6}|\Delta t|^3 |||\omega_{ttt}|||_{2,\infty}$.

### 2. Missing Square Inside the Splitting Factor $B$

- **Source location**: Section 5, Eq. `(45)` (defining $B$ in Lemma 2; `CarassoSubmit.tex:459`).
- **Printed statement**:
  $$B = \left\{1 + \frac{8}{3} (\Delta t)^2 \frac{|||P L \omega|||_{2,\infty}}{|||P \omega|||_{2,\infty}}\right\}^{1/2}.$$
- **Mathematical analysis**: Bounding $\|G V^n - \Lambda G V^n\|_2$ via $1 - e^{-x} \le x$ produces the $L^2$ norm combination
  $$\sqrt{3}\,\gamma |\Delta t| \left(\|P \omega^n\|_2^2 + \frac{8}{3}(\Delta t)^2 \|P L \omega^n\|_2^2\right)^{1/2} \le \sqrt{3}\,\gamma |\Delta t| \left\{1 + \frac{8}{3}(\Delta t)^2 \left(\frac{|||P L \omega|||_{2,\infty}}{|||P \omega|||_{2,\infty}}\right)^2\right\}^{1/2} |||P \omega|||_{2,\infty},$$
  so the norm ratio inside $B$ must be squared (`Papers.arxiv_2411_14617.sharpB` in [LinearStability.lean](Papers/arxiv_2411_14617/LinearStability.lean)). When $\frac{8}{3}(\Delta t)^2 |||P L \omega|||_{2,\infty} / |||P \omega|||_{2,\infty} > 1$, omitting the square strictly underestimates $B$.
- **Counterexample**: `Papers.arxiv_2411_14617.erratum_lemma2_unsquared_B_false` in [LinearErrata.lean](Papers/arxiv_2411_14617/LinearErrata.lean) exhibits the advection-dominated single-mode solution $\omega_0(x, y) = e^{2\pi i x}$ with $\nu = b = 1$, $a = 100$, $p = 2$, $J = 1000$, $\gamma = 4\lambda_J^{1-p}$, $T = 1/100$, $\Delta t = 1/200$, and $n = 1$, where $\|G V^1 - \Lambda G V^1\|_2$ strictly exceeds $\gamma B_{\mathrm{paper}} \sqrt{3} |\Delta t| |||P \omega|||_{2,\infty}$.

### 3. Truncation Coefficient $(24 \lambda_J)^{-1}$ vs. $(12 \lambda_J)^{-1}$ in Theorems 1–2 and Section 5.1

- **Source locations**:
  - Section 5, Eq. `(46)` (in Theorem 1; `CarassoSubmit.tex:483`).
  - Section 5, Eq. `(51)` (in Theorem 2; `CarassoSubmit.tex:542`).
  - Section 5.1, Eq. `(53)` (`CarassoSubmit.tex:565`).
- **Printed statement**: The truncation-error term in Theorems 1 and 2 and the coefficient $K_3$ in Eq. `(53)` are printed with prefactor $(24 \lambda_J)^{-1}$:
  $$(24 \lambda_J)^{-1} (\Delta t)^2 \bigl\{\exp(4 \lambda_J t_n) - 1\bigr\} |||\omega_{ttt}|||_{2,\infty}.$$
- **Mathematical analysis**: Summing the discrete Gronwall recurrence $e_{m+1} \le (1 + 4|\Delta t|\lambda_J) e_m + \|\tau^m\|_2$ with the sharp bound $\|\tau^m\|_2 \le \frac{1}{3}|\Delta t|^3 |||\omega_{ttt}|||_{2,\infty}$ divides $\frac{1}{3}|\Delta t|^3$ by $4|\Delta t|\lambda_J$, giving the sharp coefficient
  $$(12 \lambda_J)^{-1} (\Delta t)^2 \bigl\{\exp(4 \lambda_J t_n) - 1\bigr\} |||\omega_{ttt}|||_{2,\infty}$$
  (`Papers.arxiv_2411_14617.forward_error_bound` and `Papers.arxiv_2411_14617.backward_error_bound` in [LinearStability.lean](Papers/arxiv_2411_14617/LinearStability.lean), and `Papers.arxiv_2411_14617.assimK3` in [DataAssimilation.lean](Papers/arxiv_2411_14617/DataAssimilation.lean)). Note that the asymptotic $O(\Delta t)^2$ statements in Eqs. `(47)` and `(52)` remain valid unchanged.
- **Counterexamples**:
  - Forward (Theorem 1, Eq. `(46)`): `Papers.arxiv_2411_14617.erratum_thm1_twentyFourth_false` in [LinearErrata.lean](Papers/arxiv_2411_14617/LinearErrata.lean) exhibits the single-mode solution $\omega_0(x, y) = e^{2\pi i (x - y)}$ with $\nu = a = b = 1$, $p = 12$, $J = 100$, $\gamma = 4\lambda_J^{1-p}$, $T = 4 \times 10^{-7}$, $\Delta t = 10^{-7}$, $n = 4$, and exact initial data $V^1 = V^1_{\mathrm{exact}}$ ($E^1 = 0$), where $\|E^4\|_2 > 3.6 \times 10^{-16} > 3.32 \times 10^{-16}$, strictly exceeding the printed $(24 \lambda_J)^{-1}$ bound.
  - Backward (Theorem 2, Eq. `(51)`): `Papers.arxiv_2411_14617.erratum_thm2_twentyFourth_false` in [LinearErrata.lean](Papers/arxiv_2411_14617/LinearErrata.lean) exhibits the same single-mode solution with $\Delta t = -10^{-7}$, $N = 3$, $n = 3$, $\delta = 10^{-18} \ll M = 10$ ($\|V^{N+1}\|_2 \le M$), and initial vector $\tilde{V}^1 = V^1_{\mathrm{exact}}$ satisfying the Eq. `(50)` condition $\|V^1 - \tilde{V}^1\|_2 \le \delta$, where $\|E^4\|_2$ strictly exceeds the printed backward $(24 \lambda_J)^{-1}$ bound in Eq. `(51)`.

## Source & Attribution

- **Title**: *Data assimilation in 2D incompressible Navier-Stokes equations, using a stabilized explicit $O(\Delta t)^2$ leapfrog finite difference scheme run backward in time*
- **Author(s)**: Alfred S. Carasso
- **Copyright**: Copyright © 2024 Alfred S. Carasso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14617 (`arXiv:2411.14617v1`); DOI: https://doi.org/10.6028/NIST.TN.2299; 2024 NIST Technical Note 2299
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Covered mathematical content (Sections 2–6)**:
  - **Section 2**: Streamfunction–vorticity formulation of the 2D incompressible Navier–Stokes system on the unit square $(0, 1)^2$ (`TauCeti.PDE.boxDomain`) with continuous homogeneous boundary values, equivalence with the Dirichlet Poisson-eliminated vorticity evolution equation, velocity maximum norm $U_{\max}$, Reynolds number $RE = (\sqrt{A}/\nu) U_{\max}$, intensity rescaling by $0.0025$, and the Hurricane Ivan Reynolds-number setup (`NavierStokes2D.lean`).
  - **Section 3**: Knops–Payne $L^2(\Omega)$ difference energy $F(t)$, stabilizing velocity and vorticity classes $\mathcal{E}$ and $\mathcal{Q}$, differential inequality $F F'' - (F')^2 \ge a F F' - b F^2$, logarithmic-convexity interpolation $F(t) \le \Gamma(t) F(0)^{1-\mu(t)} F(T)^{\mu(t)}$, a priori uncertainty estimate $F(t) \le \Gamma(t) M^{1-\mu(t)} \delta^{\mu(t)}$, two-sided Hurricane Ivan $\mu(T/2)$ and $\Gamma(T/2)$ brackets at $T = 10^{-9}$ and $T = 10^{-8}$, non-degenerate two-solution Taylor–Green vortex witness (`0 < nsDiffEnergy`), and 2D curl / radial Poincaré bridge linking `IsStreamVorticityNS` directly to the Knops–Payne a priori bound (`KnopsPayneODE.lean`, `KnopsPayne.lean`, `KnopsPayneWitness.lean`).
  - **Sections 4 & 6**: Periodic $L^2(\mathbb{T}^2)$ Fourier multipliers $P = (-\nu \Delta)^p$, $S = \exp(-\gamma |\Delta t| (-\nu \Delta)^p)$, and smooth/L² Poisson inverse $H = (-\Delta)^{-1}$; concrete nonlinear vorticity operator $L^\dagger(\omega) = \nu\Delta\omega - (H\omega)_y \omega_x + (H\omega)_x \omega_y$ wired directly into the semi-discrete stabilized nonlinear leapfrog scheme and Robert–Asselin–Williams (RAW) time-domain filter (`nsLeapfrogStep`/`Seq`, `rawNSLeapfrogStep`/`Seq`), with single-mode spectral reduction to `lambdaGOp`, exact displacement identities, unfiltered reduction at $\eta = 0$, genuine $C^2$-trajectory Taylor $O(\Delta t)^2$ temporal consistency, and Remark 3 parameter-window checks (`FourierOperators.lean`, `NonlinearRAW.lean`).
  - **Section 5 & Section 5.1**: Unconditional linear stability of the stabilized leapfrog scheme (Lemma 1), initial-step $\tau^0$ bound (Eqs. `(32)` & `(36)`), sharp truncation-error and smoothing-splitting estimates (Lemma 2), forward and backward $L^2$ error bounds (Theorems 1 and 2, Remark 1), data-assimilation error accumulation constants $K_1, K_2, K_3, K_4$, end-to-end backward-then-forward total discrepancy bound, Table 1 numerical checks, $10\times$ time-horizon amplification, and a non-degenerate nonzero data-assimilation witness (`LinearStability.lean`, `DataAssimilation.lean`).
  - **Section 5 constant discrepancies**: Three printed numerical constants in Section 5 (`1/6` vs. `1/3` in Eq. `(25)` / Lemma 2, unsquared norm ratio inside $B$ in Eq. `(45)`, and `(24 \lambda_J)^{-1}` vs. `(12 \lambda_J)^{-1}` in Theorems 1–2 and Eq. `(53)`) are refuted by compiling single-mode counterexamples in `LinearErrata.lean` and repaired in `LinearStability.lean` and `DataAssimilation.lean`; see `## Formalization Notes`.
- **Non-theorem computational experiments (Section 7)**: The $256 \times 256$ discrete multigrid and FFT image-assimilation experiments in Section 7 (Tables 2–5 and Figures 2–6) are empirical simulations and are outside the scope of the Lean formalization.

## Module Map

- [Papers/arxiv_2411_14617.lean](Papers/arxiv_2411_14617/): Top-level umbrella importing all modules below.
- [NavierStokes2D.lean](Papers/arxiv_2411_14617/NavierStokes2D.lean): Unit-square geometry (`TauCeti.PDE.boxDomain`), coordinate calculus, streamfunction–vorticity operators, Dirichlet Poisson inverse $H$, classical 2D Navier–Stokes equivalence, and Hurricane Ivan Reynolds scaling (Section 2).
- [KnopsPayneODE.lean](Papers/arxiv_2411_14617/KnopsPayneODE.lean): Knops–Payne energy $F(t)$, classes $\mathcal{E}$ and $\mathcal{Q}$, ODE logarithmic-convexity inequality, and two-sided Hurricane Ivan $\mu(T/2)$ and $\Gamma(T/2)$ bounds (Section 3).
- [KnopsPayne.lean](Papers/arxiv_2411_14617/KnopsPayne.lean): Derivation of the Knops–Payne differential inequality and backward $L^2$ stability bounds from classical 2D Navier–Stokes solutions under general free-slip/no-slip boundary conditions (Section 3).
- [KnopsPayneWitness.lean](Papers/arxiv_2411_14617/KnopsPayneWitness.lean): Non-degenerate two-solution Taylor–Green vortex PDE witness (`0 < nsDiffEnergy`) and 2D curl / radial Poincaré bridge connecting `IsStreamVorticityNS` directly to the Knops–Payne a priori bound (Sections 2–3).
- [FourierOperators.lean](Papers/arxiv_2411_14617/FourierOperators.lean): Periodic $L^2(\mathbb{T}^2)$ Fourier symbols, smoothing operator $S$, unbounded multipliers $P$ and $L$, amplification operator $\Lambda G$, and smooth exact linear solutions (Sections 4–5).
- [LinearStability.lean](Papers/arxiv_2411_14617/LinearStability.lean): Unconditional linear stability (Lemma 1), initial-step $\tau^0$ estimate, sharp truncation and splitting bounds (Lemma 2), forward and backward error estimates (Theorems 1–2), and Remark 1 decay bound (Section 5).
- [DataAssimilation.lean](Papers/arxiv_2411_14617/DataAssimilation.lean): Data-assimilation error constants $K_1, K_2, K_3, K_4$, backward/forward/end-to-end total assimilation error bounds, Table 1 numerical verification, and nonzero joint non-vacuity witness (Section 5.1).
- [LinearErrata.lean](Papers/arxiv_2411_14617/LinearErrata.lean): Compiling counterexamples on smooth exact trajectories for the printed numerical constants in Section 5 (Eq. `(25)`/Lemma 2, Eq. `(45)`, Theorem 1 Eq. `(46)`, and Theorem 2 Eq. `(51)`).
- [NonlinearRAW.lean](Papers/arxiv_2411_14617/NonlinearRAW.lean): Smooth and $L^2$ periodic Poisson inverse $H$, concrete nonlinear vorticity operator $L^\dagger$, wired semi-discrete stabilized nonlinear leapfrog and RAW time-domain filter schemes, and genuine $C^2$-trajectory Taylor $O(\Delta t)^2$ temporal consistency (Sections 4 and 6).
