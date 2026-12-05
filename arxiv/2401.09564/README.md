# Well-posedness and decay for a nonlinear propagation wave model in atmospheric flows (`arXiv:2401.09564v1`)

## Formalization Notes

This document records mathematical statement discrepancies and claims that do not hold as stated identified
in the compiled source `main.tex` (`arXiv:2401.09564v1`), together
with their formal refutations under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `Papers/arxiv_2401_09564/Counterexamples.lean` and
`Papers/arxiv_2401_09564/Refutations.lean`, and adjusted formulations in
`Papers/arxiv_2401_09564/PointwiseDecay.lean`, `Papers/arxiv_2401_09564/WienerSpaces.lean`, and
`Papers/arxiv_2401_09564/AprioriClosure.lean`.

### 1. Conservation of Zero Mean and Negativity of the Spatial Minimum $m(t)$

- **Source location**: Section 2, Eqs. (7)–(8) and the unnumbered display preceding Eq. (8)
  (`main.tex:225–237`), together with the assertion $m(t) < 0$ (`main.tex:289`).
- **Source claim**: Integrating Eq. (5a) over $\Omega = (0, 2\pi) \times (0, 1)$ gives Eq. (7);
  the text immediately following Eq. (7) (`main.tex:228`) asserts that
  $\int_\Omega \Delta u \, dz = 0$ by horizontal periodicity and the Dirichlet boundary
  condition $u = 0$ on $\partial \Omega$ (Eq. (6)), yielding $\partial_t \int_\Omega u(z, t) \, dz =
  \alpha \int_\Omega u(z, t) \, dz$, $\int_\Omega u(z, t) \, dz = 0$ for
  all $t > 0$ (Eq. (8)), and $m(t) = \min_{z \in \overline{\Omega}} u(z, t) < 0$
  (`main.tex:289`).
- **Note**: Under homogeneous Dirichlet boundary conditions $u(x, 0) = u(x, 1) = 0$, the
  normal derivative $u_y$ need not vanish on $\{y = 0, 1\}$, so
  $$\int_\Omega \Delta u \, dz = \int_0^{2\pi} \left(u_y(x, 1) - u_y(x, 0)\right) dx$$
  is generically nonzero even when $\int_\Omega u_0 \, dz = 0$.
- **Counterexample and formalization**: In `Papers/arxiv_2401_09564/Refutations.lean`,
  `meanNonZeroCounterexampleSol` defines the exact smooth global classical solution
  $$u(t, x, y) = \varepsilon \left(e^{-(\pi^2 \mu - \alpha) t} \sin(\pi y) -
  3 e^{-(9\pi^2 \mu - \alpha) t} \sin(3\pi y)\right).$$
  Theorem `mean_zero_conservation_refuted` (`Papers.arxiv_2401_09564.mean_zero_conservation_refuted`)
  proves under standard Lean axioms that for every $\mu > 0$, $\alpha \le 0$, $\beta \in \mathbb{R}$,
  and $\delta > 0$, choosing $\varepsilon > 0$ small yields an arbitrarily small $C^3$ global
  classical solution satisfying `IsAtmosphericWaveSolution μ α β u₀ u`,
  `HasGlobalH1L2H2Regularity u`, and `HasZeroMean u₀`, for which
  $\int_\Omega \Delta u_0 = 32\pi^2 \varepsilon \ne 0$, $\int_\Omega u(t) > 0$ (hence
  `¬ HasZeroMean (u t)`) for every $t > 0$, and $m(t) = 0$ (hence `¬ (spatialMin u t < 0)`) for
  all $t \ge \frac{\log 9}{8\pi^2 \mu}$.
- **Formalization**: Theorems `mean_zero_evolution_ode` and `hasZeroMean_conserved`
  (`PointwiseDecay.lean`) and `mean_evolution_of_sol` and `hasZeroMean_conserved_of_flux_zero`
  (`AprioriClosure.lean`) prove that $\frac{d}{dt} \int_\Omega u(t) \, dz = \alpha \int_\Omega u(t) \, dz$
  and zero mean is conserved whenever the vertical boundary flux satisfies
  $\int_0^{2\pi} (u_y(x, 1, t) - u_y(x, 0, t)) \, dx = 0$.

### 2. Pointwise Maximum Principle and $L^\infty(\Omega)$ Decay Require $\beta = 0$

- **Source location**: Section 1, Theorem 1 (`main.tex:197–203`) and Section 2, Eqs. (12)–(14)
  (`main.tex:278–292`).
- **Source claim**: At an interior spatial maximum $\overline{z}_t = (\overline{x}_t, \overline{y}_t)
  \in \Omega$ of $u(\cdot, t)$ with $M(t) = u(\overline{z}_t, t) > 0$, the authors use
  $u_x(\overline{z}_t, t) = u_y(\overline{z}_t, t) = 0$ and $\Delta u(\overline{z}_t, t) \le 0$ in
  Eq. (5a) ($u_t + u u_x - Tu \, u_y = \mu \Delta u + \alpha u - \beta Tu$) to conclude that
  $M'(t) = \partial_t u(\overline{z}_t, t) \le 0$, $M(t) \le M(0)$ (Eq. (12)),
  $m(t) \ge m(0)$ (Eq. (13)), and $\|u(t)\|_{L^\infty(\Omega)} \le \|u_0\|_{L^\infty(\Omega)}$
  (Eq. (14), establishing the first claim of Theorem 1). Moreover, the proof of the second claim of
  Theorem 1 (`main.tex:201–203`) invokes Eq. (14) (`main.tex:349`) to absorb the nonlinear
  $\|\Delta u\|_{L^2}^2$ terms in the $\dot{H}^1$ energy estimate.
- **Note**: At an interior spatial maximum $\overline{z}_t = (\overline{x}_t, \overline{y}_t)
  \in \Omega$, $\partial_x u(\overline{x}_t, \xi, t)$ vanishes at the endpoint $\xi = \overline{y}_t$,
  but its vertical integral $Tu(\overline{x}_t, \overline{y}_t, t) = \int_0^{\overline{y}_t}
  \partial_x u(\overline{x}_t, \xi, t) \, d\xi$ need not vanish. When $\beta \ne 0$, $-\beta
  Tu(\overline{z}_t, t)$ can strictly dominate $\mu \Delta u(\overline{z}_t, t) +
  \alpha u(\overline{z}_t, t) \le 0$, causing $M'(t) > 0$ and $\|u(t)\|_{L^\infty(\Omega)} >
  \|u_0\|_{L^\infty(\Omega)}$.
- **Counterexample and formalization**:
  - In `Papers/arxiv_2401_09564/Counterexamples.lean`, `betaCounterexampleDatum` and
    `pointwise_max_deriv_pos_when_beta_ne_zero` show that for every $\beta \ne 0$ there exist
    $\mu > 0$, $\alpha \le 0$, and a smooth periodic Dirichlet zero-mean datum attaining its global
    maximum $1$ at $(\pi, 1/2)$ with $\mu \Delta u_0(\pi, 1/2) + \alpha u_0(\pi, 1/2) - \beta
    Tu_0(\pi, 1/2) > 0$.
  - In `Papers/arxiv_2401_09564/Refutations.lean`, `thm1CounterexampleDatum` defines the smooth,
    $2\pi$-periodic, Dirichlet-boundary, zero-mean, fully wall-compatible ($u_{0,yy}(x, 0) =
    u_{0,yy}(x, 1) = Tu_0(x, 1) = 0$) datum
    $$u_0(x, y) = \varepsilon \left(-\cos x \sin(2\pi y) +
    \delta' \sin(2m x) \sin^2(4\pi y) \sin(2\pi y)\right).$$
    Theorems `thm1_linf_decay_refuted` (`Papers.arxiv_2401_09564.thm1_linf_decay_refuted`) and
    `thm1_statement_refuted_of_beta_ne_zero`
    (`Papers.arxiv_2401_09564.thm1_statement_refuted_of_beta_ne_zero`) prove under standard Lean
    axioms that for every $\mu > 0$, $\alpha \le 0$, $\beta \ne 0$, and $\delta > 0$, choosing $m$
    large and $\varepsilon > 0$ small yields an arbitrarily small datum $u_0$ for which any
    classical solution `IsAtmosphericWaveSolution μ α β u₀ u` satisfies $\partial_t u(0, (\pi, 1/4)) > 0$
    and $\|u(t)\|_{L^\infty(\Omega)} > \|u_0\|_{L^\infty(\Omega)}$ for some $t > 0$.
- **Formalization**: In `Papers/arxiv_2401_09564/PointwiseDecay.lean`, theorems
  `deriv_spatialMax_nonpos_of_pde`, `deriv_spatialMin_nonneg_of_pde`, `spatialMax_le_init_of_beta_zero`,
  `init_le_spatialMin_of_beta_zero`, and `linfNorm_le_init_of_beta_zero` establish $M'(t) \le 0$,
  $M(t) \le M(0)$, $m(t) \ge m(0)$, and $\|u(t)\|_{L^\infty(\Omega)} \le \|u_0\|_{L^\infty(\Omega)}$
  when $\beta = 0$ (or whenever $\beta Tu(\overline{z}_t, t) \ge 0$ at interior maxima and
  $\beta Tu(\underline{z}_t, t) \le 0$ at interior minima). In
  `Papers/arxiv_2401_09564/AprioriClosure.lean`, `l2_energy_beta_zero_of_sol`,
  `dotH1_energy_integrated_of_beta_zero`, and `uniqueness_of_isAtmosphericWaveSolution_beta_zero`
  close the global $L^2(\Omega)$, $\dot{H}^1(\Omega)$, and $L^2(0, T; H^2(\Omega))$ a priori
  estimates and uniqueness unconditionally for $\beta = 0$.

### 3. Wiener-Space Banach Algebra Property and Modal Formula for $Tu$

- **Source location**: Section 3, proof of Theorem 2 (`main.tex:381–392`, specifically
  `main.tex:385` and `main.tex:391`).
- **Source claim**: `main.tex:385` asserts that the Fourier–sine Wiener-like spaces
  $$\tilde{\mathcal{A}}^s(\Omega) = \left\{ u(x, y) = \sum_{n \in \mathbb{Z}} \sum_{m \ge 1}
  \hat{u}(n, m) e^{inx} \sin(m\pi y) : \sum_{n \in \mathbb{Z}} \sum_{m \ge 1} (|n|^s + m^s)
  |\hat{u}(n, m)| < \infty \right\}$$
  form a Banach scale of Banach algebras, `main.tex:391` states the diagonal multiplier identity
  $\widehat{Tu}(n, m) = \frac{n}{m} \hat{u}(n, m)$, and `main.tex:387` omits the $\beta Tu$ contribution.
- **Note**:
  1. Every function synthesized from an absolutely summable Fourier–sine series vanishes on
     $\{y = 0, 1\}$, and for $\hat{u} \in \tilde{\mathcal{A}}^2(\Omega)$ satisfies
     $\partial_{yy} u(x, 1) = 0$ (`partYY_re_fourierSineSeries_at_y_one_eq_zero`). For
     $u(x, y) = \sin(\pi y) \in \bigcap_{s \ge 0} \tilde{\mathcal{A}}^s(\Omega)$, the product
     $u(x, y)^2 = \sin^2(\pi y)$ has $\partial_{yy} (u^2)(x, 1) = 2\pi^2 \ne 0$, so
     $\sin^2(\pi y) \notin \tilde{\mathcal{A}}^2(\Omega)$ (explicitly, the Fourier–sine
     coefficients of $\sin^2(\pi y)$ on $(0, 1)$ are $b_m = \frac{-8}{\pi m (m^2 - 4)}$ for odd
     $m \ge 1$ and $b_m = 0$ for even $m \ge 2$, so $\sin^2(\pi y) \in \tilde{\mathcal{A}}^0(\Omega)
     \cap \tilde{\mathcal{A}}^1(\Omega)$ while $\sin^2(\pi y) \notin \tilde{\mathcal{A}}^s(\Omega)$
     for every $s \ge 2$, giving a counterexample to the claim at `main.tex:385` that $\{\tilde{\mathcal{A}}^s(\Omega)\}_{s \ge 0}$
     forms a Banach scale of Banach algebras).
  2. Integrating $\sin(m\pi \xi)$ from $\xi = 0$ to $\xi = y$ gives
     $$\int_0^y \sin(m\pi \xi) \, d\xi = \frac{1 - \cos(m\pi y)}{m\pi},$$
     which takes the nonzero value $\frac{2}{m\pi}$ at $y = 1$ for odd $m$, whereas every
     Fourier–sine series vanishes at $y = 1$.
- **Counterexample and formalization**:
  - In `Papers/arxiv_2401_09564/Refutations.lean`, theorem `wienerA2_banach_algebra_refuted`
    (`Papers.arxiv_2401_09564.wienerA2_banach_algebra_refuted`) proves under standard Lean axioms
    that $\sin(\pi y) \in \bigcap_{s \in \mathbb{N}} \tilde{\mathcal{A}}^s(\Omega)$ while no
    $\hat{v} \in \tilde{\mathcal{A}}^2(\Omega)$ agrees with $\sin^2(\pi y)$ on $\Omega$.
  - In `Papers/arxiv_2401_09564/Refutations.lean`, theorem `modalNonlocalT_pointwise_refuted`
    (`Papers.arxiv_2401_09564.modalNonlocalT_pointwise_refuted`) and in
    `Papers/arxiv_2401_09564/Counterexamples.lean`, theorems `nonlocalT_sineModeDatum_eq` and
    `nonlocalT_sineModeDatum_top_boundary_ne_zero`, prove that for $u(x, y) = \sin x \sin(\pi y)$,
    $Tu(x, y) = \frac{\cos x}{\pi} (1 - \cos(\pi y))$ and $Tu(0, 1) = \frac{2}{\pi} \ne 0$, while
    `fourierSineSeries uhat (0, 1) = 0` for every coefficient family `uhat` (and similarly
    $T(\cos x \sin(\pi y))(\pi / 2, 1) = -2 / \pi \ne 0$ while the Fourier–sine series of
    `modalNonlocalT` vanishes at $(\pi / 2, 1)$).
- **Formalization**: In `Papers/arxiv_2401_09564/WienerSpaces.lean`, the diagonal multiplier
  $\widehat{Tu}(n, m) = \frac{n}{m} \hat{u}(n, m)$ (`modalNonlocalT`) is formalized directly at the
  Fourier-mode level (`wienerNorm_zero_modalNonlocalT_le_wienerNorm_one`), along with
  $\tilde{\mathcal{A}}^s \subset C^s$ (`contDiff_re_fourierSineSeries_of_memWienerSpace`), the
  interpolation inequality `wienerNorm_one_sq_le_zero_mul_two`, and the unconditional evolution
  and dissipation bounds `wiener_evolution_step` and `wiener_global_dissipation_of_evol`.

### 4. Boundary Curvature Incompatibility in Theorem 2 ($\tilde{\mathcal{A}}^2(\Omega)$ Regularity)

- **Source location**: Section 1, Theorem 2 (`main.tex:208–210`) and Section 3 (`main.tex:370–402`).
- **Source claim**: For any zero-mean initial datum $u_0 \in \tilde{\mathcal{A}}^0(\Omega)$ with
  $\|u_0\|_{\tilde{\mathcal{A}}^0(\Omega)}$ sufficiently small, Theorem 2 asserts the existence of a
  unique global-in-time solution
  $u \in C([0, \infty), \tilde{\mathcal{A}}^0(\Omega)) \cap L^1(0, \infty; \tilde{\mathcal{A}}^2(\Omega))$.
- **Note**: Every function $v(x, y) = \mathrm{Re}\sum_{n, m} \hat{v}(n, m) e^{inx} \sin(m\pi y)$
  with $\hat{v} \in \tilde{\mathcal{A}}^2(\Omega)$ satisfies $v(x, 1) = 0$, $v_{xx}(x, 1) = 0$, and
  $v_{yy}(x, 1) = 0$, hence $\Delta v(x, 1) = 0$. Passing to the limit $y \to 1^-$ in the PDE
  Eq. (5a) for any solution with $u(t) \in \tilde{\mathcal{A}}^2(\Omega)$ forces the
  nonlinear boundary compatibility identity
  $$Tu(t, x, 1) \cdot \left(\beta - u_y(t, x, 1)\right) = 0 \quad \text{for all } x \in \mathbb{T}.$$
  For the arbitrarily small smooth zero-mean initial datum $u_0(x, y) = \varepsilon \cos x \sin(\pi y)
  \in \bigcap_{s \ge 0} \tilde{\mathcal{A}}^s(\Omega)$, at $x = \pi / 4$ we have
  $$Tu_0(\pi / 4, 1) = -\frac{\sqrt{2}\varepsilon}{\pi} \ne 0 \quad \text{and} \quad
  \partial_y u_0(\pi / 4, 1) = -\frac{\sqrt{2}\pi\varepsilon}{2},$$
  so $Tu_0(\pi / 4, 1)(\beta - \partial_y u_0(\pi / 4, 1)) \ne 0$ for small $\varepsilon > 0$
  (for every $\beta \in \mathbb{R}$, including $\beta = 0$). Hence no classical positive-time
  interior solution with $C^0([0, \infty); C^1(\overline{\Omega}))$ spatial gradients and
  $C^0((0, \infty) \times \overline{\Omega})$ time derivative can satisfy
  $u(t) \in \tilde{\mathcal{A}}^2(\Omega)$ for a.e. $t > 0$ (nor along any sequence $t_k \to 0^+$).
- **Counterexample and formalization**: In `Papers/arxiv_2401_09564/Refutations.lean`, theorems
  `thm2_wiener_a2_refuted` (`Papers.arxiv_2401_09564.thm2_wiener_a2_refuted`) and
  `thm2_classical_wiener_a2_refuted` (`Papers.arxiv_2401_09564.thm2_classical_wiener_a2_refuted`)
  prove under standard Lean axioms that for every $\mu > 0$, $\alpha \le 0$, $\beta \in \mathbb{R}$,
  and $\delta > 0$, there exists $\hat{u}_0 \in \bigcap_{s \in \mathbb{N}} \tilde{\mathcal{A}}^s(\Omega)$
  with $\|\hat{u}_0\|_{\tilde{\mathcal{A}}^0} < \delta$, $\|u_0\|_{H^1}^2 < \delta$, periodicity,
  Dirichlet boundary conditions, and zero spatial mean, for which no positive-time interior
  solution `IsPositiveTimeClassicalSol μ α β u₀ u` (verified non-vacuous on
  `verticalShearSolution`) with Fourier–sine representation `uhat` can satisfy
  `MemWienerSpace 2 (uhat t)` for Lebesgue-a.e. $t > 0$ (nor along any sequence $t_k \to 0^+$).

### 5. Additional Constant, Sign, and Exponent Typos in Section 2 Energy Displays

- **Source location**: Section 2, Eqs. (15), (17), and (18) (`main.tex:297`, `main.tex:307`,
  `main.tex:313`), the unnumbered $\dot{H}^1$ energy identity (`main.tex:317`), Eq. (27)
  (`main.tex:356`), the unnumbered difference PDE (`main.tex:360`), and the unnumbered uniqueness
  inequality (`main.tex:364`).
- **Note**: Several display lines in Section 2 set $\mu = 1$, flip signs, or omit parameter
  factors: Eq. (15) and the unnumbered identity at `main.tex:317` omit $\mu$ in front of
  $\|\nabla u\|_{L^2}^2$ and $\|\Delta u\|_{L^2}^2$ (and `main.tex:317` reverses the signs on the
  convective integrals $I_1 = \int_\Omega Tu\, u_y \Delta u\, dz$ and
  $I_2 = -\int_\Omega u u_x \Delta u\, dz$); Eq. (17) writes
  $\beta \|Tu\|_{L^2}\|u\|_{L^2}$ without absolute value $|\beta|$ or $\mu$ scaling;
  Eq. (18) omits $\mu$ on $\int_0^T \|\nabla u\|_{L^2}^2\, dt$ and
  writes $e^T$ instead of $e^{(\beta^2 / \mu) T}$; Eq. (27)
  omits $\mu$ on the $L^2(0, T; H^2)$ integral, writes $e^T$ instead of $e^{(\beta^2 / \mu) T}$, and
  prints $\|u_0\|_{L^2}$ instead of $\|u_0\|_{L^2}^2$; the difference PDE at `main.tex:360` prints
  $-TU\, u_y - Tw\, U_y$ instead of $+TU\, u_y + Tw\, U_y$; and `main.tex:364` omits $\mu$ on
  $-\|\nabla U\|_{L^2}^2$ and omits $-\beta \int_\Omega TU \cdot U \, dz$.
- **Formalization**: `Papers/arxiv_2401_09564/EnergyEstimates.lean` and
  `Papers/arxiv_2401_09564/AprioriClosure.lean` formalize the exact parameter-dependent identities
  and inequalities for all $\mu > 0$, $\alpha \le 0$, and $\beta \in \mathbb{R}$
  (`l2_energy_identity_of_sol`, `l2_energy_differential_of_sol`, `l2_energy_gronwall_of_sol`,
  `dotH1_energy_identity_of_sol`, `dotH1_energy_differential_of_sol`, `difference_pde_identity`,
  `uniqueness_l2_differential_ineq`, and `uniqueness_of_isAtmosphericWaveSolution`).

## Source & Attribution

- **Title**: *Well-posedness and decay for a nonlinear propagation wave model in atmospheric flows*
- **Author(s)**: Diego Alonso-Orán, Rafael Granero-Belinchón
- **Copyright**: Copyright © 2024 Diego Alonso-Orán, Rafael Granero-Belinchón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.09564 (`arXiv:2401.09564v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) all sound definitions, a priori energy and pointwise estimates, sharp $\beta = 0$
repairs, and logically independent results of `arXiv:2401.09564v1`, while formally refuting four
claims that do not hold as stated in the source preprint (conservation of zero spatial mean, $L^\infty$
contraction for $\beta \ne 0$, Banach algebra closure of $\tilde{\mathcal{A}}^2(\Omega)$, and
global $\tilde{\mathcal{A}}^2(\Omega)$ regularity in Theorem 2).

The model studied in `arXiv:2401.09564v1` is the reduced two-dimensional nonlinear atmospheric
wave propagation system (morning-glory troposphere model) on the $2\pi$-periodic channel domain
$\Omega = \mathbb{T} \times (0, 1)$:
$$\begin{aligned}
u_t + u u_x - Tu \, u_y &= \mu \Delta u + \alpha u - \beta Tu, \quad \text{in } \Omega, \ t > 0, \\
Tu(x, y) &= \int_0^y u_x(x, \xi) \, d\xi,
\end{aligned}$$
with homogeneous Dirichlet boundary condition $u = 0$ on $\partial \Omega$ and initial condition
$u(z, 0) = u_0(z)$, where $\mu > 0$, $\alpha \le 0$, and $\beta \in \mathbb{R}$. All sound
definitions, velocity-system equivalence (Eqs. (1)–(2)), envelope derivative identities (Eq. (11)),
sharp $\beta = 0$ $L^\infty$ contraction (Eqs. (12)–(14)), $L^2(\Omega)$ and $\dot{H}^1(\Omega)$
energy identities and Grönwall bounds (Eqs. (16)–(19) and (22)–(24)), $L^4$–$L^2$–$L^\infty$
interpolation inequalities (Eqs. (20)–(21)), unconditional $L^2(\Omega)$ uniqueness
(`uniqueness_of_isAtmosphericWaveSolution`), Wiener-space embeddings
$\tilde{\mathcal{A}}^s(\Omega) \subset C^s$ and modal dissipation bounds (Section 3),
and joint intended-domain non-vacuity witnesses (`standingHypotheses_nonvacuous`) are proved
without external axioms.

## Refuted Key Results

The following compiled claims in `main.tex` (`arXiv:2401.09564v1`)
do not hold as stated under the paper's standing hypotheses and are formally disproved under standard
Lean axioms (see `## Formalization Notes` for full mathematical details and sharp
repairs):

- **Conservation of zero spatial mean and $m(t) < 0$** (Section 2, Eqs. (7)–(8),
  `main.tex:225–237`, and `main.tex:289`, `arXiv:2401.09564v1`):
  refuted by `Papers.arxiv_2401_09564.mean_zero_conservation_refuted` (using the explicit global
  classical solution `Papers.arxiv_2401_09564.meanNonZeroCounterexampleSol`, for which
  $\int_\Omega u_0 = 0$ while $\int_\Omega \Delta u_0 = 32\pi^2 \varepsilon \ne 0$,
  $\int_\Omega u(t) > 0$ for all $t > 0$, and $m(t) = 0$ for all $t \ge \frac{\log 9}{8\pi^2\mu}$).
  See `## Formalization Notes` §1.
- **Theorem 1, Claim 1 ($L^\infty$ decay for general $\beta \in \mathbb{R}$)** (Section 1,
  Theorem 1, `main.tex:197–201`, and Section 2, Eqs. (12)–(14), `main.tex:278–292`,
  `arXiv:2401.09564v1`): refuted for every $\beta \ne 0$ by
  `Papers.arxiv_2401_09564.pointwise_max_deriv_pos_when_beta_ne_zero`,
  `Papers.arxiv_2401_09564.thm1_linf_decay_refuted`, and
  `Papers.arxiv_2401_09564.thm1_statement_refuted_of_beta_ne_zero` (using the smooth, periodic,
  Dirichlet, zero-mean, wall-compatible datum `Papers.arxiv_2401_09564.thm1CounterexampleDatum`,
  for which any classical solution satisfies $\partial_t u(0, (\pi, 1/4)) > 0$ and
  $\|u(t)\|_{L^\infty(\Omega)} > \|u_0\|_{L^\infty(\Omega)}$ for some $t > 0$). See `## Formalization Notes` §2.
- **Wiener-space Banach algebra claim and pointwise modal identity $\widehat{Tu}(n, m) = \frac{n}{m}\hat{u}(n, m)$**
  (Section 3, `main.tex:385` and `main.tex:391`, `arXiv:2401.09564v1`): refuted by
  `Papers.arxiv_2401_09564.wienerA2_banach_algebra_refuted` ($\sin(\pi y) \in \bigcap_s
  \tilde{\mathcal{A}}^s(\Omega)$ while $\sin^2(\pi y) \notin \tilde{\mathcal{A}}^2(\Omega)$),
  `Papers.arxiv_2401_09564.modalNonlocalT_pointwise_refuted`, and
  `Papers.arxiv_2401_09564.nonlocalT_sineModeDatum_top_boundary_ne_zero` ($Tu(0, 1) = 2/\pi \ne 0$
  for $u(x, y) = \sin x \sin(\pi y)$). See `## Formalization Notes` §3.
- **Theorem 2 (global $\tilde{\mathcal{A}}^0 \cap L^1(0, \infty; \tilde{\mathcal{A}}^2)$
  well-posedness)** (Section 1, Theorem 2, `main.tex:208–210`, `arXiv:2401.09564v1`): refuted for all
  $\mu > 0$, $\alpha \le 0$, $\beta \in \mathbb{R}$, and $\delta > 0$ by
  `Papers.arxiv_2401_09564.thm2_wiener_a2_refuted` and
  `Papers.arxiv_2401_09564.thm2_classical_wiener_a2_refuted` (using positive-time interior
  classical regularity `Papers.arxiv_2401_09564.IsPositiveTimeClassicalSol`: every function in
  $\tilde{\mathcal{A}}^2(\Omega)$ satisfies $\partial_{yy} u(x, 1) = 0$ and $\Delta u(x, 1) = 0$,
  contradicting the PDE limit $y \to 1^-$ at $(\pi / 4, 1)$ for $u_0(x, y) = \varepsilon \cos x \sin(\pi y)$).
  See `## Formalization Notes` §4.

Downstream results not formalized (depend on the refuted first claim of Theorem 1 / Eq. (14)): Theorem 1, Claim 2 (`main.tex:201–203`, global existence and uniqueness in $C([0, \infty), H^1(\Omega)) \cap L^2(0, \infty; H^2(\Omega))$ for general $\beta \in \mathbb{R}$). (Note: the sharp $\beta = 0$ a priori $L^2(\Omega)$, $\dot{H}^1(\Omega)$, and $L^2(0, T; H^2(\Omega))$ closure and unconditional $L^2(\Omega)$ uniqueness are proved in `Papers/arxiv_2401_09564/AprioriClosure.lean`.)

## Module Map

- `Papers/arxiv_2401_09564.lean`: Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2401_09564/Defs.lean`: Spatial channel domain $\Omega = (0, 2\pi) \times (0, 1)$,
  $2\pi$-periodicity `IsXPeriodic`, Dirichlet boundary condition `HasChannelDirichletBC`,
  zero-mean condition `HasZeroMean`, partial derivatives, nonlocal operator `nonlocalT`, vertical
  velocity recovery `recoveredVerticalVel` and incompressibility identity
  `incompressibility_recoveredVerticalVel`, Lebesgue/Sobolev energy functionals, and solution
  and global-regularity predicates `IsAtmosphericWaveSolution`, `IsPositiveTimeClassicalSol`,
  and `HasGlobalH1L2H2Regularity`.
- `Papers/arxiv_2401_09564/PointwiseDecay.lean`: Section 2 conservation of zero mean under zero
  boundary flux (`mean_zero_evolution_ode`, `hasZeroMean_conserved`), spatial extrema `spatialMax`
  and `spatialMin`, Lipschitz continuity (`abs_spatialMax_sub_le`, `abs_spatialMin_sub_le`),
  envelope derivative identities (`deriv_spatialMax_eq_partT`, `deriv_spatialMin_eq_partT`),
  monotonicity (`spatialMax_le_init_of_beta_zero`, `init_le_spatialMin_of_beta_zero`), and
  unconditional $\beta = 0$ $L^\infty(\Omega)$ decay `linfNorm_le_init_of_beta_zero`.
- `Papers/arxiv_2401_09564/EnergyEstimates.lean`: Section 2 $L^2(\Omega)$ and $L^4(\Omega)$ bounds
  for `nonlocalT`, nonlocal convective cancellation `l2_nonlocal_convective_cancellation`,
  Cauchy–Schwarz and Young bounds `beta_nonlocalT_inner_bound`, Grönwall $L^2(\Omega)$ energy bounds
  `l2_energy_gronwall_bound`, periodic and Dirichlet $L^4$–$L^2$–$L^\infty$ interpolation
  inequalities `partX_l4_interpolation` and `partY_l4_interpolation`, $\dot{H}^1$ and $L^2 H^2$
  energy inequalities `convective_dotH1_bound`, `dotH1_energy_differential_ineq`,
  `dotH1_energy_small_linf_ineq`, `dotH1_energy_integrated_bound`, and $L^2(\Omega)$ uniqueness
  `uniqueness_of_small_linf`.
- `Papers/arxiv_2401_09564/WienerSpaces.lean`: Section 3 Fourier–sine mode basis `sineFourierBasis`,
  series synthesis `fourierSineSeries`, Wiener weights `wienerWeight`, Wiener spaces
  `MemWienerSpace` and norms `wienerNorm`, scale embeddings and smoothness
  `contDiff_re_fourierSineSeries_of_memWienerSpace` ($\tilde{\mathcal{A}}^s \subset C^s$), top
  boundary curvature vanishing `partYY_re_fourierSineSeries_at_y_one_eq_zero`, Cauchy–Schwarz
  interpolation `wienerNorm_one_sq_le_zero_mul_two`, nonlocal multiplier bound
  `wienerNorm_zero_modalNonlocalT_le_wienerNorm_one`, and unconditional global evolution/dissipation
  bounds `wiener_evolution_step` and `wiener_global_dissipation_of_evol`.
- `Papers/arxiv_2401_09564/Counterexamples.lean`: Compiling counterexamples
  `pointwise_max_deriv_pos_when_beta_ne_zero` and `nonlocalT_sineModeDatum_top_boundary_ne_zero`
  for the discrepancies documented in `## Formalization Notes`, together with the explicit global zero-mean
  classical solution family `verticalShearSolution`.
- `Papers/arxiv_2401_09564/AprioriClosure.lean`: Unconditional PDE-level integration by parts,
  Poincaré inequality `poincare_channel_l2_le_dotH1`, velocity-system equivalence
  `eq1_of_isAtmosphericWaveSolution`, $L^2$ and $\dot{H}^1$ energy identities and Grönwall bounds
  for `IsAtmosphericWaveSolution` (`l2_energy_gronwall_of_sol`, `l2_energy_beta_zero_of_sol`,
  `dotH1_energy_differential_of_sol`, `dotH1_energy_integrated_of_beta_zero`), and unconditional
  $L^2(\Omega)$ uniqueness `uniqueness_of_isAtmosphericWaveSolution` and
  `uniqueness_of_isAtmosphericWaveSolution_beta_zero`.
- `Papers/arxiv_2401_09564/Refutations.lean`: Standard-Lean-axiom refutations
  `mean_zero_conservation_refuted`, `thm1_linf_decay_refuted`,
  `thm1_statement_refuted_of_beta_ne_zero`, `wienerA2_banach_algebra_refuted`,
  `modalNonlocalT_pointwise_refuted`, `thm2_wiener_a2_refuted`, and
  `thm2_classical_wiener_a2_refuted` (using positive-time interior PDE regularity
  `IsPositiveTimeClassicalSol`), together with the joint intended-domain non-vacuity witness
  `standingHypotheses_nonvacuous`.
