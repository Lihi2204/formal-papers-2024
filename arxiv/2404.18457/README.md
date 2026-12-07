# Formalization of `arXiv:2404.18457`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of:

> Athanasios E. Tzavaras, *Sustained Oscillations in Hyperbolic–Parabolic Systems*, `arXiv:2404.18457` (DOI: `10.1007/s00205-024-01999-5`).

## Scope & Verification

All definitions, lemmas, propositions, theorems, and remarks compiled in `main.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`s.

Two minor locally repairable algebraic discrepancies in the source preprint (the $O(n^{-2})$ coefficient of $\rho_3(n)$ in Eq. (2.17), and the Eulerian weak-$\star$ density average in Section 5.2) are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Sustained Oscillations in Hyperbolic–Parabolic Systems*
- **Author(s)**: Athanasios E. Tzavaras
- **Copyright**: Copyright © 2024 Athanasios E. Tzavaras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18457 (`arXiv:2404.18457v1`); DOI: https://doi.org/10.1007/s00205-024-01999-5; Archive for Rational Mechanics and Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

The umbrella module `Papers/arxiv_2404_18457.lean` re-exports all nine modules in `namespace Papers.arxiv_2404_18457`:

| Module | Paper Section(s) | Main Contents |
| --- | --- | --- |
| `PeriodicOscillation.lean` | Shared foundation | Periodic two-state step and primitive functions, compactly supported $C^1$ integration by parts, asymmetric Riemann–Lebesgue lemma, and canonical two-state Young measure (`MeasureTheory.IsYoungMeasure`). |
| `LinearOscillations1D.lean` | Sections 2.1–2.2 | 1-d linear thermoviscoelasticity (`lintve1`, `lintve2`), local and periodic energy dissipation (`energy1`), Fourier-mode ODE reduction, cubic eigenvalue asymptotics (`asymev1`–`asymev3`) with Erratum 1 counterexample and sharp repair, eigenvector expansion, oscillating solutions (`oscsol1`, `oscsol2`), 1-d linear viscoelasticity (`linearvisc`–`exode4`), and hyperbolic contrast. |
| `LinearOscillationsMD.lean` | Section 2.3 | Multi-dimensional linear thermoviscoelasticity (`lintved`), plane-wave ansatz (`oscd`, `oded`), real/imaginary-part extraction, acoustic tensor `PosDef` and spectral eigenbasis under `(H₁)`–`(H₂)`, automatic `(H₃)` for full-rank `M`, eigenpair reduction (`anform`, `ode3`), and multi-d oscillating waves (`oscsold`, `behexa2`). |
| `LinearOscillationsAdiabatic.lean` | Section 2.4, Remark 2.1 | Multi-dimensional linear adiabatic thermoviscoelasticity (`linate`, $\kappa = 0$), modified acoustic tensor $Q^m = Q + (M\nu)\otimes(M\nu)$ without `(H₃)`, reduction (`odeds`, `eqb`, `exode3`), leading-order temperature oscillations (`behtheta`), and Remark 2.1 (`lintvead2`). |
| `ViscoelasticTwinningWeak.lean` | Section 3.1 (weak engine) | Hadamard jump lemma, Kelvin–Voigt Rankine–Hugoniot conditions (`rh1`–`rh3`, `kinemjump`, `steadysh`), orthogonal-splitting integration by parts, and master two-state weak-solution theorem (`IsKelvinVoigtWeakSol`). |
| `ViscoelasticTwinning.lean` | Sections 3.1.1–3.1.2, Lemma 3.1 | Universal uniform shear (`usmd`), steady Ball–James twinning, dynamic twinning (`basicsol`) under `(C)`, interlaced periodic oscillating weak solutions (Figure 1), Lemma 3.1 (violation of `(ROC)` and canonical `Matrix.IsRankOneConvex`), and smooth $C^2$ non-vacuity witness. |
| `ViscoelasticBarAndViscoplastic.lean` | Sections 3.2–3.3 | Longitudinal motions of a 1-d viscoelastic bar with weak-$\star$, strong $L^2$, and Young-measure limits on $Q = (1, 2) \times (-1, 1)$, strict Jensen gap witness, and one-dimensional nonlinear viscoplastic models including the power-law constitutive relation. |
| `AdiabaticGasDynamics.lean` | Section 4, Lemma 4.1 | 1-d viscous adiabatic thermoelastic gas, Maxwell relations, hyperbolicity, constitutive ansatz `(CF)`, uniform extension solutions, discontinuous weak solutions, Rankine–Hugoniot conditions, Lemma 4.1, and periodic oscillatory weak-$\star$ and strong $L^2$ limits. |
| `CompressibleNavierStokes.lean` | Section 5, Remark 5.1, Prop. 5.2, Thm. 5.3, Remark 5.4 | 1-d compressible Navier–Stokes in Eulerian coordinates (`compNS`), Lagrangian-to-Eulerian correspondence, scaling lemma, smooth nonmonotone pressure witness for `(AP)`, Erratum 2 counterexample and sharp weak-$\star$ limit repair, Theorem 5.3 (sustained oscillations), and Remark 5.4 (pressureless Euler). |

## Canonical Upstream Carriers Reused

- `Matrix.IsRankOneConvex` (`PaperLib.Analysis.CalculusOfVariations.RankOneConvex`)
- `MeasureTheory.IsYoungMeasure`, `MeasureTheory.youngPairing`, `MeasureTheory.measureBarycenter` (`PaperLib.Analysis.CalculusOfVariations.YoungMeasure`)
- `EuclideanSpace ℝ (Fin d)`, `Matrix`, `Matrix.PosDef`, `Matrix.IsHermitian.eigenvectorBasis`, `ContDiff`, `HasCompactSupport`, `MeasureTheory.integral`, `Asymptotics.IsBigO` (`Mathlib`)

## Formalization Notes

Source: Athanasios E. Tzavaras, *Sustained Oscillations in Hyperbolic–Parabolic Systems*, `arXiv:2404.18457` (DOI: `10.1007/s00205-024-01999-5`).

Two minor, locally repairable algebraic discrepancies in `main.tex` were identified during formalization. Neither affects any downstream theorem in the paper; for each, a formal counterexample to the printed formula and the sharp corrected result are proved under standard Lean axioms.

### 1. $O(1/n^2)$ Coefficient in Equation (2.17) (`asymev3`, `main.tex:450-453`)

- **Printed statement (`main.tex:450-453`)**: For the third root $\rho_3(n)$ of the cubic characteristic equation $\rho^3 + (\kappa + \mu) n^2 \rho^2 + (\kappa \mu n^4 + (\lambda + m^2) n^2) \rho + \kappa \lambda n^4 = 0$ with $\lambda, \mu, \kappa > 0$ and $\mu \neq \kappa$, Eq. (2.17) prints the $O(1/n^2)$ coefficient as
  $$\left(\frac{\lambda}{\mu} + \frac{m^2}{\mu - \kappa}\right)\left(\frac{\lambda}{\mu^2} + \kappa \frac{m^2}{\mu - \kappa}\right).$$
- **Actual value**: Substituting $\rho_3(n) = -\mu n^2 + \left(\frac{\lambda}{\mu} + \frac{m^2}{\mu - \kappa}\right) + r_3^2 n^{-2} + O(n^{-4})$ into the characteristic equation (or applying Vieta's trace identity $r_1^2 + r_2^2 + r_3^2 = 0$ to Eqs. (2.15)–(2.16)) yields
  $$r_3^2 = \left(\frac{\lambda}{\mu} + \frac{m^2}{\mu - \kappa}\right)\left(\frac{\lambda}{\mu^2} + \frac{m^2}{(\mu - \kappa)^2}\right).$$
  In the second factor, the printed term $\kappa \frac{m^2}{\mu - \kappa}$ has an extra factor of $\kappa$ and a missing power of $(\mu - \kappa)$ in the denominator.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2404_18457.erratum_asymev3_counterexample` (`Papers/arxiv_2404_18457/LinearOscillations1D.lean`) evaluates the concrete parameters $\lambda = 1$, $\mu = 3$, $\kappa = 1$, $m = 1$ (all strictly positive, $\mu \neq \kappa$), where the true coefficient is $65/216$ while the printed formula gives $55/108$, and proves that no root sequence $\rho_3(n)$ with $\rho_3(n) + 3 n^2 \to 5/6$ can have $O(n^{-2})$ coefficient $55/108$.
  - Sharp repair: `Papers.arxiv_2404_18457.exists_root3_asymp`, `Papers.arxiv_2404_18457.root3_second_coeff_tendsto`, and `Papers.arxiv_2404_18457.r_coeff2_sum_eq_zero` prove the corrected $O(n^{-4})$ expansion and the exact Vieta sum $r_1^2 + r_2^2 + r_3^2 = 0$. All subsequent results in Section 2 depend only on the slow root $\rho_1(n)$ (Eq. (2.15)) and remain completely unaffected.

### 2. Weak-$\star$ Density Limit in Section 5.2 (`main.tex:1739-1741`)

- **Printed statement (`main.tex:1739-1741`)**: For the rescaled Eulerian density sequence $\rho_n(t, y) = \rho(t, n y)$ constructed from the Lagrangian two-state specific volume $v(t, x) \in \{t a, t b\}$ with Lagrangian volume fractions $\theta$ and $1 - \theta$ ($0 < a < 2a < b$, $0 < \theta < 1$), the display on `main.tex:1739-1741` states
  $$\rho_n \stackrel{*}{\rightharpoonup} \rho = \theta \frac{1}{t a} + (1 - \theta) \frac{1}{t b} \quad \text{weakly-}\star \text{ in } L^\infty(Q).$$
- **Actual value**: Because the Lagrangian-to-Eulerian map $x \mapsto y(t, x)$ stretches the $v = t a$ intervals by a factor $t a$ and the $v = t b$ intervals by a factor $t b$, the Eulerian period is $t v_0(\theta)$ where $v_0(\theta) = \theta a + (1 - \theta) b$, and the Eulerian volume fractions are $\theta_E = \frac{a \theta}{v_0(\theta)}$ and $1 - \theta_E = \frac{b (1 - \theta)}{v_0(\theta)}$. Consequently, the weak-$\star$ limit of $\rho_n$ in $L^\infty(Q)$ is the harmonic-mean density
  $$\rho(t, y) = \theta_E \frac{1}{t a} + (1 - \theta_E) \frac{1}{t b} = \frac{1}{t v_0(\theta)} = \frac{1}{t (\theta a + (1 - \theta) b)}.$$
  For all $0 < a < b$, $0 < \theta < 1$, and $t > 0$,
  $$\left(\theta \frac{1}{t a} + (1 - \theta) \frac{1}{t b}\right) - \frac{1}{t v_0(\theta)} = \frac{\theta (1 - \theta)(a - b)^2}{t a b v_0(\theta)} > 0.$$
- **Formalization**:
  - Counterexample: `Papers.arxiv_2404_18457.erratum_eulerian_weakStar_limit_counterexample` (`Papers/arxiv_2404_18457/CompressibleNavierStokes.lean`) proves the strict inequality $\frac{1}{t v_0(\theta)} < \frac{\theta}{t a} + \frac{1 - \theta}{t b}$ for every $0 < a < b$, $0 < \theta < 1$, $t > 0$, and refutes weak-$\star$ convergence to $\frac{\theta}{t a} + \frac{1 - \theta}{t b}$ by testing against $\psi \equiv 1$ on $Q = (1, 2) \times (-1, 1)$.
  - Sharp repair: `Papers.arxiv_2404_18457.tendsto_eulerianRhoSeq_weakStar` and `Papers.arxiv_2404_18457.theorem_5_3_sustained_oscillations_compNS` prove Theorem 5.3 verbatim with the exact Eulerian weak-$\star$ limit $\rho(t, y) = \frac{1}{t v_0(\theta)}$ (and non-convergence in $L^2$).
