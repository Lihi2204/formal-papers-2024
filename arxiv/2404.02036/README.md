# Analytic Conjugation Between Planar Differential Systems and Potential Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: F. J. S. Nascimento
- **Source**: `arXiv:2404.02036v1` (<https://arxiv.org/abs/2404.02036>, DOI: `10.21167/cqdv24e24015`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>).
- **Lean Version**: Lean 4 (`v4.36.0`, `module` system)
- **Axioms**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Analytic conjugation between planar differential systems and potential systems*
- **Author / Creator**: F. J. S. Nascimento
- **Preprint & Publication**: `arXiv:2404.02036v1` (<https://arxiv.org/abs/2404.02036>), published in *C.Q.D. Rev. Eletr. Paul. Matem.*, 24 (2025), e24015 (DOI: `10.21167/cqdv24e24015`).
- **Copyright**: Copyright © 2024 F. J. S. Nascimento.
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), canonical URL <https://creativecommons.org/licenses/by/4.0/>, legal code <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Adaptation & Modification Notice**: This repository contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint.
- **Non-Endorsement**: No endorsement of this adaptation by the original author or publisher is implied.

## Mathematical Overview

This formalization establishes the local real-analytic conjugacy of any real-analytic planar vector
field $X = (P, Q)$ with a non-degenerate center at $(0, 0)$ to a Newtonian potential Hamiltonian
system
$$Y_V(x, y) = \bigl(y,\, -V'(x)\bigr),$$
where $V$ is an even real-analytic function near $0$ satisfying $V(0) = V'(0) = 0$ and $V''(0) > 0$.

The proof proceeds through four main stages:

1. **Poincaré–Lyapunov Rotational Normal Form (Lemma 2.1)**: $(X, (0, 0))$ is locally
   real-analytically conjugate to $X_f(\xi, \eta) = f(\xi^2 + \eta^2)(\eta, -\xi)$ for a univariate
   real-analytic germ $f$ at $0$ with $f(0) = \sqrt{\det DX(0, 0)} > 0$.
2. **Energy-Parameterized Period Formula (Lemma 2.2)**: Setting $F(z) = \frac{1}{2} \int_0^z f(s)\,ds$
   and $H(\xi, \eta) = F(\xi^2 + \eta^2)$, the minimal period of periodic orbits on level curves
   $H(\xi, \eta) = E$ is given near $0$ by the real-analytic function
   $$T(E) = \pi (F^{-1})'(E) = \frac{\pi}{F'(F^{-1}(E))} = \frac{2\pi}{f(F^{-1}(E))}.$$
3. **Abel Inverse Potential Construction (Lemma 2.3)**: From the positive real-analytic germ $T(E)$
   at $0$, the odd real-analytic half-profile
   $$\varphi(z) = \frac{\sqrt{2}}{2\pi}\,z \int_0^1 T\bigl((1 - v^2)z^2\bigr)\,dv$$
   satisfies $\varphi(0) = 0$ and $\varphi'(0) > 0$, so its odd local inverse $\psi = \varphi^{-1}$
   defines an even real-analytic potential $V(x) = \psi(x)^2$ with $V(0) = V'(0) = 0$ and
   $V''(0) = 2 / \varphi'(0)^2 > 0$. In Morse coordinates $(\sqrt{2}\psi(x), y)$, the minimal period
   of $Y_V$ at energy $H_V(x, y) = \frac{1}{2}y^2 + V(x) = E$ equals
   $2\sqrt{2}\int_0^E \frac{(V_+^{-1})'(s)}{\sqrt{E - s}}\,ds = T(E)$.
4. **Iso-Energy Coincidence and Time-Reversible Corollary (Theorem 1.1 & Corollary 2.1)**:
   Comparing the rotational normal forms of $X$ and $Y_V$ via their period functions yields local
   real-analytic conjugacy between $X$ and $Y_V$. Combining this with the Teixeira–Yang center
   criterion for time-reversible planar systems shows that any real-analytic $R$-reversible planar
   vector field ($R(u, v) = (u, -v)$, or any linear involution fixing $(0, 0)$) with
   $\det DX(0, 0) > 0$ is locally real-analytically conjugate to a Newtonian potential system.

## Module Structure

- [`Papers/arxiv_2404_02036.lean`](Papers/arxiv_2404_02036/): Root export module.
- [`Papers/arxiv_2404_02036/InversePotential.lean`](Papers/arxiv_2404_02036/InversePotential.lean):
  - `Papers.arxiv_2404_02036.exists_analytic_energyPeriod_rotational` (Lemma 2.2)
  - `Papers.arxiv_2404_02036.analyticAt_potentialVectorField`, `analyticOnNhd_potentialVectorField`, `hasFDerivAt_potentialHamiltonian`, `hasDerivAt_potentialHamiltonian_comp`, `potentialHamiltonian_comp_eq_of_isPlanarIntegralCurveIn`, `planarJacobianDet_potentialVectorField_zero`, `isNonDegeneratePlanarCenter_potentialVectorField`
  - `Papers.arxiv_2404_02036.exists_odd_analyticOnNhd_inv`, `exists_morsePotential_centerPeriod` (Morse coordinates and Abel period integral `\label{eq20}`)
  - `Papers.arxiv_2404_02036.abelHalfProfile`, `analyticAt_abelHalfProfile`, `deriv_abelHalfProfile_zero`, `exists_abelHalfProfile_period_integral_eq`, `exists_potential_of_analytic_period`, `exists_potential_with_rotational_period` (Lemma 2.3)
- [`Papers/arxiv_2404_02036/MainTheorem.lean`](Papers/arxiv_2404_02036/MainTheorem.lean):
  - `Papers.arxiv_2404_02036.lemma_2_1_rotational_normal_form` (Lemma 2.1)
  - `Papers.arxiv_2404_02036.subsection_2_1_rotational_coincidence_of_equal_energy_period` (Subsection 2.1)
  - `Papers.arxiv_2404_02036.theorem_1_1_analytic_conjugation_to_potential`, `theorem_1_1_analytic_conjugation_on_nhd` (Theorem 1.1)
  - `Papers.arxiv_2404_02036.corollary_2_1_reversible_conjugation_to_potential`, `corollary_2_1_general_involution_conjugation_to_potential`, `corollary_2_1_nonHamiltonianReversibleField` (Corollary 2.1 and concrete non-Hamiltonian reversible witness)

### Shared Mathematical Foundations (`PaperLib/Dynamics/PlanarCenter/`)

- `PaperLib.Dynamics.PlanarCenter.Basic`: singular points, Jacobian determinant and trace, global integral curves, enclosed periodic orbits (`TauCeti.filledHull`), minimal periods, period annuli, local analytic diffeomorphisms and conjugacies, rotational and potential vector fields, linear involutive reversibility.
- `PaperLib.Dynamics.PlanarCenter.RotationalNormalForm`: analyticity of rotational vector fields and radial energy primitives, circular periodic orbits, inverse energy primitive, energy-period formulas, and iso-energy uniqueness.
- `PaperLib.Dynamics.PlanarCenter.ReversibleCenter`: Teixeira–Yang center theorem for time-reversible planar vector fields (`det DX(p) > 0`).
- `PaperLib.Dynamics.PlanarCenter.LinearNormalForm`: linear invariants (`det DX(p) > 0`, `tr DX(p) = 0`) and skew-symmetric linear normal form at non-degenerate planar centers.
- `PaperLib.Dynamics.PlanarCenter.HolomorphicSeparatrix`: parametric Hadamard factorization, Briot–Bouquet holomorphic contraction at $\lambda = -2$, and real-slice-preserving saddle separatrix straightening.
- `PaperLib.Dynamics.PlanarCenter.CircleAveraging`: jointly real-analytic local flows, Bochner $S^1$-averaging linearization, rotation-invariant germ extraction, and time-rescaled rotational normal form assembly.
- `PaperLib.Dynamics.PlanarCenter.HolomorphicReturnTime`: angular polar first-return rigidity for periodic orbits around non-degenerate centers and Poincaré section return-time extraction.
- `PaperLib.Dynamics.PlanarCenter.ReturnTimeFactor`: complex polar ODE integration along straightened separatrices, holomorphic factorization of the return map, and implicit return-time analyticity.
- `PaperLib.Dynamics.PlanarCenter.PoincareNormalForm`: real-analytic return-time construction via complexified flow and holomorphic implicit function theorem, and full Poincaré–Lyapunov rotational normal form theorem.
