# Modeling and Dynamics near Irregular Elongated Asteroids (`arXiv:2411.14240v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical and typographical discrepancies found in E. Martínez, J. Vidarte, and J. L. Zapata, *"Modeling and dynamics near irregular elongated asteroids"* (`arXiv:2411.14240v1`, `StraightSementLinearDensityEnvio.tex`) during formalization. Each entry includes the exact source location, the corrected formula, and a formal counterexample theorem verified in Lean 4 under the paper's standing assumptions.

---

### 1. Endpoint orientation mismatch between eq. (2) and eqs. (3)–(4) (Section 2, lines 166–181)

- **Source statement**: In the center-of-mass frame $\{O; u, v, w\}$, eq. (2) defines the gravitational potential as the line integral over $u \in [-L - \bar{c}, L - \bar{c}]$, followed by the change of variable $u = 2 L s - L - \bar{c}$ ($s \in [0, 1]$) in eq. (3) and the closed-form evaluation in eq. (4):
  $$V(u, v, w) = -\frac{G M}{2 L}\ln\left(\frac{r_1 + r_2 + 2 L}{r_1 + r_2 - 2 L}\right) + G \alpha (r_1 - r_2) + G \alpha (u + \bar{c})\ln\left(\frac{r_1 + r_2 + 2 L}{r_1 + r_2 - 2 L}\right).$$
- **Mathematical issue**: Under $u = 2 L s - L - \bar{c}$, $s = 0$ maps to the left endpoint $E_2 = (-L - \bar{c}, 0, 0)$ (at distance $r_2$) and $s = 1$ maps to the right endpoint $E_1 = (L - \bar{c}, 0, 0)$ (at distance $r_1$), whereas eq. (3) expands $|\vec{\mathcal{P}\mathcal{Q}}| = \sqrt{r_1^2 + s^2 r_{12}^2 + 2 s r_1 r_{12}}$ starting at $E_1$ ($s = 0$, distance $r_1$) and ending at $E_2$ ($s = 1$, distance $r_2$). Consequently, eq. (3) evaluates to eq. (4) (`segmentParamIntegral_eq_closedForm`), whereas the line integral eq. (2) evaluates to eq. (4) with $(r_1, r_2)$ swapped—equivalently, with slope $-\alpha$:
  $$V(u, v, w) = -\frac{G M}{2 L}\ln\left(\frac{r_1 + r_2 + 2 L}{r_1 + r_2 - 2 L}\right) - G \alpha (r_1 - r_2) - G \alpha (u + \bar{c})\ln\left(\frac{r_1 + r_2 + 2 L}{r_1 + r_2 - 2 L}\right).$$
  The two formulas agree when $\alpha = 0$ (uniform density) and differ whenever $\alpha \neq 0$ off the perpendicular bisector plane.
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2411_14240.exists_segmentLineIntegralPotential_ne_closedForm` in [`Potential.lean`](Papers/arxiv_2411_14240/Potential.lean) (witnessing $G = 1$, $\alpha = 1/4$, $\beta = 1$, $L = 1$, $M = 2$, $\bar{c} = 1/12$, $q = (23/12, 0, 0) \notin \mathcal{S}$).
  - Corrected identities: `segmentLineIntegralPotential_eq_endpointPotential_swap`, `segmentLineIntegralPotential_eq_closedForm_neg_alpha`, and `segmentLineIntegralPotential_eq_closedForm_of_alpha_eq_zero` in [`Potential.lean`](Papers/arxiv_2411_14240/Potential.lean).

---

### 2. Time-rescaling exponent in eq. (6) (Section 3, lines 202–205)

- **Source statement**: Under the canonical transformation $q \to L Q$, $p \to \sqrt{\frac{G M}{2 L}} P$, $\alpha \to \frac{3 A M}{2 L^2}$, eq. (6) relates physical time $t$ and dimensionless time $\tau$ by $t = \frac{2 L}{G M} \tau$.
- **Mathematical issue**: Substituting $q(t) = L Q(\tau)$ and $p(t) = \sqrt{\frac{G M}{2 L}} P(\tau)$ into $\frac{d q}{d t} = p$ requires $\frac{L}{d t / d\tau} = \sqrt{\frac{G M}{2 L}}$, so the dimensionally consistent time scaling is
  $$t = \sqrt{\frac{2 L^3}{G M}} \, \tau.$$
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2411_14240.exists_paperTimeScaling_ne_scaledDeriv` in [`HamiltonianDynamics.lean`](Papers/arxiv_2411_14240/HamiltonianDynamics.lean) (witnessing $G = 1$, $M = 1$, $L = 8$).
  - Corrected scaling: `trueTimeScale` and `isUnscaledCartesianHamSolution_of_scaled` in [`HamiltonianDynamics.lean`](Papers/arxiv_2411_14240/HamiltonianDynamics.lean).

---

### 3. Factor-of-4 numerator typo in the axial equation of motion (Section 3, eqs. (10) and (12), lines 269 and 296; Section 4, eq. (13), line 318)

- **Source statement**: In eqs. (10), (12), and (13), the first numerator term in $\dot{p}_\xi = \dot{P}_x = -\partial_\xi U$ is written as $\frac{4(4 d + 12 A s)}{s^2 - d^2} = \frac{16(d + 3 A s)}{s^2 - d^2}$.
- **Mathematical issue**: Differentiating the dimensionless potential $U(Q; A) = 3 A d - \frac{1}{4}(3 A d s + 4)\ln\left(\frac{s + 2}{s - 2}\right)$ (Section 3, eq. (8)) with respect to $\xi$ gives
  $$\dot{p}_\xi = -\frac{\partial U}{\partial \xi} = \frac{4(d + 3 A s)}{s^2 - d^2} - 3 A \ln\left(\frac{s + 2}{s - 2}\right),$$
  which is a factor of $4$ smaller in the first term (and matches the equilibrium equation $F_2 = 0$ written later in eq. (16), line 340).
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2411_14240.exists_paperAxialForce_ne_negGrad` in [`BipolarCoordinates.lean`](Papers/arxiv_2411_14240/BipolarCoordinates.lean) (witnessing $A = 0$ and $Q = (2, 0, 0) \notin \mathcal{S}$, where the printed first term gives $-8/3$ while $(-\nabla_Q U(Q; 0))_0 = -2/3$).
  - Corrected gradient and ODEs: `scaledSegmentPotentialGrad`, `hasFDerivAt_scaledSegmentPotential`, `hasDerivAt_cylindricalPotential_x` in [`BipolarCoordinates.lean`](Papers/arxiv_2411_14240/BipolarCoordinates.lean), `IsCartesianHamSolution`, `IsCylindricalHamSolution` in [`HamiltonianDynamics.lean`](Papers/arxiv_2411_14240/HamiltonianDynamics.lean), and `IsReducedHamSolution` in [`PeriodicAndQuasiPeriodicOrbits.lean`](Papers/arxiv_2411_14240/PeriodicAndQuasiPeriodicOrbits.lean).

---

### 4. Swapped $\sin\theta$ and $\cos\theta$ in the cylindrical momentum transformation (Section 3, eq. (11), lines 279–286)

- **Source statement**: Eq. (11) writes the Cartesian momenta $(p_\xi, p_\eta, p_\zeta)$ in terms of cylindrical momenta $(P_r, P_\theta, P_x)$ as
  $$p_\xi = P_x, \qquad p_\eta = \frac{r P_r \sin\theta + P_\theta \cos\theta}{r}, \qquad p_\zeta = \frac{r P_r \cos\theta - P_\theta \sin\theta}{r}.$$
- **Mathematical issue**: Swapping $\sin\theta$ and $\cos\theta$ preserves the kinetic norm $p_\eta^2 + p_\zeta^2 = P_r^2 + P_\theta^2 / r^2$ (`norm_sq_paperCylindricalMomToCart`), but yields $(\dot{\eta}, \dot{\zeta}) = (p_\zeta, p_\eta)$ rather than $(\dot{\eta}, \dot{\zeta}) = (p_\eta, p_\zeta)$ along cylindrical Hamiltonian solutions. The canonical symplectic point transformation induced by $(\xi, \eta, \zeta) = (x, r\cos\theta, r\sin\theta)$ is
  $$p_\xi = P_x, \qquad p_\eta = P_r \cos\theta - \frac{P_\theta}{r}\sin\theta, \qquad p_\zeta = P_r \sin\theta + \frac{P_\theta}{r}\cos\theta.$$
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2411_14240.exists_paperCylindricalMomentum_ne_deriv` in [`HamiltonianDynamics.lean`](Papers/arxiv_2411_14240/HamiltonianDynamics.lean) (witnessing $r = 1$, $\theta = 0$, $P_r = 1$, $P_\theta = 0$, $P_x = 0$).
  - Corrected transformation and lift: `cylindricalMomToCart`, `norm_sq_cylindricalMomToCart`, and `isCartesianHamSolution_of_isCylindricalHamSolution` in [`HamiltonianDynamics.lean`](Papers/arxiv_2411_14240/HamiltonianDynamics.lean).

---

### 5. Factor-of-2 prefactor discrepancy in $|c^*|$ (Section 4, unnumbered display at line 380)

- **Source statement**: Solving $F_1 = (d^2 - 4)^2 (s^2 - 4)(3 A d + s) + 16 c^2 (d^2 - s^2) = 0$ (eq. (16), line 339) for $|c^*|$ along $s = s^* > 2$, $d = d^* \in (0, 2)$, the unnumbered display at line 380 writes
  $$|c^*| = \frac{4 - d^{*2}}{2}\sqrt{\frac{(s^{*2} - 4)(3 A d^* + s^*)}{s^{*2} - d^{*2}}}.$$
- **Mathematical issue**: Taking the square root of $c^2 = \frac{(4 - d^{*2})^2 (s^{*2} - 4)(3 A d^* + s^*)}{16(s^{*2} - d^{*2})}$ requires dividing by $\sqrt{16} = 4$ rather than $2$, so the exact angular momentum magnitude is
  $$|c^*| = \frac{4 - d^{*2}}{4}\sqrt{\frac{(s^{*2} - 4)(3 A d^* + s^*)}{s^{*2} - d^{*2}}}.$$
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2411_14240.reducedEqF1_paperAngMom_lt_zero` and `Papers.arxiv_2411_14240.reducedEqF1_paperAngMom_ne_zero` in [`EquilibriumLocus.lean`](Papers/arxiv_2411_14240/EquilibriumLocus.lean) (witnessing $A = 1/4$, $s = 10$, $d = d_+(10; 1/4)$).
  - Corrected definition and equivalence: `circularAngMomMag`, `circularAngMomMag_pos`, and `reducedEqF1_eq_zero_iff_abs_eq` in [`EquilibriumLocus.lean`](Papers/arxiv_2411_14240/EquilibriumLocus.lean).

## Source & Attribution

- **Title**: *Modeling and dynamics near irregular elongated asteroids*
- **Author(s)**: E. Martínez, J. Vidarte, J. L. Zapata
- **Copyright**: Copyright © 2024 E. Martínez, J. Vidarte, J. L. Zapata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.14240 (`arXiv:2411.14240v1`); arXiv `math.DS` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, propositions, theorems, and proofs of E. Martínez, J. Vidarte, and J. L. Zapata, *"Modeling and dynamics near irregular elongated asteroids"* (`arXiv:2411.14240v1`, `StraightSementLinearDensityEnvio.tex`), entirely inside `namespace Papers.arxiv_2411_14240` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The model describes a test particle moving in the gravitational field of a non-homogeneous straight segment of length $2L$ with linear mass density $\sigma(x) = \alpha x + \beta$ ($0 < L$, $0 < M$, $|\alpha| < M / (2 L^2)$). After shifting to the center of mass $\bar{c} = \frac{2 \alpha L^3}{3 M}$ and rescaling lengths by $L$, energies by $G M / (2 L)$, and time by $\sqrt{2 L^3 / (G M)}$, the dynamics depends on a single dimensionless asymmetry parameter $A = \bar{c}/L \in (-1/3, 1/3)$ (with $A \in (0, 1/3]$ up to reflection $\xi \mapsto -\xi$).

## Module Map

| Module | Source Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| [`Potential.lean`](Papers/arxiv_2411_14240/Potential.lean) | Section 2 | Linear density `linearSegmentDensity`, centered segment `[-L, L] × {0} × {0}`, closed-form total mass $M = 2 L \beta$ (`segmentTotalMass_eq`), center of mass $\bar{c} = \frac{2 \alpha L^3}{3 M}$ (`segmentCenterOfMassX_eq`), necessary and sufficient slope bounds $|\alpha| < M / (2 L^2)$ (`forall_mem_Icc_linearSegmentDensity_pos_iff`, `linearSegment_mass_center_slope_bounds`), center-of-mass frame distances $r_1, r_2$, and closed-form gravitational potential integrals (`segmentLineIntegralPotential_eq_endpointPotential_swap`, `segmentLineIntegralPotential_eq_closedForm_neg_alpha`, `segmentLineIntegralPotential_eq_closedForm_of_alpha_eq_zero`). |
| [`BipolarCoordinates.lean`](Papers/arxiv_2411_14240/BipolarCoordinates.lean) | Sections 3–4 | Dimensionless segment `[-1 - A, 1 - A] × {0} × {0}`, endpoint distances $r_1, r_2$, bipolar sum $s = r_1 + r_2 > 2$ and difference $d = r_1 - r_2 \in (-2, 2)$, inverse formulas $r(s, d) = \frac{1}{4}\sqrt{(s^2 - 4)(4 - d^2)}$ and $x(s, d) = -A - \frac{d s}{4}$ (`bipolarCylindricalEquiv`), scaled potential $U(\xi, \eta, \zeta)$, smoothness and exact Cartesian/cylindrical derivatives (`contDiffAt_scaledSegmentPotential`, `hasFDerivAt_scaledSegmentPotential`, `hasDerivAt_cylindricalPotential_r`, `hasDerivAt_cylindricalPotential_x`), sharp logarithmic bounds (`four_lt_mul_log_div_of_two_lt`, `four_mul_sub_sq_sub_four_mul_log_mem_Ioo`), and non-vanishing gradient (`scaledSegmentPotentialGrad_ne_zero`). |
| [`EquilibriumLocus.lean`](Papers/arxiv_2411_14240/EquilibriumLocus.lean) | Section 4 | Algebraic-logarithmic reduced equilibrium equations $F_1(A, c, s, d) = 0$ and $F_2(A, s, d) = 0$, non-degeneracy of the Jacobian $\partial_{(s,d)}(F_1, F_2)$ at $A = 0$ (`isInvertible_fderiv_reducedEqPair_comp_inr`), Implicit Function Theorem smooth continuation branch $(s(A), d(A))$ (`eventually_reducedEq_perturbedCircular`), root isolation $d_-(s; A) < -2$ and $d_+(s; A) \in (0, 2)$ (`circularDiffMinus_lt_neg_two`, `circularDiffPlus_mem_Ioo`, `existsUnique_mem_Icc_reducedEqF2_eq_zero`), angular momentum magnitude $|c^*| = \mathrm{circularAngMomMag}(A, s^*, d^*) > 0$, leftward shift slope $d'(0) > 0$ (`deriv_perturbedCircularDiff_zero_pos`), and global bijection/monotonicity of the shift parameter $A(s, d)$ (`bijective_circularShiftParam`, `strictAntiOn_circularShiftSlope`). |
| [`HamiltonianDynamics.lean`](Papers/arxiv_2411_14240/HamiltonianDynamics.lean) | Section 3 | Physical and dimensionless Hamiltonians (`unscaledHamiltonian`, `scaledHamiltonian`), dimensionless rescaling (`isUnscaledCartesianHamSolution_of_scaled`), Cartesian Hamiltonian ODEs (`IsCartesianHamSolution`) and energy conservation (`scaledHamiltonian_const_of_isCartesianHamSolution`), $\xi$-axis rotational equivariance (`isCartesianHamSolution_rotateAboutXiAxis`), invariant meridional planes (`meridionalPlane_second_deriv`), canonical cylindrical reduction (`IsCylindricalHamSolution`, `isCartesianHamSolution_of_isCylindricalHamSolution`), angular momentum and energy integrals (`cylindrical_angMom_const`, `cylindricalHamiltonian_const`), and Proposition 3.2 non-existence of cylindrical equilibria (`not_isCylindricalEquilibrium`). |
| [`PeriodicAndQuasiPeriodicOrbits.lean`](Papers/arxiv_2411_14240/PeriodicAndQuasiPeriodicOrbits.lean) | Sections 4–5 | 4D reduced Hamiltonian system (`reducedHamiltonian`, `IsReducedHamSolution`) and azimuthal reconstruction (`reconstructedAzimuth`, `isCartesianHamSolution_of_isReducedHamSolution`), equivalence of reduced equilibria with $(F_1, F_2) = (0, 0)$ (`isReducedEquilibrium_iff_reducedEq`), Theorem 4.1 small-$A$ circular orbit continuation (`smallA_circular_orbit_continuation`), Remark 2 leftward orbital shift $x(A) < 0$ (`circular_orbit_leftward_shift_smallA`), Theorem 4.2 global circular orbit existence, uniqueness up to orientation, minimal period $T = 2\pi r^{*2}/|c^*|$, and leftward shift $x^* < -A < 0$ (`circular_orbit_existence_and_uniqueness`), and Section 5 two-frequency torus reconstruction of $T$-periodic reduced orbits (`reconstructedTorusMap`, `quasiperiodic_reconstruction_of_reduced_periodic`). |
| [`../arxiv-2411.14240.lean`](Papers/arxiv_2411_14240/) | Root | Root module re-exporting all five components. |

## Scope & Verification Notes

- Every mathematical definition, proposition, theorem, corollary, and proof in `arXiv:2411.14240v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation figures (Figures 3–7 in Section 4) are illustrative plots of trajectories of the ODEs formalized in `HamiltonianDynamics.lean` and `PeriodicAndQuasiPeriodicOrbits.lean` and contain no separate theorem statements.
- Minor typographical and sign discrepancies identified in `arXiv:2411.14240v1` during formalization—none of which affect the main qualitative or structural theorems—are documented with formal counterexamples in `## Formalization Notes`.
