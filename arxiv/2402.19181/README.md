# Formalization of `arXiv:2402.19181`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Gavin M. Brown, Luke T. Peterson,
Damennick B. Henry, and Daniel J. Scheeres, *Structure of Periodic Orbit Families in the Hill
Restricted 4-Body Problem* (`arXiv:2402.19181v1`, DOI `10.1137/24m1637301`).

## Formalization Notes

### 1. Double-counted mass weights in printed `[P]` (`3_1_EHEM.tex`, Section 3.1, Eq. (21c))

1. **Source location**: `3_1_EHEM.tex` (`arXiv:2402.19181v1`), Section 3.1 ("Expanding the HR4BP Equations of Motion"), Eq. (21c):
   $$[P] = \left( \frac{1 - \mu}{R_{1 - \mu,\mathrm{C}}^3} - \frac{\mu}{R_{\mu,\mathrm{C}}^3} \right) [I_{3 \times 3}] - \frac{3}{R_{1 - \mu,\mathrm{C}}^5} \bm{R}_{1 - \mu,\mathrm{C}} \bm{R}_{1 - \mu,\mathrm{C}}^T + \frac{3}{R_{\mu,\mathrm{C}}^5} \bm{R}_{\mu,\mathrm{C}} \bm{R}_{\mu,\mathrm{C}}^T.$$

2. **Counterexample and mathematical explanation**: Both Eq. (21a) and Eq. (21b) already factor $(1 - \mu)\mu$ out in front of $[P]$, arising from subtracting the two primary inverse-cube gradients weighted by $(1 - \mu)$ and $\mu$. The isotropic identity part of $[P]$ must therefore have unweighted scalar coefficient $\kappa_3 = R_{1 - \mu,\mathrm{C}}^{-3} - R_{\mu,\mathrm{C}}^{-3}$, exactly as printed in Appendix B.2 (`A2_2_A2S2.tex`, lines 160–179, componentwise definition of $[P]$). At $\mu = 1/3 \in (0, 1)$ and the collision-free equilateral equilibrium $\bm{r} = L_4(1/3)$ (where $R_{1 - \mu,\mathrm{C}} = R_{\mu,\mathrm{C}} = 1$), the printed $[P]$ has diagonal excess $(1 - 2\mu) I_3 = \frac{1}{3} I_3 \neq 0$, causing the printed second-order term $\bm{g}_{2,\mathrm{printed}}$ at $\alpha = 0$ to disagree with the true $m^2$ coefficient of the HR4BP acceleration by $\Delta_0 = -2/27 \neq 0$.

3. **Compiling Lean disproofs (`Papers/arxiv_2402_19181/PerturbationExpansion.lean`)**:
   - `Papers.arxiv_2402_19181.hr4bpMatrixPPrinted_ne_hr4bpMatrixP_lagrangePointL4`: proves `hr4bpMatrixPPrinted (1 / 3) (lagrangePointL4 (1 / 3)) ≠ hr4bpMatrixP (1 / 3) (lagrangePointL4 (1 / 3))`.
   - `Papers.arxiv_2402_19181.not_isLittleO_hr4bpAccel_printed_lagrangePointL4`: proves that substituting `hr4bpPerturbG2Printed` into the expansion fails to give an $o(m^2)$ remainder as $m \to 0$ at $\mu = 1/3$, $\alpha = 0$, $X = (L_4(1/3), \bm{0})$.
   - `Papers.arxiv_2402_19181.not_isBigO_hr4bpAccel_printed_lagrangePointL4`: proves that it likewise fails $O(m^3)$ remainder at the same point.

4. **Amended theorem (`Papers/arxiv_2402_19181/PerturbationTerms.lean`, `Papers/arxiv_2402_19181/PerturbationExpansion.lean`)**:
   - `Papers.arxiv_2402_19181.hr4bpMatrixP` uses the unweighted isotropic scalar $\kappa_3 = R_{1 - \mu,\mathrm{C}}^{-3} - R_{\mu,\mathrm{C}}^{-3}$, matching Appendix B.2 (`Papers.arxiv_2402_19181.hr4bpMatrixP_eq_componentForm`) and giving the exact $O(m^4)$ expansion of the HR4BP acceleration (`Papers.arxiv_2402_19181.isBigO_hr4bpAccel_sub_taylor` and `Papers.arxiv_2402_19181.exists_norm_hr4bpAccel_sub_taylor_le`).

---

### Informational Proof-Display Notes (No Change to Paper Theorem Statements)

* **Intermediate step in Appendix B.2 proof of Proposition 2 (`A2_2_A2S2.tex`, lines 28–105, Eq. (30))**:
  In the intermediate display Eq. (30) of Appendix B.2, Eq. (30c) omits parentheses around $(\alpha + \tau_s)$ inside $\cos$ and $\sin$, and the subsequent step factors $\cos(2\tau_s)$ across the time-independent $(2, 2)$ entry $2/3$, causing the resulting display to show residual $-\sin(2\tau_s) z(\alpha)\hat{\bm{k}}$ instead of the exact residual $(\cos(2\tau_s) - \sin(2\tau_s) - 1) z(\alpha)\hat{\bm{k}}$ (proved in `Papers.arxiv_2402_19181.hr4bpPerturbH2_add_time` in `MelnikovHarmonics.lean`). Because $\int_0^{a T^*} z z'\,\mathrm{d}\tau = 0$ on every $T^*$-periodic $C^1$ orbit (`Papers.arxiv_2402_19181.integral_z_mul_vel_two_eq_zero`), both residuals integrate to $0$, so Proposition 2(a)–(b) holds verbatim without any repair hypothesis.
* **Removable singularity in intermediate sum identity (`A2_2_A2S2.tex`, lines 389–397, Eq. (43a))**:
  When $a = 1$ and $T^* = b\pi$, $\sin(T^*) = 0$ makes $\csc(T^*)$ singular in the intermediate trigonometric sum identity Eq. (43a). The formalization (`MelnikovFactorization.lean`) proves Eq. (43a) under the explicit non-vanishing guard `Real.sin TStar ≠ 0` (`Papers.arxiv_2402_19181.sum_sin_two_add_mul_eq_csc`) and proves the subsequent closed-form identity Eq. (43b) (`Papers.arxiv_2402_19181.sum_sin_two_add_mul_eq_factorA`) unconditionally for all coprime positive integers $a, b$ by treating $a = 1$ separately, so Proposition 3 holds verbatim.

## Source & Attribution

- **Title**: *Structure of Periodic Orbit Families in the Hill Restricted 4-Body Problem*
- **Author(s)**: Gavin M. Brown, Luke T. Peterson, Damennick B. Henry, Daniel J. Scheeres
- **Copyright**: Copyright © 2024 Gavin M. Brown, Luke T. Peterson, Damennick B. Henry, Daniel J. Scheeres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.19181v1 (`arXiv:2402.19181v1`, submitted 2024-02-29); DOI: https://doi.org/10.1137/24m1637301 (SIAM Journal on Applied Dynamical Systems)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2402.19181v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

All analytical, dynamical, variational ODE, Floquet, singular-value, symmetry, and trigonometric results in `Papers.arxiv_2402_19181` are formulated on canonical shared carriers (`EuclideanSpace ℝ (Fin 3)`, `EuclideanSpace ℝ (Fin 6)`, `EuclideanSpace ℝ (Fin 7)`, `Matrix`, `AddCircle T`, `LinearMap.singularValues`, `ContinuousLinearMap.smallestNonzeroSingularValue`, and `TauCeti.dysonSeriesLeft` / `TauCeti.dysonSeries`).

## Module Structure (`namespace Papers.arxiv_2402_19181`)

1. [`MelnikovTheory.lean`](Papers/arxiv_2402_19181/MelnikovTheory.lean) (`2_2_MELT.tex`, `A2_1_A2S1.tex`, `3_2_PHMF.tex` Proposition 1):
   Perturbed second-order dynamics (`perturbedAccel`), perturbation work integral (`workIntegral`),
   energy-principle Melnikov integral (`melnikovIntegral`), first-order work derivative and
   persistence necessary condition (`hasDerivAt_workIntegral_zero`,
   `melnikovIntegral_eq_zero_of_eventually_workIntegral_eq_zero`, `workIntegral_sub_linear_isBigO_sq`),
   multi-period summation (`melnikovIntegral_eq_sum_periods_of_continuous`), and joint/counter-directional
   phase-shift invariance on both $\mathbb{R}$ and `AddCircle T` (`melnikovIntegral_shift_both`,
   `melnikovIntegral_shift_orbit`, `melnikovQuotient`, `melnikovQuotient_shift_both`,
   `melnikovQuotient_shift_orbit`).
2. [`VectorCalculus.lean`](Papers/arxiv_2402_19181/VectorCalculus.lean) (`2_1_H4EM.tex`, `A1_HEOM.tex`):
   Rotating-frame basis (`iHat`, `jHat`, `kHat`, `omegaVec`), bilinear Euclidean cross product
   (`euclidCross`), Coriolis matrix `[S]` (`coriolisMatrixS`), rank-one outer product tensor
   (`vecOuterProd`), and Fréchet and curve derivatives of Euclidean norms, inverse distances, and
   inverse-cube gravitational force fields (`hasFDerivAt_neg_inv_norm_cube_smul`).
3. [`AutonomousLimit.lean`](Papers/arxiv_2402_19181/AutonomousLimit.lean) (`2_1_H4EM.tex`, `3_1_EHEM.tex`):
   Autonomous CR3BP limit (`cr3bpPotential`, `cr3bpGradPotential`, `cr3bpAccel`,
   `IsCr3bpSolution`, `cr3bpJacobiEnergy`), conservation of Jacobi mechanical energy, vanishing
   work of Coriolis and autonomous CR3BP forces along periodic orbits
   (`integral_coriolis_add_cr3bpAccel_dot_vel_eq_zero`), and the equilateral equilibrium
   `lagrangePointL4`.
4. [`SystemParameters.lean`](Papers/arxiv_2402_19181/SystemParameters.lean) (`2_1_H4EM.tex`, `A1_HEOM.tex`):
   Physical and nondimensional HR4BP parameters (`massRatioMu`, `periodRatioM`, `massRatioNu`,
   `massUnit`, `distUnit`, `timeUnitFromN0`, `timeUnitFromN`) and Hill variation orbit (HVO)
   coefficient tables and series (`hvoCoeffD`, `hvoCoeffC`, `hvoParamM`, `hvoScaleA0`,
   `hvoCoeffB`, `hillVariationOrbit`).
5. [`HillVariationOrbit.lean`](Papers/arxiv_2402_19181/HillVariationOrbit.lean) (`2_1_H4EM.tex`, `A1_HEOM.tex`):
   Forcing $\pi$-periodicity and reflection symmetries of $\bar{\bm{\rho}}(\tau, m)$, exact $m$ and
   $M$ derivatives (`hasDerivAt_hvoParamM`, `hasDerivAt_hvoScaleA0`, `hasDerivAt_hvoCoeffB`,
   `hasDerivAt_hillVariationOrbit_m`), gravitational mass-scale cancellation (`hvoMassScaleRatio`,
   `div_hvoScaleA0_cube_eq_hvoMassScaleRatio`), and $m \to 0$ CR3BP limits.
6. [`HillVariationAsymptotics.lean`](Papers/arxiv_2402_19181/HillVariationAsymptotics.lean) (`3_1_EHEM.tex`):
   Fourth-order small-$m$ asymptotics of $a_0(m)/m^{2/3}$, `hvoMassScaleRatio`, $b_n(m)$, and
   $\bar{\bm{\rho}}(\tau, m)$ (`isBigO_hvoScaleA0_div_rpow`, `isBigO_hvoMassScaleRatio`,
   `exists_norm_hillVariationOrbit_sub_le`, `isBigO_hillVariationOrbit`).
7. [`EquationsOfMotion.lean`](Papers/arxiv_2402_19181/EquationsOfMotion.lean) (`2_1_H4EM.tex`, `A1_HEOM.tex`):
   HR4BP primary vectors (`hr4bpPrimaryVec1`, `hr4bpPrimaryVec2`), effective potential
   (`hr4bpPotential`), gradient (`hr4bpGradPotential`), acceleration (`hr4bpAccel`), trajectory
   predicate (`IsHr4bpSolution`), $m \to 0$ CR3BP reduction, and positive-$m$ equilibrium witness
   (`exists_pos_m_isHr4bpSolution`).
8. [`VariationalEquations.lean`](Papers/arxiv_2402_19181/VariationalEquations.lean) (`2_1_H4EM.tex`, `A1_HEOM.tex`):
   Spatial potential Hessian (`hr4bpHessianPotential`), $m$- and $\mu$-sensitivities
   (`hr4bpGradPotentialDerivM`, `hr4bpGradPotentialDerivMu`), isometric 6D phase-space equivalence
   (`stateEquiv6`), Jacobian `[A]` (`hr4bpJacobianA`), parameter sensitivity matrix `[C]`
   (`hr4bpParamMatrixC`), and coupled variational ODE system (`IsHr4bpVariationalSolution`).
9. [`VariationalSolution.lean`](Papers/arxiv_2402_19181/VariationalSolution.lean) (`2_1_H4EM.tex`, `A1_HEOM.tex`):
   Canonical Dyson-series state transition matrix (`hr4bpStateTransition`) and variation-of-constants
   parameter sensitivity matrix (`hr4bpParamSensitivity`), semigroup cocycle law and invertibility
   (`hr4bpStateTransition_mul`, `isUnit_hr4bpStateTransition`), global existence and uniqueness along
   any collision-free HR4BP trajectory (`isHr4bpVariationalSolution_constructed`,
   `IsHr4bpSolution.existsUnique_variationalSolution`, `IsHr4bpVariationalSolution.unique`), and a
   positive-$m$ non-degenerate witness (`exists_pos_m_isHr4bpVariationalSolution`).
10. [`OrbitSymmetries.lean`](Papers/arxiv_2402_19181/OrbitSymmetries.lean) (`2_1_H4EM.tex`, `3_3_GHPO.tex`):
    $\pi$-periodicity of HR4BP fields and variational matrices, together with time-reversal and
    spatial reflection symmetries (`IsHr4bpSolution.symS1`, `IsHr4bpSolution.symS2`,
    `IsHr4bpSolution.periodic_planarReflect_neg`, `IsHr4bpSolution.periodic_zReflect`).
11. [`PerturbationTerms.lean`](Papers/arxiv_2402_19181/PerturbationTerms.lean) (`3_1_EHEM.tex`, `A2_2_A2S2.tex`):
    Repaired primary tidal matrix `[P]` (`hr4bpMatrixP`, `hr4bpMatrixEntryA`–`E`,
    `hr4bpMatrixP_eq_componentForm`), Wintner/Scheeres $M = m$ series comparisons (`scheeresCoeffD`,
    `scheeresCoeffC`), perturbation terms (`hr4bpPerturbG1`, `hr4bpPerturbG2`, `hr4bpPerturbG3`,
    `hr4bpPerturbH2`, `hr4bpPerturbH3`), and Melnikov integral reductions
    (`melnikovIntegral_hr4bpPerturbG1_eq_zero`,
    `melnikovIntegral_hr4bpPerturbG2_eq_melnikovIntegral_hr4bpPerturbH2`,
    `melnikovIntegral_hr4bpPerturbG3_eq_melnikovIntegral_hr4bpPerturbH3`).
12. [`PerturbationExpansion.lean`](Papers/arxiv_2402_19181/PerturbationExpansion.lean) (`3_1_EHEM.tex`):
    Inverse-cube quadratic Taylor remainder (`norm_neg_inv_norm_cube_smul_sub_taylor_le`), full
    fourth-order small-$m$ Taylor asymptotic theorem (`exists_norm_hr4bpAccel_sub_taylor_le`,
    `isBigO_hr4bpAccel_sub_taylor`), and the compiling `L₄(1/3)` disproof for printed `[P]`
    (`hr4bpMatrixPPrinted_ne_hr4bpMatrixP_lagrangePointL4`,
    `not_isBigO_hr4bpAccel_printed_lagrangePointL4`).
13. [`PeriodicOrbitSymmetry.lean`](Papers/arxiv_2402_19181/PeriodicOrbitSymmetry.lean) (`3_2_PHMF.tex`, `A2_2_A2S2.tex`, `4_POMR.tex`):
    Half-period symmetry predicate (`IsHalfPeriodSymmetric`), proof that
    $z(s + T^* - \tau) z'(s + T^* - \tau) = -z(s + \tau) z'(s + \tau)$ forces $z^2$ and primary
    distance invariance (`IsHalfPeriodSymmetric.z_sq_eq`, `norm_cr3bpPrimaryVec1_eq`,
    `norm_cr3bpPrimaryVec2_eq`), CR3BP reflections generating half-period symmetry, and
    orbit-vs.-object state sets (`orbitStateSet`, `SameOrbitObject`,
    `IsHr4bpSolution.symS1_symS2_sameOrbitObject`).
14. [`KeplerBenchmarks.lean`](Papers/arxiv_2402_19181/KeplerBenchmarks.lean) (`3_2_PHMF.tex`, `4_POMR.tex`):
    Non-constant circular and eccentric ($e = 1/4$) rotating-frame Keplerian CR3BP periodic orbits
    at $\mu = 0$ (`keplerCircPos`, `keplerEccPos`) and strict positivity of the tidal quadrupole
    integral (`integral_keplerEcc_quadrupole_pos`).
15. [`FloquetCorrections.lean`](Papers/arxiv_2402_19181/FloquetCorrections.lean) (`3_3_GHPO.tex`):
    Discharged `IsHr4bpSolution`-only Floquet monodromy power theorems
    (`IsHr4bpSolution.hr4bpStateTransition_add_period`,
    `IsHr4bpSolution.hr4bpStateTransition_nat_mul_period`), uniqueness corollaries
    (`IsHr4bpVariationalSolution.phi_add_period`, `IsHr4bpVariationalSolution.phi_nat_mul_period`),
    isometric 7D augmented state equivalence (`augStateEquiv7`), $6 \times 7$ modified corrections
    Jacobian `[DB]` (`correctionsJacobianDB`, `variationalCorrectionsJacobianDB`,
    `IsHr4bpSolution.variationalCorrectionsJacobianDB_eq`,
    `IsHr4bpSolution.variationalCorrectionsJacobianDB_two`), and positive-$m$ periodic monodromy
    witness (`exists_pos_m_periodic_hr4bp_monodromy_witness`).
16. [`BifurcationContinuation.lean`](Papers/arxiv_2402_19181/BifurcationContinuation.lean) (`3_3_GHPO.tex`):
    Guaranteed zero singular value and $\ge 1$-dimensional continuation nullspace of `[DB]`
    (`singularValues_correctionsJacobianLin_six`, `exists_unit_mem_ker_correctionsJacobianLin`),
    singular-value bifurcation indicators (`sigmaAlpha`, `sigmaBeta`, rank-drop characterizations,
    bridge to `ContinuousLinearMap.smallestNonzeroSingularValue`), branch-switching initial guess
    (`bifurcationBranchGuess`), $S_1$/$z$-reflection symmetry covariance, and full-rank / rank-drop
    symplectic witnesses.
17. [`MelnikovHarmonics.lean`](Papers/arxiv_2402_19181/MelnikovHarmonics.lean) (`3_2_PHMF.tex` Proposition 2, `A2_2_A2S2.tex`):
    Second-harmonic time-shift relations (`hr4bpPerturbH2_add_time`, `hr4bpPerturbH3_add_time`),
    Proposition 2(a)–(b) on $\mathbb{R}$ and `AddCircle T` together with
    $\pi/2$-shift zero propagation and identical vanishing from zeros at $s$ and $s + \pi/4$, and
    instantaneous tidal power decomposition (`hr4bpMelnikovJ2`, `hr4bpMelnikovK2`,
    `hr4bpMelnikovJ3`, `hr4bpMelnikovK3`) with half-period parity.
18. [`MelnikovFactorization.lean`](Papers/arxiv_2402_19181/MelnikovFactorization.lean) (`3_2_PHMF.tex` Proposition 3, `A2_2_A2S2.tex`, `4_POMR.tex`):
    Resonant sine sums (`sum_sin_two_add_mul_eq_csc`, `sum_sin_two_add_mul_eq_factorA`),
    Proposition 3 half-period factorization for both $\bm{h}_2$ and $\bm{h}_3$,
    integer-$\pi$, $a > 1$, and vertical-orbit vanishing corollaries, and joint non-vacuity
    benchmarks (`exists_cr3bp_periodic_orbit_melnikov_ne_zero`,
    `exists_interior_mass_periodic_melnikovH3_pos`).

## Scope Note on Numerical Continuation Catalog

Section 4 (`4_POMR.tex`) primarily catalogs numerical
pseudo-arclength continuation families and dynamical-substitute stability plots computed in MATLAB
at Earth-Moon-Sun mass ratios; its analytical content (the orbit-vs.-object equivalence and the
vanishing of the Melnikov integral on vertical orbits via half-period crossings) is formalized in
`PeriodicOrbitSymmetry.lean` and `MelnikovFactorization.lean`.

## Verification

Build and audit the umbrella target with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2402_19181
lake exe axioms --module Papers.arxiv_2402_19181
```
