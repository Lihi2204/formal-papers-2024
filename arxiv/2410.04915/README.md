# Formalization of `arXiv:2410.04915v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical, variational, algorithmic, and bifurcation-theoretic results in:

> Milan Jirásek, Martin Horák, Emma La Malfa Ribolla, and Chiara Bonvissuto,
> *Shear-flexible geometrically exact beam element based on finite differences*,
> `arXiv:2410.04915v3`, *Computer Methods in Applied Mechanics and Engineering*, 436, 117671 (2025).

## Upstream Foundations

All declarations live strictly inside `namespace Papers.arxiv_2410_04915` and are exported through [`Papers/arxiv_2410_04915.lean`](Papers/arxiv_2410_04915/), reusing Mathlib real calculus, matrices, and integrals, normalized Fresnel integrals `Real.fresnelC` and `Real.fresnelS` (`PaperLib.Analysis.SpecialFunctions.Mehler`), and parametric slice differentiation (`TauCeti.Analysis.Calculus.ParametricFDeriv`).

## Section-to-Module Mapping

| Source Section / Appendix (`arXiv:2410.04915v3`) | Lean Module | Key Formalized Content |
|---|---|---|
| Sec. 2.1–2.3, 3.2.2, 5.1 | [`Defs.lean`](Papers/arxiv_2410_04915/Defs.lean) | `SectionStiffness`, `SectionCompliance` (`kirchhoffCompliance`, `eulerCompliance`, `rigidCompliance`), `stiffnessRatio` ($\Gamma$), `reissnerBeta` ($\beta$), `slenderness` ($s$), `isotropicRectangular`, `eulerBucklingLoad`, Cosserat/Reissner/Ziegler kinematics, Kirchhoff identities |
| Sec. 2.1–2.3, App. A.1–A.2 | [`Constitutive.lean`](Papers/arxiv_2410_04915/Constitutive.lean) | Curve strains on $[0, L]$, Reissner & Ziegler strain energies, `HasDerivAt` work-conjugacy, sectional constitutive inversions, load and distributed-moment resultants |
| Sec. 2.2, App. A.1 | [`ReissnerVariational.lean`](Papers/arxiv_2410_04915/ReissnerVariational.lean) | First variation IBP, stationarity `iff` differential equilibrium & static BCs, integrated equilibrium `iff` first-order Reissner ODEs, Kirchhoff shear-rigid limit, `circularBending_reissner_witness` |
| Sec. 2.3, App. A.2.1–A.2.2 | [`ZieglerVariational.lean`](Papers/arxiv_2410_04915/ZieglerVariational.lean) | Ziegler first variation IBP, stationarity `iff` differential equilibrium & static BCs in conjugate and true-shear variables |
| Sec. 2.3, App. A.2.2–A.2.4 | [`ZieglerFirstOrder.lean`](Papers/arxiv_2410_04915/ZieglerFirstOrder.lean) | Integrated Ziegler equilibrium, implicit shear-angle existence/uniqueness (`zieglerImplicitShearAngle`), first-order Ziegler ODEs, `nonvacuity_zieglerFirstOrder_equivalences`, `counterexample_printedEq92_zieglerIntEquilibrium` |
| Sec. 3.1 | [`ShootingAndStiffness.lean`](Papers/arxiv_2410_04915/ShootingAndStiffness.lean) | Joint-angle offset, shooting residual, Newton–Raphson step, global force/moment balance (`printedLine546Xba_ne_equilibrium_horizontal_beam`), `6 × 6` tangent stiffness via translation & load-free $\mathrm{SO}(2)$ covariance, `nonvacuity_undeformed_elementStiffnessMatrix` |
| Sec. 3.2–3.3, 4.4 | [`ReissnerFiniteDiff.lean`](Papers/arxiv_2410_04915/ReissnerFiniteDiff.lean) | Staggered grid, affine-exact load quadratures, compliance-based explicit Reissner FD loop, rigid-body covariance, exact `HasFDerivAt` Jacobian, rigid-offset subdivision (`printedLine1732RigidMp_ne_rigidCompliance_horizontal`), $O(\Delta\xi^2)$ truncation error |
| Sec. 3.4.1–3.4.2 | [`ZieglerFiniteDiff.lean`](Papers/arxiv_2410_04915/ZieglerFiniteDiff.lean) | Midpoint shear-angle residual & Newton–Raphson solver, staggered Ziegler shooting loop, translation & load-free $\mathrm{SO}(2)$ covariance |
| Sec. 3.4.3 | [`ZieglerJacobian.lean`](Papers/arxiv_2410_04915/ZieglerJacobian.lean) | Implicit-function Fréchet differentiability of `zieglerImplicitShearAngle`, exact `HasFDerivAt` algorithmic Jacobian of the Ziegler FD loop, `nonvacuity_zieglerDiscreteShootingMap_fderiv`, `ziegler_erratum_2B_counterexample` |
| Sec. 5.1, App. C.1–C.2.2 | [`ReissnerBuckling.lean`](Papers/arxiv_2410_04915/ReissnerBuckling.lean) | Fundamental axial solution, linearized Reissner ODEs, hyperbolic triviality, degenerate mode classification, compressive buckling equivalences, Haringx critical load & strain, slenderness & Kirchhoff limits |
| Sec. 5.1, App. C.3 | [`ZieglerBuckling.lean`](Papers/arxiv_2410_04915/ZieglerBuckling.lean) | Fundamental axial solution & linearized Ziegler ODEs, unconditional absence of tensile bifurcations ($P \le 0$), oscillatory compressive mode criteria |
| Sec. 5.1, Table 5, App. C.3 | [`ZieglerCritLoads.lean`](Papers/arxiv_2410_04915/ZieglerCritLoads.lean) | Unified buckling equation, Ziegler–Engesser critical load & strain, stocky cutoff $s \ge \pi\sqrt{4 - 1/\Gamma}$, Kirchhoff/slender/stocky/Engesser asymptotics, Table 5 ordering $\varepsilon_{Zc} < \varepsilon_{Rc} < \varepsilon_E < \varepsilon_K$, `nonvacuity_zieglerCritLoads_and_buckling_mode` |
| Sec. 4.1.3, 4.2.1, 4.3, Table 1, App. B | [`AnalyticalBenchmarks.lean`](Papers/arxiv_2410_04915/AnalyticalBenchmarks.lean) | Timoshenko simply supported & clamped-clamped BVPs, exact $N$-segment Reissner & Ziegler FD initial stiffness (`zieglerFDTangentLoop_halfBeam_mul_discreteMidspanStiffness`) & uniform $< 1/(2N^2)$ locking-free bound (Table 1), nonlinear Fresnel-spiral cantilever on `Real.fresnelC`/`Real.fresnelS` |
| Sec. 5.3, Table 6, App. C.2.3 | [`TensileBifurcation.lean`](Papers/arxiv_2410_04915/TensileBifurcation.lean) | Cantilever, simply supported (including $N$-independent discrete nullmode), and double-clamped Reissner tensile critical strains, slender/stocky limits (`doubleClamped_and_reissnerTensileStrain_limits`), tensile eigenmodes, `nonvacuity_tensileBifurcation_hierarchy` |
| Sec. 5.4 | [`PostCriticalTension.lean`](Papers/arxiv_2410_04915/PostCriticalTension.lean) | Exact nonlinear simply supported post-critical branch in tension, deformed bar length vs. axial elongation (`simplySupportedPostCritical_elongation_counterexample`) |

## Source & Attribution

- **Title**: *Shear-flexible geometrically exact beam element based on finite differences*
- **Author(s)**: Milan Jirasek, Martin Horak, Emma La Malfa Ribolla, Chiara Bonvissuto
- **Copyright**: Copyright © 2025 Milan Jirasek, Martin Horak, Emma La Malfa Ribolla, Chiara Bonvissuto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.04915 (`arXiv:2410.04915v3`); DOI: https://doi.org/10.1016/j.cma.2024.117671; Computer Methods in Applied Mechanics and Engineering, 436, 117671 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All items below refer to the compiled LaTeX source `CMAME-D-24-03171.tex` of `arXiv:2410.04915v3` (*Shear-flexible geometrically exact beam element based on finite differences*, M. Jirásek, M. Horák, E. La Malfa Ribolla, and C. Bonvissuto). Each item documents a minor typographical, sign, or normalization discrepancy verified against the source equations, together with the sharp repaired Lean theorem and a compiled public shared-carrier counterexample inside `namespace Papers.arxiv_2410_04915`.

### 1. Right-End Horizontal Force Balance (`Sec. 3.1.1`, line 546)

- **Printed formula**: $X_{ba} = -X_{ab} - P_z(L)$.
- **Discrepancy**: Horizontal global force equilibrium requires subtracting the horizontal load resultant $P_x(L)$ rather than the vertical load resultant $P_z(L)$, i.e. $X_{ba} = -X_{ab} - P_x(L)$ (consistent with the right-end vertical balance $Z_{ba} = -Z_{ab} - P_z(L)$ and the integrated internal-force equations in Section 2).
- **Formalized counterexample & repair**: `ShootingAndStiffness.lean` proves `rightEndForces_of_reissner_equilibrium` and `rightEndForces_of_ziegler_equilibrium` for the repaired relation $X_{ba} = -X_{ab} - P_x(L)$, and proves `printedLine546Xba_ne_equilibrium_horizontal_beam` showing that the printed formula differs from the equilibrium reaction on a horizontally loaded straight beam satisfying both Reissner and Ziegler equilibrium with $P_x(L) \ne P_z(L)$.

### 2. Rigid-Segment Distributed-Moment Update (`Sec. 4.4`, lines 1732–1733)

- **Printed formula**: $M_{pi} = M_{p,i-1} - \bigl(m + P_x \cos\varphi_{i-1} + P_z \sin\varphi_{i-1}\bigr)\Delta\xi_R$.
- **Discrepancy**: With $\Delta x_i = \Delta\xi_R \cos\varphi_{i-1}$ and $\Delta z_i = -\Delta\xi_R \sin\varphi_{i-1}$, substituting into the general staggered update $M_{pi} = M_{p,i-1} - m\Delta\xi_R + P_x\Delta z_i - P_z\Delta x_i$ (Section 3.2.2, line 844) yields $M_{pi} = M_{p,i-1} - \bigl(m + P_x \sin\varphi_{i-1} + P_z \cos\varphi_{i-1}\bigr)\Delta\xi_R$, with $\sin\varphi_{i-1}$ and $\cos\varphi_{i-1}$ swapped relative to lines 1732–1733.
- **Formalized counterexample & repair**: `ReissnerFiniteDiff.lean` proves the exact rigid-segment update `reissnerFDStep_rigidCompliance` and proves `printedLine1732RigidMp_ne_rigidCompliance_horizontal` on a horizontal rigid segment ($\varphi_{i-1} = 0$) with $P_x \ne P_z$.

### 3. Sign of $P_2 \sin(\varphi - \chi)$ in Ziegler Implicit Shear Equation (`App. A.2.3`, line 2793)

- **Printed formula**: The axial-stretch factor in `\label{eq92}` is printed as $1 - \bigl(P_1 \cos(\varphi - \chi) + P_2 \sin(\varphi - \chi)\bigr)/(EA)$.
- **Discrepancy**: Substituting the integrated normal force $N_t = -P_1\cos(\varphi - \chi) + P_2\sin(\varphi - \chi)$ into $1 + N_t/(EA)$ gives $1 - \bigl(P_1 \cos(\varphi - \chi) - P_2 \sin(\varphi - \chi)\bigr)/(EA)$, matching Section 3.4.1 (lines 966–971) and `\label{ee110}`–`\label{ee111}` (lines 2812, 2817).
- **Formalized counterexample & repair**: `ZieglerFirstOrder.lean` formalizes the consistent residual `zieglerShearResidual` (used in `zieglerIntEquilibrium_iff_firstOrderODE`) and proves both `zieglerShearResidual_ne_printedEq92` and the curve-level equilibrium refutation `counterexample_printedEq92_zieglerIntEquilibrium` on a positive section satisfying `ZieglerIntEquilibrium` and `ZieglerTrueShearDiffEquilibrium`.

### 4. Rotation Increment in Linearized Ziegler Shear Sensitivity (`Sec. 3.4.3`, lines 1072 and 1089)

- **Printed formula**: The numerator of $\mathrm{d}\chi_{i-1/2}$ is printed with $\mathrm{d}\varphi_a$ (and $\mathrm{d}X_a, \mathrm{d}Z_a$) instead of the midpoint rotation increment $\mathrm{d}\varphi_{i-1/2}$ (and $\mathrm{d}X_{ab}, \mathrm{d}Z_{ab}$).
- **Discrepancy**: Differentiating $F(\chi_{i-1/2}; \varphi_{i-1/2}, P_{1,i-1/2}, P_{2,i-1/2}) = 0$ with respect to the shooting variables requires the midpoint increment $\mathrm{d}\varphi_{i-1/2} = \mathrm{d}\varphi_{i-1} + (\mathrm{d}M_{i-1}/EI)(\Delta\xi/2)$, which depends on $\mathrm{d}M_{ab}$ even for $N = 1$ segment and differs from $\mathrm{d}\varphi_a$.
- **Formalized counterexample & repair**: `ZieglerJacobian.lean` proves `hasFDerivAt_zieglerDiscreteShootingMap` for the repaired midpoint sensitivity `zieglerDChi` and proves `ziegler_erratum_2B_counterexample` on a positive isotropic rectangular section ($N = 1$, $\mathrm{d}M_{ab} = 1$, $\mathrm{d}\varphi_a = 0$), showing that the exact directional derivative of $z_b$ (`540 / 73`) disagrees with the printed formula (`27 / 5`).

### 5. Fresnel Integral Normalization and Vertical Sign (`App. B`, lines 2866, 2875, 2881)

- **Printed formulas**:
  1. Line 2875 defines $C(x) = \int_0^x \cos(s^2)\,\mathrm{d}s$ and $S(x) = \int_0^x \sin(s^2)\,\mathrm{d}s$ without the factor $\pi/2$ in the argument, while lines 2863, 2866, 2880, and 2881 use $\mu = L\sqrt{m/(\pi EI)}$, which requires the normalized Fresnel integrals $\int_0^x \cos(\tfrac{\pi}{2} s^2)\,\mathrm{d}s$ (`Real.fresnelC`) and $\int_0^x \sin(\tfrac{\pi}{2} s^2)\,\mathrm{d}s$ (`Real.fresnelS`).
  2. Lines 2866 and 2881 omit the leading minus sign present in line 2865 ($z_s(\xi) = -\int_0^\xi \sin(\varphi(s))\,\mathrm{d}s$), thus yielding $-z_s$ rather than $z_s$ (which is plotted directly on the $z/L$ vertical axis of Fig. 9a).
- **Formalized counterexamples & repairs**: `AnalyticalBenchmarks.lean` proves `cantileverMomentXs_eq_fresnel`, `cantileverMomentZs_eq_fresnel`, `cantileverMomentXs_tip_eq_fresnel`, `cantileverMomentZs_tip_eq_fresnel`, and `neg_cantileverMomentZs_tip_eq_fresnel` on `Real.fresnelC`/`Real.fresnelS`, together with counterexamples `cantileverMomentXs_tip_ne_unnormalizedFresnelTipXs` (at $L = 1, EI = 1, m = \pi$) and `cantileverMomentZs_tip_ne_signOmittedFresnelTipZs` (at $L = 1, EI = 1, m = \pi$).

### 6. Clamped-Free Tensile Eigenmode Factor of 4 (`App. C.2.3`, line 3490)

- **Printed formula**: Line 3490 writes $\sqrt{1 + (1 - \Gamma)\pi^2 / (\Gamma s^2)} - 1$ inside $\delta z_s(\xi)$ without the factor $4$.
- **Discrepancy**: Integrating the linearized Reissner shear-kinematic relation using $\varepsilon_{Rt}$ from `\label{eq258}` requires $\sqrt{1 + 4(1 - \Gamma)\pi^2 / (\Gamma s^2)} - 1$; notably, the paper's own numerical evaluation $33.3$ on line 3512 uses the formula with the factor $4$.
- **Formalized counterexample & repair**: `TensileBifurcation.lean` proves `cantileverTensileEigenmode_solves` and `cantileverTensile_benchmark_ratio` for the repaired mode, and proves `printedCantileverTensileZs_not_solution` showing that the line 3490 expression fails `ReissnerLinearizedODE` on the positive section $\Gamma = 1/3$, $s = 20$.

### 7. Double-Clamped Tensile Eigenmode Slenderness Convention (`App. C.2.3`, lines 3532 and 3541)

- **Printed formulas**: Line 3541 writes $\kappa = (s/2)\sqrt{\bigl(\tfrac{1-\Gamma}{\Gamma}\varepsilon_{Rt}^{(dc)} - 1\bigr)\varepsilon_{Rt}^{(dc)}}$ and line 3532 writes the coefficient $2\kappa / (s^2 \varepsilon_{Rt}^{(dc)})$ in $\delta z_s(\tilde{\xi})$.
- **Discrepancy**: For the buckling-length slenderness $s = (L/2)/i_y$ defined on lines 3434 and 3479 (so $L/i_y = 2s$), the dimensionless half-span wavenumber is $\kappa = s\sqrt{\bigl(\tfrac{1-\Gamma}{\Gamma}\varepsilon_{Rt}^{(dc)} - 1\bigr)\varepsilon_{Rt}^{(dc)}}$ and the corresponding coefficient in $\delta z_s(\tilde{\xi})$ is $\kappa / (2 s^2 \varepsilon_{Rt}^{(dc)})$. (The printed expressions correspond to replacing $s$ by the full-length slenderness $L/i_y = 2s$.)
- **Formalized counterexample & repair**: `TensileBifurcation.lean` proves `doubleClampedTensileEigenmode_solves` for the repaired `doubleClampedTensileKappa` and `doubleClampedTensileZs`, and proves `printedDoubleClampedZs_violates_right_bc` on the positive rectangular section $\Gamma = 1/3$, $h/L = 1/6$ showing that the printed formula violates $\delta z_s(L) = 0$ under either $\kappa$ expression.

### 8. Deformed Bar Length Versus Elongation on the Post-Critical Tensile Branch (`Sec. 5.4`, lines 2156–2157)

- **Printed formula**: Lines 2156–2157 equate the right-end axial displacement (elongation) $u$ to $L\sqrt{(1+\varepsilon)^2 + \gamma^2} = |P|L/(GA_s)$.
- **Discrepancy**: Along the exact straight-axis uniform-rotation post-critical branch $(x_s(\xi) = \lambda_s \xi, z_s(\xi) = 0, \varphi(\xi) = \varphi_0)$ with $\lambda_s = |P|/(GA_s)$, the quantity $L\sqrt{(1+\varepsilon)^2 + \gamma^2} = |P|L/(GA_s)$ equals the deformed total length $x_s(L)$, whereas the axial elongation $u = x_s(L) - L$ (lines 2082–2085) equals $|P|L/(GA_s) - L$.
- **Formalized counterexample & repair**: `PostCriticalTension.lean` proves `simplySupportedPostCritical_iff` and `simplySupportedPostCritical_length_and_elongation` for $x_s(L) = |P|L/(GA_s)$ and $x_s(L) - L = |P|L/(GA_s) - L$, together with `simplySupportedPostCritical_elongation_counterexample` at $\Gamma = 1/3$, $L = 1$, $\varphi_0 = \pi/3$ where $x_s(1) = 3$ and $x_s(1) - 1 = 2 \ne 3$.
