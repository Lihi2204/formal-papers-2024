# Formalization of arXiv:2407.00533 — *Fully Discrete Energy-Dissipative and Conservative Discrete Gradient Particle Methods for a Class of Continuity Equations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All statement discrepancies between the compiled LaTeX source
(`main.tex`, `arXiv:2407.00533`) of *Fully discrete
energy-dissipative and conservative discrete gradient particle methods for a class of continuity
equations* (Jingwei Hu, Samuel Q. Van Fleet, and Andy T. S. Wan) and the Lean 4 formalization are
documented below with exact source locations, mathematical explanations, compiling Lean
counterexamples, and amended theorems.

---

### 1. Global Product-Space Integrability Assumption in the Compatibility Lemma (Section 2, lines 323–329)

1. **Source location**:
   `main.tex`, Section 2.1, Lemma 2.1, lines 323–329 (and its application in Corollary 2.2, lines 366–385).
2. **Mathematical explanation**:
   The statement assumes that $F(t, \bm x, y)$, $G(t, \bm x, y)$, $F_y(t, \bm x, y)$, and
   $G_y(t, \bm x, y)$ are integrable on $(0, \infty) \times \mathbb{R}^d \times \mathbb{R}$.
   However, when Corollary 2.2 specializes the lemma to the regularized
   aggregation-diffusion energy (2.15) (lines 367–369) with $G(t, \bm x, y) = V(\bm x) + \frac{1}{2} y$
   and $F(t, \bm x, y) = y \log y$ or $\frac{1}{m-1} y^m$, the partial derivative
   $G_y(t, \bm x, y) = \frac{1}{2}$ is a nonzero constant and therefore not integrable on the
   infinite-measure domain $(0, \infty) \times \mathbb{R}^d \times \mathbb{R}$ (nor are $F, G, F_y$
   integrable with respect to $(t, \bm x, y)$ since they do not depend on $t$). What the proof in
   lines 330–364 actually uses is local spatial dominated integrability with respect to $\bm x$
   along the particle convolution $(f^N * u)(\bm x)$ for differentiation under the integral sign.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2407_00533/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2407_00533.not_integrableOn_const_half_prod`: proves
     `¬ IntegrableOn (fun _ : ℝ × ℝ^(1) × ℝ ↦ (1 / 2 : ℝ)) (Ioi 0 ×ˢ univ ×ˢ univ)`.
   - `Papers.arxiv_2407_00533.not_integrableOn_aggDiff_Gy`: proves for every external potential
     `V : ℝ^(1) → ℝ` that `y ↦ deriv (fun y ↦ V x + y / 2) y` is not integrable on
     `(0, ∞) × ℝ¹ × ℝ`.
4. **Amended statements** (`Papers/arxiv_2407_00533/ParticleCompatibility.lean`):
   - `Papers.arxiv_2407_00533.compatibility_generalRegEnergy`: replaces the global product-space
     integrability assumption with spatial dominated integrability around the particle state and
     evaluation point (together with joint differentiability of $G(t, \cdot, \cdot)$).
   - `Papers.arxiv_2407_00533.compatibility_aggDiffRegEnergy_log`,
     `Papers.arxiv_2407_00533.compatibility_aggDiffRegEnergy_power`, and
     `Papers.arxiv_2407_00533.compatibility_landauRegEnergy`: prove the Gaussian-mollifier
     compatibility identities unconditionally for every $\varepsilon > 0$, weights $w \ge 0$ with
     $w_p \ne 0$, and $C^1$ potentials $V, W$ (even $W$) using heat-kernel domination bounds.

---

### 2. Energy Symbol in the Discrete Landau Scheme Statement (Section 3.3, lines 511–516)

1. **Source location**:
   `main.tex`, Section 3.3, Lemma 3.7 (following (3.5)),
   lines 511–516 (specifically line 515).
2. **Mathematical explanation**:
   Equation (3.7) on line 514 steps with the discrete gradient
   $\overline{\nabla E_L^\varepsilon}(\bm X^{n+1}, \bm X^n)$ of the regularized Boltzmann entropy
   $E_L^\varepsilon$, and the proof (lines 518–532) proves dissipation of $E_L^\varepsilon(\bm X)$.
   Line 515 prints $E_A^\varepsilon(\bm X)$ instead of $E_L^\varepsilon(\bm X)$ as the dissipated
   quantity. Because $\overline{\nabla E_L^\varepsilon}$ is independent of the aggregation-diffusion
   potentials $V$ and $W$ in $E_A^\varepsilon$, a step solving (3.7) and
   conserving mass, momentum, and kinetic energy while strictly dissipating $E_L^\varepsilon$ need
   not decrease $E_A^\varepsilon$.

   Explicitly, for $N = 3$ particles in $d = 2$ with unit weights $w = (1, 1, 1)$, Maxwell kernel
   parameters $C = 1/16$, $\gamma = 0$, mollifier width $\varepsilon = 1/20$, and states
   $$
   \bm X^0 = \bigl((-4, 0), (-4, 0), (8, 0)\bigr), \qquad
   \bm X^1 = \bigl((6, 2), (-6, 2), (0, -4)\bigr),
   $$
   mass ($3$), momentum ($(0, 0)$), and kinetic energy ($48$) are preserved identically,
   $E_L^\varepsilon(\bm X^1) < E_L^\varepsilon(\bm X^0)$ holds strictly, and the midpoint operator
   $-W^{-1} \mathcal{A}\bigl(\frac{\bm X^0 + \bm X^1}{2}\bigr) W^{-1}$ maps the adjoint vector
   $\bm v = \bigl((-64/3, 32/9), (32/9, 0), (0, 0)\bigr)$ to $\bm X^1 - \bm X^0$ with
   $\langle \bm v, \bm X^1 - \bm X^0 \rangle = -640/3 < 0$. Choosing $\Delta t = \alpha^{-1} > 0$
   with $\alpha = (E_L^\varepsilon(\bm X^1) - E_L^\varepsilon(\bm X^0)) / (-640/3) > 0$ and a
   consistent discrete gradient $g$ of $E_L^\varepsilon$ taking value $\alpha \bm v$ on
   $(\bm X^1, \bm X^0)$ satisfies (3.7) exactly, whereas for the smooth
   confining-free potential $V(x_1, x_2) = -M x_1^3$ ($M = 1 + \lvert E_L^\varepsilon(\bm X^1) - E_L^\varepsilon(\bm X^0) \rvert$, $W = 0$),
   $\sum_{p=1}^3 V(\bm x_p^0) = -384 M$ while $\sum_{p=1}^3 V(\bm x_p^1) = 0$, giving
   $E_A^\varepsilon(\bm X^0) < E_A^\varepsilon(\bm X^1)$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2407_00533/ErrataCounterexamples.lean`):
   - `Papers.arxiv_2407_00533.discreteLandau_not_dissipates_aggDiffEnergy`: constructs explicit
     $N = 3, d = 2$ states, positive weights, $C = 1/16, \gamma = 0, \varepsilon = 1/20, \Delta t > 0$,
     a consistent discrete gradient `g` of `landauStateEnergy ε w`, and a `ContDiff ℝ ⊤` potential
     `V` (`W = 0`) satisfying the exact midpoint discrete Landau scheme, mass/momentum/kinetic
     energy conservation, `landauStateEnergy ε w X₁ < landauStateEnergy ε w X₀`, and
     `aggDiffStateEnergy (fun y ↦ y * Real.log y) V (fun _ ↦ 0) ε w X₀ < aggDiffStateEnergy ... X₁`.
4. **Amended statements** (`Papers/arxiv_2407_00533/DiscreteSchemes.lean`):
   - `Papers.arxiv_2407_00533.landauDisc_dissipates_energy_and_conserves_invariants` (general
     energy $E$ with discrete gradient $g$),
   - `Papers.arxiv_2407_00533.landauDisc_landauRegEnergy_avgVectorField`,
   - `Papers.arxiv_2407_00533.landauDisc_landauRegEnergy_gonzalez`, and
   - `Papers.arxiv_2407_00533.landauDisc_landauRegEnergy_itohAbe` (all establishing
     $E_L^\varepsilon(\bm X^{n+1}) \le E_L^\varepsilon(\bm X^n)$ alongside mass, momentum, and
     kinetic energy conservation).

---

### 3. Minor Typographical Notes (Non-Counterexample)

The following minor typographical points in `main.tex` are recorded
as formalization notes without counterexamples:

1. **Midpoint operator symmetry footnote** (Section 3.1, line 424, footnote 6): prints
   $\tilde B(\bm X^{n+1}, \bm X^n) = \tilde B(\bm X^{n+1}, \bm X^n)$ (repeated argument order) and
   $\tilde B(\bm X^n, \bm X^{n+1}) = B\bigl(\frac{\bm X^{n+1}+\bm X^n}{2}\bigr)$ where argument
   symmetry $\tilde B(\bm X^{n+1}, \bm X^n) = \tilde B(\bm X^n, \bm X^{n+1})$ is meant.
2. **Coulomb kernel exponent in 2D numerical example** (Section 1, line 203 vs. Section 4.6,
   line 862): Section 1 states $-d \le \gamma \le 1$, while the 2D numerical example in Section 4.6
   uses the physical 3D Coulomb exponent $\gamma = -3$. Because `landauKernelMatrix C γ x`
   vanishes at $x = 0$ and is symmetric and positive semidefinite for every $C \ge 0$ and every
   real $\gamma \in \mathbb{R}$, all discrete operator, dissipation, and conservation results hold
   verbatim for `coulombKernelMatrix` (`γ = -3`, `d = 2`) as proved in `AnalyticalExamples.lean`
   and `DiscreteSchemes.lean`.

## Source & Attribution

- **Title**: *Fully Discrete Energy-Dissipative and Conservative Discrete Gradient Particle Methods for a Class of Continuity Equations*
- **Author(s)**: Jingwei Hu, Samuel Q. Van Fleet, Andy T. S. Wan
- **Copyright**: Copyright © 2025 Jingwei Hu, Samuel Q. Van Fleet, Andy T. S. Wan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00533 (`arXiv:2407.00533v1`); DOI: https://doi.org/10.1137/24m1674054; SIAM Journal on Scientific Computing, 47(3), A1835–A1857 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

- **Source file**: `main.tex` (`arXiv:2407.00533v1`)
- **Umbrella module**: `Papers/arxiv_2407_00533.lean` (`Papers.arxiv_2407_00533`)
- **Upstream `PaperLib` modules authored**:
  - `PaperLib.LinearAlgebra.Matrix.BlockLaplacian` (`PaperLib/LinearAlgebra/Matrix/BlockLaplacian.lean`)
  - `PaperLib.NumericalAnalysis.TimeIntegration.DissipativeGradient` (`PaperLib/NumericalAnalysis/TimeIntegration/DissipativeGradient.lean`)
- **Axioms & scope**: All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All 10 compiled theoretical statements in Sections 1–3 (9 lemmas and 1 corollary), together with the analytical benchmark PDE solutions, mass/moment/conservation laws, and discrete diagnostic functionals in Section 4, are formalized. Numerical MATLAB experiments, four-point Gauss–Legendre quadrature computations, fixed-point solver iteration counts, and empirical convergence plots in Section 4 are outside the scope of the formalization.

## Mathematical Architecture

1. **Block-Scalar Diagonal Matrices & Block-Weighted Graph Laplacians (`PaperLib.LinearAlgebra.Matrix.BlockLaplacian`)**:
   Develops `Matrix.blockDiagScalar`, `Matrix.blockRowOnes`, and `Matrix.blockWeightedLaplacian` on product indices `ι × κ`, including determinants, invertibility, symmetry/Hermitian criteria, row/column sum vanishing, difference-form action, unordered and ordered Dirichlet bilinear identities, positive semidefiniteness for arbitrary fibers, inverse-congruence conservation, connected kernel rigidity, and `EuclideanSpace` operator lifting.
2. **Discrete Gradient Calculus (`PaperLib.NumericalAnalysis.TimeIntegration.DissipativeGradient`)**:
   Develops `NumericalAnalysis.IsDiscreteGrad`, `NumericalAnalysis.IsConsistentDiscreteGrad`, algebraic closure, continuity-implies-consistency, 1D scalar uniqueness, the Average Vector Field (`avgVectorField`), Gonzalez midpoint (`gonzalezDiscreteGradient`), and Itoh–Abe coordinate (`itohAbeDiscreteGradient`) discrete gradients, exactness on quadratic-affine functionals, continuous dissipative/conservative flow theorems, single-step and multi-step discrete dissipation and conservation (`IsDiscreteGradStep`), and concrete witnesses.
3. **Continuum Bilinear-Form Framework (`ContinuumBilinear.lean`)**:
   Defines `spatialDiv`, multivariable integration by parts on `EuclideanSpace ℝ (Fin d)`, `IsContinuityPDE`, symmetric negative semi-definite bilinear forms (`IsSymmetricBilinearFormOn`, `IsNegSemiDefBilinearForm`), the continuum dissipation and conservation lemma, the Gateaux variation of `aggDiffEnergy`, and the Landau collision kernel `landauKernelMatrix` (`A(x)ᵀ = A(x)`, `A(x) ⪰ 0`, `A(x) x = 0`, `landauBilinear_invariants_zero`, `landau_dissipation_and_invariants_conservation`).
4. **Particle Compatibility Condition (`ParticleCompatibility.lean`)**:
   Formalizes `particleMeasure`, `gaussianMollifier` (via `InformationTheory.isotropicGaussianPDF`), `blobDensity`, regularized energies `aggDiffRegEnergy_particle` and `landauRegEnergy_particle`, particle bilinear identities, block-gradient infrastructure, the general compatibility theorem `compatibility_generalRegEnergy`, and unconditional Gaussian-mollifier compatibility corollaries (`compatibility_aggDiffRegEnergy_log`, `compatibility_aggDiffRegEnergy_power`, `compatibility_landauRegEnergy`) using heat-kernel domination bounds.
5. **Semi-Discrete & Fully Discrete Schemes (`DiscreteSchemes.lean`)**:
   Formalizes `ParticleState N d`, the isometric equivalence `particleStateFinEquiv` and transported Itoh–Abe discrete gradient `particleItohAbeDiscreteGradient`, general semi-discrete and fully discrete dissipation/conservation theorems, unconditional AVF discrete gradient proofs for `E_A^ε` and `E_L^ε`, block operators `aggDiffOperator` and `landauOperator`, exact gradient and discrete gradient evaluations for `particleMass`, `particleMomentumComp`, and `particleKineticEnergy`, particlewise scheme equivalences, and the `discreteDissipationRate` identity.
6. **Analytical Examples & Diagnostics (`AnalyticalExamples.lean`)**:
   Formalizes discrete $L^p$ / $L^\infty$ grid errors (`discreteLpErrorPow`, `discreteLinfError`), `regEpsOfH`, the 1D heat equation (`heatSolution`), the 1D porous medium Barenblatt solution (`barenblattSolution1D`, interior PDE verification, Euler Beta/Gamma total mass `integral_barenblattSolution1D`, and `porousMedium_eq_aggDiff`), the 1D linear and nonlocal Fokker–Planck equivalence (`linearFPSolution`, `nonlocalFP_equiv_linearFPSolution`), the 2D Maxwell BKW solution (`bkwSolution_solves_landau`, unit mass, zero momentum, unit kinetic energy), and the 2D Coulomb kernel, bimodal initial data, `discreteFisherInfo`, and `discreteDissipationRate`.
7. **Source Discrepancy Counterexamples (`ErrataCounterexamples.lean`)**:
   Provides compiling Lean counterexamples for the global `(0, ∞) × ℝ^d × ℝ` integrability assumption in Section 2 (`not_integrableOn_const_half_prod`, `not_integrableOn_aggDiff_Gy`) and for the $E_A^\varepsilon$ vs. $E_L^\varepsilon$ statement discrepancy in Section 3.3 (`discreteLandau_not_dissipates_aggDiffEnergy`).

## Source-to-Lean Correspondence

| Source Location (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 ((1.1), Lemma 1.1, lines 180–255) | `ContinuumBilinear.lean` | `IsContinuityPDE`, `continuum_energy_dissipation_of_bilinear`, `continuum_invariant_conservation_of_bilinear`, `aggDiffEnergy_gateaux_deriv`, `aggDiff_dissipation_and_mass_conservation`, `landau_dissipation_and_invariants_conservation` |
| Sec. 2 ((2.1)–(2.10), Lemma 2.1, Corollary 2.2, lines 280–394) | `ParticleCompatibility.lean` | `particleMeasure`, `blobDensity`, `compatibility_generalRegEnergy`, `compatibility_aggDiffRegEnergy_log`, `compatibility_aggDiffRegEnergy_power`, `compatibility_landauRegEnergy`, `landauParticleVelocity_eq_blockGrad` |
| Sec. 3 (Lemma 3.1, Lemma 3.2, lines 401–438) | `DiscreteSchemes.lean` | `semiDiscrete_energy_antitone`, `semiDiscrete_invariant_eq`, `fullyDiscrete_energy_le`, `fullyDiscrete_invariant_eq` |
| Sec. 3.2 (Lemmas 3.3–3.4, aggregation-diffusion ODE & discrete scheme, lines 441–462) | `DiscreteSchemes.lean` | `aggDiffODE_dissipates_energy`, `aggDiffDisc_dissipates_energy`, `aggDiffDisc_aggDiffRegEnergy_log_avgVectorField`, `aggDiffDisc_aggDiffRegEnergy_power_avgVectorField`, `aggDiffDisc_aggDiffRegEnergy_gonzalez`, `aggDiffDisc_aggDiffRegEnergy_itohAbe` |
| Sec. 3.3 (Lemmas 3.5–3.7, Landau ODE & discrete scheme, lines 465–532) | `DiscreteSchemes.lean` | `landauBlockMatrix_posSemidef`, `landauOperator_neg_semiDef`, `landauODE_dissipates_energy`, `landauODE_conserves_momentum_and_kineticEnergy`, `landauDisc_dissipates_energy_and_conserves_invariants`, `landauDisc_landauRegEnergy_avgVectorField`, `landauDisc_landauRegEnergy_gonzalez`, `landauDisc_landauRegEnergy_itohAbe` |
| Sec. 4 ((4.1)–(4.7), lines 539–577) | `AnalyticalExamples.lean`, `DiscreteSchemes.lean` | `discreteLpErrorPow`, `discreteLinfError`, `regEpsOfH`, `aggDiffDisc_iff_particlewise`, `landauDisc_iff_particlewise` |
| Sec. 4.1 (Heat equation, lines 581–595) | `AnalyticalExamples.lean` | `heatSolution`, `heatSolution_eq_isotropicGaussianPDF_real`, `heatSolution_solves_PDE`, `integral_heatSolution_eq_one` |
| Sec. 4.2 (Porous medium equation, lines 635–654) | `AnalyticalExamples.lean` | `barenblattSolution1D`, `barenblattSolution1D_solves_PME`, `integral_barenblattSolution1D`, `porousMedium_eq_aggDiff` |
| Sec. 4.3–4.4 (Linear & nonlocal Fokker–Planck, lines 698–760) | `AnalyticalExamples.lean` | `linearFPSolution_solves_PDE`, `linearFPSolution_integral_eq_one`, `linearFPSolution_firstMoment_eq_zero`, `nonlocalFP_equiv_linearFPSolution` |
| Sec. 4.5 (Landau equation with Maxwell kernel, lines 800–810) | `AnalyticalExamples.lean` | `maxwellKernelMatrix`, `bkwSolution`, `bkwSolution_integral_eq_one`, `bkwSolution_momentum_eq_zero`, `bkwSolution_kineticEnergy_eq_one`, `bkwSolution_solves_landau` |
| Sec. 4.6 (Landau equation with Coulomb kernel, lines 860–902) | `AnalyticalExamples.lean`, `DiscreteSchemes.lean` | `coulombKernelMatrix`, `coulombInitialData_pos`, `discreteFisherInfo_nonneg`, `discreteDissipationRate_nonpos`, `energy_sub_landauDisc_eq_dt_mul_discreteDissipationRate` |
| Sec. 2 (Lemma 2.1, line 324) & Sec. 3.3 (Lemma 3.7, line 515) discrepancies | `ErrataCounterexamples.lean` | `not_integrableOn_const_half_prod`, `not_integrableOn_aggDiff_Gy`, `discreteLandau_not_dissipates_aggDiffEnergy` |

## Module Summary

| File | Role | Lines |
|:--- |:--- | ---: |
| `PaperLib/LinearAlgebra/Matrix/BlockLaplacian.lean` | Scalar block-diagonal & block-weighted graph Laplacian library | 1,152 |
| `PaperLib/NumericalAnalysis/TimeIntegration/DissipativeGradient.lean` | Discrete gradient integrators & flow dissipation/conservation library | 892 |
| `Papers/arxiv_2407_00533.lean` | Root paper umbrella module | 92 |
| `Papers/arxiv_2407_00533/ContinuumBilinear.lean` | Section 1 continuum bilinear-form framework | 915 |
| `Papers/arxiv_2407_00533/ParticleCompatibility.lean` | Section 2 particle method & compatibility condition | 920 |
| `Papers/arxiv_2407_00533/DiscreteSchemes.lean` | Section 3 semi-discrete & fully discrete schemes | 1,008 |
| `Papers/arxiv_2407_00533/AnalyticalExamples.lean` | Section 4 analytical PDE solutions & discrete diagnostics | 926 |
| `Papers/arxiv_2407_00533/ErrataCounterexamples.lean` | Compiling counterexamples for source discrepancies | 528 |
