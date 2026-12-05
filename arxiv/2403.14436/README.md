# Formalization of `arXiv:2403.14436v1`

## Source & Attribution

- **Title**: *Spectral Methods for Quantum Optimal Control: Artificial Boundary Conditions*
- **Author(s)**: Ales Wodecki, Jakub Marecek, Vyacheslav Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura
- **Copyright**: Copyright © 2024 Ales Wodecki, Jakub Marecek, Vyacheslav Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14436 (`arXiv:2403.14436v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical content of *Spectral Methods for Quantum Optimal Control: Artificial Boundary Conditions* (`arXiv:2403.14436v1`, `main.tex`) in Lean 4 inside `namespace Papers.arxiv_2403_14436`. Every definition, construction, claim, and proof across Sections 2–5 is verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero conjecture or external megatheorem axioms.

Five literal formula or convention discrepancies present in `arXiv:2403.14436v1` are refuted by formal counterexamples under standard Lean axioms and repaired with sharp, verified formulations; see [Formalization Notes](#formalization-notes) for exact source labels, line numbers, counterexample theorems, and repairs.

## Canonical Carriers and Supporting Modules

The formalization uses shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Function spaces and propagators**: `MeasureTheory.Lp ℝ ⊤ volume`, `MeasureTheory.Lp ℂ 2 volume`, `ContinuousMap (Set.Ici (0 : ℝ)) _`, `MeasureTheory.AEEqFun`, `TauCeti.Analysis.PDE.Schrodinger.Basic` (`TauCeti.schrodingerPropagator`), and `PaperLib.Analysis.Semigroups.Duhamel`.
- **Laplace transform and Bromwich inversion**: `PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic` (`PaleyWiener.oneSidedLaplace`), `PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane` (`HasHalfPlaneDecay`, `bromwichHalfPlane`), `PaperLib.Analysis.LaplaceTransform.BromwichParam`, and `PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness`.
- **Transparent boundary prerequisites (`PaperLib`)**:
  - `PaperLib/Analysis/PDE/TransparentBoundary/HalfLineODE.lean`: constant-coefficient second-order ODE general solutions on open convex real sets, Schrödinger dispersion root $\sqrt{-\mathrm{i}s + V}$, and half-line $L^2$ radiation selection.
  - `PaperLib/Analysis/PDE/TransparentBoundary/LaplaceEvolution.lean`: unilateral Laplace integration by parts and parametric spatial differentiation under `PaleyWiener.oneSidedLaplace`.
  - `PaperLib/Analysis/PDE/TransparentBoundary/SchrodingerLaplace.lean`: Laplace-domain reduction of the one-dimensional time-dependent Schrödinger PDE and exterior constant-potential ODE.
- **Quantum information and tensor products**: `PaperLib.LinearAlgebra.QuantumInformation.Defs` (`QuantumInformation.QubitSpace`, `QuantumInformation.IsNormalizedState`, `QuantumInformation.transmonHamiltonian`, `QuantumInformation.ket`), `PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder`, and `PaperLib.LinearAlgebra.PiTensorProduct.Basic`.

## Module Map

Root import module: [../arxiv-2403.14436.lean](Papers/arxiv_2403_14436/)

| Module | Paper Section(s) | Summary of Formalized Content |
| :--- | :--- | :--- |
| [ControlSets.lean](Papers/arxiv_2403_14436/ControlSets.lean) | Sec. 2, Sec. 2.1 | Spatial/temporal Banach and Hilbert spaces (`SpatialLInfSpace`, `ControlPotentialSpace`, `SpatialL2Space`, `WaveTrajectorySpace`), convex unstructured control sets $C_{\mathrm{hom}}^{x_l, x_r}$ and $C^{x_l, x_r}$ (`convex_homogeneousControlSet`, `convex_exteriorConstantControlSet`, strict inclusion), full-line Schrödinger predicate `IsFullLineSchrodingerSol`, and standing-wave / free-Gaussian witnesses. |
| [MildSolutions.lean](Papers/arxiv_2403_14436/MildSolutions.lean) | Sec. 2.1 (`\label{control_1}` well-posedness) | Pointwise potential multiplication `mulPotentialL2`, Duhamel mild solution predicate `IsMildSchrodingerSol`, global existence and uniqueness `existsUnique_mildSchrodingerSol` via Bielecki-weighted Picard contraction, and specializations to $C_{\mathrm{hom}}^{x_l, x_r}$ and $C^{x_l, x_r}$. |
| [StructuredControls.lean](Papers/arxiv_2403_14436/StructuredControls.lean) | Sec. 2.1, Sec. 2.2 | Driven quantum harmonic oscillator potential, refutation of literal eq. (`paperHarmonicCorrection_not_exterior_constant`) and repaired exterior correction (`repairedHarmonicCorrection_exterior_constant`), structured control set `structuredControlSet`, affine convexity, driven harmonic instantiation, mild-solution existence, non-convexity counterexample, and magnetic momentum operator `magneticMomentumOp`. |
| [TransparentBC.lean](Papers/arxiv_2403_14436/TransparentBC.lean) | Sec. 2.3 | Interior/exterior spatial partition, equivalence `fullLineSchrodinger_iff_coupledSchrodinger` between full-line and coupled transmission problems, left/right exterior Laplace ODEs, refutation of the positive exponent in eq. (`paperBoundaryLaplace_counterexample`) and repaired $L^2$ half-line formulas, Robin symbol `tbcBoundarySymbol`, and reduced interior problem `IsReducedInteriorTBC`. |
| [InteriorReduction.lean](Papers/arxiv_2403_14436/InteriorReduction.lean) | Sec. 2.3 (bidirectional TBC equivalence) | Complex Lerch uniqueness, forward reduction `coupledSchrodinger_implies_reducedInteriorTBC`, Bromwich modal synthesis `exteriorBromwichField` and converse `reducedInteriorTBC_implies_coupledSchrodinger`, bidirectional equivalence `coupledSchrodinger_iff_reducedInteriorTBC`, and non-trivial standing-wave and outgoing-radiation witnesses. |
| [OptimalControl.lean](Papers/arxiv_2403_14436/OptimalControl.lean) | Sec. 3, Sec. 4 (`\label{semi-spectral-problem}`, eq. (4.2)) | Direct cost `directObjective`, exact-target controllability reduction, refutation of literal eq. (`paperExteriorTraceLaplace_left_counterexample`) and piecewise repair `repairedExteriorTraceLaplace`, refutation of omitted $-i\psi_{\mathrm{ini}}$, spurious $\widehat{v}=\psi_{\mathrm{ini}}/s$, and $\lim_{\|x\|\to 0}\widehat{w}=0$ in eq., regularized Bromwich inversion `regularizedBromwichInv`, repaired semi-spectral equivalence `repairedSemiSpectralObjective_eq_directObjective`, fully spectral cost `fullySpectralObjective`, and joint non-vacuity witness. |
| [SuperconductingQubits.lean](Papers/arxiv_2403_14436/SuperconductingQubits.lean) | Sec. 5.1, Sec. 5.2, Sec. 5.3 | Two-qubit QFT unitary matrix `qft2Mat`, compression of uniform state to $\|00\rangle$, orthonormal harmonic basis `qft2HarmonicBasis`, transmon phase-basis Hamiltonian and Schrödinger problem (with canonical commutation sign verification), $2\pi$-periodicity and eigenmode witness, convex control boxes with ratio image theorem, fluxonium Hamiltonian and $E_L \ne 0$ non-periodicity, and positive-$E_L$ Gaussian ground-state witness. |
| [StateEncoding.lean](Papers/arxiv_2403_14436/StateEncoding.lean) | Sec. 5.4 | Normalized single-qubit target state `singleQubitTarget`, approximate transmon spectrum `transmonApproxEnergy` with constant anharmonicity $-E_c$ and two-level addressability, spectral bridge to `QuantumInformation.transmonHamiltonian`, separable-Hilbert-space eigenbasis isometry `twoLevelEigenbasisIsometry`, Bromwich linearity `bromwichHalfPlane_target_linear`, and multi-qubit tensor-product extension via `PiTensorProduct`. |

## Formalization Notes

- All formal results are proved in full generality on canonical carriers under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Five literal typographical or formula discrepancies in `arXiv:2403.14436v1` are formally refuted and replaced by repaired counterparts in the formalization; see [Formalization Notes](#formalization-notes).
- Section 2.2 notes that incorporating magnetic-field vector potentials in full control optimization is left as an extension in the source paper; `magneticMomentumOp` and its basic linearity/reduction properties are formalized cleanly in [StructuredControls.lean](Papers/arxiv_2403_14436/StructuredControls.lean).
- Equation in Section 5.4 is stated as a perturbative energy-level approximation ($E_n \approx \dots$) in the source paper; [StateEncoding.lean](Papers/arxiv_2403_14436/StateEncoding.lean) formalizes the exact formula `transmonApproxEnergy`, its exact spacing and anharmonicity identities, and its exact diagonal equivalence with `QuantumInformation.transmonHamiltonian`.

Every verified discrepancy between the literal compiled text of `main.tex` (`arXiv:2403.14436v1`) and the corresponding mathematically valid formulations is documented below, together with its formal counterexample theorem and sharp repair in `Papers.arxiv_2403_14436` (all proved under standard Lean axioms).

1. **Driven harmonic oscillator exterior correction (`main.tex:114-127`)**:
   - *Source formula*: Eq. defines the exterior drive correction on $(x_r, +\infty)$ and $(-\infty, x_l)$ as
     $$R(x, t) = \frac{1}{x(t)} \left[ x_{r,l} + \frac{\omega^2(t) x^2(t)}{2m} J(t) \right],$$
     while eq. and the line above (`main.tex:114-118`) specify $V(x, t) = \frac{\omega^2(t) q^2(x, t)}{2m} - (J(t) + R(x, t)) q(x, t)$.
   - *Discrepancy*: For position $q(x, t) = x$, substituting $R(x, t)$ gives
     $$V(x, t) = \frac{\omega^2(t) x^2}{2m}(1 - J(t)) - J(t) x - x_{r,l},$$
     which depends non-trivially on $x$ whenever $J(t) \ne 1$ or $J(t) \ne 0$ and fails to be spatially constant on $(-\infty, x_l)$ and $(x_r, +\infty)$ as required by `\label{key_condition_to_pinpoint_BC}`.
   - *Formal refutation*: `Papers.arxiv_2403_14436.paperHarmonicCorrection_not_exterior_constant` ([StructuredControls.lean](Papers/arxiv_2403_14436/StructuredControls.lean)) proves explicitly for $(x_l, x_r, m, \omega, J) = (-1, 1, 1, 1, 0)$ that $V(2, 0) = 1 \ne 7/2 = V(3, 0)$ on $(1, +\infty)$, refuting `IsExteriorConstantPotential`.
   - *Sharp repair*: Setting
     $$R(x, t) = \frac{1}{x}\left(\frac{\omega^2(t) x^2}{2m} - V_{r,l}(t)\right) - J(t)$$
     on $(x_r, +\infty)$ and $(-\infty, x_l)$ restores exact exterior constancy $V(x, t) = V_{r,l}(t)$ whenever $m > 0$ and $x_l \le 0 \le x_r$, proved in `repairedHarmonicCorrection_exterior_constant` and `isExteriorConstantPotential_repairedHarmonic` ([StructuredControls.lean](Papers/arxiv_2403_14436/StructuredControls.lean)).

2. **Sign in the right exterior Laplace solution (`main.tex:171-180`)**:
   - *Source formula*: Eq. (`\label{boundary_laplace}`, `main.tex:176`) writes
     $$\widehat{w}(x, s) = e^{\sqrt{-is + V_r}(x - x_r)} \widehat{v}(x_r, s) \quad \text{on } \Omega_r = (x_r, +\infty),$$
     with a positive sign in the exponent, after setting $c(s)^+ = 0$ from $\widehat{w}(\cdot, s) \in L^2(\Omega_r)$ (`main.tex:171-172`) and immediately before differentiating to obtain $\partial_x \widehat{w}(x_r, s) = -\sqrt{-is + V_r}\,\widehat{v}(x_r, s)$ (`main.tex:180`).
   - *Discrepancy*: Under the right-half-plane square-root branch with $\mathrm{Re}\sqrt{-is + V_r} > 0$ (for $\mathrm{Re}(s) > 0$), $x \mapsto e^{+\sqrt{-is + V_r}(x - x_r)}\widehat{v}(x_r, s)$ grows exponentially as $x \to +\infty$ and fails to lie in $L^2(\Omega_r)$ whenever $\widehat{v}(x_r, s) \ne 0$, and its derivative at $x_r$ is $+\sqrt{-is + V_r}\,\widehat{v}(x_r, s)$ rather than $-\sqrt{-is + V_r}\,\widehat{v}(x_r, s)$.
   - *Formal refutation*: `Papers.arxiv_2403_14436.paperBoundaryLaplace_counterexample` ([TransparentBC.lean](Papers/arxiv_2403_14436/TransparentBC.lean)) proves both $L^2((x_r, +\infty))$ non-membership and derivative sign mismatch for every $\mathrm{Re}(s) > 0$, $V_r, x_r \in \mathbb{R}$, and $\widehat{v}_{x_r} \ne 0$.
   - *Sharp repair*: Using the decaying exponential `repairedRightExteriorLaplace` ($\exp(-\sqrt{-is + V_r}(x - x_r))\widehat{v}(x_r, s)$) restores $L^2((x_r, +\infty))$ membership and the boundary derivative $-\sqrt{-is + V_r}\,\widehat{v}(x_r, s)$ (`repairedRightExteriorLaplace_memLp_and_deriv`, `rightExterior_radiation_of_coupled` in [TransparentBC.lean](Papers/arxiv_2403_14436/TransparentBC.lean)).

3. **Single-ray exterior trace formula for $g(\eta)$ (`main.tex:212, 219`)**:
   - *Source formula*: Eq. (`\label{g_def}`, `main.tex:219`) defines
     $$g(\eta) = e^{-\sqrt{-is + V_r}(x - x_r)} \widehat{v}(x_r, s)$$
     as the single boundary/exterior datum for $w = \mathcal{L}^{-1}(g(\eta))$ on $\{x_l, x_r\} \times \mathbb{R}_0^+$ (`main.tex:212`).
   - *Discrepancy*: Evaluating this right-ray expression at the left boundary $x = x_l < x_r$ yields $e^{\sqrt{-is + V_r}(x_r - x_l)} \widehat{v}(x_r, s)$, which differs from $\widehat{v}(x_l, s)$ whenever $\mathrm{Re}(s) > 0$, $\widehat{v}(x_r, s) \ne 0$, and $\widehat{v}(x_l, s) = \widehat{v}(x_r, s)$, and grows exponentially as $x \to -\infty$ so that it fails to belong to $L^2(\Omega_l)$.
   - *Formal refutation*: `Papers.arxiv_2403_14436.paperExteriorTraceLaplace_left_counterexample` ([OptimalControl.lean](Papers/arxiv_2403_14436/OptimalControl.lean)).
   - *Sharp repair*: The piecewise outgoing exterior Laplace trace `repairedExteriorTraceLaplace` (matching `repairedRightExteriorLaplace` for $x \ge x_r$ and `repairedLeftExteriorLaplace` for $x \le x_l$) satisfies exact boundary matching at both $x_l$ and $x_r$ as well as $L^2$ integrability on both $\Omega_r$ and $\Omega_l$ (`repairedExteriorTraceLaplace_right`, `repairedExteriorTraceLaplace_left`, `repairedExteriorTraceLaplace_memLp` in [OptimalControl.lean](Papers/arxiv_2403_14436/OptimalControl.lean)).

4. **Semi-spectral interior equation, initial condition, and far-field limit (`main.tex:238-245`)**:
   - *Source formulas*: Eq. writes:
     1. $is\widehat{v} + \partial_x^2 \widehat{v} = \mathcal{L}(V(\eta)v)$ (`main.tex:239`) and $\widehat{v} = \frac{1}{s}\psi_{\mathrm{ini}}$ on $\Omega_{\mathrm{in}} \times \{0\}$ (`main.tex:241`), while evaluating the terminal cost via $\mathcal{L}^{-1}(\widehat{v}(s, T; \eta))(x)$ (`main.tex:238`).
     2. $\lim_{|x|\to 0} \widehat{w}(x, t) = 0$ (`main.tex:243`) for the exterior far-field decay condition (and labels Laplace-domain constraints with time-variable domains $\times \mathbb{R}_0^+$ / $t \in \mathbb{R}^+$ in `main.tex:239-244`).
   - *Discrepancies*:
     1. Taking the unilateral Laplace transform of $i\partial_t v + \partial_x^2 v = V v$ with $v(\cdot, 0) = \psi_{\mathrm{ini}}$ yields $is\widehat{v} + \partial_x^2 \widehat{v} - i\psi_{\mathrm{ini}} = \mathcal{L}(V v)$, so omitting $-i\psi_{\mathrm{ini}}$ fails whenever $\psi_{\mathrm{ini}} \ne 0$, and $\widehat{v}(x, s) = \frac{1}{s}\psi_{\mathrm{ini}}(x)$ holds only for time-independent $v$. For the standing wave $v(x, t) = e^{-it}\sin x$ with $\psi_{\mathrm{ini}}(x) = \sin x$ and $V = 0$, both literal equations fail at $(x, s) = (\pi/2, 1)$. In addition, unregularized Bromwich inversion at $t = 0$ vanishes identically (`bromwichHalfPlane_eq_zero_of_nonpos`) and requires initial-value subtraction $\widehat{v}(x, s) - \psi_{\mathrm{ini}}(x)/(s + 1)$ to recover $v(x, t)$ at $t > 0$ and $\psi_{\mathrm{ini}}(x)$ at $t = 0$ when $\psi_{\mathrm{ini}} \ne 0$.
     2. The far-field condition $\lim_{|x|\to 0} \widehat{w} = 0$ reverses $|x| \to \infty$ to $|x| \to 0$: on $x_l = -2 < -1 = x_r$ (where $0 \in \Omega_r$), the outgoing right exterior mode satisfies $\lim_{x\to+\infty}\widehat{w}(x, 1) = 0$ whereas $\widehat{w}(0, 1) \ne 0$.
   - *Formal refutations*: `Papers.arxiv_2403_14436.paperSemiSpectralInterior_initial_counterexample` and `Papers.arxiv_2403_14436.paperSemiSpectralFarField_zero_counterexample` ([OptimalControl.lean](Papers/arxiv_2403_14436/OptimalControl.lean)).
   - *Sharp repairs*: `IsRepairedSemiSpectralAdmissible`, `directAdmissible_implies_semiSpectralAdmissible`, `regularizedBromwichInv`, `regularizedBromwichInv_oneSidedLaplace_eq`, and `repairedSemiSpectralObjective_eq_directObjective` ([OptimalControl.lean](Papers/arxiv_2403_14436/OptimalControl.lean)), restoring exact admissibility forward-transformation and exact objective equivalence for $T > 0$ on $\{s \in \mathbb{C} : \sigma_0 < \mathrm{Re}(s)\}$.

5. **Canonical commutation sign convention for the transmon charge and phase operators (`main.tex:299, 311-313`)**:
   - *Source formula*: Section 5.2 (`main.tex:299`) states $[\widehat{n}, \widehat{\varphi}] = \hbar i$ alongside the phase-basis substitution $\widehat{n} = -i \frac{\partial}{\partial \varphi}$ (`main.tex:311-313`).
   - *Discrepancy*: For $(\widehat{n}\psi)(\varphi) = -i\partial_\varphi\psi(\varphi)$ and $(\widehat{\varphi}\psi)(\varphi) = \varphi\,\psi(\varphi)$, direct differentiation gives $[\widehat{n}, \widehat{\varphi}]\psi = -i\psi$ and $[\hbar\widehat{n}, \widehat{\varphi}]\psi = -i\hbar\psi$, whereas $+i\hbar\psi$ equals the reversed commutator $[\widehat{\varphi}, \hbar\widehat{n}]\psi$ (or corresponds to dimensionless $\hbar = 1$ with reversed sign/order).
   - *Formal refutation*: `Papers.arxiv_2403_14436.canonical_commutation_scaled_charge_phase_ne_pos` ([SuperconductingQubits.lean](Papers/arxiv_2403_14436/SuperconductingQubits.lean)) proves $([\hbar\widehat{n}, \widehat{\varphi}] 1)(0) \ne i\hbar$ and $([\widehat{n}, \widehat{\varphi}] 1)(0) \ne \hbar i$ for every $\hbar > 0$.
   - *Exact identities*: `canonical_commutation_charge_phase`, `canonical_commutation_scaled_charge_phase`, and `canonical_commutation_phase_scaled_charge` ([SuperconductingQubits.lean](Papers/arxiv_2403_14436/SuperconductingQubits.lean)).
