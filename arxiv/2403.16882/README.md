# Entropy-conservative high-order methods for high-enthalpy gas flows (`arXiv:2403.16882v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, thermodynamic models, entropy-conservative and entropy-stable numerical flux derivations, tabulation algorithms, and asymptotic error-convergence theorems in Georgii Oblapenko and Manuel Torrilhon, *"Entropy-conservative high-order methods for high-enthalpy gas flows"* (`arXiv:2403.16882v2`), built on shared `Mathlib` and `PaperLib` foundations and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record four typographical discrepancies in printed equations and algorithms of `sn-article.tex` (`arXiv:2403.16882v2`, Georgii Oblapenko and Manuel Torrilhon, *"Entropy-conservative high-order methods for high-enthalpy gas flows"*, 2024). All four are minor, localized formula discrepancies (Case 1): each literal printed formula is shown not to hold as stated by an explicit Lean 4 counterexample theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and each sharp amended formula is verified and used throughout the formalization.

---

### 1. Cut-off oscillator vibrational specific heat missing $1/Z_{\mathrm{vibr}}$ normalization

- **Source location**: Section 2.1, displayed equation at `sn-article.tex:132` (`arXiv:2403.16882v2`).
- **Printed formula**:
  $$c_{v,\mathrm{vibr}} = \frac{1}{m Z_{\mathrm{vibr}}}\frac{1}{k T^2} \left( \sum_{i=0}^{i_{\max}} \varepsilon_{v,i}^2 \exp\left(-\frac{\varepsilon_{v,i}}{k T}\right) - \left(\sum_{i=0}^{i_{\max}} \varepsilon_{v,i} \exp\left(-\frac{\varepsilon_{v,i}}{k T}\right)\right)^2 \right).$$
- **Note**: The factor $1 / Z_{\mathrm{vibr}}$ is omitted before the squared first moment $\bigl(\sum_{i=0}^{i_{\max}} \varepsilon_{v,i}\exp(-\varepsilon_{v,i}/(kT))\bigr)^2$. Because $Z_{\mathrm{vibr}} \ne 1$ in general, the printed expression is not the variance of $\varepsilon_{v,i}$ under the Boltzmann distribution, can become strictly negative at positive physical parameters, and disagrees with $\mathrm{d}\varepsilon_{\mathrm{vibr}}/\mathrm{d}T$.
- **Lean counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2403_16882.cutoffOscillatorSpecificHeatPrinted_lt_zero` ([`Thermodynamics.lean`](Papers/arxiv_2403_16882/Thermodynamics.lean)): at valid physical parameters $k = 1$, $m = 1$, $\theta_v = 1$, $i_{\max} = 1$, $T = 10 > 0$, `cutoffOscillatorSpecificHeatPrinted 1 1 1 (cutoffHarmonicLevel 1 1) 10 < 0`.
  - `Papers.arxiv_2403_16882.cutoffOscillatorSpecificHeatPrinted_ne_deriv` ([`Thermodynamics.lean`](Papers/arxiv_2403_16882/Thermodynamics.lean)): at the same parameters, `cutoffOscillatorSpecificHeatPrinted` disagrees with `deriv (cutoffOscillatorEnergy 1 1 1 (cutoffHarmonicLevel 1 1)) 10`.
- **Formalization**: `Papers.arxiv_2403_16882.cutoffOscillatorSpecificHeat`, including the missing $1 / Z_{\mathrm{vibr}}$ factor, verified in `hasDerivAt_cutoffOscillatorEnergy` and `cutoffOscillatorSpecificHeat_nonneg`.

---

### 2. Partial-cell slope denominator $\Delta T$ vs. $T - T_N$ in the tabulated entropy integral

- **Source location**: Section 3.2, `\label{eq:eta_compute}` at `sn-article.tex:381`, and Section 3.4, `\label{alg:fluxes}` at `sn-article.tex:569` (`arXiv:2403.16882v2`). (Additionally, line 383 omits parentheses around $T - T_{\min}$ in $\lfloor T - T_{\min}/\Delta T \rfloor$ and line 569 omits the subscript $i$ on $\ln(T / T_A[I_{T,i}])$.)
- **Printed formula**:
  $$\eta(T) = \sum_{i=0}^{N-1} \eta_i + \left(c_{v,N} - \frac{(c_v(T) - c_{v,N}) T_N}{\Delta T}\right) \ln\left(\frac{T}{T_N}\right) + (c_v(T) - c_{v,N}).$$
- **Note**: On the partial cell $[T_N, T] \subseteq [T_N, T_{N+1})$, the linear interpolant of $c_v$ has slope $(c_{v,N+1} - c_{v,N})/\Delta T = (c_v(T) - c_{v,N}) / (T - T_N)$ for $T > T_N$. Using $c_v(T) - c_{v,N}$ in the numerator together with $\Delta T$ in the denominator scales the slope by $(T - T_N) / \Delta T$ instead of $1$, so the formula fails to equal $\int_{T_{\min}}^T (c_{v,\mathrm{lin}}(\tau) / \tau)\,\mathrm{d}\tau$ whenever $c_{v,N+1} \ne c_{v,N}$ and $T \in (T_N, T_{N+1})$.
- **Lean counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2403_16882.tabulatedEntropyPrinted_ne_entropyIntegral` ([`Tabulation.lean`](Papers/arxiv_2403_16882/Tabulation.lean)): for the nonconstant linear specific heat $c_v(\tau) = \tau$ (`id`) on $T_{\min} = 1$, $\Delta T = 2$ at the interior point $T = 2 \in (1, 3)$, `tabulatedEntropyPrinted id 1 2 2 = 1 + (1 / 2) * Real.log 2`, whereas `entropyIntegral (uniformLinearInterp id 1 2) 1 2 = 1`.
- **Formalization**: `Papers.arxiv_2403_16882.tabulatedEntropy` uses the cell slope $(c_{v,N+1} - c_{v,N}) / \Delta T$, which agrees identically with $(c_v(T) - c_{v,N}) / (T - T_N)$ for $T > T_N$ (`partialCellSlope_eq_div_sub_of_gt`, `tabulatedEntropy_eq_div_sub_of_gt`) and equals `entropyIntegral (uniformLinearInterp cv Tmin ΔT) Tmin T` everywhere on $[T_{\min}, \infty)$ (`tabulatedEntropy_eq_entropyIntegral`).

---

### 3. Right-endpoint factor $T_A[i]$ vs. $T_A[i-1]$ in Algorithm 1

- **Source location**: Section 3.4, `\label{alg:tables}` (Algorithm 1), recurrence step at `sn-article.tex:544` (`arXiv:2403.16882v2`).
- **Printed formula**:
  $$\eta_A[i] \gets \eta_A[i-1] + \left(c_{v,A}[i-1] - \frac{(c_{v,A}[i] - c_{v,A}[i-1]) T_A[i]}{\Delta T}\right) \ln\left(\frac{T_A[i]}{T_A[i-1]}\right) + (c_{v,A}[i] - c_{v,A}[i-1]).$$
- **Note**: Compared with the exact single-cell integral over $[T_A[i-1], T_A[i]]$ in `sn-article.tex:385`, the linear intercept term multiplies the slope $(c_{v,A}[i] - c_{v,A}[i-1]) / \Delta T$ by the right endpoint $T_A[i]$ instead of the left endpoint $T_A[i-1]$. Consequently, the recurrence fails to match $\int_{T_{\min}}^{T_A[i]} (c_{v,\mathrm{lin}}(\tau)/\tau)\,\mathrm{d}\tau$ and can produce negative cumulative entropy increments for positive $c_v$.
- **Lean counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2403_16882.alg1EtaArrayPrinted_lt_zero` ([`Tabulation.lean`](Papers/arxiv_2403_16882/Tabulation.lean)): for $c_v(\tau) = \tau$, $T_{\min} = 1$, $\Delta T = 2$, $i = 1$, `alg1EtaArrayPrinted id 1 2 1 = 2 - 2 * Real.log 3 < 0`.
  - `Papers.arxiv_2403_16882.alg1EtaArrayPrinted_ne_entropyIntegral` ([`Tabulation.lean`](Papers/arxiv_2403_16882/Tabulation.lean)): at the same parameters, `alg1EtaArrayPrinted id 1 2 1` differs from the exact entropy integral $\int_1^3 (\tau/\tau)\,\mathrm{d}\tau = 2$.
- **Formalization**: `Papers.arxiv_2403_16882.alg1EtaArray` multiplies by the left endpoint $T_A[i-1]$, matching `entropyIntegral (uniformLinearInterp cv Tmin ΔT) Tmin (tempGridNode Tmin ΔT i)` identically (`alg1EtaArray_eq_entropyIntegral`).

---

### 4. Near-diagonal midpoint sign $(T_+ - T_-)/2$ vs. $(T_- + T_+)/2$ in Algorithm 2

- **Source location**: Section 3.4, `\label{alg:fluxes}` (Algorithm 2), line at `sn-article.tex:572` (`arXiv:2403.16882v2`).
- **Printed formula**:
  $$\overline{T} \gets (T_+ - T_-) / 2 \qquad \text{inside the branch } |T_+ - T_-| < r.$$
- **Note**: As stated in the prose immediately following Algorithm 2 (`sn-article.tex:585`), the near-diagonal fallback is intended to evaluate derivatives at the arithmetic mean $\overline{T} = (T_- + T_+)/2$. With a minus sign, $\overline{T} = (T_+ - T_-)/2$ vanishes on the diagonal $T_- = T_+$ (causing division by zero in $\overline{c_v} / \overline{T}$, which under Lean totalized division yields $0 \ne c_{v,\mathrm{lin}}(T)/T$) and evaluates at negative temperatures whenever $T_+ < T_-$.
- **Lean counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2403_16882.alg2MidpointPrinted_self_eq_zero` ([`Tabulation.lean`](Papers/arxiv_2403_16882/Tabulation.lean)): whenever $r > 0$, every diagonal pair $(T, T)$ enters the guard $|T - T| < r$ and yields `alg2MidpointPrinted T T = 0`.
  - `Papers.arxiv_2403_16882.alg2EntropySlopePrinted_self_ne` ([`Tabulation.lean`](Papers/arxiv_2403_16882/Tabulation.lean)): whenever $r > 0$, $T > 0$, and $c_{v,\mathrm{lin}}(T) \ne 0$, `alg2EntropySlopePrinted cv Tmin ΔT r T T ≠ uniformLinearInterp cv Tmin ΔT T / T`.
- **Formalization**: `Papers.arxiv_2403_16882.alg2EntropySlope` and `alg2EnergySlope` use `arithMean TL TR = (TL + TR) / 2`, guaranteeing diagonal convergence and exact flux consistency (`tendsto_uncurry_alg2EntropySlope_diag`, `isConsistentFlux_alg2FluxXCons`, `isConsistentFlux_alg2FluxYCons`).

---

### Formalization Note: Entropy Constant Gauge Shift (Section 3.1, lines 226–230)

In Section 3.1 (`sn-article.tex:228`), the authors explicitly omit the constant term $(k/m, 0, 0, 0)^{\mathrm{T}}$ independent of the flow variables when passing from $(\partial \mathfrak{s} / \partial \mathbf{z})(\partial \mathbf{u} / \partial \mathbf{z})^{-1}$ to $\bm{\omega}$. We verify this exact offset in `Papers.arxiv_2403_16882.vecMul_mathEntropyPrimGrad_primToConsJacobianInv` ([`Thermodynamics.lean`](Papers/arxiv_2403_16882/Thermodynamics.lean)) and formalize the shifted mathematical volume entropy `shiftedMathEntropy` $\tilde{\mathfrak{s}}(\rho, T) = \mathfrak{s}(\rho, T) - (k/m)\rho$, whose conservative Fréchet gradient equals $\bm{\omega}(\mathbf{u})$ identically (`hasFDerivAt_shiftedMathEntropyCons`) while preserving Tadmor's entropy flux potential and entropy conservation.

## Source & Attribution

- **Title**: *Entropy-conservative high-order methods for high-enthalpy gas flows*
- **Author(s)**: Georgii Oblapenko, Manuel Torrilhon
- **Copyright**: Copyright © 2024 Georgii Oblapenko, Manuel Torrilhon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16882 (`arXiv:2403.16882v2`); arXiv physics.flu-dyn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axiomatic basis**: Every theorem, lemma, corollary, non-vacuity witness, and discrepancy counterexample in `Papers.arxiv_2403_16882` and `PaperLib.NumericalAnalysis.SummationByParts.KineticEnergyPreserving` is verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Covered source scope**: All compiled mathematical definitions, thermodynamic closures (calorically perfect, rigid-rotor diatomic, infinite harmonic oscillator, and cut-off harmonic/anharmonic oscillator models including $\mathrm{O}_2$ and $\mathrm{N}_2$ dissociation cut-offs), entropy variables and Hessian positivity, exact two-point entropy-conservative flux derivation, Theorems 1–3, Lemma 1, Remark 1, Algorithms 1–2, Section 3.6 dissipative fluxes, Section 4.1.1 calorically perfect exactness, and Section 4.1.2 $O((\Delta T)^2)$ piecewise-linear convergence for $\mathrm{O}_2$ flows in `sn-article.tex` (`arXiv:2403.16882v2`).
- **Printed-formula discrepancies repaired**: Four printed typographical discrepancies in `sn-article.tex` (Section 2.1 line 132, Section 3.2 line 381 / Section 3.4 line 569, Section 3.4 line 544, and Section 3.4 line 572) are formalized both as exact public counterexamples refuting the literal printed formulas and via sharp amended definitions used in the main theorems; see `## Formalization Notes`.
- **Computational benchmarks and PDE plots**: Empirical timing tables (Julia/Mutation++ CPU nanoseconds in Section 4.1.3) and numerical Trixi.jl / DLR TAU solver plots (Sections 4.1–4.4) are experimental solver benchmarks rather than mathematical theorems and are not replicated as code benchmarks in Lean, while the mathematical statements for the flow models in Sections 4.1.1–4.1.2 are formalized in full.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`PaperLib/NumericalAnalysis/SummationByParts/KineticEnergyPreserving.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/SummationByParts/KineticEnergyPreserving.lean) | Paper-independent `d`-dimensional Jameson–Ranocha kinetic-energy-preserving Euler flux theory, Chandrashekar's flux (`chandrashekarEulerFlux`), 3D air witness, and arithmetic-mean counterexamples. |
| [`Papers/arxiv_2403_16882.lean`](Papers/arxiv_2403_16882/) | Top-level export module importing all paper submodules. |
| [`Defs.lean`](Papers/arxiv_2403_16882/Defs.lean) | 2D primitive/conservative carriers, `CompressibleEuler` bridges, entropies, flux potentials, means, divided differences, two-point numerical fluxes, admissible sets, and uniform temperature-grid interpolation carriers. |
| [`Thermodynamics.lean`](Papers/arxiv_2403_16882/Thermodynamics.lean) | Internal energy closures, cut-off vibrational partition function and specific heat (with Note 1 disproofs), Leibniz derivative of `entropyIntegral`, primitive-conservative Jacobians, chain-rule entropy variables, Tadmor potentials, and entropy Hessian positive definiteness. |
| [`EntropyFlux.lean`](Papers/arxiv_2403_16882/EntropyFlux.lean) | Section 3.2 jump-average calculus, mean-value temperature slopes, invertible upper-triangular jump matrix system `omegaJumpMatrix`, closed-form matrix-inverse solution and uniqueness, symmetry, diagonal reduction, and exact Tadmor entropy conservation. |
| [`FluxProperties.lean`](Papers/arxiv_2403_16882/FluxProperties.lean) | Theorem 1 (consistency and diagonal continuity), Theorem 2 (kinetic-energy preservation), Remark 1 (constant-$c_v$ reduction to Chandrashekar's flux), and Section 3.6 matrix-dissipation and local Lax–Friedrichs entropy-stable fluxes. |
| [`Tabulation.lean`](Papers/arxiv_2403_16882/Tabulation.lean) | Uniform-grid piecewise-linear interpolation properties, exact closed-form integration (`tabulatedEntropy`), Algorithm 1 pre-computation arrays, Algorithm 2 tolerance-guarded slopes and consistency, Formalization notes 2–4 disproofs, and Section 4.1.1 calorically perfect Algorithm 2 exactness. |
| [`FluxError.lean`](Papers/arxiv_2403_16882/FluxError.lean) | Lemma 1 (`invFunOn_sub_isBigO` and quantitative inverse-perturbation bounds) and Theorem 3 (`ecFluxXCons_interp_error_isBigO`, `ecFluxYCons_interp_error_isBigO`, and approximate-solver variants). |
| [`ModelConvergence.lean`](Papers/arxiv_2403_16882/ModelConvergence.lean) | Uniform piecewise-linear $O((\Delta T)^2)$ error bounds, full-range calorically perfect reduction (`tabulatedECFluxXCons_const_cv_eq_chandrashekar`, `YCons`), convergence of `tabulatedECFluxXCons` / `tabulatedECFluxYCons`, and concrete $\mathrm{O}_2$ flow instantiations. |

## Statement Correspondence

- **Section 2 & 2.1 (`eqns:euler-1`, `eqns:euler-flux_x`, `eqns:euler-flux_y`, `eq:iho`, cut-off oscillator, $\mathrm{O}_2$/$\mathrm{N}_2$ spectra)**: `eulerFluxXPrim`, `eulerFluxYPrim`, `eulerFluxXCons`, `eulerFluxYCons`, `diatomicInternalEnergy`, `diatomicSpecificHeat`, `infiniteHarmonicEnergy`, `infiniteHarmonicSpecificHeat`, `hasDerivAt_infiniteHarmonicEnergy`, `strictMonoOn_diatomicInfiniteHarmonic`, `cutoffOscillatorEnergy`, `cutoffOscillatorSpecificHeat`, `hasDerivAt_cutoffOscillatorEnergy`, `cutoffOscillatorSpecificHeat_nonneg`, `oxygen_anharmonic_cutoff_35`, `nitrogen_anharmonic_cutoff_46` (with printed line 132 refuted by `cutoffOscillatorSpecificHeatPrinted_lt_zero` and `cutoffOscillatorSpecificHeatPrinted_ne_deriv`).
- **Section 3.1 (`eq:entropy-def`, `eq:omega-chainrule`, `eq:omega-vector`)**: `entropyIntegral`, `hasDerivAt_entropyIntegral`, `primToConsJacobian`, `primToConsJacobianInv`, `hasFDerivAt_primToCons`, `vecMul_mathEntropyPrimGrad_primToConsJacobianInv`, `hasFDerivAt_shiftedMathEntropyCons`, `tadmor_fluxPotential_eulerFluxXCons`, `tadmor_fluxPotential_eulerFluxYCons`, `posDef_entropyHessianCons`.
- **Section 3.2 (`eqn:ec-fluxes`, `eqn:ec-fluxes-matrix`, Eq. (17), `eq:avg_mean`–`eq:avg_log`, `eq:jump-omega1`–`eq:flux-ec-energy`, `eq:eta_compute`)**: `jump_mul`, `jump_sq`, `jump_div`, `jump_log_eq_jump_div_logarithmicMean`, `exists_temp_star_entropy_jump`, `exists_temp_star_star_energy_jump`, `omegaJumpMatrix`, `isUnit_omegaJumpMatrix`, `ecFluxXPrim_eq_vecMul_inv`, `ecFluxYPrim_eq_vecMul_inv`, `eq_ecFluxXPrim_of_transpose_mulVec`, `eq_ecFluxYPrim_of_transpose_mulVec`, `isEntropyConservativeFlux_exactECFluxXCons`, `isEntropyConservativeFlux_exactECFluxYCons`, and `tabulatedEntropy_eq_entropyIntegral` (with printed `eq:eta_compute` refuted by `tabulatedEntropyPrinted_ne_entropyIntegral`).
- **Section 3.3 (Theorem 1 `theorem:consistency`, Theorem 2, Remark 1, Lemma 1 `lemma-inverse`, Theorem 3)**:
  - Theorem 1: `ecFluxXPrim_self_of_tendsto`, `ecFluxYPrim_self_of_tendsto`, `tendsto_ecFluxXPrim_diag`, `tendsto_ecFluxYPrim_diag`, `isConsistentFlux_exactECFluxXCons_of_deriv`, `isConsistentFlux_exactECFluxYCons_of_deriv`.
  - Theorem 2: `isKineticEnergyPreservingEulerFlux_ecFlux2D`, `consInner_kineticEnergyGrad_ecFlux2D`.
  - Remark 1: `ecFlux2D_const_cv_eq_chandrashekarEulerFlux`, `exactECFluxXCons_const_cv_eq_chandrashekarEulerFluxFin`, `exactECFluxYCons_const_cv_eq_chandrashekarEulerFluxFin`, `tabulatedECFluxXCons_const_cv_eq_chandrashekar`, `tabulatedECFluxYCons_const_cv_eq_chandrashekar`.
  - Lemma 1: `abs_invFunOn_sub_le`, `abs_invFunOn_sub_le_of_continuousOn`, `invFunOn_sub_isBigO`.
  - Theorem 3: `ecFluxXCons_approxSolver_error_isBigO`, `ecFluxYCons_approxSolver_error_isBigO`, `ecFluxXCons_interp_error_isBigO`, `ecFluxYCons_interp_error_isBigO`, and `tabulatedECFluxXCons_error_isBigO` / `tabulatedECFluxYCons_error_isBigO`.
- **Section 3.4 (Algorithms 1 & 2, `alg:tables`, `alg:fluxes`)**: `alg1GridCount`, `alg1TempArray`, `alg1EnergyArray`, `alg1CvArray`, `alg1EtaArray_eq_entropyIntegral`, `tabulatedEntropy_eq_alg1EtaArray_add`, `alg2EntropySlope`, `alg2EnergySlope`, `alg2FluxXCons`, `alg2FluxYCons`, `isConsistentFlux_alg2FluxXCons`, `isConsistentFlux_alg2FluxYCons` (with printed Algorithms 1–2 typos refuted by `alg1EtaArrayPrinted_lt_zero`, `alg1EtaArrayPrinted_ne_entropyIntegral`, `alg2MidpointPrinted_self_eq_zero`, and `alg2EntropySlopePrinted_self_ne`).
- **Section 3.6 (`eq:flux_es_diffusive`, `eq:flux_diffusive`)**: `matrixDissFluxXCons`, `matrixDissFluxYCons`, `isEntropyStableFlux_matrixDissFluxXCons`, `isEntropyStableFlux_matrixDissFluxYCons`, `laxFriedrichsECFluxXCons`, `laxFriedrichsECFluxYCons`, `isConsistentFlux_laxFriedrichsECFluxXCons`, `isConsistentFlux_laxFriedrichsECFluxYCons`, `laxFriedrichsECFluxXCons_zero`, `laxFriedrichsECFluxYCons_zero`, `isEntropyStableFlux_laxFriedrichsECFluxXCons`, `isEntropyStableFlux_laxFriedrichsECFluxYCons`.
- **Sections 4.1.1 & 4.1.2**: `alg2FluxXCons_const_cv_eq_chandrashekar`, `alg2FluxYCons_const_cv_eq_chandrashekar`, `diatomicInfiniteHarmonic_tabulatedECFlux_isBigO`, `oxygenInfiniteHarmonic_states_admissible_and_distinct`, `oxygenInfiniteHarmonic_tabulatedECFlux_isBigO`, `diatomicCutoffOscillator_tabulatedECFlux_isBigO`, `oxygenCutoffAnharmonic_states_admissible_and_distinct`, `oxygenCutoffAnharmonic_tabulatedECFlux_isBigO`.
