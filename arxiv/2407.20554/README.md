# An Anisotropic Traffic Flow Model with Look-Ahead Effect for Mixed Autonomy Traffic (`arXiv:2407.20554`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `draftTRR.tex` (`arXiv:2407.20554v2`, updated 2024-12-06). For each discrepancy, the formalization provides both a compiling counterexample to the printed formula and a proof of the consistent amended statement.

### 1. Relaxation Sign in the Single-Class Look-Ahead ARZ Momentum Equation

- **Source location**: Section 2, Eq. (4), `draftTRR.tex`, line 175.
- **Note**: The momentum equation in Eq. (4) is printed as
  $$(v + h(\rho))_t + v(v + h(\rho))_x = \frac{v - V(\rho^*)}{\tau},$$
  whereas the classical inhomogeneous ARZ model Eq. (3) (line 97) has $(V(\rho) - v)/\tau$, and the Section 3 linearization around $(\rho_0, V(\rho_0))$ (line 215) uses $+\frac{1}{\tau}$ on the diagonal and $-\frac{\zeta}{\tau}$, which corresponds to $(V(\rho^*) - v)/\tau$. Under the printed sign with $\tau > 0$, deviations from equilibrium grow exponentially rather than relaxing.
- **Counterexample & repair** (`Papers/arxiv_2407_20554/MacroscopicModels.lean`):
  - `errata_printedLookAheadARZ_uniform_blowup`: for any $\tau > 0$, $L_D \ne 0$, uniform density $\rho(t, x) \equiv \rho_0$, and initial velocity $v_0 \ne V(\rho_0)$, the profile $v(t, x) = V(\rho_0) + (v_0 - V(\rho_0)) e^{t/\tau}$ solves the printed equation (`printedLookAheadMomentumResidual = 0`) everywhere while $|v(t, x) - V(\rho_0)| > |v_0 - V(\rho_0)|$ for all $t > 0$.
  - `repairedLookAheadARZ_uniform_relaxation`: under the consistent sign $(V(\rho^*) - v)/\tau$ (`IsClassicalLookAheadARZ`), $v(t, x) = V(\rho_0) + (v_0 - V(\rho_0)) e^{-t/\tau}$ solves the system everywhere and decays strictly toward $V(\rho_0)$ for all $t > 0$.

### 2. Weight Normalization in Weighted Look-Ahead Density

- **Source location**: Section 2, Remark 1 & Eq. (5), `draftTRR.tex`, lines 185–187.
- **Note**: Remark 1 defines the weighted look-ahead density as
  $$\rho^*(L_D, w) = \frac{\int_x^{x + L_D} w(\xi)\rho(t, \xi)\, d\xi}{L_D}$$
  while simultaneously stating that $w$ satisfies $\int_x^{x + L_D} w(\xi)\, d\xi = 1 / L_D$. Combining outer division by $L_D$ with integral $1 / L_D$ scales constant densities $\rho \equiv \rho_0$ by $1 / L_D^2$ rather than preserving $\rho_0$ (and disagrees with the unweighted case $w \equiv 1$ in Eq. (4)).
- **Counterexample & repair** (`Papers/arxiv_2407_20554/MacroscopicModels.lean`):
  - `errata_printedWeightedLookAheadAvg_const_ne`: for any $L_D > 0$ with $L_D \ne 1$ and $\rho_0 \ne 0$, the constant weight $w \equiv L_D^{-2}$ satisfies $\int_x^{x + L_D} w(\xi)\, d\xi = 1 / L_D$ (`printedWeightedNormalizeCond`) yet gives $\rho^*(L_D, w) = \rho_0 / L_D^2 \ne \rho_0$.
  - `weightedLookAheadAvg_const`: under the normalization $\int_x^{x + L_D} w(\xi)\, d\xi = L_D$ (`IsNormalizedLookAheadWeight`), $\rho^*(L_D, w) = \rho_0$ for every constant density profile $\rho \equiv \rho_0$ and agrees with `lookAheadAvg` at $w \equiv 1$.

### 3. Monotonicity of $|\sin x| / x$ and $\tau$-Independence of the Linear Stability Criterion

- **Source location**: Section 3, Eq. (9), `draftTRR.tex`, lines 231 & 233.
- **Note**: Line 231 states the sufficient stability condition
  $$h'(\rho_0) + \frac{|\sin(k L_D)|}{k L_D} V'(\rho_0) > 0,$$
  and line 233 states that $|\sin x| / x$ is a decreasing function of $x$ and that the stability criterion does not depend on $\tau$. Both statements hold on the principal positive lobe $x = k L_D \in (0, \pi]$, where $\sin x \ge 0$ and $\sin x / x$ is strictly decreasing, but fail on $(0, \infty)$ when $\sin(k L_D) < 0$:
  1. $|\sin x| / x$ is not decreasing on $(0, \infty)$ (for instance, $|\sin \pi| / \pi = 0 < 2 / (3\pi) = |\sin(3\pi / 2)| / (3\pi / 2)$).
  2. When $\sin(k L_D) < 0$, the exact Bilharz–Frank Hurwitz condition for all dispersion roots $\sigma$ to satisfy $\operatorname{Re}(\sigma) < 0$ is
     $$\frac{1 - \cos(k L_D)}{k \rho_0 \tau} + \sin(k L_D)\left(h'(\rho_0) + \frac{\sin(k L_D)}{k L_D} V'(\rho_0)\right) > 0,$$
     which depends explicitly on $\tau$ and fails for sufficiently large $\tau$ even when $h'(\rho_0) + \frac{|\sin(k L_D)|}{k L_D} V'(\rho_0) > 0$.
- **Counterexamples & repair** (`Papers/arxiv_2407_20554/StabilityAnalysis.lean`):
  - `errata_absSinDiv_not_antitone`: disproves `AntitoneOn (fun x ↦ |Real.sin x| / x) (Set.Ioi 0)` via $x_1 = \pi$ and $x_2 = 3\pi / 2$.
  - `errata_printedStabilityCriterion_sec5_unstable_Ld15`: on Section 5's own model ($\rho_0 = 56$, $v_f = 20$, $\rho_f = 10$, $\rho_j = 140$, $\tau = 3$, $L_D = 15$) at wave number $k = \pi / 10$ ($k L_D = 3\pi / 2$), `printedStabilityCriterion` holds strictly while `wavePerturbationDet` admits an eigenvalue $\sigma$ with $\operatorname{Re}(\sigma) > 0$.
  - `errata_printedStabilityCriterion_fails_large_tau`: establishes general instability for all $\tau > \frac{1}{k \rho_0 (h'(\rho_0) + \frac{-V'(\rho_0)}{3\pi / 2})}$ whenever $k L_D = 3\pi / 2$ and $h'(\rho_0) + \frac{V'(\rho_0)}{3\pi / 2} > 0$.
  - `forall_re_neg_wavePerturbationDet_iff`, `forall_re_neg_wavePerturbationDet_of_sin_nonneg`, `strictAntiOn_sinDiv_Ioc_pi`, and `lookAheadStabilityMargin_strictMonoOn_LD`: prove the exact Bilharz–Frank criterion, $\tau$-independent stability for $\sin(k L_D) \ge 0$, and strict widening of the stability margin with $L_D$ on $k L_D \in (0, \pi]$.

### 4. Relaxation Signs in the Multi-Class Look-Ahead ARZ System

- **Source location**: Section 4, Eq. (10), `draftTRR.tex`, lines 245 & 247.
- **Note**: Both momentum equations in Eq. (10) print inverted relaxation terms $(v^h - V(\rho^s))/\tau$ and $(v^c - V(\rho^*))/\tau$ instead of $(V(\rho^s) - v^h)/\tau$ and $(V(\rho^*) - v^c)/\tau$.
- **Counterexample & repair** (`Papers/arxiv_2407_20554/MulticlassModel.lean`):
  - `errata_printedMultiClassARZ_uniform_blowup`: for any $\tau > 0$, $L_D \ne 0$, uniform mixed densities $\rho^h \equiv \rho_{h,0}$, $\rho^c \equiv \rho_{c,0}$ ($\rho_{s,0} = \rho_{h,0} + \rho_{c,0}$), and non-equilibrium initial speeds $v_{h,0}, v_{c,0} \ne V(\rho_{s,0})$, the exponentially diverging profiles $v^k(t, x) = V(\rho_{s,0}) + (v_{k,0} - V(\rho_{s,0})) e^{t/\tau}$ solve `IsPrintedMultiClassLookAheadARZ` everywhere while moving strictly away from equilibrium for all $t > 0$.
  - `repairedMultiClassARZ_uniform_relaxation`: under the consistent relaxation signs (`IsClassicalMultiClassLookAheadARZ`), the corresponding $e^{-t/\tau}$ profiles solve the system everywhere and converge monotonically to $V(\rho_{s,0})$.

### 5. Discrete Look-Ahead Stencil and Conservative Flux Relaxation Update

- **Source location**: Section 5, Eq. (11), `draftTRR.tex`, lines 258 & 262–263.
- **Note**:
  1. Lines 258 and 262 write the upper summation bound of the spatial Riemann sum $\rho_i^*$ as $L_D / \Delta t$ (using time step $\Delta t$ rather than spatial cell width $\Delta x$) and sum over the unshifted indices $j = 1, \dots, N$ independent of cell index $i$.
  2. Line 263 prints the update for the conserved momentum-like variable $q = \rho(v + h(\rho))$ as
     $$q_i^{n+1} = q_i^n - \frac{\Delta t}{\Delta x}\left((F_q)_{i+\frac{1}{2}}^n - (F_q)_{i-\frac{1}{2}}^n\right) - \frac{\Delta t}{\tau}\left(V(\rho_i^*) + h(\rho_i^{n+1})\right),$$
     omitting the density factor $\rho_i^{n+1}$ and implicit $-q_i^{n+1}$ relaxation term (as well as inverting the relaxation sign) required by $\partial_t q + \partial_x(q v) = \frac{\rho(V(\rho^*) + h(\rho)) - q}{\tau}$, so uniform equilibrium states are not preserved.
- **Counterexamples & repair** (`Papers/arxiv_2407_20554/NumericalScheme.lean`):
  - `errata_printedDiscreteLookAhead_const_in_cell`: verifies $L_D / \Delta t = 300 \ne 3 = L_D / \Delta x$ on Section 5's parameters ($L_D = 15$, $\Delta t = 0.05$, $\Delta x = 5$) and shows that `printedDiscreteLookAhead` is independent of cell index $i$, whereas the shifted spatial Riemann sum `discreteLookAhead` varies across cells.
  - `errata_printedDiscreteFluxStep_not_equilibrium` and `errata_printedDiscreteFluxStep_sec5_witness`: show that `printedDiscreteFluxStep` shifts any uniform equilibrium $q_0 = \rho_0(V(\rho_0) + h(\rho_0))$ by $-(\Delta t / \tau)(V(\rho_0) + h(\rho_0)) \ne 0$.
  - `discreteFluxStep_equilibrium_eq` and `discreteARZFullStep_equilibrium` (and `discreteARZFullStep_sec5_equilibrium`): prove that the semi-implicit balance update `discreteFluxStep` preserves every uniform equilibrium state identically.

*(Note: Line 269 describes the piecewise-linear fundamental diagram $V(\rho)$ as "smooth"; `greenshieldsTriangularFD_continuous` and `hasDerivAt_greenshieldsTriangularFD_of_mem_Ioo` formalize its global continuity and $C^\infty$ smoothness on $(\rho_f, \rho_j)$, while `not_differentiableAt_greenshieldsTriangularFD_free` and `not_differentiableAt_greenshieldsTriangularFD_jam` record the corners at $\rho_f$ and $\rho_j$.)*

## Source & Attribution

- **Title**: *An anisotropic traffic flow model with look-ahead effect for mixed autonomy traffic*
- **Author(s)**: Shouwei Hui, Michael Zhang
- **Copyright**: Copyright © 2024 Shouwei Hui, Michael Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.20554 (`arXiv:2407.20554v2`, updated 2024-12-06); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), covers the mathematical models, analytical stability derivations, multi-class extensions, and finite-volume discretization properties in `draftTRR.tex` (`arXiv:2407.20554v2`, updated 2024-12-06):

1. **Macroscopic traffic flow PDEs and look-ahead operators**: classical formulations of the Lighthill–Whitham–Richards (Eq. (1)), Payne–Whitham (Eq. (2)), inhomogeneous Aw–Rascle–Zhang (Eq. (3)), and non-local look-ahead ARZ (Eq. (4)) systems, together with weighted look-ahead operators (Remark 1 & Eq. (5)), the short-range limit $L_D \to 0^+$, ring-road periodic mass conservation, full-observation reduction ($L_D = L$), and conservative balance laws for $q = \rho(v + h(\rho))$.
2. **Wave-perturbation linear stability analysis**: normal-mode expansion $(\rho_0 + R e^{ikx + \sigma t}, V(\rho_0) + U e^{ikx + \sigma t})$ (Eqs. (6)–(7)), derivation of the $2 \times 2$ dispersion matrix (Eq. (8)) and complex quadratic dispersion relation, exact Bilharz–Frank Hurwitz stability characterization (`forall_re_neg_wavePerturbationDet_iff`), $\tau$-independent stability and strict monotonicity in $L_D$ on the principal lobe $k L_D \in (0, \pi]$, the $L_D \to 0^+$ subcharacteristic limit $h'(\rho_0) + V'(\rho_0) > 0$, unconditional ring-road stability at $L_D = L$ (Remark 2), and concrete stability/instability evaluations at Section 5's equilibrium parameters.
3. **Multi-class HDV/CAV look-ahead ARZ system**: the coupled two-class PDE (Eq. (10)), single-class reductions ($\rho^h \equiv 0$ and $\rho^c \equiv 0$), total-density continuity, conservative flux balance laws for both classes, ring-road periodic mass conservation, and full-observation invariance.
4. **Finite-volume HLL discretization and Section 5 distributions**: Harten–Lax–van Leer (HLL) numerical fluxes, cell-centered Riemann-sum look-ahead averaging, semi-implicit balance updates (Eq. (11)), discrete periodic mass conservation, exact preservation of uniform equilibria in both single-class and multi-class schemes, analytical properties of the piecewise-linear equilibrium speed $V(\rho)$ (Eq. (12)) and ARZ pressure $h(\rho)$, and exact ring-mass formulas for sinusoidal initial waves (Eq. (13)) and even vs. segregated CAV distributions (Eq. (14)).

*(Note: Section 5's simulation plots in Figures 2–11 are empirical PDE/finite-volume numerical experiments rather than analytical theorems; the analytical parameter regimes and discrete scheme invariants underlying those experiments are formalized in `StabilityAnalysis.lean`, `NumericalScheme.lean`, and `MulticlassModel.lean`.)*

## Module Map

| Module | Source Section (`draftTRR.tex`) | Key Definitions & Theorems |
|:--- |:--- |:--- |
| [`Papers/arxiv_2407_20554.lean`](Papers/arxiv_2407_20554/) | Sections 1–5 | Umbrella module re-exporting all declarations in `Papers.arxiv_2407_20554`. |
| [`MacroscopicModels.lean`](Papers/arxiv_2407_20554/MacroscopicModels.lean) | Sections 1–2 (lines 80–194) | `lookAheadAvg`, `weightedLookAheadAvg`, `IsNormalizedLookAheadWeight`, `IsClassicalLWR`, `IsClassicalPW`, `IsClassicalARZ`, `IsClassicalLookAheadARZ`, `tendsto_lookAheadAvg_zero_right`, `tendsto_lookAheadARZ_relaxation_zero_right`, `periodicMass_const_of_continuity`, `lookAheadAvgXT_periodic_const`, `hasDerivAt_conservativeFlux_of_lookAheadARZ`, Formalization notes 1–2. |
| [`StabilityAnalysis.lean`](Papers/arxiv_2407_20554/StabilityAnalysis.lean) | Section 3 (lines 198–237) & Section 5 (lines 269–287) | `lookAheadWeight`, `wavePerturbationMatrix`, `linearizedLookAheadSystem_exp_iff`, `wavePerturbationDet_eq_quadratic`, `lookAheadStabilityNum`, `forall_re_neg_wavePerturbationDet_iff`, `strictAntiOn_sinDiv_Ioc_pi`, `lookAheadStabilityMargin_strictMonoOn_LD`, `classicalARZ_subcharacteristic_limit_iff`, `forall_re_nonpos_wavePerturbationDet_fullRing`, `sec5_localARZ_unstable_at_56`, `sec5_lookAhead_stable_Ld100`, `sec5_lookAhead_neutral_Ld1000`, Note 3. |
| [`MulticlassModel.lean`](Papers/arxiv_2407_20554/MulticlassModel.lean) | Section 4 (lines 238–255) & Section 5 (lines 267, 363–498) | `IsClassicalMultiClassLookAheadARZ`, `isClassicalMultiClassLookAheadARZ_to_lookAheadARZ`, `isClassicalMultiClassLookAheadARZ_to_arz`, `hasDerivAt_multiClassTotalDensity_continuity`, `hasDerivAt_multiClassConservativeFlux`, `multiClassPeriodicMass_const`, `multiClassLookAheadAvgXT_periodic_const`, `multiClassHLLStepDensity`, `multiClassHLLStepFlux`, `multiClassFullStep_equilibrium`, `multiClass_sec5_even_segregated_mass_eq`, Note 4. |
| [`NumericalScheme.lean`](Papers/arxiv_2407_20554/NumericalScheme.lean) | Section 5 (lines 256–442) | `greenshieldsTriangularFD`, `arzPressure`, `sinusoidalInitialDensity`, `evenCAVDensity`, `segregatedCAVDensity`, `arzConsState`, `arzHLLFlux`, `discreteDensityStep`, `discreteLookAhead`, `discreteFluxStep`, `sum_Icc_discreteDensityStep_arzHLL_periodic`, `discreteLookAhead_periodic_full`, `discreteARZFullStep_equilibrium`, Note 5. |
