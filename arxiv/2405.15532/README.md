# Dynamical Analysis of a Cocaine-Heroin Epidemiological Model with Spatial Distributions (`arXiv:2405.15532v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dynamical Analysis of a Cocaine-Heroin Epidemiological Model with Spatial Distributions*
- **Author(s)**: Achraf Zinihi, Moulay Rchid Sidi Ammi, Matthias Ehrhardt, Ahmed Bachir
- **Copyright**: Copyright © 2024 Achraf Zinihi, Moulay Rchid Sidi Ammi, Matthias Ehrhardt, Ahmed Bachir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15532 (`arXiv:2405.15532v1`); DOI: https://doi.org/10.1186/s13662-025-03924-w; Published (math.DS, DOI `10.1186/s13662-025-03924-w`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion notes are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the 4-compartment spatial cocaine-heroin reaction-diffusion system
$(S, C, H, R)$ (Sections 2–6, Theorems 1–4), the extended 6-compartment treatment model
$(S, C, U_c, H, U_h, R)$ (Section 7, Theorem 5 and Sections 7.2.1–7.2.2), and the Section 8
benchmark parameter regimes (Tables 3 and 4) from `paper.tex`
(`arXiv:2405.15532v1`) on smooth bounded/connected planar domains $\mathcal{U} \subset \mathbb{R}^2$
under homogeneous Neumann boundary conditions, with $(L^2(\mathcal{U}))^m$ initial-perturbation and
trajectory norms for Lyapunov and local asymptotic stability and sharp non-vanishing active
cocaine initial data ($C^0 \ne 0$ a.e.) for supercritical endemic global asymptotic stability.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
strictly inside `namespace Papers.arxiv_2405_15532`, with zero `sorry`s and no additional axioms.
The empirical finite-difference simulation plots of Section 8 (Figs. 3–6) are numerical
visualizations rather than mathematical theorems; the compartmental transfer diagrams (Figs. 1–2)
are formalized in `schrReaction` and `extSchrReaction`, while the numerical rate sets of Tables 3
and 4 and concrete global strong PDE trajectory convergence on the planar unit disk
$B_1 \subset \mathbb{R}^2$ are formally verified in `Benchmarks.lean`.

Four mathematical discrepancies found in the compiled preprint (`C⁰ = 0` endemic GAS boundary,
extended next-generation trace formula $\mathcal{R}_{0,\mathrm{ext}}$ with relapse $\mu_2 > 0$,
Section 7.2.1 derivative regrouping, and non-dissipativity of the unweighted quadratic sum
$\hat{F}$ in Section 7.2.2), together with a factor-of-2 proof integration typo in Theorem 2, are
documented with compiling PDE counterexamples and sharp repaired theorems in
[Formalization Notes](#formalization-notes).

## Module Map

All modules reside under `Papers/arxiv_2405_15532/`:

| Module | Sections / Results |
| :--- | :--- |
| `Model.lean` | Sections 2 & 4, Table 3: `EpidemicRates`, `schrReaction`, next-generation matrices, `basicReproductionNumber`, `drugFreeEquilibrium`, `endemicEquilibrium`, equilibrium classification |
| `Trajectory.lean` | Section 2: canonical `Wkp`/`W1p`/`BochnerW1p` Neumann diffusion operators, `IsStrongReactionDiffusionSolution`, `IsGlobalStrongReactionDiffusionSolution`, `(L²(𝒰))^m` stability predicates |
| `ExtendedModel.lean` | Section 7 & Table 4: `ExtEpidemicRates`, `extSchrReaction`, exact `extBasicReproductionNumber` vs displayed `extPaperR0`, `extDrugFreeEquilibrium`, `extEndemicEquilibrium`, `extGapCounterexampleRates` |
| `ParabolicElliptic.lean` | 2D Sobolev embeddings `H² ↪ L^∞`, `H¹ ↪ L⁴`, trilinear `L² × H¹ × H¹`, Poincaré–Wirtinger, Green's identity, homogeneous Neumann `H²` elliptic lift |
| `ParabolicBridge.lean` | Bidirectional equivalence between strong reaction-diffusion and linear Neumann parabolic solutions, spatially homogeneous ODE lift |
| `ParabolicSystem.lean` | Globally Lipschitz `m`-compartment parabolic contraction solver |
| `ParabolicComparison.lean` | One-sided Lipschitz Barbălat lemma, time-shift and exponential integrating-factor rescaling, parabolic super-/subsolution comparison principles |
| `ParabolicLyapunov.lean` | Damped linear `L²` parabolic decay and Bochner–Sobolev Volterra dissipation identity |
| `ParabolicDissipation.lean` | Shared constant/time-shift linearity, polarized `L²` energy identity, spatial integral balance, exit-time trapping, improper `Ici` integrability, Lipschitz integral-averaging Barbălat lemma, Neumann heat-kernel positivity mixing (`exists_pos_lower_shift_of_ne_ae_zero`) |
| `VolterraAveraging.lean` | Shared Volterra forcing integrability, `Lp` quotient continuity for Fisher-information terms, sliding-window one-sided upper Lipschitz Barbălat lemma |
| `ParabolicUniqueness.lean` | Unconditional finite-horizon and global uniqueness for 2D quadratic-Lipschitz systems |
| `ParabolicInvariants.lean` | Clamped contraction invariants, Stampacchia non-negativity, `L^∞` mass-dissipation and exponential lower bounds |
| `WellPosedness.lean` | Section 3, Theorems 1 & 2: finite-horizon/global existence, uniqueness, non-negativity, `L^∞` bounds, parabolic energy identity and 4-norm finiteness (`m = 4`) |
| `ExtendedWellPosedness.lean` | Section 7.1, Theorem 5: global well-posedness, `L^∞` regularity, and strict positivity (`m = 6`) |
| `SpectralLinearization.lean` | Section 5, eqs. `(5.1)`–`(5.3)`: Jacobian linearization, Neumann mode characteristic equations, Routh–Hurwitz criteria, Bartels–Stewart `2 × 2` SPD Lyapunov matrix |
| `ExtendedLyapunov.lean` | Section 7.2: extended equilibrium classification, Section 7.2.1 linear drug-free Lyapunov functional and sharp `R₀_ext < 1` equivalence, Section 7.2.2 Volterra and `(H, U_h)` dissipation identities, unweighted quadratic `F̂` sign-indefiniteness counterexample |
| `HomogeneousODE.lean` | Positive spatially homogeneous ODE solver and `(L²(𝒰))^m` instability / GAS refutation toolkit |
| `InstabilityCounterexamples.lean` | Supercritical `E_f` instability (`m = 4, 6`), `C⁰ = 0` endemic GAS boundary refutations, `extGapCounterexampleRates` PDE counterexample, Table 4 strict-increase witness for `∫_𝒰 F̂` |
| `LocalStability.lean` | Section 5, Theorem 3 (Part A): subcritical `(L²(𝒰))⁴` Lyapunov and local asymptotic stability of `E_f` (`R₀ < 1`) |
| `EndemicLocalStability.lean` | Section 5, Theorem 3 (Part B & dichotomy): supercritical `(L²(𝒰))⁴` Lyapunov and local asymptotic stability of `E*` (`R₀ > 1`), `schr_local_stability_theorem` |
| `GlobalStability.lean` | Section 6, Theorem 4: global asymptotic stability of `E_f` (`R₀ < 1`), endemic global asymptotic stability of `E*` (`R₀ > 1`, `C⁰ ≠ 0` a.e.), `schr_global_stability_theorem` |
| `ExtendedDrugFreeAttractivity.lean` | Section 7.2.1: global `(L²(𝒰))⁶` attractivity of `extDrugFreeEquilibrium` when `R₀_ext < 1` |
| `ExtendedDrugFreeStability.lean` | Section 7.2.1: Lyapunov, local, and global asymptotic stability of `extDrugFreeEquilibrium` when `R₀_ext < 1`, and threshold dichotomy `ext_drugFree_stability_theorem` |
| `ExtendedEndemicLocal.lean` | Section 7.2.2: supercritical `(L²(𝒰))⁶` Lyapunov and local asymptotic stability of `extEndemicEquilibrium` via coupled 5-compartment SPD quadratic form `extEndemicQuad5` |
| `ExtendedEndemicGlobal.lean` | Section 7.2.2: supercritical `(L²(𝒰))⁶` endemic global asymptotic stability of `extEndemicEquilibrium` (`C⁰ ≠ 0` a.e.) via Neumann heat-kernel positivity mixing, coupled `(S, C, U_c)` Volterra and `(H, U_h)` weighted quadratic dissipation, `ext_endemic_stability_theorem` |
| `Benchmarks.lean` | Section 8, Tables 3 & 4: joint non-vacuity and concrete global strong trajectory convergence on the planar unit disk `unitBall2D = B₁(0) ⊂ ℝ²` |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled source
`paper.tex` (`arXiv:2405.15532v1`, Achraf Zinihi, Moulay Rchid Sidi
Ammi, Matthias Ehrhardt, Ahmed Bachir, *Dynamical Analysis of a Cocaine-Heroin Epidemiological Model
with Spatial Distributions*, DOI `10.1186/s13662-025-03924-w`) under the paper's standing
assumptions, together with Lean 4 counterexamples and repaired theorems in
`Papers/arxiv_2405_15532/`.

### 1. Endemic Global Asymptotic Stability Boundary (`C⁰ = 0`)

- **Compiled location**: `paper.tex`, Section 6 (Theorem 4, lines 715–717) and Section 7.2.2
  (lines 955–1014).
- **Statement in source**: When $\mathcal{R}_0 > 1$, the endemic equilibrium $E^*$ is stated to be
  globally asymptotically stable without excluding the drug-free boundary $C^0 = 0$.
- **Discrepancy**: For any positive rate parameters with $\mathcal{R}_0 > 1$ (in either the
  4-compartment or 6-compartment system), the spatially homogeneous drug-free equilibrium $E_f$
  (where $C^0 \equiv 0$) is a non-negative, Neumann-compatible $(H^2(\mathcal{U}))^m$ stationary
  strong solution that remains at strictly positive $L^2(\mathcal{U})$ distance from $E^*$ for all
  $t \ge 0$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2405_15532.not_isGloballyAsymptoticallyStableL2_endemic_of_one_lt`
    (`InstabilityCounterexamples.lean`)
  - `Papers.arxiv_2405_15532.not_isGloballyAsymptoticallyStableL2_extEndemic_of_one_lt`
    (`InstabilityCounterexamples.lean`)
- **Repaired theorems**:
  - `Papers.arxiv_2405_15532.isEndemicGloballyAsymptoticallyStableL2_endemic_of_one_lt`
    (`GlobalStability.lean`)
  - `Papers.arxiv_2405_15532.isEndemicGloballyAsymptoticallyStableL2_extEndemic_of_one_lt`
    (`ExtendedEndemicGlobal.lean`)
  Both establish global asymptotic stability of $E^*$ in $(L^2(\mathcal{U}))^m$ over all
  non-negative $(H^2(\mathcal{U}))^m$ initial data with non-vanishing active cocaine compartment
  ($\neg(C^0 = 0\text{ a.e. on }\mathcal{U})$), proved via Neumann heat-kernel positivity mixing
  (`exists_pos_lower_shift_of_ne_ae_zero`) after a positive waiting time.

### 2. Extended Model Basic Reproduction Number Formula

- **Compiled location**: `paper.tex`, Section 7.2 (lines 868–871).
- **Statement in source**: The extended next-generation formula
  $\mathcal{R}_0 = \mathrm{tr}(-\tilde{T}(E_f)\tilde{K}^{-1})$ is evaluated on line 870 as
  $\frac{\beta \Lambda}{\eta_1 (\eta_2 + \sigma + \gamma_1 + \mu_1)}$.
- **Discrepancy**: Because treated cocaine users relapse to $C$ at rate $\mu_2 > 0$, the $(C, U_c)$
  submatrix of $\tilde{K}$ is non-triangular, so the exact next-generation trace is
  $$\mathcal{R}_{0,\mathrm{ext}} = \mathrm{tr}(-\tilde{T}(E_f)\tilde{K}^{-1})
    = \frac{\beta \Lambda (\mu_2 + \eta_5 + \gamma_3)}{\eta_1 \bigl((\eta_2 + \sigma + \gamma_1 + \mu_1)(\mu_2 + \eta_5 + \gamma_3) - \mu_1 \mu_2\bigr)},$$
  which strictly exceeds the displayed expression for all positive parameters (note that the formula
  for $S^*$ on line 879 matches $\Lambda / (\eta_1 \mathcal{R}_{0,\mathrm{ext}})$). When the
  displayed expression is below $1$ while $\mathcal{R}_{0,\mathrm{ext}} > 1$, the drug-free
  equilibrium $E_f$ is nonlinearly unstable in $(L^2(\mathcal{U}))^6$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2405_15532.trace_neg_extSchrTransmission_mul_inv` and
    `Papers.arxiv_2405_15532.trace_neg_extSchrTransmission_mul_inv_ne_extPaperR0`
    (`ExtendedModel.lean`)
  - `Papers.arxiv_2405_15532.extGapCounterexampleRates_values` (`ExtendedModel.lean`) and
    `Papers.arxiv_2405_15532.extGapCounterexampleRates_counterexample`
    (`InstabilityCounterexamples.lean`), where the displayed formula equals $43/52 < 1$ while
    $\mathcal{R}_{0,\mathrm{ext}} = 129/56 > 1$ and $E_f$ is neither Lyapunov stable nor globally
    asymptotically stable in $(L^2(\mathcal{U}))^6$.
- **Repaired theorems**: `extBasicReproductionNumber` (`ExtendedModel.lean`),
  `exists_pos_extDrugFreeLyapunov_weights_iff` (`ExtendedLyapunov.lean`),
  `ext_drugFree_stability_theorem` (`ExtendedDrugFreeStability.lean`), and
  `ext_endemic_stability_theorem` (`ExtendedEndemicGlobal.lean`).

### 3. Regrouping of the Extended Drug-Free Lyapunov Derivative

- **Compiled location**: `paper.tex`, Section 7.2.1 (lines 924–929).
- **Statement in source**: Along the linear functional
  $\tilde{F} = C + \alpha_1 U_c + \alpha_2 H + \alpha_3 U_h$, the reaction derivative
  $\nabla \tilde{F} \cdot \tilde{\xi}$ is regrouped without the $+\alpha_1 \mu_1 C$ entry term,
  with $\sigma C$ in place of $\alpha_2 \sigma C$, and with
  $(-\alpha_2(\eta_3 + \gamma_2) + \alpha_2 \kappa_2)C$ in place of
  $-(\alpha_2(\eta_3 + \gamma_2 + \kappa_1) - \alpha_3 \kappa_1)H$.
- **Discrepancy**: Because the $+\alpha_1 \mu_1 C$ feedback term is omitted in lines 924–929, the
  resulting weight inequalities would correspond to the truncated expression `extPaperR0 < 1`
  rather than the true threshold $\mathcal{R}_{0,\mathrm{ext}} < 1$.
- **Formalized analysis and repair**:
  - `Papers.arxiv_2405_15532.extDrugFreeLyapunov_deriv_eq`,
    `Papers.arxiv_2405_15532.not_exists_pos_extDrugFreeLyapunov_weights_of_one_le`,
    `Papers.arxiv_2405_15532.exists_pos_extDrugFreeLyapunov_weights_of_lt_one`, and
    `Papers.arxiv_2405_15532.exists_pos_extDrugFreeLyapunov_weights_iff`
    (`ExtendedLyapunov.lean`) establish the exact algebraic identity and prove that positive
    dissipative weights exist on $\{y \ge 0 \mid S \le \Lambda/\eta_1\}$ if and only if
    $\mathcal{R}_{0,\mathrm{ext}} < 1$.
  - `Papers.arxiv_2405_15532.isGloballyAsymptoticallyStableL2_extDrugFree_of_lt_one`
    (`ExtendedDrugFreeStability.lean`) proves global asymptotic stability of $E_f$ in
    $(L^2(\mathcal{U}))^6$ whenever $\mathcal{R}_{0,\mathrm{ext}} < 1$.

### 4. Non-Dissipativity of the Unweighted Quadratic Functional $\hat{F}$ in Section 7.2.2

- **Compiled location**: `paper.tex`, Section 7.2.2 (lines 955–1014).
- **Statement in source**: Global stability of the extended endemic equilibrium $E^*$ when
  $\mathcal{R}_0 > 1$ is argued via the unweighted 5-compartment quadratic sum
  $\hat{F}(y) = (S - S^*)^2 + (C - C^*)^2 + (U_c - U_c^*)^2 + (H - H^*)^2 + (U_h - U_h^*)^2$ by
  claiming $\frac{d}{dt}\int_{\mathcal{U}} \hat{F} \le 0$.
- **Discrepancy**: The unweighted quadratic functional $\hat{F}$ is not dissipative on the positive
  invariant region $\{y > 0 \mid S \le \Lambda / \eta_1\}$, even on the paper's own Table 4 endemic
  parameter set (`table4EndemicRates`), because cross-terms in $(S - S^*)(C - C^*)$ and
  $(H - H^*)(C - C^*)$ can overwhelm the diagonal damping.
- **Formalized counterexamples**:
  - `Papers.arxiv_2405_15532.exists_pos_extPaperQuadLyapunovDeriv_pos_le_carrying`
    (`ExtendedLyapunov.lean`), exhibiting a strictly positive state with $S \le \Lambda/\eta_1$ on
    `table4EndemicRates` at which $\nabla \hat{F} \cdot \tilde{\xi} > 0$.
  - `Papers.arxiv_2405_15532.exists_globalStrongExtSCHR_paperQuadFunctional_increasing`
    (`InstabilityCounterexamples.lean`), constructing a strictly positive, Neumann-compatible
    $(H^2(\mathcal{U}))^6$ initial datum with $S^0 \le \Lambda/\eta_1$ a.e. on any smooth connected
    planar domain $\mathcal{U}$ whose global strong PDE solution strictly increases
    $\int_{\mathcal{U}} \hat{F}$ over $(0, \tau)$.
- **Repaired proofs**:
  - Local Lyapunov and asymptotic stability of $E^*$ in $(L^2(\mathcal{U}))^6$ via the coupled
    5-compartment SPD quadratic Lyapunov form `extEndemicQuad5`
    (`ExtendedEndemicLocal.lean`: `isLyapunovStableL2_extEndemic_of_one_lt`,
    `isLocallyAsymptoticallyStableL2_extEndemic_of_one_lt`).
  - Endemic global asymptotic stability of $E^*$ in $(L^2(\mathcal{U}))^6$ via the coupled
    $(S, C, U_c)$ Volterra functional `extVolterraCocaine_deriv_eq` and weighted $(H, U_h)$
    quadratic form `extHeroinQuad_deriv_eq`
    (`ExtendedLyapunov.lean`, `ExtendedEndemicGlobal.lean`:
    `isEndemicGloballyAsymptoticallyStableL2_extEndemic_of_one_lt`).

### 5. Factor of 2 in Theorem 2 Gradient Dissipation Proof

- **Compiled location**: `paper.tex`, Section 3 (Theorem 2 proof, lines 498–510).
- **Statement in source**: When squaring the first PDE of `(2.4)` in the proof of Theorem 2,
  lines 500–501 integrate $\int_0^t \int_{\mathcal{U}} \partial_\tau \psi_1 \Delta \psi_1 \,d\tau\,dx$
  by parts without the factor $1/2$, displaying $2 d \int_{\mathcal{U}} (|\nabla \psi_1|^2 -
  |\nabla \psi_1^0|^2)\,dx$ on lines 508–509 instead of
  $d \int_{\mathcal{U}} (|\nabla \psi_1|^2 - |\nabla \psi_1^0|^2)\,dx$.
- **Formalization**: `Papers.arxiv_2405_15532.schr_strongSolution_parabolic_bounds`
  (`WellPosedness.lean`) formalizes the exact energy identity with diffusion coefficient `r.d`
  (equivalently `2 * r.d` on the gradient terms when divided without the `1 / 2` factor on
  time-derivative and Laplacian terms), alongside the four-norm finiteness of Theorem 2.
