# Travelling Waves in a Minimal Go-or-Grow Model of Cell Invasion (`arXiv:2404.11251`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carles Falcó, Rebecca M. Crossley, and Ruth E. Baker, *Travelling waves in a minimal go-or-grow model of cell invasion*, proved **under standard Lean axioms** (`[propext, Classical.choice, Quot.sound]`, with no custom axioms or `sorry`).

## Source & Attribution

- **Title**: *Travelling waves in a minimal go-or-grow model of cell invasion*
- **Author(s)**: Carles Falcó, Rebecca M. Crossley, Ruth E. Baker
- **Copyright**: Copyright © 2024 Carles Falcó, Rebecca M. Crossley, Ruth E. Baker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11251 (`arXiv:2404.11251v1`); arXiv math.AP (2024), staged publication date 2024-04-17
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Boundaries

This formalization covers all analytical results in Sections 1–3 of `main.tex` (`arXiv:2404.11251`), together with exact analytical characterizations of the concrete benchmark switching functions appearing in Figures 1 and 2:

- **Formalized under standard Lean axioms**:
  - The full two-population reaction-diffusion PDE system on $\mathbb{R}^d \times [0, \infty)$, total-density cancellation PDE, spatial Euclidean symmetries, time-shift invariance, standard monotonicity hypotheses on $\Gamma_1, \Gamma_2$, benchmark switching families, and uniform steady-state/logistic PDE solutions.
  - The formal fast phenotypic switching scaling $\Gamma_i(\rho) = \tilde{\Gamma}_i(\rho)/\varepsilon$, quasi-steady equilibrium fractions and $O(\varepsilon)$ convergence of the switching balance residual, effective diffusivity $D(\rho)$ and proliferation rate $r(\rho)$, divergence-form Laplacian identity, sign/monotonicity theorems ($D \ge 0$, $r' \le 0$) with explicit sharpness counterexamples, low-density degenerate diffusion asymptotics ($D(0)=0$, $D'(0)=2\Gamma_2'(0)/\Gamma_1(0)$, quadratic error, and $D(\rho) = O(\rho^2)$ for Hill switching), and the constant-switching Fisher–KPP reduction including the full existence-and-nonexistence threshold $c \ge 2\sqrt{\theta(1-\theta)}$ and universal bound $\le 1$.
  - The linearized travelling-wave ODE around $(0, 0)$, exponential ansatz matrix determinant, dispersion relation $c(\sigma)$, $c(1) = 1$, exact slope $c'(1) = (\gamma_2 - \gamma_1)/(\gamma_1 + \gamma_2)$, global minimum speed $c_{\min} \le 1$, minimizer classification ($\sigma^* > 1$ for $\gamma_1 > \gamma_2$, $\sigma^* = 1$ for $\gamma_1 = \gamma_2$, $\sigma^* < 1$ for $\gamma_1 < \gamma_2$), explicit $\gamma_2 = 0$ and $\gamma_1 = 0$ minimum speeds, and $\varepsilon \to 0^+$ convergence to the Fisher–KPP dispersion relation.
  - The nonlinear travelling-wave ODE system, planar wave equivalence with the PDE system, mean-value-theorem derivation of the exact integral wave-speed identity $c = \int_{\mathbb{R}} U_2(1 - U)\,\mathrm{d}z$, steady-state classification on $[0, 1]^2$ for both interior coexistence and boundary ($\Gamma_1(u^*) = 0$) regimes, and an explicit non-constant logistic connecting front when $\Gamma_2 \equiv 0$.
  - Complete decaying-solution classification of the linearized $\gamma_2 = 0$ system across all speed regimes (including the resonant mode $z e^{-z/c}$ at $c = c_{\min}$ and homogeneous mode $B e^{-z/c}$), linear unattainability and subcritical obstruction $c > c_{\min}$ whenever $U_1 \not\equiv 0$ (plus the $U_1 \equiv 0$ boundary family and sharpness at $\gamma_1 = 0$ and $\gamma_1, \gamma_2 > 0$), nonlinear leading-front linearization residuals, and eventual vanishing when $c = 0$.
- **Explicitly out of scope (matching Section 4 of the preprint)**:
  - The paper's Discussion (Section 4) notes that rigorous global proofs of the conjectural nonlinear speed bounds $c_{\min} \le c \le 1$ and the limit $c \to 1$ under large nonlinear switching rates remain open problems; these conjectures are not formalized. Numerical PDE discretizations and plots in Figures 1 and 2 are not formalized, while all exact equilibria, dispersion thresholds, and switching-function properties for those benchmark parameter sets are proved analytically.

## Section-to-Module Mapping

| Source section | Lean module | Key formalized declarations |
| :--- | :--- | :--- |
| Section 2 (`sec:model`), Eqs. (1)–(2), Fig. 1/2 switching rates | [`Model.lean`](Papers/arxiv_2404_11251/Model.lean) | `IsGoOrGrowSol`, `IsGoOrGrowSol.totalDensity_pde`, `IsMonotoneSwitching`, `constSwitching`, `linearSwitching`, `oneSubSwitching`, `hillDecSwitching`, `hillIncSwitching`, `isGoOrGrowSol_steady_of_pos`, `isGoOrGrowSol_steady_boundary`, `isGoOrGrowSol_logistic_inv_one_add_exp` |
| Section 2.1, Eqs. (3)–(5) | [`FastLimit.lean`](Papers/arxiv_2404_11251/FastLimit.lean) | `fastFrac₁`, `fastFrac₂`, `quasiSteady₁`, `quasiSteady₂`, `IsGoOrGrowSol.fastSwitching_balance_residual`, `tendsto_sub_quasiSteady_fast_limit`, `effectiveDiffusivity`, `effectiveProliferation`, `laplacian_quasiSteady₁_eq_spatialDiv`, `IsFastLimitSol`, `IsMonotoneSwitching.effectiveDiffusivity_nonneg`, `IsMonotoneSwitching.deriv_effectiveProliferation_nonpos`, `hasDerivAt_effectiveDiffusivity_zero`, `effectiveDiffusivity_isBigO_sq`, `IsFKPPDiffSol`, `IsFKPPDiffTravelingFront`, `exists_isFKPPDiffTravelingFront_iff`, `fkppDiffMinSpeed_le_one` |
| Sections 3.1–3.2, Eqs. (7)–(9) | [`Dispersion.lean`](Papers/arxiv_2404_11251/Dispersion.lean) | `IsLinearTW`, `dispMatrix`, `exp_ansatz_isLinearTW_iff`, `det_dispMatrix_eq_zero_iff`, `dispSpeed`, `hasDerivAt_dispSpeed_at_one`, `dispMinSpeed`, `dispMinSpeed_lt_one_iff`, `exists_dispSpeed_minimizer`, `dispMinSpeed_gamma2_zero`, `dispMinSpeed_gamma1_zero_of_le_one`, `dispMinSpeed_gamma1_zero_of_ge_one`, `tendsto_dispSpeed_fast_limit`, `not_attained_gamma1_zero`, `fkppMinSpeed_lt_dispMinSpeed_half_one` |
| Section 3, Eq. (6), Fig. 1 steady states, Fig. 2 speed integral | [`TravelingWave.lean`](Papers/arxiv_2404_11251/TravelingWave.lean) | `IsGoOrGrowTW`, `IsGoOrGrowFront`, `IsGoOrGrowConnectingFront`, `planarWave`, `isGoOrGrowSol_planarWave_iff`, `IsGoOrGrowTW.speed_mul_sub_eq_integral`, `IsGoOrGrowConnectingFront.speed_eq_integral`, `isGoOrGrowSteadyState_trichotomy`, `isGoOrGrowSteadyState_iff_of_pos`, `isGoOrGrowConnectingFront_logistic` |
| Section 3.3 | [`Unattainability.lean`](Papers/arxiv_2404_11251/Unattainability.lean) | `linearDecayRate`, `linearPosRoot`, `c_mul_linearDecayRate_sub_one_pos_iff`, `isLinearTW_gamma2_zero_decaying_iff_of_ne`, `isLinearTW_gamma2_zero_decaying_iff_at_minSpeed`, `dispMinSpeed_lt_of_isLinearTW_gamma2_zero_nonneg_real`, `not_exists_nonneg_decaying_isLinearTW_gamma2_zero_at_minSpeed`, `exists_pos_decaying_isLinearTW_minSpeed_of_pos`, `IsGoOrGrowFront.linearization_isBigO_sq_one_gamma2_zero`, `IsGoOrGrowFront.eventually_zero_of_speed_zero` |
| Figures 1–2 benchmark synthesis | [`Witnesses.lean`](Papers/arxiv_2404_11251/Witnesses.lean) | `benchmarkA_const_half_one_witness`, `benchmarkB_const_linear_witness`, `benchmarkC_oneSub_linear_witness`, `benchmarkD_hill_witness`, `logistic_benchmark_witness`, `balanced_critical_speed_witness`, `benchmarkA_fast_scaling_witness`, `positive_dim_planar_wave_witness` |
| Umbrella re-export | [`../arxiv-2404.11251.lean`](Papers/arxiv_2404_11251/) | `Papers.arxiv_2404_11251` |

## Reused Fisher–KPP Traveling-Wave Infrastructure

The constant-switching reduction in `FastLimit.lean` builds on the generalized Fisher–KPP traveling-front speed-threshold theorem `(∃ φ, IsTravelingFront f c φ) ↔ kppMinimalSpeed f ≤ c` proved in [`PaperLib/Analysis/PDE/FisherKPP/GeneralSpeed.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/FisherKPP/GeneralSpeed.lean).

## Formalization Notes

See [Formalization Notes](#formalization-notes) for three localized statement clarifications and counterexamples.

### Statement Clarifications and Formalization Notes (`arXiv:2404.11251`)

This file records localized statement discrepancies identified when translating the compiled source `main.tex` (`arXiv:2404.11251`, 2024-04-17) into Lean 4, together with explicit compiling counterexamples and repaired statements satisfying the paper's standing assumptions.

### 1. Hypotheses required for $D(\rho) \ge 0$ and $r'(\rho) \le 0$ (Section 2.1, line 123)

- **Compiled source location**: `main.tex`, Section 2.1, lines 120–124 (`arXiv:2404.11251`).
- **Discrepancy**: Line 123 states that assuming $\Gamma_1$ is a non-increasing function of total cell density is sufficient to conclude both $D(\rho) \ge 0$ for all $\rho \ge 0$ and $r'(\rho) \le 0$.
  1. Non-increasing $\Gamma_1$ alone does not prevent $D(\rho) < 0$ when $\Gamma_2$ decreases: for constant (hence non-increasing) $\Gamma_1(\rho) = 1$ and smooth positive decreasing $\Gamma_2(\rho) = (1 + \rho^2)^{-1}$, one obtains $D(2) = -1/18 < 0$. Notice line 98 introduces the paper's biological assumption that $\Gamma_1$ is non-increasing *and* $\Gamma_2$ is non-decreasing; adding the monotonicity assumption on $\Gamma_2$ restores $D(\rho) \ge 0$ for all $\rho \ge 0$.
  2. Even when both $\Gamma_1$ is non-increasing and $\Gamma_2$ is non-decreasing (with $\Gamma_1, \Gamma_2 \ge 0$ on $[0, \infty)$), the proliferation rate $r(\rho) = \Gamma_1(\rho)(1 - \rho)/(\Gamma_1(\rho) + \Gamma_2(\rho))$ can have $r'(\rho) > 0$ once $\rho > 1$ (since $\Gamma_1(\rho)/(\Gamma_1(\rho) + \Gamma_2(\rho))$ decreases in $\rho$, multiplying a negative factor $1 - \rho$). For example, taking $\Gamma_1(\rho) = (1 + \rho^2)^{-1}$ and $\Gamma_2(\rho) = 10$ gives $r'(3) = 19/10201 > 0$. Restricting to the biological carrying-capacity range $\rho \in [0, 1]$ restores $r'(\rho) \le 0$ (and `AntitoneOn r (Icc 0 1)` without requiring differentiability).
- **Lean counterexamples**:
  - `Papers.arxiv_2404_11251.sharpness_effectiveDiffusivity_neg_of_decreasing_gamma2` in [`FastLimit.lean`](Papers/arxiv_2404_11251/FastLimit.lean)
  - `Papers.arxiv_2404_11251.sharpness_deriv_effectiveProliferation_pos_of_gt_one` in [`FastLimit.lean`](Papers/arxiv_2404_11251/FastLimit.lean)
- **Repaired statements**:
  - `Papers.arxiv_2404_11251.IsMonotoneSwitching.effectiveDiffusivity_nonneg` (`MonotoneOn Γ₂ (Ici 0)` via `IsMonotoneSwitching`)
  - `Papers.arxiv_2404_11251.antitoneOn_effectiveProliferation_Icc` and `Papers.arxiv_2404_11251.IsMonotoneSwitching.deriv_effectiveProliferation_nonpos` (on `ρ ∈ Icc 0 1`)

### 2. Non-attainment of $\sigma^* \in (0, 1)$ on the boundary $\gamma_1 = 0$, $\gamma_2 \ge 1$ (Section 3.1, line 208)

- **Compiled source location**: `main.tex`, Section 3.1, line 208, and Section 3.2, lines 229–236 (`arXiv:2404.11251`).
- **Discrepancy**: Line 208 states that for $\gamma_1 < \gamma_2$ there exists a positive minimizer $\sigma^* < 1$ attaining $c_{\min} = c(\sigma^*) < 1$. When $\gamma_1 = 0$ and $\gamma_2 \ge 1$ (satisfying $0 \le \gamma_1 < \gamma_2$), Section 3.2 notes $c_{\min} = 0$ while the dispersion branch simplifies to $c(\sigma) = \sigma > 0$ for every $\sigma > 0$. Thus $c_{\min} = 0 < 1$ is only approached as $\sigma \to 0^+$, and no $\sigma^* > 0$ attains $c(\sigma^*) = c_{\min}$. Adding $0 < \gamma_1 \lor \gamma_2 < 1$ guarantees attainment at a positive $\sigma^* \in (0, 1)$.
- **Lean counterexample**:
  - `Papers.arxiv_2404_11251.not_attained_gamma1_zero` in [`Dispersion.lean`](Papers/arxiv_2404_11251/Dispersion.lean)
- **Repaired statements**:
  - `Papers.arxiv_2404_11251.exists_dispSpeed_minimizer` and `Papers.arxiv_2404_11251.exists_dispSpeed_minimizer_lt_one_of_lt` (with explicit hypothesis `0 < γ₁ ∨ γ₂ < 1`)

### 3. Comparison of $c_{\min}$ with the single-population Fisher–KPP wave speed (Section 3.1, line 209)

- **Compiled source location**: `main.tex`, Section 2.1, line 134, and Section 3.1, line 209 (`arXiv:2404.11251`).
- **Discrepancy**: Line 209 writes that the minimum wave speed $c_{\min}(\gamma_1, \gamma_2)$ of the two-population system is "at most, the minimum travelling wave speed corresponding to the FKPP model, Eq. (5)". As clarified in Section 2.1 (line 134, "We note that $c_{\min} \le 1$ for $\theta \in (0, 1)$, which we use as a reference to compare with the speed of propagation..."), this upper bound holds against the universal Fisher–KPP reference speed $1 = \sup_{\theta \in (0, 1)} 2\sqrt{\theta(1 - \theta)}$. If instead compared directly against the matched fast-limit Eq. (5) speed $2\sqrt{\theta(1 - \theta)}$ at $\theta = \gamma_2/(\gamma_1 + \gamma_2)$ for finite switching rates, $c_{\min}(\gamma_1, \gamma_2)$ can strictly exceed $2\sqrt{\theta(1 - \theta)}$: for $\gamma_1 = 1/2$, $\gamma_2 = 1$ ($\theta = 2/3$), $2\sqrt{\theta(1 - \theta)} = 2\sqrt{2}/3 < 19/20 \le c_{\min}(1/2, 1)$, while $c_{\min}(\gamma_1/\varepsilon, \gamma_2/\varepsilon)$ approaches $2\sqrt{\theta(1 - \theta)}$ in the $\varepsilon \to 0^+$ limit.
- **Lean counterexample**:
  - `Papers.arxiv_2404_11251.fkppMinSpeed_lt_dispMinSpeed_half_one` in [`Dispersion.lean`](Papers/arxiv_2404_11251/Dispersion.lean)
- **Repaired statements**:
  - `Papers.arxiv_2404_11251.dispMinSpeed_le_one` (`dispMinSpeed γ₁ γ₂ ≤ 1`) and `Papers.arxiv_2404_11251.dispMinSpeed_fast_limit_bound` ($\varepsilon \to 0^+$ limit to $2\sqrt{\theta(1 - \theta)}$)
