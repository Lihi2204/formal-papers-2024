# Normalizing Flow Regularization for Photoacoustic Tomography (`arXiv:2409.16564`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Chao Wang and Alexandre H. Thiery's *Normalizing flow regularization for
photoacoustic tomography* (*Inverse Problems*, 2024; `arXiv:2409.16564`,
DOI `10.1088/1361-6420/ad7d30`), based on the compiled LaTeX source
`glow_3rd_clean.tex` and metadata in
[formalization.yaml](formalization.yaml).

## Source & Attribution

- **Title**: *Normalizing flow regularization for photoacoustic tomography*
- **Author(s)**: Chao Wang, Alexandre H. Thiery
- **Copyright**: Copyright © 2024 Chao Wang, Alexandre H. Thiery (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16564 (`arXiv:2409.16564v1`); DOI: https://doi.org/10.1088/1361-6420/ad7d30; *Inverse Problems*, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All formal definitions, variational formulations, normalizing-flow
  pushforward measure and change-of-variables expectation identities, composite log-determinant
  chain rules, Glow regularity and Fréchet Jacobian calculations, well-posedness results
  (existence, stability, universal subsequence convergence), parameter-selection analysis
  (admissibility, monotonicity, bracketing, argmin stability, consistency existence), adaptive
  closed-interval and coupled incremental-gradient algorithm properties (`alg:1`), 3D patch
  operators and coercive patch-regularized minimizer existence, Gaussian measurement noise density,
  and image-quality metrics (`RRA`, `PSNR`, `SSIM`, and unbiased optimal affine scaling) from
  Sections 2–5 of `glow_3rd_clean.tex` are formalized.
- **Empirical exclusions**: Numerical simulations, ELCAP lung-CT data preprocessing, TorchIO
  augmentations, neural-network training runs, and empirical benchmark tables in Section 5 are
  experimental observations rather than formal mathematical theorems and are out of scope; their
  underlying mathematical definitions and analytic properties (`patchRegObj`, `IsAffineScaledRecon`,
  `rra`, `psnr`, `ssim`, and the isotropic Gaussian noise law `eq:4.1`) are proved.

## Section-to-Module Map

| Source section / labels | Module | Contents |
| :--- | :--- | :--- |
| `sec:PAT.IP`, `sec:NF` | [WaveAndMapDefs.lean](Papers/arxiv_2409_16564/WaveAndMapDefs.lean) | Kirchhoff wave operator, Bayesian posterior/MAP and Tikhonov objectives, normalizing flows |
| `sec:glow` (`eq:step-flow`) | [GlowLayers.lean](Papers/arxiv_2409_16564/GlowLayers.lean) | Glow channel splitting, ActNorm, invertible 1x1 convolution, three-layer ReLU coupling networks |
| `sec:glow` (`eq:NF-consist-of`, `eq:step-flow`) | [GlowModel.lean](Papers/arxiv_2409_16564/GlowModel.lean) | Glow affine coupling, flow steps, composed Glow flows, regularizer continuity, concrete coercive/non-coercive witnesses |
| `sec:3.3`, `sec:4`, `sec:5` | [SelectionAndMetricDefs.lean](Papers/arxiv_2409_16564/SelectionAndMetricDefs.lean) | Admissibility and noise-assumption predicates, adaptive interval state, incremental gradient descent, 3D patches, evaluation metrics |
| `sec:PAT.IP`, `sec:NF` (`eq:wave`, `glow_3rd_clean.tex:291`, `eq.post`, `eq.MAP`, `eq.pi.theta`, `eq.chain.rule`, `eq.fitting.flow`, `eq:objective`) | [WaveAndFlow.lean](Papers/arxiv_2409_16564/WaveAndFlow.lean) | 3D wave Cauchy problem, Kirchhoff arrival/departure support and derivative formulas, Bayes Gaussian posterior and MAP equivalence, pushforward measure/expectation change-of-variables, chain rule, flow regularizer continuity, MLE equivalence |
| `sec:glow` (`eq:NF-consist-of`, `eq:step-flow`) | [GlowRegularity.lean](Papers/arxiv_2409_16564/GlowRegularity.lean) | Glow inverse homeomorphisms, `C¹` smoothness, and `NormalizingFlow` lift `GlowFlow.toNormalizingFlow` |
| `sec:glow` (`eq:NF-consist-of`, `eq:step-flow`) | [GlowJacobians.lean](Papers/arxiv_2409_16564/GlowJacobians.lean) | Exact Fréchet Jacobian determinants for Glow layers, steps, and flows matching `GlowFlow.logDet` |
| `sec:glow`, `sec:3.2`, `sec:3.3` | [GlowWitnesses.lean](Papers/arxiv_2409_16564/GlowWitnesses.lean) | Coercive, non-coercive, and positively scaled Glow regularizer witness analyses |
| `sec:3.2` (`eq:obj-glow`, `eq:deep-prior-solu`, `the:1`) | [WellPosedness.lean](Papers/arxiv_2409_16564/WellPosedness.lean) | Compact sublevel sets, `sInf` deep-prior characterization and existence, existence/stability/convergence (`thm_1_*`), non-injective projection witness on `GlowFlow.coerciveExample` |
| `sec:3.3` (`def:admissible`, `the:2`, `the:monotonicity-of-R`) | [ParameterAdmissibility.lean](Papers/arxiv_2409_16564/ParameterAdmissibility.lean) | Injectivity equivalence on `(ker F)ᗮ`, regularizer-consistency admissibility (`the_2_*`), monotonicity of `R`, and `λ → 0⁺` / `λ → +∞` limits (`thm_monotonicity_of_R_*`) |
| `sec:3.3` (`as:noise-assumption`, `cor:exist-rx`, `the:continuous-lambda`, `the:exist-rx-lambda`) | [ParameterExistence.lean](Papers/arxiv_2409_16564/ParameterExistence.lean) | Noise assumptions, strict finite-`λ` bracketing, compact argmin upper hemicontinuity, and consistency parameter existence (including compact box `Ω = [0, M]^{D_x}`) |
| `sec:3.3` | [ParameterWitness.lean](Papers/arxiv_2409_16564/ParameterWitness.lean) | Joint intended-domain witness on `posScaledGlowFlow` and `projFstCLM` |
| `sec:3.2`, `sec:3.3` | [FlowRegularization.lean](Papers/arxiv_2409_16564/FlowRegularization.lean) | Continuity-free `NormalizingFlow` and `GlowFlow` specializations of Sections 3.2–3.3 |
| `sec:4.1` (`eq:prior-ref`, `alg:1`, `eq:l0-u0`) | [AdaptiveAlgorithm.lean](Papers/arxiv_2409_16564/AdaptiveAlgorithm.lean) | Empirical prior reference, closed-interval bracket invariants, ratio contraction, and finite-step tolerance termination |
| `sec:4.1`, `sec:4.2` (`alg:1`, `eq:3.9`, `eq:3.10`) | [GradientAndPatches.lean](Papers/arxiv_2409_16564/GradientAndPatches.lean) | Hilbert-space gradient correspondence for `igDescentStep`, coupled `alg1Run` bracket and stopping theorems, geometric bracket scaling, 3D patch contraction, and `patchRegObj` minimizer existence |
| `sec:5` (`eq:4.1`, `eq:4.2`) | [NoiseAndMetrics.lean](Papers/arxiv_2409_16564/NoiseAndMetrics.lean) | Isotropic Gaussian noise density, unbiased optimal affine scaling (`isAffineScaledRecon_iff_starProjection`, `sum_eq_of_isAffineScaledRecon`), and `RRA`/`PSNR`/`SSIM` equivalences |
| `sec:PAT.IP`, `sec:3.2`, `sec:3.3` | [CounterexamplesRegularization.lean](Papers/arxiv_2409_16564/CounterexamplesRegularization.lean) | Counterexamples for Kirchhoff speed factor, negative regularizers and log-densities, non-coercive Glow flows, and objective monotonicity |
| `sec:3.3` (`the:2`) | [CounterexamplesAdmissibility.lean](Papers/arxiv_2409_16564/CounterexamplesAdmissibility.lean) | Counterexamples on genuine `NormalizingFlow` carriers for `the:2` vacuity at `F x* = 0`, non-unique minimizers, and non-coercive accumulation failure |
| `sec:3.3`, `sec:4.1` | [CounterexamplesSelectionAndAlg.lean](Papers/arxiv_2409_16564/CounterexamplesSelectionAndAlg.lean) | Counterexamples on `GlowFlow` and `NormalizingFlow` carriers for boundary equalities in `cor:exist-rx`, discontinuous argmin jumps in `the:continuous-lambda`/`the:exist-rx-lambda`, and step-0 width preservation in Algorithm 1 |
| Umbrella module | [../arxiv-2409.16564.lean](Papers/arxiv_2409_16564/) | Re-exports all 19 modules |

## Formalization Notes

Every compiled-source mathematical discrepancy documented below against
`glow_3rd_clean.tex` is backed by a public counterexample theorem in
[CounterexamplesRegularization.lean](Papers/arxiv_2409_16564/CounterexamplesRegularization.lean),
[CounterexamplesAdmissibility.lean](Papers/arxiv_2409_16564/CounterexamplesAdmissibility.lean),
[CounterexamplesSelectionAndAlg.lean](Papers/arxiv_2409_16564/CounterexamplesSelectionAndAlg.lean), or
[GlowWitnesses.lean](Papers/arxiv_2409_16564/GlowWitnesses.lean) on canonical Euclidean, `NormalizingFlow`, or `GlowFlow`
carriers satisfying the standing assumptions of the paper, paired with the corresponding sharp
repaired theorems in the main modules.

### 1. Extraneous Speed Factor `c₀` in Kirchhoff's Formula (`glow_3rd_clean.tex:291`)

- **Source statement**: `glow_3rd_clean.tex:291` (`sec:PAT.IP`) states
  `p(r, t) = ∂_t { c₀ t · (A p₀)(r, c₀ t) }`.
- **Discrepancy**: Differentiating `s ↦ (c₀ * s) * (A p₀)(r, c₀ * s)` at `t = 0` yields
  `c₀ * p₀(r)` rather than the initial condition `p₀(r)` whenever `c₀ ≠ 1`. The Kirchhoff
  spherical-mean formula omits the leading `c₀` inside the time derivative:
  `p(r, t) = ∂_t { t · (A p₀)(r, c₀ t) }`.
- **Counterexample**: `Papers.arxiv_2409_16564.counterexample_kirchhoff_speed_factor`
  ([CounterexamplesRegularization.lean](Papers/arxiv_2409_16564/CounterexamplesRegularization.lean)), with compactly
  supported `C³` initial pressure `p₀ y = (max (1 - ‖y‖ ^ 2) 0) ^ 4` vanishing outside
  `Ω = ball 0 1` and solving `eq:wave` everywhere, `c₀ = 2`, and `r = 0 ∈ Ω`, gives
  `2 ≠ 1 = p₀ 0` at `t = 0` and `23625 / 32768 ≠ 23625 / 65536` against `kirchhoffPressure` at
  positive time `t = 1 / 8`.
- **Repaired statements**: `Papers.arxiv_2409_16564.deriv_mul_sphericalMean_eq_kirchhoffPressure`
  and `Papers.arxiv_2409_16564.kirchhoffPressure_zero` ([WaveAndFlow.lean](Papers/arxiv_2409_16564/WaveAndFlow.lean)).

### 2. Sign of Normalizing-Flow Regularizers and Log-Densities (`glow_3rd_clean.tex:658`)

- **Source statement**: `glow_3rd_clean.tex:658` (`as:noise-assumption` remark) states that
  `R(x) ≥ 0` holds for every `x ∈ ℝ^{D_x}` and asserts `π_{θ⋆}(x) < 1` so `-log π_{θ⋆}(x) > 0`.
- **Discrepancy**: A continuous probability density `π_{θ⋆}` can exceed `1` on open neighborhoods,
  making `-log π_{θ⋆}(x)` strictly negative; likewise,
  `R(x) = 1/2 ‖N(x)‖² - log |det J_N(x)|` omits the additive constant `(D_x / 2) log(2π)` and can
  be strictly negative even for linear flows.
- **Counterexamples**: `Papers.arxiv_2409_16564.counterexample_scaleShift_neg_regularizer`
  (`c = 2`, `R(0) = -log 2 < 0`) and
  `Papers.arxiv_2409_16564.counterexample_scaleShift_density_gt_one` (`c = 4`, witnessing
  `1 < π_θ(0)`, `-log π_θ(0) < 0`, and `R(0) = -log 4 < 0`) in
  [CounterexamplesRegularization.lean](Papers/arxiv_2409_16564/CounterexamplesRegularization.lean).
- **Repaired statements**: Statements relying on nonnegativity of `R` assume `0 ≤ R` explicitly,
  such as `Papers.arxiv_2409_16564.thm_monotonicity_of_R_step` and
  `Papers.arxiv_2409_16564.thm_monotonicity_of_R_antitone`
  ([ParameterAdmissibility.lean](Papers/arxiv_2409_16564/ParameterAdmissibility.lean)).

### 3. Non-Coercivity of General Glow Regularizers (`glow_3rd_clean.tex:478`, `glow_3rd_clean.tex:491`)

- **Source statement**: `glow_3rd_clean.tex:478` (`the:1`) and `glow_3rd_clean.tex:491` assert that
  the Glow regularizer `R(x) = 1/2 ‖N_{θ⋆}(x)‖² - log |det J_{N_{θ⋆}}(x)|` is continuous and
  automatically satisfies `lim_{‖x‖ → ∞} R(x) = ∞`, deducing existence, stability, and convergence
  without further hypotheses.
- **Discrepancy**: Global continuity holds unconditionally for every `C¹` `NormalizingFlow`
  (`Papers.arxiv_2409_16564.NormalizingFlow.continuous_regularizer` in
  [WaveAndFlow.lean](Papers/arxiv_2409_16564/WaveAndFlow.lean)) and every `GlowFlow` with continuous activation
  (`Papers.arxiv_2409_16564.GlowFlow.continuous_regularizer` and
  `Papers.arxiv_2409_16564.GlowFlow.continuous_regularizer_relu` in
  [GlowModel.lean](Papers/arxiv_2409_16564/GlowModel.lean)), whereas `log |det J_N(x)|` can grow faster than
  `1/2 ‖N(x)‖²`, so a genuine ReLU Glow normalizing flow can fail to be coercive or bounded below,
  causing `tikhonovMapObj` to have no global minimizer for every `λ > 0`.
- **Counterexamples**:
  - `Papers.arxiv_2409_16564.GlowFlow.not_isCoercive_nonCoerciveExample_regularizer` and
    `Papers.arxiv_2409_16564.GlowFlow.not_bddBelow_nonCoerciveExample_regularizer`
    ([GlowWitnesses.lean](Papers/arxiv_2409_16564/GlowWitnesses.lean)) prove that the two-step ReLU Glow flow
    `GlowFlow.nonCoerciveExample` on `ℝ²` diverges to `-∞` along `t ↦ (log t · e^{-t}, t)`.
  - `Papers.arxiv_2409_16564.counterexample_glow_no_minimizer`
    ([CounterexamplesRegularization.lean](Papers/arxiv_2409_16564/CounterexamplesRegularization.lean)) pairs
    `GlowFlow.nonCoerciveExample` with `projFstCLM` and proves `tikhonovMapObj` is unbounded below
    and attains no global minimizer for any `λ > 0` and any `y`.
- **Repaired statements**: `Papers.arxiv_2409_16564.thm_1_existence`,
  `Papers.arxiv_2409_16564.thm_1_stability`, and `Papers.arxiv_2409_16564.thm_1_convergence`
  ([WellPosedness.lean](Papers/arxiv_2409_16564/WellPosedness.lean)) under explicit `Continuous R` and `IsCoercive R`, and
  continuity-free `Papers.arxiv_2409_16564.NormalizingFlow.thm_1_existence`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_1_stability`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_1_convergence`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_1_existence`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_1_stability`, and
  `Papers.arxiv_2409_16564.GlowFlow.thm_1_convergence`
  ([FlowRegularization.lean](Papers/arxiv_2409_16564/FlowRegularization.lean)) assuming only `IsCoercive`.

### 4. Non-Monotonicity of `λ ↦ ℒ(x_λ; λ, y)` Without `R ≥ 0` (`glow_3rd_clean.tex:578`, `glow_3rd_clean.tex:599`)

- **Source statement**: `glow_3rd_clean.tex:578` (`the:monotonicity-of-R`(1)) states that
  `ℒ(x_λ; λ, y)` is monotonically increasing in `λ`, while its proof at `glow_3rd_clean.tex:599`
  uses `R(x_{λ₂}) > 0`.
- **Counterexample**: `Papers.arxiv_2409_16564.counterexample_monotonicity_L_neg_R`
  ([CounterexamplesRegularization.lean](Papers/arxiv_2409_16564/CounterexamplesRegularization.lean)) uses
  `NormalizingFlow.scaleShift` (`c = 2`, bijective `F = id`, `y = 0`) to obtain
  `ℒ(0; 2, 0) < ℒ(0; 1, 0)` where `0` is a global minimizer for both `λ = 1` and `λ = 2`.
- **Repaired statements**: `Papers.arxiv_2409_16564.thm_monotonicity_of_R_step` and
  `Papers.arxiv_2409_16564.thm_monotonicity_of_R_antitone`
  ([ParameterAdmissibility.lean](Papers/arxiv_2409_16564/ParameterAdmissibility.lean)) include `0 ≤ R x₂` (respectively
  `∀ x, 0 ≤ R x`) for objective monotonicity.

### 5. Hypotheses and Quantifiers in Admissibility (`glow_3rd_clean.tex:541`)

- **Source statement**: `glow_3rd_clean.tex:541` (`the:2`) assumes that for any `η` with
  `‖η‖₂ < ‖y‖₂` there exist `λ` and `x_λ^η ∈ argmin_x ℒ(x; λ, y_η)` with `R(x_λ^η) = R(x*)`,
  concludes that the rule is admissible (`def:admissible`, which quantifies over *any* minimizer
  `x_λ^η`), and asserts existence and optimality of accumulation points when `x*` is a deep-prior
  solution.
- **Discrepancies**:
  1. When `y = F x* = 0`, the condition `‖η‖₂ < ‖y‖₂` is vacuous, so `λ(η) = 4` satisfies the
     hypothesis trivially while failing `IsAdmissibleStrategy`.
  2. Even when `y = F x* ≠ 0` and `R` is the regularizer of a continuous, coercive, strictly
     positive `NormalizingFlow`, existence of *some* minimizer `x₁ ∈ argmin ℒ(·; λ, y_η)` with
     `R(x₁) = R(x*)` does not preclude a second global minimizer `x₂` at the same `λ` staying
     bounded away from `x*` in `ker(F)ᗮ`, violating `IsAdmissibleStrategy`.
  3. Without coercivity of `R`, even for a genuine `C¹` normalizing flow satisfying
     `R ≥ log 2 > 0`, `R(x_k) = R(x*)` along `η_k → 0` does not confine `(x_k)` to a compact set
     when `ker(F) ≠ {0}`, so accumulation points need not exist.
- **Counterexamples**:
  - `Papers.arxiv_2409_16564.counterexample_the_2_vacuous_y_zero`
    ([CounterexamplesAdmissibility.lean](Papers/arxiv_2409_16564/CounterexamplesAdmissibility.lean)) uses
    `NormalizingFlow.scaleShift` (`c = 1/2`, bias `![-(1/2)]`, `R(x) = 1/8 (x - 1)² + log 2`) with
    `F = id` and `x* = 0`.
  - `Papers.arxiv_2409_16564.counterexample_the_2_nonunique_admissibility`
    ([CounterexamplesAdmissibility.lean](Papers/arxiv_2409_16564/CounterexamplesAdmissibility.lean)) uses the `C¹`
    normalizing flow `nonuniqueAdmFlow : NormalizingFlow 2`
    (`(x₀, x₁) ↦ (100 x₀, exp(s(x₀)) x₁)`, coercive with `R ≥ 8`) and `projFstCLM` with
    `x* = (1, 0)`.
  - `Papers.arxiv_2409_16564.counterexample_the_2_no_accum_without_coercivity`
    ([CounterexamplesAdmissibility.lean](Papers/arxiv_2409_16564/CounterexamplesAdmissibility.lean)) uses the non-coercive
    `C¹` normalizing flow `nonCoerciveAccumFlow : NormalizingFlow 2`
    (`(x₀, x₁) ↦ (1/2 exp(x₁² / 2) x₀, x₁)`, `R(x) = 1/8 exp(x₁²) x₀² + log 2 ≥ log 2`) and
    `projFstCLM` with `x_k = (0, k)`.
- **Repaired statements**: `Papers.arxiv_2409_16564.the_2_selected_convergence`,
  `Papers.arxiv_2409_16564.the_2_admissible`,
  `Papers.arxiv_2409_16564.the_2_admissible_of_map_ne_zero`,
  `Papers.arxiv_2409_16564.the_2_admissible_of_unique`,
  `Papers.arxiv_2409_16564.the_2_admissible_of_relaxed_range`,
  `Papers.arxiv_2409_16564.the_2_accumulation_deepPriorSol`
  ([ParameterAdmissibility.lean](Papers/arxiv_2409_16564/ParameterAdmissibility.lean)),
  `Papers.arxiv_2409_16564.NormalizingFlow.the_2_accumulation_deepPriorSol`, and
  `Papers.arxiv_2409_16564.GlowFlow.the_2_accumulation_deepPriorSol`
  ([FlowRegularization.lean](Papers/arxiv_2409_16564/FlowRegularization.lean)).

### 6. Non-Strict Inequalities in `as:noise-assumption` and `cor:exist-rx` (`glow_3rd_clean.tex:652`, `glow_3rd_clean.tex:665`)

- **Source statement**: `glow_3rd_clean.tex:652` (`as:noise-assumption`(3)) and
  `glow_3rd_clean.tex:665` (`cor:exist-rx`) assume `min R > 0` and `R(x_η) ≥ R(x*)` (non-strict),
  and assert that there exist finite `λ̄ ≤ λ̲` with `R(x_{λ̲}^η) ≤ R(x*)` and `R(x_{λ̄}^η) ≥ R(x*)`.
- **Discrepancy**: Because the limits `lim_{λ→∞} R(x_λ^η) = min R` and
  `lim_{λ→0⁺} R(x_λ^η) = R(x_η)` are approached monotonically from above and below, equality in
  `min R = R(x*)` or `R(x_η) = R(x*)` prevents the finite-`λ` values `R(x_λ^η)` from reaching
  `R(x*)` at any finite `λ > 0`.
- **Counterexamples**:
  `Papers.arxiv_2409_16564.counterexample_cor_exist_rx_lower_boundary` (`x* = (0, 0)`,
  `η = (1, 0)`) and `Papers.arxiv_2409_16564.counterexample_cor_exist_rx_upper_boundary`
  (`x* = (1, 0)`, `η = (-2, 0)`) in
  [CounterexamplesSelectionAndAlg.lean](Papers/arxiv_2409_16564/CounterexamplesSelectionAndAlg.lean) instantiate the
  genuine 1-step ReLU `GlowFlow` regularizer `posScaledGlowFlow.regularizer`
  (`R(x) = 1/8 ‖x‖² + 2 log 2 ≥ 2 log 2 > 0`) with `F = id`, satisfying `NoiseAssumptions` while
  forcing `R(x*) < R(x_λ)` (respectively `R(x_λ) < R(x*)`) for every `λ > 0`.
- **Repaired statements**: `Papers.arxiv_2409_16564.cor_exist_rx_strict` and
  `Papers.arxiv_2409_16564.cor_exist_rx` ([ParameterExistence.lean](Papers/arxiv_2409_16564/ParameterExistence.lean)),
  together with `Papers.arxiv_2409_16564.NormalizingFlow.cor_exist_rx_strict`,
  `Papers.arxiv_2409_16564.NormalizingFlow.cor_exist_rx`,
  `Papers.arxiv_2409_16564.GlowFlow.cor_exist_rx_strict`, and
  `Papers.arxiv_2409_16564.GlowFlow.cor_exist_rx`
  ([FlowRegularization.lean](Papers/arxiv_2409_16564/FlowRegularization.lean)), assume strict inequalities
  `∃ x₀, R x₀ < R xStar` and `∀ xEta ∈ S_LS, R xStar < R xEta`.

### 7. Quantifier Order in `the:continuous-lambda` and Jump Gap in `the:exist-rx-lambda` (`glow_3rd_clean.tex:687`, `glow_3rd_clean.tex:770`)

- **Source statements**:
  - `glow_3rd_clean.tex:687` (`the:continuous-lambda`) asserts that for every
    `x_λ ∈ argmin_{x ∈ Ω} ℒ(x; λ, y)`, there exists `x_{λ̄} ∈ argmin_{x ∈ Ω} ℒ(x; λ̄, y)` close to
    `x_λ` when `|λ̄ - λ| < δ` (lower hemicontinuity).
  - `glow_3rd_clean.tex:770` (`the:exist-rx-lambda`) invokes `the:continuous-lambda` at the
    threshold `l = u` to obtain `λ > 0` and `x_λ^η ∈ argmin_Ω ℒ(·; λ, y_η)` with
    `R(x_λ^η) = R(x*)`.
- **Discrepancy**: The proof of `the:continuous-lambda` establishes *upper hemicontinuity*
  (`∀ x_{λ̄}, ∃ x_λ` close), not lower hemicontinuity (`∀ x_λ, ∃ x_{λ̄}` close). At a discontinuous
  tie-breaking jump `l = u` between two distinct minimizers on `Ω`, `R(x_λ)` can jump strictly over
  `R(x*)` without ever attaining `R(x*)`, even under strict `NoiseAssumptions`.
- **Counterexamples**:
  `Papers.arxiv_2409_16564.counterexample_the_continuous_lambda_jump` and
  `Papers.arxiv_2409_16564.counterexample_the_exist_rx_lambda_jump`
  ([CounterexamplesSelectionAndAlg.lean](Papers/arxiv_2409_16564/CounterexamplesSelectionAndAlg.lean)) use the polynomial
  shear normalizing flow `shearJumpFlow : NormalizingFlow 2` on `Ω = [0, 8]²` with `F = id`,
  `x* = (2, 1)`, `η = (-1, 3)` (`F x* + η = (1, 4)`), and tie-point `λ = 4` between `(1, 7/2)` and
  `(3, 7/2)`.
- **Repaired statements**: `Papers.arxiv_2409_16564.thm_continuous_lambda_upper_hemicont`,
  `Papers.arxiv_2409_16564.thm_continuous_lambda_of_unique`,
  `Papers.arxiv_2409_16564.thm_exist_rx_lambda`,
  `Papers.arxiv_2409_16564.thm_exist_rx_lambda_of_unique`,
  `Papers.arxiv_2409_16564.thm_exist_rx_lambda_of_strict_noiseAssumptions`, and
  `Papers.arxiv_2409_16564.thm_exist_rx_lambda_nonneg_box`
  ([ParameterExistence.lean](Papers/arxiv_2409_16564/ParameterExistence.lean)), together with
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_continuous_lambda_upper_hemicont`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_continuous_lambda_of_unique`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_exist_rx_lambda`,
  `Papers.arxiv_2409_16564.NormalizingFlow.thm_exist_rx_lambda_of_strict_noiseAssumptions`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_continuous_lambda_upper_hemicont`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_continuous_lambda_of_unique`,
  `Papers.arxiv_2409_16564.GlowFlow.thm_exist_rx_lambda`, and
  `Papers.arxiv_2409_16564.GlowFlow.thm_exist_rx_lambda_of_strict_noiseAssumptions`
  ([FlowRegularization.lean](Papers/arxiv_2409_16564/FlowRegularization.lean)).

### 8. Algorithm 1 Step-0 Interval Width (`glow_3rd_clean.tex:833`, `glow_3rd_clean.tex:858`)

- **Source statement**: `glow_3rd_clean.tex:833` (`alg:1`) initializes `λ₀ = l₀`, and
  `glow_3rd_clean.tex:858` states that the interval lengths satisfy
  `|u_{i+1} - l_{i+1}| ≤ max(β, 1 - β) |u_i - l_i|`.
- **Discrepancy**: At iteration `i = 0`, if `R(x¹) > C`, setting `l₁ = λ₀ = l₀` and `u₁ = u₀`
  leaves `|u₁ - l₁| = |u₀ - l₀|` unchanged (while placing `λ₁ = l₁ + β (u₁ - l₁)` inside the
  bracket so strict contraction holds for all subsequent steps `i ≥ 1`).
- **Counterexample**: `Papers.arxiv_2409_16564.counterexample_alg_1_step_zero_width`
  ([CounterexamplesSelectionAndAlg.lean](Papers/arxiv_2409_16564/CounterexamplesSelectionAndAlg.lean)) evaluates
  `posScaledGlowFlow.regularizer` along exact MAP minimizers `xLam lam = (8 / (4 + lam), 0)` for
  `F = projFstCLM`, `x* = (1, 0)`, `η = (1)`, `C = R(x*)`, `st₀ = ⟨1, 8, 1⟩`, and `β = 1/2`,
  satisfying `R(xLam st₀.upper) ≤ C ≤ R(xLam st₀.lower)` and `C < rSeq 0` while step `0` preserves
  width `7`.
- **Repaired statements**:
  `Papers.arxiv_2409_16564.closedIntervalRun_width_succ_le_of_lam_eq_lower` (contraction for all
  `n ≥ 1`), `Papers.arxiv_2409_16564.closedIntervalRun_width_le_pow_of_ratio` (contraction for
  all `n ≥ 0` under interior ratio initialization), and
  `Papers.arxiv_2409_16564.closedIntervalRun_stop_tolerance`
  ([AdaptiveAlgorithm.lean](Papers/arxiv_2409_16564/AdaptiveAlgorithm.lean)), together with coupled
  `Papers.arxiv_2409_16564.alg1Run_stop_tolerance`
  ([GradientAndPatches.lean](Papers/arxiv_2409_16564/GradientAndPatches.lean)).
