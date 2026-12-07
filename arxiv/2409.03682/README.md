# Formalization of `arXiv:2409.03682v2`: A New First-Order Meta-Learning Algorithm with Convergence Guarantees

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A New First-Order Meta-Learning Algorithm with Convergence Guarantees*
- **Author(s)**: El Mahdi Chayti, Martin Jaggi
- **Copyright**: Copyright © 2026 El Mahdi Chayti, Martin Jaggi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03682 (`arXiv:2409.03682v2`); Transactions on Machine Learning Research (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This folder contains a formalization in Lean 4 of the mathematical theory of First-Order Bi-Level Model-Agnostic Meta-Learning (FO-B-MAML) from `arXiv:2409.03682v2`, built over complete real Hilbert spaces `H` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including direct formal proofs of all cited first-order optimization prerequisites (`ClippedGradientDescent`, biased `SGD`, symmetric generalized smoothness, and without-replacement finite-population variance bounds).

The formalization covers all mathematical definitions, constructions, assumptions, propositions, theorems, corollaries, and analytical derivations in Sections 3–5, Section 7, Appendix C, and Appendix D.1 of `arXiv:2409.03682v2`:

- **Formulations and Standing Assumptions** (Sections 3–4, 5.1, 5.3): vanilla MAML, one-step GD, FO-MAML, Reptile, proximal bi-level MAML (`innerObj`, `bmamlTaskObj`, `bmamlObj`), ES-MAML prior-perturbation equivalence, well-posedness and uniqueness of `innerSol` and `perturbedSol`, exact and inexact forward/symmetric meta-gradient estimators, and Assumptions 1–6 (`TrainRegularity`, `TrainHigherRegularity`, `TestRegularity`, `TestHigherRegularity`, `IsInnerStronglyConvex`, `HasTaskSimilarity`, `HasBoundedGradVariance`). Note that in the compiled manuscript, the higher-order training regularity assumption for the symmetric case compiles as Assumption 2, so test regularity, strong convexity, task similarity, and bounded variance compile as Assumptions 3–6, respectively.
- **Meta-Gradient Sensitivity and Generalizations** (Section 4 Proposition 1, Section 7 Eq. (20), Appendix C.1, Appendix D.1): implicit differentiation of `innerSol`, the perturbation meta-gradient identity `∇F_i(θ) = -λ (d/dν)|_{ν=0} φ★_{i,ν}(θ)` (together with `prop1_requires_nondegenerate_inner_curvature`, a smooth quartic-cubic example showing that non-degenerate inner curvature cannot be omitted), the general bi-level inner-problem identity on parameter spaces `P`, and closed-form verification on positive-semidefinite quadratic objectives (`quadTaskObj`).
- **Estimator Bias and Inexact Inner Solvers** (Section 4, Section 5.2 Proposition 2 and Corollary 1, Appendix C.2–C.3): `O(λ |ν|)` forward bias and `O(λ ν²)` symmetric bias via Landau–Kolmogorov Hessian interpolation and higher-order solution-path derivatives, together with deterministic and stochastic inexact inner-solver error bounds yielding `O(λ √δ)` (`ν ~ δ^(1/2)`) and `O(λ δ^(2/3))` (`ν ~ δ^(1/3)`) total bias rates.
- **Generalized Smoothness and Convergence** (Section 5.2 Proposition 3, Section 5.3 Theorems 1–2 and Table 1, Appendix C.4–C.6): symmetric-minimum `(L₀, L₁)`-smoothness and classical Lipschitz-gradient smoothness of per-task and empirical multi-task objectives, Theorem 1 convergence with ClippedGD (deterministic, mini-batch, non-vanishing-noise, and stochastic inner-solver regimes), Theorem 2 convergence with SGD, stochastic total oracle complexity bounds `O(M Δ σ̃² σ² ε⁻⁶)` vs `O(M Δ σ̃² σ² ε⁻⁵·⁵)` with `O(ε^(1/2))` speedup, Table 1 deterministic `O(ε⁻² √κ log(1/ε))` complexity, non-asymptotic combined schedules reaching `𝔼‖∇F(θ_t)‖ ≤ ε`, and a joint two-task Hilbert-space witness.

Sections 6, Appendix A, Appendix B, and Appendix D.2–D.5 of the preprint present experimental benchmarks and empirical figures (synthetic meta-gradient error measurements, MNIST-1D and Omniglot classification accuracy, ConvNet/Transformer GPU memory profiling, and hyperparameter sensitivity plots) rather than mathematical claims; only the closed-form quadratic problem derivation in Appendix D.1 is mathematical and formalized here.

## Formalization Notes

This section records statement-level constant, parameter-uniformity, and regime discrepancies identified in the compiled source `main.tex` (`arXiv:2409.03682v2`, El Mahdi Chayti and Martin Jaggi, *A New First-Order Meta-Learning Algorithm with Convergence Guarantees*, TMLR 2026). All assumption and equation numbers below follow the compiled PDF numbering (where the higher-order training regularity assumption compiles as Assumption 2, shifting test regularity, strong convexity, task similarity, and bounded variance to Assumptions 3–6). Every numbered item below corresponds to a compiling counterexample on the real Hilbert space `ℝ` under all standing and local assumptions in `Papers/arxiv_2409_03682/Errata.lean`, paired with its sharp repaired theorem in `Papers/arxiv_2409_03682/Bias.lean`, `Papers/arxiv_2409_03682/Smoothness.lean`, `Papers/arxiv_2409_03682/OuterEstimators.lean`, `Papers/arxiv_2409_03682/Convergence.lean`, and `Papers/arxiv_2409_03682/Complexity.lean`.

### 1. Generalized Smoothness Factor and Multi-Task Averaging in Proposition 3

- **Compiled source location**: Section 5.2, Proposition 3 (`main.tex:417-421`) and Appendix C.4, Eq. (34) (`main.tex:818-841`).
- **Statement discrepancy (factor `1/4` vs. `4`)**: Proposition 3 states that under
  Assumptions 1 and 3 with `λ ≥ 2 L̂₁`, each task objective `F_i` satisfies
  `‖∇F_i(θ) - ∇F_i(θ')‖ ≤ min(L(θ), L(θ')) ‖θ - θ'‖` with
  `L(θ) = L₁ / 4 + (L̂₂ / (4 λ)) ‖∇F_i(θ)‖`. In Appendix C.4 (`main.tex:819-825`), passing from
  `(1 - L̂₁ / λ) ‖∇F_i(θ) - ∇F_i(θ')‖ ≤ (L₁ + (L̂₂ / λ) ‖∇F_i(θ')‖) ‖φ★_{i,0}(θ) - φ★_{i,0}(θ')‖`
  under `1 - L̂₁ / λ ≥ 1 / 2` divides the right-hand side by `8` instead of multiplying by `2`;
  combining with `‖φ★_{i,0}(θ) - φ★_{i,0}(θ')‖ ≤ 2 ‖θ - θ'‖` (`main.tex:838`) inverts the overall
  factor of `4 = 2 × 2`.
  - **Counterexample (`errata_smoothness_quarter_factor_counterexample`)**: On `H = ℝ` with
    `f̂(φ) = 0` (`L̂₁ = L̂₂ = L̂₃ = 0`), `f(φ) = sin φ` (`L₀ = L₁ = L₂ = 1`), and `λ = μ = 1 ≥ 2 L̂₁`,
    one has `F_1(θ) = sin θ` and `∇F_1(θ) = cos θ`, so at `θ = 0` and `θ' = π / 2`,
    `‖∇F_1(0) - ∇F_1(π / 2)‖ = 1 > π / 8 = min(L(0), L(π / 2)) ‖0 - π / 2‖`.
  - **Sharp repair**: Replacing `1 / 4` by `4` yields `L(θ) = 4 L₁ + (4 L̂₂ / λ) ‖∇F_i(θ)‖` under
    `λ ≥ 2 L̂₁` (and more generally `(λ / μ)² (L₁ + (L̂₂ / λ) ‖∇F_i(θ)‖)` under `μ`-strong convexity
    of the inner objective, recovering the tight modulus `L₁ + (L̂₂ / λ) ‖∇F_i(θ)‖` when `μ = λ`).
- **Multi-task averaging note (`errata_multitask_zero_L1_smoothness_counterexample`)**: Proposition 3
  proves generalized `(L₀, L₁)`-smoothness per task `F_i`, and Theorem 1 (Section 5.3,
  `main.tex:428-435`) applies generalized smoothness to the empirical outer objective
  `F(θ) = (1 / M) ∑_{i=1}^M F_i(θ)`. When `M > 1` with task heterogeneity `ζ > 0` (Assumption 5,
  task similarity), averaging `‖∇F_i(θ)‖` across tasks introduces an additive shift
  `L₁_smooth ζ` into the zeroth-order smoothness constant: on `H = ℝ` with `M = 2`, `λ = 4`,
  `f_0(φ) = φ`, `f̂_0(φ) = 1 - cos φ`, `f_1(φ) = -(4 / 5) φ`, `f̂_1(φ) = 0`, both tasks satisfy
  Assumptions 1–4 with `L₁ = 0` and Assumption 5 with `ζ = 16 / 15`, yet `∇F(0) = 0` while
  `∇F(π / 2 + 1 / 4) = 1 / 10 ≠ 0`, so no modulus with zeroth-order term proportional solely to
  `L₁ = 0` can bound `‖∇F(θ') - ∇F(0)‖`. Under Assumption 5, Cauchy–Schwarz yields global
  symmetric `(L₀_smooth + L₁_smooth ζ, L₁_smooth)`-smoothness of `F` (reducing to `L₀_smooth` when
  `M = 1` or `ζ = 0`).

### 2. Solution-Velocity Prefactors in Proposition 2 and Factor `λ` in Appendix C.2 Eq. (27)

- **Compiled source location**: Section 5.2, Proposition 2, Equations (18)–(19) (`main.tex:388-400`)
  and Appendix C.2, Eq. (27) (`main.tex:746-751`).
- **Statement discrepancy**:
  1. For fixed problem parameters as `ν → 0`, the `O(λ |ν|)` and `O(λ ν²)` rates in Proposition 2
     hold as stated. Viewed as parameter-uniform bounds across problem constants `(L₀, L₁, L₂, L̂₂,
     L̂₃, μ, λ)`, Equation (18) omits one factor of the solution-path velocity bound `L₀ / μ`
     (compare `main.tex:744` and `main.tex:775`), and Equation (19) omits `(L₀ / μ)²`.
     - **Counterexamples (`errata_forward_bias_missing_L0_div_mu_counterexample`,
       `errata_symmetric_bias_missing_L0_div_mu_sq_counterexample`)**: On `H = ℝ` with `f̂ = 0`,
       `λ = μ = 1`, and `f_K(φ) = K sin φ` (`L₀ = L₁ = L₂ = K`) as `K → ∞` at `ν = 1 / (4 K²)`, the
       forward bias at `θ = π / 4` scales as `Θ(K² ν)` while `λ ν [L₁ / μ + L₀ L̂₂ / μ²] = K ν`, and
       the symmetric bias at `θ = 0` scales as `Θ(K³ ν²)` while
       `λ ν² [L₂ / μ + (L₁ L̂₂ + L₀ L̂₃) / μ² + L₀ L̂₂² / μ³] = K ν²`.
     - **Sharp repair**: Including the `(L₀ / μ)` and `(L₀ / μ)²` prefactors (together with the
       Landau–Kolmogorov Hessian interpolation bound `‖∇²f(x)‖² ≤ 2 L₀ L₂`) yields fully explicit
       parameter-uniform bounds alongside the fixed-parameter `=O[𝓝[≠] 0]` asymptotics.
  2. In Appendix C.2, Eq. (27) (`main.tex:749`), the inexact-solver error term is
     written `2 δ / ν` rather than `2 λ δ / |ν|` (cf. `main.tex:306, 311`).
     - **Counterexample (`errata_app_ovb_missing_lambda_counterexample`)**: On `H = ℝ` with
       `f = f̂ = 0`, `λ = μ = 2`, `ν = 1`, `δ = 1`, `φ̃_ν = 1`, `φ̃_0 = -1`, the estimator error is
       `4 > 2 = 2 δ / ν`.

### 3. Additive Deterministic Complexity Term in Theorem 1

- **Compiled source location**: Section 5.3, Theorem 1, second bullet (`main.tex:428-435`) and
  Appendix C.6 (`main.tex:902-905`).
- **Statement discrepancy**: In the stochastic case (`σ̃ > 0`), Theorem 1 writes the outer iteration
  complexity as `O(Δ σ̃² max(L₀ / ε⁴, L₁⁴ / L₀³))` without the additive deterministic term
  `L₀ Δ / ε² + L₁² Δ / L₀` present in the cited Theorem 3.2 of Zhang et al. (NeurIPS 2020) (compare
  Theorem 2, `main.tex:438`, which retains `L Δ / ε² + L Δ σ̃² / ε⁴`).
  - **Counterexample (`errata_thm1_stochastic_missing_det_term_counterexample`)**: For any putative
    universal constant `C > 0`, on a two-task family `f_0(φ) = (1 + α) sin φ`,
    `f_1(φ) = (1 - α) sin φ`, `f̂_i = 0`, `λ = μ = 1`, `M = 2`, `B = 1` started at `θ_0 = 0` where
    `‖∇F(0)‖ = 1 > 1 / 2 = ε`, choosing `α > 0` sufficiently small keeps `σ̃² = α² / 2 > 0` while
    making `C Δ σ̃² max(L₀ / ε⁴, L₁⁴ / L₀³) < 1`, which would force `T = 0` outer steps.
  - **Sharp repair**: Retain the full additive bound
    `O(L₀ Δ / ε² + L₁² Δ / L₀ + Δ σ̃² max(L₀ / ε⁴, L₁⁴ / L₀³))`, which specializes to
    `O(Δ σ̃² max(L₀ / ε⁴, L₁⁴ / L₀³))` in the non-vanishing-noise regime
    `σ̃ ≥ min(ε, L₀ / L₁)`.

## Module Map

### Paper Modules (`Papers.arxiv_2409_03682`)

- `Papers/arxiv_2409_03682.lean` — Root aggregator re-exporting all formalization modules.
- `Papers/arxiv_2409_03682/Defs.lean` — Core MAML/B-MAML definitions, strong-convexity minimizer existence/uniqueness, solution maps, estimators, and standing assumptions.
- `Papers/arxiv_2409_03682/MetaGradient.lean` — Implicit meta-gradient, perturbation identity (Proposition 1), Section 7 general inner problem (Eq. (20)), and Appendix D.1 quadratic verification.
- `Papers/arxiv_2409_03682/Bias.lean` — Forward and symmetric bias bounds (Proposition 2), Landau–Kolmogorov Hessian bound, solution-path derivatives, and inexact inner-solver propagation (Corollary 1).
- `Papers/arxiv_2409_03682/Smoothness.lean` — Generalized `(L₀, L₁)`-smoothness and classical smoothness for `bmamlTaskObj` and `bmamlObj` (Proposition 3).
- `Papers/arxiv_2409_03682/OuterEstimators.lean` — Smoothness bridges, Algorithm 1 outer estimators, and finite-population / product-measure bias-variance decompositions.
- `Papers/arxiv_2409_03682/Convergence.lean` — Theorem 1 convergence guarantees for FO-B-MAML with ClippedGD.
- `Papers/arxiv_2409_03682/SGDConvergence.lean` — Theorem 2 convergence guarantees for FO-B-MAML with SGD.
- `Papers/arxiv_2409_03682/Complexity.lean` — Stochastic total oracle complexity comparison (`O(ε⁻⁶)` vs `O(ε⁻⁵·⁵)`), Table 1 deterministic `O(ε⁻² √κ log(1/ε))` bounds, non-asymptotic combined schedules, and the two-task joint witness.
- `Papers/arxiv_2409_03682/Errata.lean` — Compiling `ℝ`-valued counterexamples for all discrepancies in `README.md#formalization-notes`, plus `prop1_requires_nondegenerate_inner_curvature` demonstrating the necessity of non-degenerate inner curvature in Proposition 1.

### Supporting General Theory (`PaperLib.Optimization.FirstOrder`)

- `PaperLib/Optimization/FirstOrder/SymmetricSmoothness.lean` — Symmetric-minimum generalized `(L₀, L₁)`-smoothness (`IsMinModulusSmooth`, `IsMinL0L1Smooth`), `TauCeti.HasLipschitzGrad` bridge (`hasLipschitzGrad_iff_isMinL0L1Smooth_zero`), quadratic sandwich, and adaptive modulus gradient descent.
- `PaperLib/Optimization/FirstOrder/BiasedSGD.lean` — Stochastic trajectory measure framework (`stochasticTraj`) and biased SGD convergence under `TauCeti.HasLipschitzGrad`.
- `PaperLib/Optimization/FirstOrder/ClippedGradientDescent.lean` — Deterministic and stochastic convergence of ClippedGD (`adaptiveClippedGDStep`) with estimator bias under `IsMinL0L1Smooth`.
- `PaperLib/Optimization/FirstOrder/MiniBatchVariance.lean` — Uniform without-replacement mini-batch law (`withoutReplacementBatchLaw`), exact unbiasedness, and finite-population variance bound.
