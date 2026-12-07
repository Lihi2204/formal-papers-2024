# Formalization of `arXiv:2408.10213`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Mono-cluster flocking and uniform-in-time stability of the discrete Motsch-Tadmor model*
- **Author(s)**: Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, Wook Yoon
- **Copyright**: Copyright © 2024 Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, Wook Yoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10213 (`arXiv:2408.10213v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, assumptions, lemmas, propositions, theorems,
corollaries, and proofs of Seung-Yeal Ha, Franca Hoffmann, Dohyeon Kim, and Wook Yoon,
*Mono-cluster flocking and uniform-in-time stability of the discrete Motsch-Tadmor model*
(`arXiv:2408.10213`), inside `namespace Papers.arxiv_2408_10213` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

### Scope Notes

- **Formalized mathematical content**: All compiled mathematical items across Sections 1–4,
  Appendix A (Lemma A.1), and the analytical communication-kernel bounds of Section 5
  (the power-law communication kernel, inflection point `s*`, sharp global Lipschitz bound `Lₐ`, and
  explicit flocking threshold `M`) are proved in full, including global existence and uniqueness on
  `[0, ∞)` for both the continuous Cucker–Smale model (`existsUnique_continuousCSSol`,
  `existsUnique_continuousCSSol_of_isMTKernel`) and the continuous Motsch–Tadmor model
  (`existsUnique_continuousMTSol`), unconditional initial-data corollaries for Cucker–Smale
  momentum and energy evolution (Equations (2.3)–(2.5)), and non-degenerate multi-particle 2D
  inhabitation witnesses (`exists_nondegenerate_continuousCSSol`,
  `exists_nondegenerate_continuousCSSol_isMTKernel`,
  `exists_nondegenerate_sec5_flocking_and_transition`, `exists_nondegenerate_stability_pair`).
- **Source discrepancies**: Four compiled-source statement discrepancies are documented under
  [`## Formalization Notes`](#formalization-notes) below, accompanied by compiling
  counterexamples on genuine ensembles and repaired theorems.
- **Outside scope (non-theorem numerical experiments)**: Section 5 numerical simulation figures and
  plots (`Figures 1–10`, corresponding to the `.jpg` plots under `figures_dynamics/`,
  `figures_flocking/`, and `figures_stability/`) contain no mathematical theorems, lemmas, or
  corollaries and are outside the formalization scope.

## Module Map

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2408_10213/Defs.lean) | Sec. 1–2.1, 3.1–3.2 | `ParticleEnsemble`, `MTPhaseSpace`, `frobPairNorm`, `frobPairDiffNorm`, `diamEnsemble`, `IsMTKernel`, `commWeight`, `cs_momentum_deriv_eq`, `cs_momentum_deriv_eq_zero`, `cs_energy_deriv_eq`, `IsContinuousMTSol`, `IsMonoClusterFlocking`, `discreteMTSol`, `IsDiscreteMTSol`, `phiLip`, `flockingThreshold`, `psiDecay` |
| [`ContinuousCSWellPosedness.lean`](Papers/arxiv_2408_10213/ContinuousCSWellPosedness.lean) | Sec. 1, 2.1 (Eqs. (1.1), (2.1), (2.3)–(2.5)) | `csVectorField`, `continuousCS_norm_vel_le`, `existsUnique_continuousCSSol`, `existsUnique_continuousCSSol_of_isMTKernel`, `cs_momentum_eq_init`, `cs_energy_le_init`, `continuousCS_momentum_deriv_eq_of_init`, `continuousCS_momentum_deriv_eq_zero_of_init`, `continuousCS_energy_deriv_eq_of_init`, `exists_nondegenerate_continuousCSSol`, `exists_nondegenerate_continuousCSSol_isMTKernel` |
| [`ContinuousWellPosedness.lean`](Papers/arxiv_2408_10213/ContinuousWellPosedness.lean) | Sec. 2.1–2.2, 3.3 | `norm_commWeight_sub_pair_le`, `norm_mtVelRHS_sub_le`, `continuousMT_norm_vel_le`, `existsUnique_continuousMTSol` |
| [`ContinuousSDDI.lean`](Papers/arxiv_2408_10213/ContinuousSDDI.lean) | Sec. 2.2 (Eqs. (2.11), (2.12), unnumbered Lyapunov inequality) | `continuousMT_diam_pos_lip_integral`, `continuousMT_diam_pos_deriv_le`, `continuousMT_diam_vel_le_of_isMTKernel`, `continuousMT_sddi_vel_mt14`, `mtLyapunovPlus`, `mtLyapunovMinus`, `continuousMT_lyapunov_bound_repaired` |
| [`ContinuousFlocking.lean`](Papers/arxiv_2408_10213/ContinuousFlocking.lean) | Sec. 2.2 (Theorem 2.4, Corollary 2.5) | `continuousMT_flocking_of_isMTKernel`, `continuousMT_v_limit_of_isMTKernel`, `continuousMT_flocking_mt14`, `continuousMT_v_limit_mt14`, `continuousMT_v_limit_agree`, `not_lyapunov_B06`, `not_sddi_vel_B05_of_isMTKernel`, `not_conti_flocking_of_isMTKernel`, `not_continuous_v_limit_of_isMTKernel` |
| [`DiscreteFlocking.lean`](Papers/arxiv_2408_10213/DiscreteFlocking.lean) | Sec. 3.1–3.2, App. A (Lemmas 3.1, 3.2, Proposition 3.4, Lemma A.1, Theorem 3.5, Corollary 3.7) | `commWeight_sub_le_phiLip`, `triple_delta_sum_le`, `sum_sq_vel_mul_sq_pos_le`, `discreteMT_delta_recurrence`, `reindex_antitone_sum_le`, `discreteMT_reindex`, `discreteMT_flocking_sharp`, `discreteMT_flocking`, `discreteMT_v_limit` |
| [`FiniteTimeTransition.lean`](Papers/arxiv_2408_10213/FiniteTimeTransition.lean) | Sec. 3.3 (Proposition 3.10, Lemma 3.11, Corollary 3.12) | `eulerTruncationError`, `eulerGlobalError`, `euler_ball_invariant_of_lipschitz`, `euler_truncation_max_tendsto_zero`, `euler_global_error_le`, `not_finite_transition_without_cont_in_ball`, `discreteMT_finite_time_transition`, `discreteMT_finite_time_transition_discreteMTSol` |
| [`VelocityDiscrepancyProp.lean`](Papers/arxiv_2408_10213/VelocityDiscrepancyProp.lean) | Sec. 4.1 (Lemmas 4.3–4.5, Proposition 4.2) | `mtLambdaMin`, `mtAlphaMax`, `velDiscrepancyI1`, `velDiscrepancyI2`, `propCoeffC1`, `propCoeffC2`, `propCoeffC3`, `discreteMT_vel_discrepancy_decomp`, `sum_norm_sq_velDiscrepancyI1_le`, `sum_norm_sq_velDiscrepancyI2_le`, `discreteMT_vel_discrepancy_sq_step` |
| [`UniformTransition.lean`](Papers/arxiv_2408_10213/UniformTransition.lean) | Sec. 3.3, Sec. 5 (Definition 3.9, Theorem 3.13, Section 5 kernel) | `IsUniformInTimeTransition`, `uniformTransitionConst`, `discreteMT_pos_discrepancy_uniform_le`, `discreteMT_vel_uniform_transition_eps`, `discreteMT_uniform_time_transition`, `sec5Kernel`, `sec5InflectionPoint`, `sec5LipConst`, `isMTKernel_sec5Kernel`, `exists_nondegenerate_sec5_flocking_and_transition` |
| [`UniformStability.lean`](Papers/arxiv_2408_10213/UniformStability.lean) | Sec. 4, 4.2 (Lemma 4.6, Corollary 4.7, Theorem 4.1, orbital stability remark) | `frobPairDiffNorm_linearIsometry_eq`, `frobPairDiffNorm_eq_zero_iff_exists_translate`, `discreteMT_vel_discrepancy_step`, `discreteMT_vel_discrepancy_decay`, `not_vel_fluctuation_bound_uniform_eps`, `tendsto_stabilityErrorC`, `discreteMT_uniform_stability`, `discreteMT_uniform_stability_pos`, `exists_nondegenerate_stability_pair` |
| [`../arxiv_2408_10213.lean`](Papers/arxiv_2408_10213/) | Root export | Public imports for all modules above |

## Formalization Notes

The following compiled statements in `arXiv:2408.10213` do not hold as printed under the paper's standing assumptions; each has a compiling counterexample and a repaired Lean statement inside `namespace Papers.arxiv_2408_10213` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section 2.2, unnumbered Lyapunov energy-type inequality:**
   - *Source statement*: `𝒟(V(t)) + κ ∫_0^{𝒟(X(t))} a(η) dη ≤ 𝒟(V^0)` for `t ≥ 0`.
   - *Note*: The derivation from `ℋ⁺(t) ≤ ℋ⁺(0)` (Equation (2.12)) omits the initial integral term `+ κ ∫_0^{𝒟(X^0)} a(η) dη` from `ℋ⁺(0)` on the right-hand side. Whenever `𝒟(X^0) > 0`, `κ > 0`, and `a > 0`, the printed inequality fails at `t = 0`.
   - *Counterexample & resolution*: `not_lyapunov_B06` (`ContinuousFlocking.lean`) exhibits a constant two-particle solution (`N = 2`, `d = 1`, `a ≡ 1`, `κ = 1`, `X(0) = (0, 1)`, `V(0) = 0`) satisfying all standing kernel and `[MT14]` assumptions for which `𝒟(V(0)) = 0 < 1 = 𝒟(V(0)) + κ ∫_0^{𝒟(X(0))} a(η) dη`. Under `0 < a ≤ 1`, antitonicity, and continuity on `[0, ∞)`, `continuousMT_lyapunov_bound_repaired` (`ContinuousSDDI.lean`) proves the sharp variation inequality `𝒟(V(t)) + κ |∫_{𝒟(X(s))}^{𝒟(X(t))} a(η) dη| ≤ 𝒟(V(s))` together with `ℋ⁺(t) ≤ ℋ⁺(s)` and `ℋ⁻(t) ≤ ℋ⁻(s)` for all `0 ≤ s ≤ t`.

2. **Section 2.2, continuous SDDI velocity bound, flocking theorem, and asymptotic velocity estimate (Equation (2.11), Theorem 2.4, Corollary 2.5):**
   - *Source statement*: Cites Motsch–Tadmor (`MT14`) for `d/dt 𝒟(V(t)) ≤ -κ a(𝒟(X(t))) 𝒟(V(t))`, `𝒟(V(t)) ≤ 𝒟(V^0) exp(-κ a(𝒟^∞) t)`, and `‖v_i(t) - v_i^∞‖ ≤ (N 𝒟(V(0)) / a(𝒟^∞)) exp(-κ a(𝒟^∞) t)` without restating the `[MT14]` assumptions that `0 < a(r) ≤ 1` and `a` is non-increasing on `[0, ∞)`. (Additionally, Equation (2.14) prints `ϕ(s)` instead of `a(s)`.)
   - *Note*: The paper's standing Assumption 2.1 only imposes `0 < c₁ ≤ a(r) ≤ c₂` and Lipschitz continuity on `[0, ∞)`, permitting `a(r) > 1`. The proofs of Theorem 2.4 and Corollary 2.5 use the `exp(-κ a(𝒟^∞) t)` decay rate from `[MT14]`, which does not hold when `a > 1`.
   - *Counterexample & resolution*: With `N = 2`, `d = 1`, `a ≡ 2` (`IsMTKernel a 2 2 1`), `κ = 1`, and `x₁(t) = -e^{-t}`, `x₂(t) = e^{-t}`, `v₁(t) = e^{-t}`, `v₂(t) = -e^{-t}`, the theorems `not_sddi_vel_B05_of_isMTKernel`, `not_conti_flocking_of_isMTKernel`, and `not_continuous_v_limit_of_isMTKernel` (`ContinuousFlocking.lean`) refute all three unguarded estimates under Assumption 2.1 alone (Equation (2.13) holds vacuously in `not_conti_flocking_of_isMTKernel` since `a ≡ 2` is non-integrable on `(𝒟(X^0), ∞)`). Under explicit `0 < a ≤ 1`, antitonicity, and continuity hypotheses, `continuousMT_sddi_vel_mt14`, `continuousMT_flocking_mt14`, and `continuousMT_v_limit_mt14` establish all three statements; under Assumption 2.1 alone, `continuousMT_flocking_of_isMTKernel` and `continuousMT_v_limit_of_isMTKernel` prove unconditional flocking at rate `κ c₁ / c₂`.

3. **Section 3.3, general finite-time convergence error bound (Proposition 3.10, Part (2)):**
   - *Source statement*: Under `(𝒜1)` (`f` is `L_f`-Lipschitz on `Ω = {y : ‖y - y₀‖ < R}`) and `(𝒜2)` (`‖y_n - y₀‖ ≤ R` for `0 ≤ n ≤ ⌊T/h⌋`), asserts `ℰ₂^h(n) ≤ (max_{0 ≤ m ≤ ⌊T/h⌋} ℰ₁^h(m) / L_f) (e^{L_f n h} - 1)`.
   - *Note*: The hypotheses `(𝒜1)–(𝒜2)` constrain only the discrete iterates `y_n`, not the continuous grid values `y(n h)`. If `y(n h)` exits `Ω` into a region where `f` has a larger Lipschitz constant, the one-step stability bound `‖f(y(kh)) - f(y_k)‖ ≤ L_f ‖y(kh) - y_k‖` does not apply.
   - *Counterexample & resolution*: `not_finite_transition_without_cont_in_ball` (`FiniteTimeTransition.lean`) constructs a continuous piecewise-linear (globally Lipschitz) scalar ODE `y' = f(y)` (with a `C¹` solution `y`) where `y₀ = 0`, `R = 13/2`, `T = 2`, `h = 1`, `f(u) = 1 + 4 u` on `[-13/2, 13/2]` (exact Lipschitz constant `L_f = 4` on `closedBall 0 (13/2)`), and all discrete iterates `y₀, y₁, y₂` lie strictly inside `ball 0 (13/2)`, while `y(2)` exits `closedBall 0 (13/2)` and violates the global error bound in Proposition 3.10 Part (2) at `n = 2`. Requiring `y(m h)` to remain in the Lipschitz ball alongside `(𝒜2)` repairs the estimate (`euler_global_error_le` and `euler_global_error_le_of_ball`). Corollary 3.12 holds unconditionally without small `‖y₀‖` (`discreteMT_finite_time_transition`), because Motsch–Tadmor continuous and discrete trajectories both stay inside a common velocity convex-hull ball.

4. **Section 4.2, velocity shape discrepancy decay corollary (Corollary 4.7):**
   - *Source statement*: "For `h > 0` sufficiently small, suppose that framework `(ℱ1)–(ℱ2)` holds ... Then for any `0 < ε < 1`, `‖Δ^v(n) - Δ^{\bar v}(n)‖_F ≤ (1 - ε)^n ‖Δ^v(0) - Δ^{\bar v}(0)‖_F + (b₁ e^{b₂} / (1 - (1 - ε) e^{b₂})) e^{-b₂ n}`."
   - *Note*: Quantifying `h > 0` sufficiently small outside `ε ∈ (0, 1)` cannot satisfy the step requirement `(1 - ε) exp(b₂(h)) < 1` (`h < log(1 / (1 - ε)) / (C κ ψ(M))`) used in the proof of Corollary 4.7 (and written in Step B of Theorem 4.1 as "for any `0 < ε < 1` and `h` small enough").
   - *Counterexample & resolution*: `not_vel_fluctuation_bound_uniform_eps` (`UniformStability.lean`) gives a two-particle discrete MT solution (`N = 2`, `d = 1`, `a ≡ 1`, `κ = 100`) satisfying `(ℱ1)–(ℱ2)` with `‖Δ^v(0)‖_F > 0` on which, for every `h > 0` and `C ∈ (0, 1]`, choosing `ε = (1 - exp(-b₂(h))) / 2 ∈ (0, 1)` yields a strictly negative denominator and `RHS < 0 = ‖Δ^v(1) - Δ^{\bar v}(1)‖_F` at `n = 1`. The sharp `ε`-dependent bound (`∀ ε ∈ (0, 1), ∃ h₀ > 0`) is formalized in `discreteMT_vel_discrepancy_decay`.

## Verification

Verified with scoped commands on the repository root:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2408_10213`
