# Online Learning with Unknown Constraints (`arXiv:2403.04033v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Formalization notes: *Online Learning with Unknown Constraints* (`arXiv:2403.04033v1`)

This document records claims and proofs compiled in Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"* (`arXiv:2403.04033v1`), whose statements as written fail under the paper's standing assumptions, together with our Lean 4 counterexamples (under standard Lean axioms) and minimal amended statements.

---

### E1. Missing Additive Eluder Complexity Term when `Reg_OR(T, δ, F₀) < 1 / 2`

- **Compiled locations**: `sec_appendix.tex` (Lemma B.3, lines 149–171, step `(iii)` at line 162); `sec_main_results.tex` (Theorem 4.3, lines 42–59; Lemma 4.4, lines 75–80).
- **Note**: In the proof of Lemma B.3 (`sec_appendix.tex` line 162), replacing `(4 * Reg_OR / (2^i α)^2 + 1) * E(F₀, 2^i α)` by `(5 * Reg_OR / (2^i α)^2) * E(F₀, 2^i α)` asserts `1 ≤ Reg_OR(T, δ, F₀) / (2^i α)^2` even for `2^{i+1} α ≤ 2` and `Reg_OR < (2^i α)^2` (for instance `Reg_OR = 0`). When `Reg_OR = 0`, `eluderComplexityTerm F₀ 0 α = α * T`, so taking `α → 0⁺` yields `eluderComplexityBound F₀ 0 T = 0`, whereas both the realized cumulative width and cumulative constraint violation can be `1` (or `T`).
- **Counterexamples (`Papers/arxiv_2403_04033/ErrataUpperBounds.lean`)**:
  - `counterexample_sumOfWidths_and_mainTheorem_zero_regOR` (`T = 1`, `A = Fin 2`, `A₀ = {0}`, `regOR = 0`, `δ = exp (-1 / 4)`): proves `eluderComplexityBound (initialSafeClass F A₀) 0 1 = 0 < 1 = ∑ classWidth`, `constrainedRegret = 1` strictly exceeds both the `κ`-infimum and `κ = 1` bounds in Theorem 4.3 with probability `1`, and `∑ f₁' = 1 > 0` violates Lemma 4.4.
  - `counterexample_mainTheorem_zero_regOR_posProb` (`T = 20`, `A = Fin 21`, `δ = 1 / 4`, `0 < 1 - 3 * δ = 1 / 4`, `regOR = 0`): proves `constrainedRegret = 20` violates Theorem 4.3 with probability `0 < 1 - 3 * δ`.
- **Amended formalization (`Papers/arxiv_2403_04033/MainUpperBound.lean`)**: Under `B_f ^ 2 / 2 ≤ regOR` (here `1 / 2 ≤ regOR` when `|f| ≤ 1`), `sum_versionSpace_width_le` establishes the stated bound with constant factor `20`; unconditionally for all `regOR ≥ 0`, `sum_versionSpace_width_le_bounded` (`eluderComplexityBoundBounded`) retains the additive `4 * B_f * eluderDim` term inside the `inf_{α > 0}` (corresponding to `+ 4 * B_f * E(F₀, α)` in Lemma B.3).

---

### E2. Pathwise vs. Expectation / Conditional-Expectation Width Bound for Randomized `p_t`

- **Compiled locations**: `sec_appendix.tex` (Lemma B.3, lines 149–171, especially line 171); `sec_main_results.tex` (Theorem 4.3, lines 42–59, proof at `sec_appendix.tex` lines 200–211).
- **Note**: In line 171 of `sec_appendix.tex`, the proof obtains a pathwise bound for realizations `a_t ~ p_t` and deduces `∑_{t=1}^T E_{a_t ~ p_t}[Δ_{F_t}(a_t, x_t)] ≤ inf_α { α T + 20 Reg_OR E(F₀, α) / α }` pathwise on a single random trajectory, whereas `F_t` itself depends on the previously sampled actions `a_1, ..., a_{t-1}`. When `p_t` is randomized and the version-space event holds, `∑_t E_{a_t ~ p_t}[Δ_{F_t}(a_t, x_t)]` can exceed the pathwise threshold `eluderComplexityBound F₀ regOR T` with strictly positive probability.
- **Counterexample (`Papers/arxiv_2403_04033/ErrataUpperBounds.lean`)**: `counterexample_sumOfWidths_pathwise_condExp` (`T = 400`, `A = Fin 2`, `A₀ = Set.univ`, `regOR = 1`, uniform i.i.d. `p_t` on `Fin 400 → Fin 2`) proves all measurability, boundedness (`B_f = 1`), `1 / 2 ≤ 1`, regression-oracle (`regOR = 1`), and conditional-expectation hypotheses hold, `eluderComplexityBound F₀ 1 400 ≤ 580 / 3`, yet on the all-zeros path `(1 / 2) ^ 400 ≤ P.real {ω | eluderComplexityBound F₀ 1 400 < ∑ ∫ classWidth ∂(p t ω)}`.
- **Amended formalization (`Papers/arxiv_2403_04033/MainUpperBound.lean`)**: `integral_sum_condExp_versionSpace_width_le_bounded` and `integral_sum_condExp_versionSpace_width_le` establish the unconditional expectation bounds `E[∑ Δ] ≤ eluderComplexityBoundBounded` (resp. `eluderComplexityBound` when `B_f ^ 2 / 2 ≤ regOR`), `sum_condExp_versionSpace_width_prob_le` gives the high-probability conditional-width bound with `2 * B_f * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))`, and `main_constrained_regret_bound_fixed_kappa` / `main_constrained_regret_bound_randomized` account for conditional-expectation fluctuations via Azuma–Hoeffding concentration (`2 * B_f * √(2 T log (2 / δ))` plus loss concentration).

---

### E3. `literalPessimisticKappa` Taken Over `Δ(P_t)` Instead of `Δ(O_t)`

- **Compiled locations**: `sec_main_results.tex` (Theorem 4.3, lines 52–58) and `sec_appendix.tex` (lines 184–190 and 213–225).
- **Note**: Line 54 of `sec_main_results.tex` writes `sup_{x ∈ X, p̃ ∈ Δ(P_t), y ∈ Y}` for `κ*` (copied in `sec_appendix.tex` lines 186 and 214). However, `p̃_t` produced by `Oracle_OL` is supported on the optimistic set `O_t`, not `P_t`. When `M` maps distributions supported on `P_t` identically to themselves, `literalPessimisticKappa` over `Δ(P_t)` equals `0`, making `V_0(p̃_t) > 0` possible and falsifying the `κ*` bound of Theorem 4.3 whenever `p̃_t` places mass on `O_t \ P_t`.
- **Counterexamples (`Papers/arxiv_2403_04033/ErrataUpperBounds.lean`)**:
  - `counterexample_literalPessimisticKappa_fails` (`X_act = closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 1)`, `b = 1 / 2`, `T = 1`, `δ = exp (-1 / 40)`, `linearScalingMapping`): proves `literalPessimisticKappa = 0 < 1 / 4 ≤ optimalKappa` and `constrainedRegret = 1 / 4` exceeds the `literalPessimisticKappa` bound with probability `1`.
  - `counterexample_literalPessimisticKappa_fails_posProb` (`b = 1 / 100`, `T = 625`, `δ = 1 / 4`, `0 < 1 - 3 * δ = 1 / 4`): proves `literalPessimisticKappa = 0` while `constrainedRegret = 625 * (99 / 200)` exceeds the `literalPessimisticKappa` bound everywhere (`P.real = 0 < 1 - 3 * δ`).
- **Amended formalization (`Papers/arxiv_2403_04033/Defs.lean`, `MainUpperBound.lean`, `RelaxationMappings.lean`)**: Define `optimalKappa` (`optimalKappaOn`) over `IsSupportedProbMeasure q (optimisticSet A_set (F_seq t) x')` (matching the proofs of Lemmas 5.1, 5.2, 5.5, and 6.1), and retain `literalPessimisticKappa` solely to document the discrepancy here.

---

### E4. Omitted Azuma–Hoeffding Concentration Term in Lemma 4.4

- **Compiled locations**: `sec_main_results.tex` (Lemma 4.4, lines 75–80) and `sec_appendix.tex` (lines 228–274).
- **Note**: In `sec_appendix.tex` line 271, the proof transfers `regretol(T, δ)` (an expected-loss guarantee for randomized `p_t = Oracle_OL(x_t, O_t)`) directly to the realized regret `regret_T = ∑ ℓ(a_t, x_t, y_t) - min ...` without applying Azuma–Hoeffding concentration on `∑ (ℓ(a_t) - E_{p_t}[ℓ])`. At `T = 2`, a randomized online-learning oracle can achieve expected regret `0` with probability `1` while realized regret is positive with probability `1 / 4`.
- **Counterexample (`Papers/arxiv_2403_04033/ErrataUpperBounds.lean`)**: `counterexample_longTerm_realized_regret_without_azuma` (`T = 2`, `A = A₀ = Fin 2`, `δ = 1 / 10`, alternating losses, uniform sampling `unif2` on `Fin 2 → Fin 2`) proves `SatisfiesOnlineRegressionOracle`, `SatisfiesOnlineLearningOracle ... 0`, and conditional-expectation identities all hold, yet `P.real {ω | constrainedRegret ... ≤ 0} = 3 / 4 < 4 / 5 = 1 - 2 * δ`.
- **Amended formalization (`Papers/arxiv_2403_04033/MainUpperBound.lean`)**: `longTerm_realized_regret_and_violation_bound` adds the `Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))` Azuma–Hoeffding concentration term for realized `constrainedRegret` at confidence `1 - 3 * δ`, while `longTerm_expected_regret_and_violation_bound` and `longTerm_deterministic_regret_and_violation_bound` prove the `1 - 2 * δ` bounds for expected regret over `p_t` and deterministic point-mass outputs `Measure.dirac (a_t)`.

---

### E5. Lower-Bound Regularity Gaps (Lemma 4.5 Infinite Classes and Proposition 4.6 Fixed-`δ` Randomized Learners)

- **Compiled locations**: `sec_main_results.tex` (Lemma 4.5, lines 93–104; Proposition 4.6, lines 107–115; Theorem 4.7, lines 119–128) and `sec_appendix.tex` (lines 277–327).
- **Discrepancies**:
  - **E5a (Lemma 4.5 Property 2)**: On `A = Fin 2`, `A₀ = {0}`, `ℓ = ![1, 0]`, and `F = {![0, 0]} ∪ {![-1/(n+2), 1/(n+2)] : n ∈ ℕ}`, `F` is infinite (compact in the product topology) and has eluder dimension `≤ 2` at every scale `ε > 0`. For `fStar = 0`, `zHat ≡ 0`, and `φ(T) = √T`, every `f_n` satisfies `∑_{s<T} (f_n(0) - 0)^2 ≤ √T` once `T` is small relative to `(n+2)^4`, so `P_t = {0}` for all `t`, giving `lim (1/T) ∑ V_κ = 1` for every `κ ≥ 0` and every valid mapping `M`, while NO `P* ⊇ {0}` is non-expandable (`1` cannot be in `P*` since `ℓ 1 = 0`, yet `fStar 1 = 0` so no `f ∈ F` with `f 0 = 0` gives `f 1 > 0`).
  - **E5b (Proposition 4.6 Fixed-`δ` Randomized Learners)**: Proposition 4.6 asserts that at fixed `δ ∈ (0, 1)`, any `(1 - δ)`-safe learner suffers `regret_T ≥ T * c*`. When `|A \ P*| ≥ ⌈1/δ⌉` (e.g., `δ = 1/2`, `A = Fin 3`, `P* = {0}`, `F = {0, ![0, 1, 0], ![0, 0, 1]}`, `ℓ = ![1, 0, 0]`), a learner that samples uniformly from `{1, 2}` on round `0` and commits to that arm violates each `f ∈ F` with probability at most `1/2 = δ` while achieving `constrainedRegret = 0 < T * 1` with probability `1`.
- **Counterexamples (`Papers/arxiv_2403_04033/ErrataLowerExamples.lean`)**: `counterexample_lem_lb2_infinite_compact_class` (E5a) and `counterexample_prop_lb1_fixed_delta_randomized` (E5b).
- **Amended formalization (`Papers/arxiv_2403_04033/LowerBound.lean`)**: `exists_nonExpandableSuboptimalSafeSet_of_liminf_stepTradeoff` assumes `F.Finite`; `not_isLittleOAtTop_regret_of_almostSure_safe` and `not_isLittleOAtTop_regret_of_highProb_safe` formalize the `δ = 0` almost-sure and `δ → 0` universal high-probability (`δ < 1 / m`, `m = |A \ P*|`) lower bounds matching the finite-action construction.

---

### E6. GLM Link Derivative Bounds Restricted to `[-1, 1]` Instead of `[-(D_a + b), D_a + b]`

- **Compiled locations**: `sec_examples.tex` (Lemma 5.5, lines 66–69) and `sec_appendix.tex` (Lemma C.2, lines 432–459; proof of Lemma 5.5, lines 460–512).
- **Note**: Section 5.3 defines `c_lo = min_{β ∈ [-1, 1]} σ'(β)` and `c_hi = max_{β ∈ [-1, 1]} σ'(β)`, yet applies the Mean Value Theorem to `σ(⟨w, a⟩ - b)` for `‖w‖ ≤ 1` and `a ∈ X_act` with `‖a‖ ≤ D_a`, where `⟨w, a⟩ - b ∈ [-(D_a + b), D_a + b]` can lie far outside `[-1, 1]` when `D_a > 1 + b` (or even `b ≥ 1`).
- **Counterexample (`Papers/arxiv_2403_04033/ErrataLowerExamples.lean`)**: `counterexample_glm_derivative_bound_on_unit_interval` (`σ(z) = (2 / π) * arctan z`, `d = 1`, `b = 20`, `D_a = 100`, `D_ℓ = 1 / 200`, `c_low = 1 / π`, `c_high = 2 / π` on `[-1, 1]`) proves all stated assumptions hold, yet `scalingFactor P_t aTilde = 1 / 5 < 20 / (20 + π * Δ(aTilde))` (violating Lemma C.2) and `(c_high / c_low) * D_ℓ * D_a / (b * c_low) = π / 20 < 2 / 5 ≤ optimalKappa` (violating Lemma 5.5).
- **Amended formalization (`Papers/arxiv_2403_04033/RelaxationMappings.lean`)**: `le_scalingFactor_pessimisticSet_glm` and `glm_optimalKappa_le` require `c_lo ≤ deriv σ z ≤ c_hi` on `[-(D_a + b), D_a + b]`.

---

### E7. Section 5.1 `argmax` Domain Typo (`a ∈ A` Instead of `a ∈ P_t`)

- **Compiled location**: `sec_examples.tex` (line 14, definition of `a_Δ`).
- **Note**: Line 14 writes `a_Δ := argmax_{a ∈ A} Δ_{F_t}(a)` over the entire action space `A` instead of `a ∈ P_t`, even though line 25 and Lemma 5.1 rely on playing `a_Δ` inside `P_t` (so `Map_t(p̃_t) ∈ Δ(P_t)` is supported on `P_t` and preserves safety).
- **Counterexample (`Papers/arxiv_2403_04033/ErrataLowerExamples.lean`)**: `counterexample_mab_argmax_over_all_actions_unsafe` (`A = Fin 3`, `A₀ = {0}`, `P_t = {0, 1}`, `2 ∉ P_t`, `classWidth = ![1/2, 0, 3/2]`) shows the global `argmax` picks unsafe action `2` (`f₀ 2 = 1 > 0`), whereas `mabMaxWidthAction` (`argmax` over `P_t`) selects `0 ∈ P_t`.

---

### E8. Unanchored Boltzmann Scalar Feedback Shift-Invariance Obstruction (`sec_extensions.tex` Section 6.2)

- **Compiled location**: `sec_extensions.tex` (Section 6.2, lines 20–22).
- **Note**: Section 6.2 models scalar feedback as drawing one of `m` constraints `i ∈ [m]` with probability proportional to `exp(f^*_i(a_t, x_t))` (`boltzmannChoicePMF`) and claims that running a multinomial logistic regression oracle over `F^m` yields squared-error guarantees suitable for constrained online learning. However, `boltzmannChoicePMF` is invariant under uniform additive shifts `f^*_i ↦ f^*_i + c` (`boltzmannProb_add_const`, `boltzmannChoicePMF_add_const`), whereas constraint safety (`f^*_i(a, x) ≤ 0`) depends critically on the zero threshold. Any uniformly safe model `fSafe ≡ -(1 / 2)` and unsafe model `fUnsafe ≡ 1 / 2` generate the exact same `(1/2, 1/2)` feedback distribution on `Fin 2`, making `f^*_i` unidentifiable from Boltzmann choices alone.
- **Counterexample (`Papers/arxiv_2403_04033/ErrataLowerExamples.lean`)**: `counterexample_boltzmann_unanchored_unidentifiable` (`m = 2`, `A = X = Unit`, `fSafe ≡ -(1/2)`, `fUnsafe ≡ 1/2`) proves identical `boltzmannChoicePMF` distributions, `IsSafeAction` separation, minimax expected squared-error lower bounds `1 / 2 ≤ max ...` at `T = 1` and `(T : ℝ) / 2 ≤ max ...` for all `T ≥ 1` (for both deterministic predictors and randomized measure estimators), joint impossibility of `SatisfiesOnlineRegressionOracle` for both models whenever `δ < 1 / 2` and `regOR < T / 4`, and ≥ `1 / 2` safety classification error.
- **Amended formalization (`Papers/arxiv_2403_04033/BoltzmannRegression.lean`)**: Anchoring the multinomial model with an extra `0`-logit baseline/no-violation category `none` (`anchoredBoltzmannPMF` on `Option (Fin m)`, assigning `none` probability `1 / (1 + ∑_j exp(z_j))` and `some i` probability `exp(z_i) / (1 + ∑_j exp(z_j))`) breaks shift invariance, makes `anchoredBoltzmannLogPart` `lam`-strongly convex on `[-B, B]^m` (`anchoredBoltzmann_bregman_ge` with `lam = exp(-B) / (1 + m * exp B)^2`), and allows `anchoredBoltzmannRegret_to_sqError_prob_ge` to deduce simultaneous high-probability `SatisfiesOnlineRegressionOracle` guarantees for all `m` constraints from multinomial logistic regret via Freedman's inequality (`3 ≤ T`, `δ ∈ (0, 1)`).

---

### Minor Typographic Notes (Non-Semantic)

1. `sec_examples.tex` line 9 (Assumption 5.1): writes `f(a) - f(a)` inside the display equation; the prose and intended meaning are `|f(a) - f'(a)| ≥ Δ₀` (`IsActionSeparatedOn` in `RelaxationMappings.lean`).
2. `sec_main_results.tex` line 13: says "optimistic sets" instead of "pessimistic sets" in Proposition 4.2.
3. `sec_main_results.tex` lines 57–58 & `sec_appendix.tex` lines 189–190, 200–210: write `√(T log(δ⁻¹))` without the `√2` factor present in lines 46 & 178 (`√(2 T log(δ⁻¹))`), and `sec_appendix.tex` line 139 writes `20` where line 138 gives `4 Reg_OR` (carried as `4` in `MainUpperBound.lean`).
4. `sec_extensions.tex` line 5 (`F_{Polytopic}`): writes `F ∈ ℝ^{d × m}` while referencing rows `F_i ∈ ℝ^d` (`i ∈ [m]`, i.e., `m × d` matrix / `Fin m → EuclideanSpace ℝ (Fin d)`), and uses `b ∈ ℝ` with `‖F_i‖ ≤ 1` matching positive `b` from Section 5.2.
5. `sec_appendix.tex` line 6 has a trailing `s`, and line 19 writes `\tilde{ℓ}(\hat{z}_t - z_t)` for the two-argument link loss `\tilde{ℓ}(\hat{z}_t, z_t)` defined on line 13.

## Source & Attribution

- **Title**: *Online Learning with Unknown Constraints*
- **Author(s)**: Karthik Sridharan, Seung Won Wilson Yoo
- **Copyright**: Copyright © 2024 Karthik Sridharan, Seung Won Wilson Yoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.04033 (`arXiv:2403.04033v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the compiled mathematical results of Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"* (`arXiv:2403.04033v1`), inside `namespace Papers.arxiv_2403_04033` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Every theorem and proof compiles `sorry`-free under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

Where compiled statements in `arXiv:2403.04033v1` fail under the stated hypotheses as written, the exact discrepancies are proved via compiling counterexamples in `ErrataUpperBounds.lean` and `ErrataLowerExamples.lean` and documented in `## Formalization Notes`, alongside the amended theorems proved in the main modules.

## Module Map

- `Papers/arxiv_2403_04033/Defs.lean` — Core problem objects (`IsSafeAction`, `safeSet`, `hindsightSafeSet`, `cumLoss`, `fixedActionLoss`, `bestSafeLoss`, `constrainedRegret`), confidence version spaces (`initialSafeClass`, `versionSpace`, `pessimisticSet`, `optimisticSet`), oracle predicates (`IsSupportedProbMeasure`, `SatisfiesOnlineRegressionOracle`, `SatisfiesOnlineLearningOracle`), loss-width tradeoffs (`stepTradeoff`, `optimalKappaOn`, `optimalKappa`, `literalPessimisticKappa` in `ℝ≥0∞`), and infimized eluder complexities (`eluderComplexityTerm`, `eluderComplexityBound`, `eluderComplexityTermBounded`, `eluderComplexityBoundBounded`).
- `Papers/arxiv_2403_04033/Setup.lean` — Section 3 and Appendix A: strongly convex link potentials and losses (`IsStronglyConvexLink`, quadratic/logistic witnesses), high-probability link-regret to squared-error reduction via exponential supermartingale concentration (`satisfiesOnlineRegressionOracle_of_linkRegret`), non-constructive sequential-Rademacher online learning oracle existence via Sion's minimax theorem (`exists_onlineLearningOracle_le_two_mul_sequentialRademacher`), and action-context eluder characterizations.
- `Papers/arxiv_2403_04033/MainUpperBound.lean` — Section 4.1 and Appendix B.1: version-space optimism/pessimism (Propositions 4.1–4.2), threshold width counts and cumulative width bounds (Lemmas B.2–B.3), main constrained regret bounds (Theorem 4.3), saddle-point optimal mapping (`Map^κ`), long-term constraint guarantees (Lemma 4.4), and the `A₀ = {0}` linear lower-bound construction.
- `Papers/arxiv_2403_04033/LowerBound.lean` — Section 4.2 and Appendix B.6: context-free lower bounds (Lemma 4.5, Proposition 4.6, and Theorem 4.7 on the impossibility of `o(T)` regret for safe learners), causal history invariance (`prob_trajectory_eq_of_eq_on_set`), and concrete finite-action witnesses.
- `Papers/arxiv_2403_04033/LinearConstructiveOracle.lean` — Algorithm 3 and Lemma 5.3: projected online gradient descent over `convexHull ℝ O_t` paired with Carathéodory decomposition (`caratheodoryMeasure`, `linearConstructiveOracleDist`) and the Section 6.2 Boltzmann scalar feedback model (`boltzmannProb`, `boltzmannNegLogLikelihood`).
- `Papers/arxiv_2403_04033/RelaxationMappings.lean` — Sections 5.1–5.3 and Appendix C.1: optimistic-to-pessimistic mappings and `optimalKappa` bounds for finite action spaces (`mabMapping`, Lemma 5.1), single linear constraints with `ℓ₁`/`ℓ_∞` duality (`scalingFactor`, `linearScalingMapping`, Lemma C.1, Lemma 5.2), and generalized linear constraints (`glmConstraintClass`, Lemma C.2, Lemma 5.5).
- `Papers/arxiv_2403_04033/PolytopicBounds.lean` — Bounded-action linear eluder complexity (`linearActionClassSub`, `eluderDim_linearActionClass_sub_le`), shifted Vovk–Azoury–Warmuth regression (`linearVawZHat`, `linearVawVersionSpace`), and Section 6.1 / Appendix D polytopic extensions (`polytopicPessimisticSet`, `polytopicOptimisticSet`, `polytopicWidth`, `polytopicOptimalKappa`, `polytopicScaledOracleDist`, Lemma D.1, Lemma 6.1, and finite-sample bounded-feedback Corollary 6.2).
- `Papers/arxiv_2403_04033/Corollaries.lean` — Single-constraint and bounded-feedback polytopic finite-sample bounds and order-of-magnitude `Big-O` reductions (`cor_linear_algorithm_bigO`, `cor_polytopic_algorithm_bigO`, and unconditional `log (2 + T / (d * δ))` companions), `polytopic_bigO_of_regOR_le`, Section 5.2 `ℓ₁`/`ℓ_∞` duality and `O(log d)` eluder bounds (`linfActionClassSub`, `initialSafeClass_linearConstraintClass_l1Ball_eq`, `eluderDim_linfActionClass_sub_le_of_l1`, `linf_eluder_log_factor_le`), together with joint non-vacuity domain witnesses (`exists_joint_cor_linear_algorithm_witness`).
- `Papers/arxiv_2403_04033/PolytopicSubgaussian.lean` — Unclipped Vovk–Azoury–Warmuth forecaster (`linearVawUnclippedZHat`) and unbounded conditionally `R^2`-sub-Gaussian / independent standard normal (`gaussianReal 0 1`) Corollary 6.2 theorems (`vaw_euclidean_sq_error_prob_le_of_subgaussian`, `cor_polytopic_algorithm_subgaussian_bound`, `cor_polytopic_algorithm_subgaussian_bigO`, `cor_polytopic_algorithm_gaussian_bigO`, and `_unconditional` companions).
- `Papers/arxiv_2403_04033/AdaptiveKappa.lean` — Section 4.1 adaptive-`κ` mixing over the doubling grid `{2 ^ i}_{i=0}^K` (`doublingGridCount`, `doublingGrid_stepTradeoff_factor_two`, `adaptiveKappaHedgeDist`, `adaptiveKappaHedge_regret_le`, `adaptiveKappaHedge_constrained_regret_bound`) and a `Fin 2` non-vacuity witness.
- `Papers/arxiv_2403_04033/BoltzmannRegression.lean` — Baseline-anchored multinomial Boltzmann logistic regression (`anchoredBoltzmannProb`, `anchoredBoltzmannPMF`, `anchoredBoltzmann_bregman_ge`, `anchoredBoltzmannRegret_to_sqError_prob_ge`) repairing the Section 6.2 scalar-feedback unidentifiability obstruction via Freedman's inequality, plus a `Fin 3 × Fin 3 × Fin 3` non-vacuity witness.
- `Papers/arxiv_2403_04033/ErrataUpperBounds.lean` — Formalized counterexamples E1–E4 showing the compiled upper-bound gaps in Lemma B.3, Theorem 4.3, and Lemma 4.4.
- `Papers/arxiv_2403_04033/ErrataLowerExamples.lean` — Formalized counterexamples E5a–E5b, E6, E7, and E8 covering Lemma 4.5, Proposition 4.6, Lemma C.2 / Lemma 5.5, the Section 5.1 `argmax` typo, and Section 6.2 unanchored Boltzmann feedback shift-invariance.

## Faithful Scope & Repaired Assumptions

- **Upper bounds (`MainUpperBound.lean`, `Setup.lean`, `AdaptiveKappa.lean`)**: Formalized with boundedness, regularity, and measurability conditions explicit, incorporating the repaired width-sum additive term `4 * B_f * (eluderDim F₀ α).toNat` inside the `sInf` (`eluderComplexityBoundBounded`), `optimalKappa` (`optimalKappaOn`, `literalPessimisticKappa`) typed in `ℝ≥0∞` over `Δ(O_t)` with an explicit `≠ ⊤` finiteness guard in `main_constrained_regret_bound_randomized` (preventing Mathlib real `/ 0` and unguarded `sSup` collapse to `0`), and Azuma–Hoeffding concentration on both conditional width sums (for randomized `p_t`) and realized losses in Lemma 4.4. The adaptive-`κ` mixture over `{2 ^ i}` (`sec_main_results.tex:70`) is proved for full-information Hedge over `p_cand` (as all candidate maps' expected losses are evaluated) with additive regret `√(T log T)` rather than multi-armed bandit EXP3.
- **Lower bounds (`LowerBound.lean`)**: Lemma 4.5 assumes finite `F` (see E5a in `## Formalization Notes`), and Proposition 4.6 quantifies over `δ → 0` (universal high-probability safety across small `δ > 0`) and almost-sure safety (see E5b in `## Formalization Notes`).
- **Examples & Extensions (`RelaxationMappings.lean`, `PolytopicBounds.lean`, `Corollaries.lean`, `PolytopicSubgaussian.lean`, `BoltzmannRegression.lean`)**: Lemma C.2 and Lemma 5.5 require derivative bounds on `[-(D_a + b), D_a + b]` (see E6 in `## Formalization Notes`), and `mabMaxWidthAction` maximizes over `P_t` (see E7 in `## Formalization Notes`). Polytopic constraints intersect explicitly with `X_act` in `polytopicPessimisticSet` / `polytopicOptimisticSet`, enforce non-empty `1 ≤ m` guards on `polytopicWidth`, `polytopicScaledOracleDist`, and `ℝ≥0∞`-valued `polytopicOptimalKappa`, and cover Corollary 6.2 (`sec_extensions.tex:7–17`) both for uniformly bounded feedback (`PolytopicBounds.lean`, `Corollaries.lean`) and for unbounded conditionally `R^2`-sub-Gaussian and independent standard normal (`gaussianReal 0 1`) feedback via an unclipped VAW forecaster (`PolytopicSubgaussian.lean`). The literal `log (T / (d * δ))` reductions (`cor_linear_algorithm_bigO`, `cor_polytopic_algorithm_bigO`, `cor_polytopic_algorithm_subgaussian_bigO`, `cor_polytopic_algorithm_gaussian_bigO`) explicitly guard log-positivity (`2 * d ≤ T`, `δ ∈ (0, 1 / 2]`) and are paired with unconditional `log (2 + T / (d * δ))` companion theorems. Section 6.2 (`sec_extensions.tex:20–22`) formalizes the literal unanchored Boltzmann model (`LinearConstructiveOracle.lean`), proves its additive shift-invariance obstruction (see E8 in `## Formalization Notes`), and provides the baseline-anchored multinomial logistic regression reduction to simultaneous squared-error guarantees across `m` constraints (`BoltzmannRegression.lean`). The commented-out `cor:ex:multiplegeneralconstraints` and Sections 6.3–6.4 (`sec_extensions.tex:23–58`) as well as the uncompiled orphan `sec_conclusion.tex` are excluded per compiled source scope.
