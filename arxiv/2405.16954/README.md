# Convergence of SGD with Momentum in the Nonconvex Setting (`arXiv:2405.16954`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Junwen Qiu, Bohao Ma, and Andre Milzarek, *"Convergence of SGD with momentum in the nonconvex setting: A time window-based analysis"* (`arXiv:2405.16954v3`, 2024).

## Formalization Notes

All items below refer to the compiled preprint `arXiv:2405.16954v3` (submitted 2024-05-27, revised 2024-12-27).

### 1. Extrapolated `SGD` (`λ = 0`, `ν > 0`) in Lemmas 3.3, 3.4, and 4.3

#### Locations in the Paper

- **Lemma 3.3** (first inequality, Equation (10)) and its proof in Appendix A (specifically the step-size requirement `L ν α_{γ_k} ≤ λ ι`).
- **Lemma 3.4** and its proof in Appendix A (specifically the step-size requirement `L ν^2 α_{γ_k} ≤ λ^2 / 80`).
- **Lemma 4.3** and its proof in Appendix A.

#### Note

The statements of Lemma 3.3, Lemma 3.4, and Lemma 4.3 allow all `λ ∈ [0, 1)` and `ν ≥ 0`. However:

1. The proof of Lemma 3.3 imposes `L ν α_{γ_k} ≤ λ ι`, and the proof of Lemma 3.4 imposes `L ν^2 α_{γ_k} ≤ λ^2 / 80`. When `λ = 0` and `ν > 0`, positive step sizes `α_{γ_k} > 0` violate both inequalities.
2. When `λ = 0`, `z^k = x^k` for every `k ≥ 1`, so `‖z^{γ_k} - x^{γ_k}‖ = 0` and `ℳ(x^{γ_k}, z^{γ_k}) = f(x^{γ_k})`. When `ν > 0`, the extrapolation step at `γ_k` uses `x^{γ_k} + ν(x^{γ_k} - x^{γ_k - 1})`, whose gradient depends on the nonzero momentum difference `x^{γ_k} - x^{γ_k - 1}` even if `x^{γ_k} ∈ crit(f)` and `s_k = 0`. Thus `‖x^{γ_k + 1} - x^{γ_k}‖` (and hence `d_k`) can be strictly positive while the right-hand side of Equation (10) in Lemma 3.3 vanishes, and while `Ψ_k - Ψ_{k+1} + u_k^ϑ ≤ 0` and `ℳ(x^{γ_{k+1}}, z^{γ_{k+1}}) - ℳ(x^{γ_k}, z^{γ_k}) ≤ 0`.

#### Lean Counterexamples (Genuine `SGDM` Processes on `Ω = ℕ × Bool × Bool`)

For every `ν > 0`, `Papers/arxiv_2405_16954/WitnessesAndErrata.lean` constructs `f(y) = y^2 / 2` (`IsSmoothLowerBounded 1 0 f`, `HasLojasiewiczOnCrit f`), `α_k = (1 + ν)⁻¹ / (k + 1)` (`IsAdmissibleStepSize α (fun _ ↦ 1)`), natural filtration `ℱ_k = σ(x^0, ..., x^k)`, and `IsSGDMNoise e ℱ P 1` where at `ω₀ = (K_T, true, true)` (carrying strictly positive mass) and `k = K_T + 3`: `x^{γ_k}(ω₀) = z^{γ_k}(ω₀) = 0 ∈ crit(f)`, `s_k(ω₀) = 0`, `u_k(ω₀) = u_{k+1}(ω₀) = 0`, and `d_k(ω₀) > 0`. This refutes all three literal statements for every `K_T ≥ 1`:

- `Papers.arxiv_2405_16954.refute_literal_iterate_bound` (`WitnessesAndErrata.lean`)
- `Papers.arxiv_2405_16954.refute_literal_approx_descent` (`WitnessesAndErrata.lean`)
- `Papers.arxiv_2405_16954.refute_literal_kl_ineq` (`WitnessesAndErrata.lean`)

#### Amended Statements

Replacing `x^{γ_k}` in the first merit/difference argument by `meritFirst lam x (γ_k)` (defined in `Model.lean` as `x^{k - 1}` when `λ = 0` and `x^k` when `λ ≠ 0`) tracks `x^{γ_k} - x^{γ_k - 1}` when `λ = 0`, repairing all three lemmas uniformly for all `λ ∈ [0, 1)` and `ν ≥ 0` while preserving every downstream global, iterate-convergence, and rate theorem (Theorem 4.1, Theorem 4.2, Theorem 5.1, and Corollary 5.1). Under the exact parameter restriction `(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)`, the literal `x^{γ_k}` inequalities hold verbatim:

- Unified repairs: `iterate_bound_unified`, `ae_iterate_bound_unified` (`WindowBounds.lean`); `approx_descent_unified`, `ae_approx_descent_unified` (`ApproxDescent.lean`); `kl_window_ineq_unified` (`MeritKL.lean`).
- Literal `x^{γ_k}` statements under `(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)`: `ae_iterate_bound` (`WindowBounds.lean`); `approx_descent_all`, `ae_approx_descent` (`ApproxDescent.lean`); `kl_window_ineq` (`MeritKL.lean`).

### 2. Exponential-Clock Weight Exponent Sign in Theorem 5.1(b)

The statement of Theorem 5.1(b) writes `g(x) = x^p exp(rx)` (`p ≥ 0`), whereas its proof and the harmonic specialization in Corollary 5.1(b) use `g(x) = exp(rx) / x^p` (`p ≥ 0`). Formalizing `g(x) = x^q exp(rx)` in `ExpRateAnalysis.lean` (`convergence_rate_exp`) for arbitrary `q : ℝ` proves both cases simultaneously (`q = p ≥ 0` and `q = -p ≤ 0`).

### 3. Vector BDG Inequality Setting in Lemma A.1

In `ErrorEstimate.lean`, `hilbert_bdg_two` proves the `p = 2` vector maximal inequality in an arbitrary real Hilbert space (used in Lemma 3.2), while `vector_bdg_ineq` proves the general `p ∈ (1, ∞)` vector Burkholder–Davis–Gundy inequality in any finite-dimensional real inner-product space (`[FiniteDimensional ℝ E]`, matching the paper's `ℝ^d` setting).

## Source & Attribution

- **Title**: *Convergence of SGD with momentum in the nonconvex case: A time window-based analysis*
- **Author(s)**: Junwen Qiu, Bohao Ma, Andre Milzarek
- **Copyright**: Copyright © 2024 Junwen Qiu, Bohao Ma, Andre Milzarek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16954 (`arXiv:2405.16954v3`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, concrete Rademacher/Łojasiewicz witnesses, and counterexamples are proven under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Upfront formalization disclosures:

1. **Extrapolation `λ = 0, ν > 0` in intermediate window lemmas**: As documented in `## Formalization Notes`, the literal `x^{γ_k}` forms of Lemmas 3.3, 3.4, and 4.3 do not hold when `λ = 0` and `ν > 0`. Compiling counterexamples on `Ω = ℕ × Bool × Bool` are formalized in `WitnessesAndErrata.lean` (`refute_literal_iterate_bound`, `refute_literal_approx_descent`, `refute_literal_kl_ineq`). Replacing `x^{γ_k}` in the first slot with `meritFirst lam x (γ_k)` (`x^{γ_k - 1}` when `λ = 0`, `x^{γ_k}` when `λ > 0`) repairs every intermediate bound and preserves all downstream main results (Theorems 4.1, 4.2, 5.1, and Corollary 5.1) uniformly for all `λ ∈ [0, 1)` and `ν ≥ 0`; restricting to `(0 < lam ∧ lam < 1 ∧ 0 ≤ nu) ∨ (lam = 0 ∧ nu = 0)` recovers each literal inequality verbatim.
2. **Exponential-clock weight exponent sign (Theorem 5.1(b))**: The statement of Theorem 5.1(b) writes `g(x) = x^p exp(rx)` (`p ≥ 0`), whereas its proof and the harmonic specialization in Corollary 5.1(b) use `g(x) = exp(rx) / x^p` (`p ≥ 0`). Formalizing `g(x) = x^q exp(rx)` in `ExpRateAnalysis.lean` (`convergence_rate_exp`) for arbitrary `q : ℝ` proves both cases simultaneously (`q = p ≥ 0` and `q = -p ≤ 0`).
3. **Vector BDG setting (Lemma A.1)**: `hilbert_bdg_two` proves the `p = 2` vector maximal inequality in an arbitrary real Hilbert space (used in Lemma 3.2), while `vector_bdg_ineq` proves the general `p ∈ (1, ∞)` vector BDG inequality in any finite-dimensional real inner-product space (`[FiniteDimensional ℝ E]`, matching the paper's `ℝ^d` setting).

## Module Overview

All Lean declarations reside inside `namespace Papers.arxiv_2405_16954` (`Papers/arxiv_2405_16954.lean` re-exports all 15 leaf modules):

| Module | Paper sections / results | Main declarations |
|:--- |:--- |:--- |
| `TimeWindow.lean` | Section 3.2, Lemma 3.1, Equations (5), (14), (23) | `timeScale`, `timeClock`, `windowEnd`, `windowIndex`, `windowSet`, `IsAdmissibleStepSize`, `IsBasicStepSize`, `timeScale_windowIndex_mem_Icc` |
| `ChungRates.lean` | Lemma B.1, Theorem 5.1, Corollary 5.1 | `generalized_chung_rate_harmonic`, `generalized_chung_rate_subharmonic`, `ratePhi`, `ratePsi`, `polyRatePhi`, `polyRatePsi` |
| `ScheduleRates.lean` | Theorem 4.2, Corollary 5.1 (and proof) | `tsum_rpow_neg_le`, `polyStepSchedule`, `isBasicStepSize_polyStepSchedule`, `summable_polyStepSchedule_sq_mul_rpow`, `timeClock_harmonic_bounds`, `summable_harmonic_exp_sq` |
| `Model.lean` | Section 2, Assumptions 2.1–2.3, Equations (4), (7), (9), (12), (13) | `IsSGDMSeq`, `IsSGDMProcess`, `IsSGDMNoise`, `IsSmoothLowerBounded`, `HasSmoothLojasiewiczAt`, `HasLojasiewiczOnCrit`, `auxZ`, `meritFirst`, `windowDiam`, `canonicalWindow`, `merit`, `meritGrad` |
| `ErrorEstimate.lean` | Lemma A.1, Equation (6), Lemma 3.2 | `hilbert_bdg_two`, `vector_bdg_ineq`, `aggError`, `errorEvent`, `prob_errorEvent_eq_one`, `ae_mem_errorEvent` |
| `WindowBounds.lean` | Lemma 3.3 | `iterateBoundIota`, `iterate_bound_unified`, `ae_iterate_bound_unified`, `ae_iterate_bound` |
| `ApproxDescent.lean` | Lemma 3.4 | `approx_descent_unified`, `ae_approx_descent_unified`, `approx_descent_all`, `ae_approx_descent` |
| `GlobalConvergence.lean` | Section 4.1, Theorem 4.1 | `tailError`, `global_convergence_pathwise`, `global_convergence` |
| `MeritKL.lean` | Section 4.3, Lemmas 4.2 and 4.3 | `merit_smooth_lojasiewicz_at`, `klPotential`, `kl_window_ineq_unified`, `kl_window_ineq` |
| `IterateConvergence.lean` | Sections 4.2–4.3, Theorem 4.2, Remark 4.1 | `boundedSubseqEvent`, `limitIter`, `tendsto_of_summable_windowDiam`, `iterate_convergence_pathwise`, `iterate_convergence_event_prob_eq_one`, `iterate_convergence_on_boundedSubseqEvent` |
| `RateAnalysis.lean` | Section 5.1, Theorem 5.1(a) | `HasMeritLojasiewiczAt`, `merit_smooth_lojasiewicz_at_exists`, `merit_sub_kl_recursion`, `convergence_rate_rpow_pathwise`, `convergence_rate_rpow` |
| `ExpRateAnalysis.lean` | Section 5.1, Theorem 5.1(b) | `clampedExpWeight`, `convergence_rate_exp_pathwise`, `convergence_rate_exp` |
| `PolynomialRates.lean` | Section 5.1, Corollary 5.1(a)–(b) | `local_rate_lt_one`, `local_rate_one`, `local_rate`, `polyRate_optimal_gamma`, `polyRatePhi_ge_tadic` |
| `RademacherWitness.lean` | Section 3.1, Corollary 5.1 witness | `nonconvexSinQuad`, `sgdmSeq`, `nonconvex_sgdm_witness`, `section3_1_non_summable_sgd` |
| `WitnessesAndErrata.lean` | Lemmas 3.3, 3.4, and 4.3 (`λ = 0, ν > 0` counterexamples) | `refute_literal_iterate_bound`, `refute_literal_approx_descent`, `refute_literal_kl_ineq` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2405_16954
```
