# Validated Numerics for Algebraic Path Tracking (`arXiv:2401.17973v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of *Validated numerics for algebraic path tracking* by Alexandre Guillemot and Pierre Lairez (`arXiv:2401.17973v1`, `path-continuation.tex`), together with the compiling counterexamples and amended definitions formalized in Lean 4 under `Papers.arxiv_2401_17973`.

---

### 1. Grow-loop center variable in Algorithm 2 (`algo:refine`, line 671)

- **Compiled location**: `path-continuation.tex:671` (Algorithm 2, grow-loop line).
- **Note**: Line 671 reads `while 2s <= 1 and M(□f, □df, x, 2s, U, τ): s <- 2s`, invoking Algorithm 1 around the initial input center `x` instead of the current refined center `y`. This differs from the Section 4.1 prose (`path-continuation.tex:592-593`: *"check if, by chance, `(y, 2s, U)` is also a `τ`-Moore box"*), and Theorem 4.3 (`path-continuation.tex:684-690`) does not hold as written whenever `y ≠ x` and `s` has shrunk enough that `(x, 2s, U)` passes `M` while `(y, 2s, U)` does not.
- **Counterexample (`Papers/arxiv_2401_17973/ErratumRefine.lean`)**: `erratum_algo_refine_line671` constructs the 1D polynomial circuit `erratum1Circuit` ($f(z) = (z - \tfrac{36}{127}(1+i)) + \tfrac{3}{128}z^{13}$) over `rationalExactModel` with input `(7/8)`-Moore box `(x, r, A) = (0, 1/2, 127/128)` and `τ = 109/125`. After one quasi-Newton step to `y = (9/32)(1+i)` and one radius halving to `s = 1/4`, `(y, s, U)` is certified as a `τ`-Moore box and `algoM ... x (2 * s) U τ = true`, yet `(y, 2 * s, U)` fails to be a `ρ`-Moore box for every `ρ : ℝ`.
- **Repair in formalization**: `refineGrow` (`Papers/arxiv_2401_17973/Refinement.lean`) checks `algoM ... y (2 * s) U τ = true` around the refined center `y`.

---

### 2. Subinterval in halved-step acceptance test in Algorithm 4 (`algo:track:fast`, line 1238)

- **Compiled location**: `path-continuation.tex:1236-1238` (Algorithm 4).
- **Note**: After the first test on `[0, h]` fails (line 1235), line 1236 halves `h <- h / 2`, and line 1238 tests `||K([0, h / 2])||_□ > 7 / 8` rather than `||K([0, h])||_□ > 7 / 8`, while line 1242 advances `t <- t + h`. Consequently, acceptance certifies `K` only on `[0, h / 2]` (a quarter of the candidate step before halving) while advancing by `h` (half of the candidate step), allowing `t + h` to step past a singularity outside `maximalInterval`.
- **Counterexample (`Papers/arxiv_2401_17973/ErratumTrackHalving.lean`)**: `erratum_algo_track_fast_line1238` uses `erratum2Circuit` ($F_t(z) = (1 - 4t)z$) over `rationalExactModel` with initial `(7/8)`-Moore box `(0, 1, 1)` at `t = 0, h₀ = 1/2` (whose maximal regular zero interval is `maximalInterval_erratum2Circuit = (-∞, 1/4)`, so `1 ∉ I`). On step 1, `h_cand = 5/8` fails the `[0, 5/8]` test (`5/2 > 7/8`), `h_halved = 5/16` passes the double-halved `[0, 5/32]` test (`5/8 ≤ 7/8`), and advancing to `t₁ = 5/16 > 1/4` yields a triple `(x₁, r', A)` that is not a `ρ`-Moore box for `F_{t₁}` for any `ρ, r' : ℝ`.
- **Repair in formalization**: `trackFastStep` (`Papers/arxiv_2401_17973/Predictors.lean`) evaluates `fastStepAccepts` on the halved interval `[0, h']` (`h' = h_cand / 2`) after halving.

---

### 3. Unclamped final step size in Algorithm 4 (`algo:track:fast`, lines 1242–1243)

- **Compiled location**: `path-continuation.tex:1242-1243` (Algorithm 4).
- **Note**: Line 1227 initializes `h <- 1 / 2`, line 1230 multiplies `h <- (5 / 4) * h`, and line 1242 unconditionally updates `t <- t + h` while the loop condition is `while t < 1`. Without clamping `h <= 1 - t` (e.g., `h <- min((5/4) * h, 1 - t)`), the final step can overshoot `t = 1` and return a Moore box for `F_{t_N}` with `t_N > 1` rather than for `F_1`, contradicting Theorem 6.1 (`path-continuation.tex:1262-1264`).
- **Counterexample (`Papers/arxiv_2401_17973/ErratumTrackClamping.lean`)**: `erratum_algo_track_fast_lines1242_1243` constructs `erratum3Circuit` ($F_t(z) = z - 8t$, maximal interval `Set.univ` with exact branch `Z_t = 8t`) over `rationalExactModel`. Starting from `(0, 1/8, 1)` at `t = 0, h₀ = 1/2`, two accepted unclamped steps (`h₁ = 5/8`, `h₂ = 25/32`) terminate at `t₂ = 45/32 > 1` and `x₂ = 45/4`, which is not a `ρ`-Moore box for `F_1` for any `ρ : ℝ`.
- **Repair in formalization**: `fastStepCandH st` (`Papers/arxiv_2401_17973/Predictors.lean`) defines the candidate step as `min ((5 / 4) * st.h) (1 - st.t)`.

---

### 4. Uncertified rounded predictor midpoint in Algorithm 4 (`algo:track:fast`, line 1243)

- **Compiled location**: `path-continuation.tex:1243` (Algorithm 4).
- **Note**: While `K([0, h]) <= 7 / 8` certifies that `(X(h), r, A)` (the exact polynomial value `X(h)` evaluated at `h`) is a `(7/8)`-Moore box for `F_{t+h}`, line 1243 sets `x <- mid(X(h))` where `mid` includes adaptive outward rounding and predictor evaluation interval width. Without bounding `width(X(h))` or re-certifying `M(□F_{t+h}, □dF_{t+h}, mid(X(h)), r, A, 7/8)`, the rounded point `mid(X(h))` can deviate from exact `X(h)` far enough that `(mid(X(h)), r, A)` fails to be a Moore box for `F_{t+h}`, breaking the loop invariant for the subsequent `refine` call.
- **Counterexample (`Papers/arxiv_2401_17973/ErratumTrackMidpoint.lean`)**: Using a valid `AdaptiveIntervalModel` with relative outward rounding on non-`{0, ±1}` products (`rationalRoundedModel`, `u = 1/256`), `erratum_algo_track_fast_line1243` constructs `erratum4Circuit` ($F_t(z) = (z - 2t)(1 + 24(z - 2t))$) starting from `(0, 1/1024, 1)` at `t = 0, h = 5/8`. The Taylor-model certificate `||K([0, 5/8])||_□ ≤ 7/8` holds and exact `X(5/8) = 5/4` is a `(7/8)`-Moore box for `F_{5/8}`, yet `x₁ = mid(X(5/8)) = 5/4 - 5/2052` fails `IsMooreBox` for `F_{5/8}` for every `ρ : ℝ`.
- **Repair in formalization**: `fastStepAccepts` (`Papers/arxiv_2401_17973/Predictors.lean`) requires `vecBoxWidth (evalVecBoxTM ... (RealInterval.singleton b)) ≤ (1/8) * out.s` and `algoM ... (RealInterval.singleton (t + b)) (fastStepMid ...) out.s out.U (7/8) = true`.

---

### 5. Sign in the auxiliary stationary shift (Section 6.1, line 1123)

- **Compiled location**: `path-continuation.tex:1123` (Section 6.1, *Rationale*).
- **Note**: With velocity vector `v = -A · Ḟ_t(x)` (`path-continuation.tex:1115`, approximating `-dF_t(x)⁻¹ Ḟ_t(x)`), line 1123 defines `G_η(x) = F_{t+η}(x - η v)` and writes that it satisfies `Ġ_0(x) = 0` (line 1124). By the chain rule, `(d/dη)|_{η=0} F_{t+η}(x - η v) = Ḟ_t(x) - dF_t(x) v = 2 Ḟ_t(x)`, whereas the stationary shift is `F_{t+η}(x + η v)` (matching Algorithm 4 line 1232, `X <- x + v η`).
- **Counterexample (`Papers/arxiv_2401_17973/PredictorFormulas.lean`)**: `erratum_sec61_line1123` evaluates `erratum3Circuit` ($F_t(z) = z - 8t$) at `(t, x, r, A) = (0, 0, 1/8, 1)`, showing `v = 8` and `HasDerivAt (fun η ↦ F_{η}(x - η v)) (-16) 0` (`-16 ≠ 0`), while `stationaryShift_deriv_zero` proves `HasDerivAt (fun η ↦ F_{t+η}(x + η v)) 0 0`.

---

### 6. Quadratic coefficient in the Hermite cubic predictor (Section 6.3, line 1274)

- **Compiled location**: `path-continuation.tex:1274-1277` (Section 6.3, *Path tracking with a predictor*).
- **Note**: Using `w = v + v_prev` and `Δx = (x - x_prev) / h_prev` (`path-continuation.tex:1276`), line 1274 displays the quadratic term `(2 w - 3 Δx) η² / h_prev`, whose numerator expands to `2 v + 2 v_prev - 3 Δx`. However, the four Hermite interpolation conditions on line 1277 (`X(0) = x`, `X'(0) = v`, `X(-h_prev) = x_prev`, `X'(-h_prev) = v_prev`) uniquely require quadratic numerator `2 v + v_prev - 3 Δx`. With `2 w - 3 Δx`, the cubic fails to match `x_prev` and `v_prev` at `-h_prev`.
- **Counterexample (`Papers/arxiv_2401_17973/PredictorFormulas.lean`)**: `erratum_sec63_line1274` evaluates the compiled formula (`hermitePredictorPaperPoly`) at `h_prev = 1, x_prev = 0, v_prev = 1, x = 1, v = 1`, obtaining `P(-1) = 1 ≠ 0 = x_prev` and `P'(-1) = -1 ≠ 1 = v_prev`, whereas the corrected `hermitePredictorPoly` satisfies all four Hermite interpolation conditions and uniqueness (`hermitePredictor_unique`).

## Source & Attribution

- **Title**: *Validated numerics for algebraic path tracking*
- **Author(s)**: Alexandre Guillemot, Pierre Lairez
- **Copyright**: Copyright © 2024 Alexandre Guillemot, Pierre Lairez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17973 (`arXiv:2401.17973v1`); DOI: https://doi.org/10.1145/3666000.3669673; Proceedings of ISSAC 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical theorems, lemmas, propositions, definitions, and algorithms in Sections 2–6 of Guillemot and Lairez (*Validated numerics for algebraic path tracking*, `arXiv:2401.17973v1`), built over `Mathlib`, `TauCeti`, and `PaperLib` (`NumericalAnalysis.RealInterval` and `NumericalAnalysis.ComplexRectInterval`). Every theorem and counterexample is verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Scope

- **Covered (Sections 2–6)**:
  - Section 2 (Theorem 2.1): quantitative Moore criterion in finite-dimensional real normed spaces via Banach's fixed-point theorem.
  - Section 3 (Proposition 3.1, Algorithm 1, Lemma 3.2): arithmetic circuits and forward automatic differentiation, real `∞`-norm and Hausdorff metrics on boxes, adaptive-precision interval arithmetic (`AdaptiveIntervalModel` and `rationalExactModel`), Moore boxes, and interval certification.
  - Section 4 (Algorithm 2, Theorem 4.3, Lemmas 4.4–4.6): Moore box refinement, quasi-Newton convergence, root tracking, asymptotic analysis, and correctness/termination (incorporating the repaired grow-loop center test; see `## Formalization Notes`).
  - Section 5 (Section 5.1, Algorithm 3, Theorem 5.1, Lemma 5.2): maximal regular zero curve `(I, Z)` and ODE / boundary dichotomy via semialgebraic geometry, parametric interval extensions, step-halving path tracking, continuation invariant, and correctness/termination iff `1 ∈ I`.
  - Section 6 (Algorithm 4, Theorem 6.1, Sections 6.1–6.3): order-`ν` Taylor models and arithmetic, tangent velocity vector, corrected stationary parametric shift, predictor Moore-box operator `predictorKTM`, repaired tangent-predictor path tracking (`trackFastStep`, `thm_track_fast`), corrected Hermite cubic predictor polynomial and uniqueness, and theoretical step-length necessity.
  - Compiled-source discrepancy counterexamples: six concrete compiling counterexamples covering every compiled-source discrepancy identified during formalization (see `## Formalization Notes`).
- **Outside mathematical scope (Section 7)**: Section 7 (`Experiments`, Table 1 / `benchmarks.tex`, Figure 1 / `algpath_hc_comparison.tikz`) reports empirical Rust, Julia (`HomotopyContinuation.jl`), and `Macaulay2` timings and step counts rather than mathematical theorems, and is not formalized.

## Paper-to-Lean Correspondence

| Paper item (`path-continuation.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 2.1 | `moore_criterion` | `MooreCriterion.lean` |
| Section 3.1 (`ArithCircuit`, `∂`) | `ArithCircuit`, `ArithCircuit.partialCircuit` | `Circuits.lean` |
| Section 3.2–3.3 (`‖·‖`, `width`, `dist`, eq. (20)) | `realInfNorm`, `vecBoxWidth`, `vecBoxNorm`, `vecBoxDist_eq_hausdorffDist` | `BoxMetrics.lean` |
| Section 3.3 (eqs. (6)–(7), `F`) | `AdaptiveIntervalModel`, `boxMul_eq7`, `rationalExactModel` | `AdaptiveIntervals.lean` |
| Proposition 3.1 | `ArithCircuit.prop_lipschitz_continuity`, `ArithCircuit.evalBox_lipschitz_on_bounded` | `Circuits.lean` |
| Algorithm 1 & Lemma 3.2 | `IsMooreBox`, `mooreBox_criterion`, `algoM`, `lem_moore_interval` | `CircuitsAndMooreBoxes.lean` |
| Algorithm 2 & Theorem 4.3 | `refineBox`, `thm_refine` | `Refinement.lean` |
| Lemma 4.4 & Lemma 4.5 | `lem_convergence_y`, `lem_track_y` | `RefinementAlgo.lean` |
| Lemma 4.6 | `lem_refine_technical` | `RefinementTechnical.lean` |
| Section 5.1 (eq. (1), boundary dichotomy) | `maximalInterval`, `maximalCurve`, `hasDerivAt_maximalCurve`, `maximalCurve_boundary_dichotomy`, `unique_maximal_curve` | `MaximalZeroCurve.lean` |
| Section 5.2 (`□F_T`, `□dF_T`) | `paramEvalBox`, `paramEvalJacBox`, `lem_moore_param` | `PathTrackingBridge.lean` |
| Algorithm 3, Theorem 5.1, Lemma 5.2 | `trackStep`, `trackIter`, `trackOutput`, `lem_track`, `thm_track` | `PathTracking.lean` |
| Section 6.1 (`v = mid(-A · □Ḟ_t(x))`, stationary shift) | `tangentVel`, `hasDerivAt_paramShift`, `stationaryShift_deriv_zero` | `PredictorFormulas.lean` |
| Section 6.2 (Taylor models & `K` operator) | `TaylorModel`, `Encloses`, `evalBoxTM`, `squeezeTM`, `addTM`, `mulTM` | `TaylorModelCore.lean`, `TaylorModelArith.lean`, `TaylorModelCircuits.lean` |
| Section 6.3 (`K` certification & `O(h + u)` convergence) | `predictorKTM`, `isMooreBox_of_predictorKTM`, `vecBoxNorm_evalVecBoxTM_predictorKTM_le` | `TaylorModels.lean` |
| Algorithm 4 & Theorem 6.1 | `trackFastStep`, `trackFastIter`, `trackFastOutput`, `lem_track_fast`, `thm_track_fast` | `Predictors.lean` |
| Section 6.3 (Hermite cubic predictor & uniqueness) | `hermitePredictorPoly`, `hermitePredictorCoeffs`, `hermitePredictor_unique` | `PredictorFormulas.lean` |
| Section 6.3 (theoretical step-length necessity) | `mooreBox_step_necessity`, `predictorKTM_step_necessity` | `PredictorFormulas.lean` |

## Module Map

- `Papers/arxiv_2401_17973.lean` — Top-level umbrella importing all 27 paper modules.
- `Papers/arxiv_2401_17973/MooreCriterion.lean` — Section 2 Moore criterion (`moore_criterion`).
- `Papers/arxiv_2401_17973/BoxMetrics.lean` — Real `∞`-norm, matrix operator norm, box metrics, Hausdorff distance equivalence.
- `Papers/arxiv_2401_17973/AdaptiveIntervals.lean` — `AdaptiveIntervalModel`, interval bounds (6)–(7), `rationalExactModel`.
- `Papers/arxiv_2401_17973/Circuits.lean` — `ArithCircuit`, forward AD (`ArithCircuit.partialCircuit`), Lipschitz continuity (`ArithCircuit.prop_lipschitz_continuity`).
- `Papers/arxiv_2401_17973/CircuitsAndMooreBoxes.lean` — `IsMooreBox`, Algorithm 1 (`algoM`), `lem_moore_interval`.
- `Papers/arxiv_2401_17973/MaximalZeroCurve.lean` — Maximal regular zero interval and curve (`maximalInterval`, `maximalCurve`), ODE, boundary dichotomy.
- `Papers/arxiv_2401_17973/RefinementEstimates.lean` — Quantitative box width/norm estimates and analytic helpers for refinement.
- `Papers/arxiv_2401_17973/RefinementAlgo.lean` — Algorithm 2 state machine, `lem_convergence_y`, `lem_track_y`.
- `Papers/arxiv_2401_17973/RefinementTechnical.lean` — Nonterminating main-loop analysis (`lem_refine_technical`).
- `Papers/arxiv_2401_17973/Refinement.lean` — Repaired `refineGrow`, `refineBox`, and Theorem 4.3 (`thm_refine`).
- `Papers/arxiv_2401_17973/TaylorModelCore.lean` — `ArithCircuit.specializeParam`, core order-`ν` Taylor models, Horner evaluation, squeezing.
- `Papers/arxiv_2401_17973/TaylorModelArith.lean` — Taylor-model polynomial arithmetic and uniform coefficient norm bounds.
- `Papers/arxiv_2401_17973/TaylorModelCircuits.lean` — Circuit evaluation on Taylor models (`ArithCircuit.evalTM`, `ArithCircuit.evalParamJacTM`).
- `Papers/arxiv_2401_17973/TaylorModels.lean` — `predictorKTM` operator, `isMooreBox_of_predictorKTM`, `O(h + u)` convergence.
- `Papers/arxiv_2401_17973/PathTrackingBridge.lean` — Parametric extensions (`paramEvalBox`, `paramEvalJacBox`), `lem_moore_param`, `exactAlgoMBox`.
- `Papers/arxiv_2401_17973/PathTrackingUniform.lean` — Uniform `O(dist + u)` convergence of `algoMBox` to `exactAlgoMBox`.
- `Papers/arxiv_2401_17973/PathTrackingAnalytic.lean` — Preconditioner limit (`tendsto_paramRefinePrecond`) and `lem_track_interval`.
- `Papers/arxiv_2401_17973/PathTrackingContraction.lean` — Eq. (21) small-radius contradiction (`eq21_contradiction`) and step convergence.
- `Papers/arxiv_2401_17973/PathTracking.lean` — Algorithm 3 (`algo:track`), `lem_track`, Theorem 5.1 (`thm_track`), representability.
- `Papers/arxiv_2401_17973/ErrataHelpers.lean` — Shared exact-rational and order-2 Taylor-model helpers for formalization notes counterexamples.
- `Papers/arxiv_2401_17973/ErratumRefine.lean` — Counterexample to Algorithm 2 line 671 grow-loop center (`erratum_algo_refine_line671`).
- `Papers/arxiv_2401_17973/ErratumTrackHalving.lean` — Counterexample to Algorithm 4 line 1238 halved-interval check (`erratum_algo_track_fast_line1238`).
- `Papers/arxiv_2401_17973/ErratumTrackClamping.lean` — Counterexample to Algorithm 4 lines 1242–1243 unclamped step (`erratum_algo_track_fast_lines1242_1243`).
- `Papers/arxiv_2401_17973/ErratumTrackMidpoint.lean` — `rationalRoundedModel` and counterexample to Algorithm 4 line 1243 uncertified midpoint (`erratum_algo_track_fast_line1243`).
- `Papers/arxiv_2401_17973/PredictorFormulas.lean` — `tangentVel`, stationary shift + line 1123 counterexample, Hermite cubic + line 1274 counterexample, step-length necessity.
- `Papers/arxiv_2401_17973/PredictorUniform.lean` — Uniform Lipschitz estimates on `exactAlgoMBox` and `O(|J| + u)` midpoint/width bounds on `evalVecBoxTM`.
- `Papers/arxiv_2401_17973/Predictors.lean` — Repaired Algorithm 4 (`algo:track:fast`), `lem_track_fast`, Theorem 6.1 (`thm_track_fast`), representability.
