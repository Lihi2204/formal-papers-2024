# Formalization of `arXiv:2404.11616v1` (*On Abstract Nonlinear Integro-Dynamic Equations in Time Scale*)

This formalization covers the sound definitions, preliminary time-scale results, range-compactness and composition propositions, Banach-space constructions, sharp local existence and uniqueness theorem (`thm-3.1`), and Section 3 worked example from `arXiv:2404.11616v1`, proves formal disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for five irreparably false Section 3 claims (`lemma-3.2`, `Prop-3.6`, `prop-7`, `prop-8`, and the Main Theorem), and omits the strictly dependent global Banach contraction fixed-point proof of the Main Theorem.

## Source & Attribution

- **Title**: *On Abstract Nonlinear Integro-Dynamic Equations in Time Scale*
- **Author(s)**: Abdul Awal Hadi Ahmed, Bipan Hazarika
- **Copyright**: Copyright © 2024 Abdul Awal Hadi Ahmed, Bipan Hazarika (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.11616 (`arXiv:2404.11616v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Five Section 3 claims in `arXiv:2404.11616v1` are false even under all standing time-scale, semigroup, `(H1')`–`(H4')`, and `0 < M_F < ∞` hypotheses. Each literal claim is refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and documented in [Formalization Notes](#formalization-notes):

- **Lemma 3.2 (`lemma-3.2`, main.tex:490, `arXiv:2404.11616v1`)**: `Papers.arxiv_2404_11616.not_lemma_3_2_forward` and `Papers.arxiv_2404_11616.not_lemma_3_2` (detailed in [Formalization Notes](#formalization-notes)).
- **Proposition 3.6 (`Prop-3.6`, main.tex:652, `arXiv:2404.11616v1`)**: `Papers.arxiv_2404_11616.not_prop_3_6` (detailed in [Formalization Notes](#formalization-notes)).
- **Proposition 7 (`prop-7`, main.tex:678, `arXiv:2404.11616v1`)**: `Papers.arxiv_2404_11616.not_prop_7` (detailed in [Formalization Notes](#formalization-notes)).
- **Proposition 8 (`prop-8`, main.tex:724, `arXiv:2404.11616v1`)**: `Papers.arxiv_2404_11616.not_prop_8` (detailed in [Formalization Notes](#formalization-notes)).
- **Main Theorem (main.tex:737, `arXiv:2404.11616v1`)**: `Papers.arxiv_2404_11616.not_main_theorem_exists` and `Papers.arxiv_2404_11616.not_main_theorem` (detailed in [Formalization Notes](#formalization-notes)).

Downstream results not formalized (depend on refuted `lemma-3.2`, `Prop-3.6`, `prop-7`, `prop-8`, Main Theorem): Main Theorem global Banach contraction fixed-point proof (main.tex:740–792).

## Scope

- Every declaration lives strictly inside `namespace Papers.arxiv_2404_11616` and builds with zero `sorry`s strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Joint satisfiability of all Section 3 standing hypotheses (including nontrivial symmetric semigroup time scale containing `0`, translation invariance, exponentially stable uniformly continuous contraction $C_0$-semigroup, `(H1')`–`(H4')`, and `0 < M_F < ∞`) is witnessed on `TimeScale.real` by `Papers.arxiv_2404_11616.exists_joint_standing_hypotheses_witness`, and `Papers.arxiv_2404_11616.eq_zero_of_hasH2'_real` proves that `(H2')` on `TimeScale.real` forces `L_H ≡ 0`.
- Minor statement discrepancies (dummy-variable typos in Gronwall's inequality, omitted nontriviality on `𝕋`, the omitted `= ∅` in Guérékata's lemma `(ii)`, the omitted `(S - s₀)` and `1 - γ` factors in `thm-3.1`'s ball radius, joint continuity in the periodic bi-almost automorphic remark, the `(H2')` label typo in `prop-5`, and the time-scale/formula discrepancies in the Section 3 worked example) are proved alongside sharp counterexamples and logged in [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv-2404.11616.lean](Papers/arxiv_2404_11616/) — top-level public export module.
- [Defs.lean](Papers/arxiv_2404_11616/Defs.lean) — `IsCompactMap`, `IsCompletelyContinuous`, `IsSemigroupTimeScale`, `IsSymmetricTimeScale`, `translationPeriods`, `IsTranslationInvariant`, `TimeScaleSemigroup`, multivariate `rd`-continuity, mild and improper mild solutions, `IsAlmostAutomorphic*`, `IsAsymptoticallyAlmostAutomorphic*`, `IsBiAlmostAutomorphic*`, `IsBiAsymptoticallyAlmostAutomorphic*`, and hypotheses `(H1)–(H4)` and `(H1')–(H4')`.
- [Preliminaries.lean](Papers/arxiv_2404_11616/Preliminaries.lean) — `thm_2_3`, `thm_2_1`, `thm_2_2`, `lemma_2_1`, `lemma_2_2` (plus `lemma_2_2_literal_typo_counterexample`), `remark_symmetric_semigroup_translationInvariant` (plus singleton sharpness witness), `lemma_guerekata_periods` (plus literal falsehood witness), `isAlmostAutomorphic_mu`, `aaa_decomposition_unique`, `aaa3_decomposition_unique`, and `P_ab` properties (`example_F_not_isF0BoundedOn`).
- [AlmostAutomorphicProps.lean](Papers/arxiv_2404_11616/AlmostAutomorphicProps.lean) — range compactness (`prop_1`, `prop_2`) and composition propositions (`prop_4`, `prop_5`).
- [LocalExistence.lean](Papers/arxiv_2404_11616/LocalExistence.lean) — integral equivalence `lemma_mild_iff_integral`, strong continuity on `𝕋 ∩ [0, ∞)` under exponential stability, sharp local existence and uniqueness (`thm_3_1_sharp`, `thm_3_1_sharp_of_isF0BoundedOn`), and `thm_3_1_radius_counterexample`.
- [RefutedResults.lean](Papers/arxiv_2404_11616/RefutedResults.lean) — `eq_zero_of_hasH2'_real`, `exists_joint_standing_hypotheses_witness`, and the disproofs `not_lemma_3_2`, `not_prop_3_6`, `not_prop_7`, `not_prop_8`, `not_main_theorem_exists`, and `not_main_theorem`.
- [BanachSpaces.lean](Papers/arxiv_2404_11616/BanachSpaces.lean) — `AlmostAutomorphicSubmodule` and `AAASpace` with `CompleteSpace` instances, non-constant witnesses, `remark_aaa_norm_not_well_defined_of_singleton`, and `remark_periodic_isBiAlmostAutomorphic` with `remark_periodic_separate_rdContinuous_counterexample`.
- [Example.lean](Papers/arxiv_2404_11616/Example.lean) — Section 3 worked example (`not_isSemigroupTimeScale_P_ab`, `isEmpty_timeScaleSemigroup_P_ab`, `not_mem_P_ab_two_mul_add_one_witness`, `exampleG`, `exampleF`, `exampleH`, `hasH2'_exampleH_real_false`, `example_localExistence`, `example_localExistence_real`).

Built on canonical `PaperLib` modules (`PaperLib.Analysis.TimeScales.*`, `PaperLib.Analysis.FixedPoint.Karakostas`, and `PaperLib.Analysis.Semigroups.Spectral`).

## Formalization Notes

This note records statement discrepancies and refuted Section 3 claims identified during formalization of Abdul Awal Hadi Ahmed and Bipan Hazarika, *"On Abstract Nonlinear Integro-Dynamic Equations in Time Scale"* (`arXiv:2404.11616v1`), together with the corresponding Lean 4 counterexamples, disproofs, and sharp repairs in `namespace Papers.arxiv_2404_11616` under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Irreparable Key Results Disproved Under Standard Lean Axioms

The joint non-vacuity witness `Papers.arxiv_2404_11616.exists_joint_standing_hypotheses_witness` shows that all standing hypotheses in Section 3 (a nontrivial symmetric semigroup time scale containing `0`, translation invariance, an exponentially stable uniformly continuous contraction $C_0$-semigroup, `(H1')`–`(H4')`, and `0 < M_F < ∞`) are jointly satisfiable on `TimeScale.real`. Moreover, `Papers.arxiv_2404_11616.eq_zero_of_hasH2'_real` proves that on `TimeScale.real`, the integrability condition `L_H ∈ L¹((-∞, s)) ∩ AA(ℝ, ℝ⁺)` in `(H2')` forces `L_H ≡ 0`. Even under all standing and local hypotheses, the five Section 3 claims below do not hold:

1. **Lemma 3.2 (`lemma-3.2`, `main.tex:490–495`, `arXiv:2404.11616v1`)**
   - **Formal disproofs**: `Papers.arxiv_2404_11616.not_lemma_3_2_forward` and `Papers.arxiv_2404_11616.not_lemma_3_2`.
   - **Discrepancy**: For a fixed initial-value problem `(s₀, y₀)` (`(3.1)–(3.2)`), the improper $\Delta$-integral `(3.8)` has no dependence on the initial value `y₀` and need not agree with `(3.1)–(3.2)`. Explicitly, on `𝕋 = TimeScale.real`, `Y = ℝ`, `T(t) = e^{-t} id`, `F ≡ 1`, `H ≡ 0`, `s₀ = 0`, `y₀ = 2`, the function `y(s) = 1 + e^{-max(s, 0)}` lies in `BC_rd(ℝ, ℝ)` and solves `(3.1)–(3.2)` for all `s ≥ 0`, yet `y(0) = 2 ≠ 1 = ∫_{-∞}^0 e^t dt`, violating `(3.8)`.
2. **Proposition 3.6 (`Prop-3.6`, `main.tex:652–654`, `arXiv:2404.11616v1`)**
   - **Formal disproof**: `Papers.arxiv_2404_11616.not_prop_3_6`.
   - **Discrepancy**: The hypotheses `J ∈ bAA(𝕋 × 𝕋 × Y, Y)` and `(H2')` ensure neither uniform tail decay nor continuity of the improper integral `Φ(s) = ∫_{-∞}^s J(s, τ, y(τ)) Δτ`. On `𝕋 = TimeScale.real`, `Y = ℝ`, `J(s, τ, y) = sin²(π s) e^{-|s - τ| sin²(π s)}` lies in `bAA`, satisfies `(H2')` (`L_H ≡ 0`), and is integrable on `(-∞, s)` for every `s`, while `y ≡ 0 ∈ AA(ℝ, ℝ)` produces `Φ(s) = 1_{ℝ \ ℤ}(s)`, which is discontinuous at `0` and hence not in `AA(ℝ, ℝ)`.
3. **Proposition 7 (`prop-7`, `main.tex:678–681`, `arXiv:2404.11616v1`)**
   - **Formal disproof**: `Papers.arxiv_2404_11616.not_prop_7`.
   - **Discrepancy**: Taking `H = J` from Proposition 3.6 and `y ≡ 0 ∈ AAA(ℝ^+, ℝ)` satisfies `bAAA`, `(H2')`, and everywhere integrability on `(-∞, s)`, yet `Φ(s) = 1_{ℝ \ ℤ}(s)` is discontinuous at `1 ∈ [0, ∞)` and hence not in `AAA(ℝ^+, ℝ)`.
4. **Proposition 8 (`prop-8`, `main.tex:724–726`, `arXiv:2404.11616v1`)**
   - **Formal disproof**: `Papers.arxiv_2404_11616.not_prop_8`.
   - **Discrepancy**: Under `(H1')`–`(H3')`, the nested improper integral `Ψ(s)` need not even be bounded on `[0, ∞)`. On `𝕋 = TimeScale.real`, `Y = ℝ`, `T(t) = e^{-t} id`, `F(t, x, z) = z` (`L_F ≡ 1`), `H(t, τ, y) = e^{-|t - τ| g(t)}` with `g(t) = 2 + cos(2π t) + cos(2π √2 t)` (`L_H ≡ 0`, strictly positive by irrationality of `√2`), and `y ≡ 0`, both improper integrals converge everywhere yet `Ψ(s) = ∫_{-∞}^s e^{-(s - t)} / g(t) dt` grows linearly along Pell-convergent times and is not in `AAA(ℝ^+, ℝ)`.
5. **Main Theorem (`main.tex:737–739`, `arXiv:2404.11616v1`)**
   - **Formal disproofs**: `Papers.arxiv_2404_11616.not_main_theorem_exists` and `Papers.arxiv_2404_11616.not_main_theorem`.
   - **Discrepancy**: Even under all standing hypotheses, `(H1')`–`(H4')`, and `0 < M_F < ∞`, taking `𝕋 = TimeScale.real`, `Y = ℝ`, `T(t) = e^{-t} id`, `F(s, x, z) = 1 + (1/10) sin(log(z² + 1))` (`L_F ≡ 1/5`, `M_F = 11/10`), `H ≡ 1` (`L_H ≡ 0`), `s₀ = 0`, `y₀ = 0` gives a mild solution satisfying `y(s) = 1 + (1/10) sin(log(s² + 1)) + o(1)` as `s → ∞`. Since `sin(log(s² + 1))` varies slowly over shifts while oscillating between `-1` and `1` along exponential subsequences, `y` is not asymptotically almost automorphic.

Downstream results not formalized (depend on refuted `lemma-3.2`, `Prop-3.6`, `prop-7`, `prop-8`, Main Theorem): Main Theorem global Banach contraction fixed-point proof (`main.tex:740–792`).

### 2. Repaired Statement Discrepancies

1. **Gronwall inequality (`lemma-2.2`, `main.tex:204–211`)**
   - **Formal artifacts**: `Papers.arxiv_2404_11616.lemma_2_2_literal_typo_counterexample` (disproof of the literal inequality with `h` evaluated at the upper endpoint), and repaired theorems `lemma_2_2_a`, `lemma_2_2_b`, `lemma_2_2`, `lemma_2_2_zero`, `lemma_2_2_linear`.
   - **Discrepancy**: `main.tex:205, 208` reuses the dummy variable `s`/`t` as both the integration variable (`Δs`) and upper limit (`∫_a^s h(s) ... Δs`). Evaluating `h` at the upper endpoint `s` fails on `𝕋 = TimeScale.real` for `a = 0, s = 1, f ≡ 1, g ≡ 0, h(u) = 1 - u, y(u) = 1 + u - u² / 2` (`h(1) = 0`); renaming the bound integration variable to `u` (`Δu`) recovers the cited Wong–Yeh–Hong inequality.
2. **Translation-invariance and `AAA` norm remarks (`main.tex:248–250, 313–315`)**
   - **Formal artifacts**: `Papers.arxiv_2404_11616.remark_symmetric_semigroup_not_translationInvariant_of_singleton`, `remark_symmetric_semigroup_translationInvariant`, `remark_aaa_norm_not_well_defined_of_singleton`, `aaa_decomposition_unique`, `aaa3_decomposition_unique`, `AAASpace`.
   - **Discrepancy**: Both remarks implicitly exclude the singleton time scale `𝕋 = {0}` (on which `Π = {0}`, violating `Π ≠ {0}`, and values on `𝕋^+` do not determine `g` on `𝕋`). Adding `Nontrivial 𝕋` yields both the translation-invariance deduction and uniqueness of the `AAA` principal/corrective decomposition.
3. **Guérékata translation-period lemma part `(ii)` (`main.tex:251–257`, line `256`)**
   - **Formal artifacts**: `Papers.arxiv_2404_11616.lemma_guerekata_periods_ii_literal_false` and `lemma_guerekata_periods`.
   - **Discrepancy**: Line `256` prints `Π ∩ 𝕋 ↔ 0 ∉ 𝕋` omitting `= ∅` (`Π ∩ 𝕋 ≠ ∅` always holds when `0 ∈ 𝕋` since `0 ∈ Π`). Restoring `= ∅` yields the intended identity `Π ∩ 𝕋 = ∅ ↔ 0 ∉ 𝕋`.
4. **Local existence ball radius (`thm-3.1`, `main.tex:354–454`, lines `364, 386, 440`)**
   - **Formal artifacts**: `Papers.arxiv_2404_11616.thm_3_1_radius_counterexample` and sharp theorems `thm_3_1_sharp`, `thm_3_1_sharp_of_isF0BoundedOn`.
   - **Discrepancy**: The proof defines `B_k` with `k = 2 M (‖y₀‖ + M_F)` (`main.tex:364`), omitting both the interval length `(S - s₀)` in the integral estimate (`main.tex:386, 439`) and the contraction denominator `1 - γ`. For `𝕋 = TimeScale.real`, `T(t) = e^{-(3/8) t}`, `F(t, x, z) = 1 + (3/8) x`, `H = 0`, `s₀ = 0`, `S = 5/2`, `y₀ = 0` (`γ = 15/16 < 1`, `M_F = 1`), the literal radius `k_lit = 2` is neither invariant under `W` nor contains the unique mild solution `y(s) = s`, whereas the sharp radius `M (‖y₀‖ + M_F (S - s₀)) / (1 - γ) = 40` closes Step 3. Note also the minor typo `(S - s₀)` omitted from the last term in `main.tex:425`.
5. **Periodic bi-almost automorphic remark (`main.tex:464–466`)**
   - **Formal artifacts**: `Papers.arxiv_2404_11616.remark_periodic_isBiAlmostAutomorphic` and `remark_periodic_separate_rdContinuous_counterexample`.
   - **Discrepancy**: Joint `(T, T)`-periodicity with separate `rd`-continuity alone is insufficient for `bAA` (as shown by `(2 sin(π s) sin(π t)) / (sin²(π s) + sin²(π t))` on `ℝ`, which is separately continuous, bounded by `1`, and `(1, 1)`-periodic, yet fails `bAA`); joint continuity `Continuous (Function.uncurry H)` suffices.
6. **Proposition 5 hypothesis label (`prop-5`, `main.tex:627–650`, lines `628, 641`)**
   - **Formal artifact**: `Papers.arxiv_2404_11616.prop_5`.
   - **Discrepancy**: The statement and proof cite `(H₂')` in place of `(H₁')` for the Lipschitz bound on `F`; formalized under `(H₁')`.
7. **Section 3 worked example (`main.tex:793–827`)**
   - **Formal artifacts**: `Papers.arxiv_2404_11616.not_isTranslationInvariant_P_ab`, `not_isSymmetricTimeScale_P_ab`, `not_isSemigroupTimeScale_P_ab`, `isEmpty_timeScaleSemigroup_P_ab`, `not_mem_P_ab_two_mul_add_one_witness`, `example_F_not_isF0BoundedOn`, `exampleF_hasH1`, `exampleF_hasH1'`, `exampleH_hasH2`, `hasH2'_exampleH_real_false`, `example_localExistence`, `example_localExistence_real`.
   - **Discrepancies**:
     - `P_{a,b} = ⋃_{k=0}^∞ [k(a+b), k(a+b)+a]` is forward-shift invariant (`P_ab_shift_forward`), but is neither translation-invariant (`Π = {0}`), symmetric, nor a semigroup time scale, so `TimeScaleSemigroup (P_ab a b ha hb) Y` is empty; furthermore `S = 2m + 1` need not lie in `P_{a,b}` for general `a, b, m`.
     - For `exampleF`, `M_F = sup {‖F(s, 0, z)‖} = ∞` whenever `0 ∈ 𝕋, α₁ ≠ 0` (`example_F_not_isF0BoundedOn`), because `F` is linear in `z`; local boundedness on `[s₀, S]_𝕋` suffices to apply `thm_3_1_sharp` on any time scale carrying a semigroup (`example_localExistence`, instantiated on `TimeScale.real` in `example_localExistence_real`).
     - In `main.tex:806`, `G` omits the factor `α₁`; in `main.tex:812, 814`, the Lipschitz estimate omits the factor `|α₁|` on `‖y₁ - y₂‖` (the true constant is `L_F ≡ |α₁|`); and `main.tex:819` has a sign typo `+ sin y₂` in place of `- sin y₂`.
     - While `exampleH` satisfies `(H₂)` with `L_H ≡ 2` (`exampleH_hasH2`), it does not satisfy `(H₂')` on `TimeScale.real` (`hasH2'_exampleH_real_false`), as `(H₂')` on `ℝ` forces `L_H ≡ 0` (`eq_zero_of_hasH2'_real`).
