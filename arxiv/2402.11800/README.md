# Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arman Adibi, Nicolò Dal Fabbro, Luca Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, and Aritra Mitra, *Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling* (`arXiv:2402.11800v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

These notes document statement discrepancies encountered while formalizing `main.tex` (`arXiv:2402.11800v3`), together with compiling counterexamples on canonical two-state Markov chains (`TauCeti.Probability.markovChainLaw`, `Matrix.rowStochastic`) and the amended hypotheses or constants proved in the formalization.

---

### 1. Delay-Adaptive SA: Sample-Selection Bias and `lemma:tavg` (`thm:picky`, `lemma:tavg` (i)–(iii))

- **Compiled source locations**: `main.tex:753-780`, `main.tex:2188-2198`, `main.tex:2454-2477`, and proof `main.tex:2135-2751`.
- **Note**: In `eq:algo`, updates occur iff `‖θ_t - θ_{t - τ_t}‖ ≤ ε` (`I_t = 1`). When `τ_t` varies with `t`, whether `I_t = 1` holds depends on the current iterate `θ_t`, which depends on past observations, and when `τ_t = 0` at `t` can even constrain the current observation `o_t` through `‖g(θ_t, o_t)‖ ≤ ε / α` (`ε = α`). Consequently, conditioning on `{I_t = 1}` introduces observation-selection bias even under `Definition 1` (`eqn:mix`) and `Assumptions 1–4` (together with all Appendix A normalizations `L ≥ 1`, `σ ≥ max{1, ‖θ₀‖, ‖θ*‖}`, `μ < 1`, `τMix ≥ 1`), and `lemma:tavg` (ii) also drops a factor of `2` at `main.tex:2466`:
  1. For `lemma:tavg` (iii) (`main.tex:2196`), on an i.i.d. two-state chain with `τ_0 = 0`, `τ_1 = 1`, `θ₀ = 1/4`, and `θ* = 0`, the event `{I_1 = 1}` occurs with probability `3/4` iff `o_0 = 0`, leaving `E[-K_{1,3} | I_1 = 1] ≥ 1/16` independently of `α`, violating any `O(α)` bound (`counterexample_lemma_tavg_iii` in `ErrataCounterexamples.lean`).
  2. For `lemma:tavg` (ii) (`main.tex:2194, 2454-2477`), line `2466` drops a factor of `2` from line `2463`'s `2 (L ‖θ_t‖ + c)`, leading to the stated `2 L² τMix (E[r_t²] + β²)`. On an i.i.d. two-state chain (`2/3, 1/3`) with `g(θ, 0) = 1 - θ/4`, `g(θ, 1) = -θ - 1`, `θ₀ = 1`, `θ* = 2/3`, `μ = 1/2`, `L = σ = τMix = 1`, `τ_0 = 0`, `τ_1 = 1`, and `α = 1/4000 ≤ μ / (1152 L² τMix)`, `{I_1 = 1}` holds with probability `2/3` (`o_0 = 0`), where `E[K_{1,2} | I_1 = 1] > 121/48 > 2 L² τMix (E[r_1² | I_1 = 1] + β²)` (`counterexample_lemma_tavg_ii` in `ErrataCounterexamples.lean`).
  3. For `lemma:tavg` (i) (`main.tex:2192`), on a symmetric non-i.i.d. two-state chain (`2/3, 1/3`) with `τ_k = 0` and `τ_{k+1} = 1`, `{I_{k+1} = 1}` selects `o_k = 0` (probability `1/2`), introducing an `Ω(α)` bias into `E[K_{k+1,1} | I_{k+1} = 1]` that exceeds `O(α² τMix)` (`counterexample_lemma_tavg_i` in `ErrataCounterexamples.lean`).
  4. For `thm:picky` (`main.tex:753-780`), on an i.i.d. two-state chain (`7/8, 1/8`) with `τ_t = t mod 2`, `θ₀ = 0`, and `θ* = 0`, each two-step block rejects one branch of a second update when `θ ∈ (1, 5)`, pushing the fixed point away from `θ* = 0` so that `E[‖θ_{2k} - θ*‖²] ≥ 1/20` uniformly for small `α` and large `k` (`counterexample_thm_picky` in `ErrataSelectionBias.lean`).
  5. In the proof text (`main.tex:2709-2715, 2738`), the active subsequence `t'_0 ≥ τMax + τMix` is bounded by substituting `E[r_{t'_0}²] = E[r_{τMix}²] ≤ 3 σ²` and applying unconditional bounds (`lemma:tavg`) to `I_t = 1`-filtered steps.
- **Formalization resolution**:
  - `DelayAdaptiveMixing.lean` proves `expect_adaptJ1_le` unconditionally for all `t ≥ τMix` (without conditioning on `I_t = 1`) and pathwise `adaptJ2_on_gate_le` (`16 L² ‖θ_t - θ*‖² + 24 L² (ε + σ)²`) on `updateGate`.
  - `DelayAdaptiveRate.lean` formalizes three amended Theorem 3 convergence regimes: deterministic operators (`delayAdaptive_deterministic_rate`), worst-case bounded noise (`delayAdaptive_boundedNoise_rate`), and exogenous delay-gated Markovian SA (`delayGatedSeq`, `delayGated_markov_rate`, `delayGated_markov_rate_unnormalized`), where gating depends only on `τ_t ≤ τThresh`.

---

### 2. Drift Lemma Missing Step-Size Hypothesis and `β` Definition (`lemma:lemmaSrikantOurs`)

- **Compiled source locations**: `main.tex:2178-2184`, `main.tex:2144` (`β := ε + σ`), `main.tex:2213-2284`.
- **Note**:
  1. `lemma:lemmaSrikantOurs` omits the step-size bound `α τ L ≤ 1/4`, although the proof invokes `α τ L ≤ 1/4` at `main.tex:2240` and `α τ ≤ 1/(4 L)` at `main.tex:2253`. Without `α τ L ≤ 1/4`, even under all standing and Appendix A/B.3 normalizations (`L = σ = τMix = 1`, `‖θ₀‖ ≤ σ`, `‖θ*‖ ≤ σ`, `μ = 98/100 < 1`, `ε = α = 1/12 ≤ 1/(12 τMix L²)`), taking `g(θ, 0) = -θ`, `g(θ, 1) = θ` on an i.i.d. `(99/100, 1/100)` two-state chain with `τ_t ≡ 0`, `θ₀ = 1`, `θ* = 0`, `τ = 54`, `t = 108`, and `o_k = 1` (`k < 54`) followed by `o_k = 0` (`k ≥ 54`) yields `θ_{54} = (13/12)^{54} ≥ 64` and `θ_{108} = (143/144)^{54} ≤ 1`, violating `‖θ_{108} - θ_{54}‖ ≤ 4 α τ L (‖θ_{108} - θ*‖ + 2 max(ε + σ, L ε + L σ))` (`counterexample_lemma_srikant_ours_step` in `ErrataCounterexamples.lean`).
  2. Line `2183` defines `β = L ε + L σ`, whereas line `2144` defines `β = ε + σ` and `c = L β` (and line `2266` substitutes `c = L β` after already using `β = ε + σ`). When `L < 1`, `β = L ε + L σ` fails even with `α τ L ≤ 1/4`: taking `L = 1/16`, `σ = 160`, `α = 1/100`, `ε = 0`, `τ = 1`, `t = 1`, and `θ₀ = 0` yields `‖θ₁ - θ₀‖ = 1/10 > 0.05025` (`counterexample_lemma_srikant_ours_beta` in `ErrataCounterexamples.lean`).
- **Formalization resolution**: `delayAdaptive_drift_norm_le_norm`, `delayAdaptive_drift_norm_le`, and `delayAdaptive_drift_norm_sq_le` in `DelayAdaptive.lean` include the hypothesis `α * τ * L ≤ 1 / 4` and use `β = ε + σ`.

---

### 3. Initial `[0, τMix]` Distance Bound (`eq:initial_cond`)

- **Compiled source locations**: `main.tex:2675-2701`.
- **Note**: Line `2694` applies `(1 + 17 α L²)^τMix σ²`, whereas line `2688` bounds `r_0² ≤ (‖θ₀‖ + ‖θ*‖)² ≤ 4 σ²` (not `σ²`), so `2 r_0²` alone reaches `8 σ²` (or `(4/3) · 4 σ² = (16/3) σ²` using the sharper inverse bound `exp(1/4) ≤ 4/3`). Also line `2690` drops the factor `17` inside the geometric sum before line `2694` restores `17`. With `θ₀ = 1`, `θ* = -1`, `L = σ = τMix = 1`, `μ = 1/2`, and `α = 1/100 ≤ 1/(68 τMix L²)`, all standing and Appendix A assumptions hold yet `r_1² = (1.99)² = 3.9601 > 3 σ²` (`counterexample_initial_cond` in `ErrataCounterexamples.lean`).
- **Formalization resolution**: `delayAdaptive_initial_dist_sq_le` in `DelayAdaptiveMixing.lean` proves the sharp bound `‖θ_t - θ*‖² ≤ 6 σ²` for `0 ≤ t ≤ τMix`.

---

### 4. Appendix A Scale Normalizations and `Definition 1` (`main.tex:973-977`)

- **Compiled source locations**: `main.tex:463-474`, `main.tex:973-977`.
- **Note**: Appendix A assumes without loss of generality that `L ≥ 1`, `σ ≥ max{‖θ₀‖, ‖θ*‖}`, and `μ < 1`. Rescaling `g ↦ c g` changes `μ` and `L` by `c`, which breaks `IsMixingTime` (`eqn:mix`) at fixed `(α, τMix)` unless the step size `α` is simultaneously rescaled (so the normalized step-size condition `α ≤ μ / (C L² τ̄)` is invariant only if the normalization is accompanied by step-size/time adjustments). Witnessed in `counterexample_appendixA_wlog` (`ErrataCounterexamples.lean`).
- **Formalization resolution**: Every normalized main theorem carries explicit `1 ≤ L`, `1 ≤ σ`, `‖θ₀‖ ≤ σ`, `‖θ*‖ ≤ σ`, `1 ≤ τMix` hypotheses where used, and companion unnormalized theorems (`constDelay_weighted_rate_unnormalized`, `constDelay_randomOut_rate_unnormalized`, `constDelay_randomOut_rate_at_stepsize_unnormalized`, `tv_convergence_rate_unnormalized`, `tv_convergence_rate_at_stepsize_unnormalized`, `delayGated_markov_rate_unnormalized`) prove the general cases via `L₀ = max L 1`, `σ₀ = max σ (max 1 (max ‖θ₀‖ ‖θ*‖))`, and `τMix₀ = max τMix 1`. Theorems 1 and 2 (`ConstantDelayRate.lean`, `TimeVaryingRate.lean`) also avoid assuming `μ < 1`, deriving `μ ≤ L` via `mu_le_L` (`Basic.lean`).

---

### 5. Minor Typographical, Constant, and Notation Notes

1. **Q-learning Bellman residual (`eq:Qlearnig`, `main.tex:382`)**: Line `382` prints `-\hat{Q}(s_{t+1}, a_t; θ_t)` instead of `-\hat{Q}(s_t, a_t; θ_t)`. `qLearningOperator` in `Basic.lean` formalizes the standard residual using `⟪θ, φ s a⟫_ℝ`.
2. **Theorem 1 constants and subscripts (`main.tex:519, 1469, 1518, 1529, 1591, 1596`)**:
   - Line `519` writes `C_α = O(1/(α μ) + τ̄ σ² / μ)` omitting the `‖θ₀ - θ*‖²` factor that appears in line `1591` (`C_α (1 - 0.5 α μ)^{T+1} r̃₀²`).
   - Line `1469` drops `L²` in writing `B = 111 σ²` (vs. `111 L² σ²` in Lemma 4(iii) at line `1323`).
   - Line `1529` invokes `α ≤ 1/(72 τ L²)` (together with `μ ≤ 1` at line `1518`), whereas line `1596` substitutes `α = μ/(150 L² τ̄)`.
   - Line `1591` writes `r_{t+1}²` inside the weighted sum instead of `r_t²`.
   - `ConstantDelayRate.lean` proves `constDelay_weighted_rate` and `constDelay_rate_at_stepsize` with exact valid constants (`C₁ = 240`, `2 ‖θ₀ - θ*‖² / (α μ) + 888 τ̄ L² σ² / μ`, `180 α τ̄ L² σ² / μ`, noise floor `(3/4) σ²`) and `[Nontrivial E]` on `constDelay_randomOut_rate` (`mu_le_L` guarantees `0.5 α μ < 1`).
3. **Lemma 2 constants (`th:thm2_l2`, `main.tex:1816, 1969`)**: Appendix B.2 gives explicit intermediate constants `28`/`34` (`E[J_{t,1}]`, lines `1688–1804`) and `28` (`E[-J_{t,3}]`, lines `1900, 1961–1969`) containing minor arithmetic slips, while Section 4 states those bounds using `O(·)`. `TimeVaryingDelay.lean` proves explicit valid bounds `28`/`40` (`expect_tvJ1_le`) and `40` (`expect_neg_tvJ3_le`).
4. **Theorem 2 base case and step-size constant (`main.tex:1982, 2009, 2041, 2122`)**: Line `2009` includes an extra `τMax` factor in `q`, line `2041` writes `ρ^{τ'} ≤ (1 + α)^{τ'}`, and line `2122` writes `C = 196` without the `μ` numerator relative to line `1982`'s `1/(24 L² τ')`. `TimeVaryingRate.lean` proves `tv_baseCase_dist_sq_le_of_step` (`α ≤ 1/(24 L² τ')`), `tv_baseCase_dist_sq_le` (`α ≤ 1/(36 L τ')`), and `tv_convergence_rate` with `C = 320`.
5. **Lemma 10(ii) factor and TD notation (`main.tex:2194, 2313, 2440, 2466`)**: Line `2466` drops a factor of `2` from line `2463`'s `2 (L ‖θ_t‖ + c)`, leading to `2 L² τMix (E[r_t²] + β²)` at line `2194`; `adaptJ2_on_gate_le` proves `16 L² ‖θ_t - θ*‖² + 24 L² (ε + σ)²` on `updateGate`. Lines `2313` and `2440` also retain `ω(1 - γ)` in place of `μ`.

## Source & Attribution

- **Title**: *Stochastic Approximation with Delayed Updates: Finite-Time Rates under Markovian Sampling*
- **Author(s)**: Arman Adibi, Nicolo Dal Fabbro, Luca Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra
- **Copyright**: Copyright © 2024 Arman Adibi, Nicolo Dal Fabbro, Luca Schenato, Sanjeev Kulkarni, H. Vincent Poor, George J. Pappas, Hamed Hassani, Aritra Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.11800 (`arXiv:2402.11800v3`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Notes

This formalization targets the compiled manuscript `main.tex` (`arXiv:2402.11800v3`, the sole arXiv version on record). Uncompiled draft `.tex` files in the source archive and the empirical simulation plot in Appendix C (`app:sim`, Figure 1) are outside scope.

Every theorem and lemma is formalized inside `namespace Papers.arxiv_2402_11800` over canonical Hilbert space (`NormedAddCommGroup E`, `InnerProductSpace ℝ E`, `CompleteSpace E`), Bochner integral, and Markov-chain carriers (`TauCeti.Probability.IsMarkovChain`, `TauCeti.Probability.markovChainLaw`, `Matrix.rowStochastic`, `ProbabilityTheory.Kernel.IsIrreducible`, `TauCeti.Probability.Kernel.IsAperiodic`, `ProbabilityTheory.Kernel.Invariant`, and `PaperLib.Probability.MarkovChain.FiniteMixing`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Model, Mixing Bridge & Non-Vacuity (`Basic.lean`, `MarkovMixing.lean`)**:
  - Assumptions 1–4 (`IsStronglyMonotone`, `IsLipschitzGrowth`, `IsBoundedDelay`), steady-state and kernel operators (`meanOp`, `condExpKernelOp`, `IsSARoot`), mixing time (`IsMixingTime`, Definition 1), and the Hilbert-space comparison `mu_le_L` (`[Nontrivial E]`).
  - Finite-state bridge (`isIrreducible_toKernel_iff`, `exists_isMixingTime_of_isIrreducible_isAperiodic`) deriving a finite mixing time `τMix ≥ 1` at any precision `α > 0` from irreducibility, aperiodicity, invariance, and `IsLipschitzGrowth`. Remark 2's logarithmic rate `τMix ≤ K log(1 / α)` requires an explicit geometric mixing rate and is not claimed from bare irreducibility/aperiodicity alone.
  - Exemplar operators (`tdOperator`, `qLearningOperator`, `sgdOperator`) with proofs of `IsLipschitzGrowth` (`Assumption 3`; for `qLearningOperator`, using the standard Bellman residual `⟪θ, φ s a⟫_ℝ` rather than `eq:Qlearnig`'s `s_{t+1}` subscript typo) and a concrete non-degenerate Markovian SA witness `exists_nontrivial_SA_system` on `EuclideanSpace ℝ (Fin 2)`.
  - Measurability propagation and Bochner `L²` closure culminating in the conditional-expectation mixing lift `markov_inner_mixing_le` (`eq:mixingEq`).

- **Constant Delays (`ConstantDelay.lean`, `ConstantDelayRate.lean`)**:
  - Full virtual-iterate error-feedback analysis (`constDelaySeq`, `virtualIterate`, `constDelayGap`, `weightSeq`, `weightSum`), including Lemmas `th:thm1_l1`, `th:thm1_l3`, `th:thm1_l4`, and `lem:weights`.
  - Complete finite-time Theorem 1 in weighted (`constDelay_weighted_rate`, `constDelay_rate_at_stepsize`) and randomized-output (`constDelayOutPMF`, `constDelay_randomOut_rate`, `constDelay_randomOut_rate_at_stepsize`) forms, plus unnormalized variants (`*_unnormalized`) that drop Appendix A's side conditions (`1 ≤ L`, `1 ≤ σ`, `‖θ₀‖ ≤ σ`, `‖θ*‖ ≤ σ`, `1 ≤ τMix`). The randomized-output PMF theorems assume `[Nontrivial E]` so `mu_le_L` ensures `0.5 * α * μ < 1`; `constDelay_weighted_rate` holds for arbitrary Hilbert spaces `E`.

- **Time-Varying Delays (`TimeVaryingDelay.lean`, `TimeVaryingRate.lean`)**:
  - Windowed supremum `tvWindowSup`, error decomposition (`tvDelayError`, `tvJ1`, `tvJ2`, `tvJ3`), multi-step drift bounds (`th:thm2_l1`), and expectation bounds (`th:thm2_l2`: `expect_tvJ1_le`, `expect_tvJ2_le`, `expect_neg_tvJ3_le`).
  - Inductive uniform boundedness (`th:baseCaseBounded`: `tv_baseCase_dist_sq_le_of_step`, scale-invariant `tv_baseCase_dist_sq_le`; `th:thm2_l3`: `tv_uniform_dist_sq_le`) and finite-time Theorem 2 (`tv_convergence_rate`, `tv_convergence_rate_at_stepsize`, plus `*_unnormalized` variants) without requiring `μ < 1`.

- **Delay-Adaptive SA, Statement Discrepancies & Repaired Regimes (`DelayAdaptive.lean`, `DelayAdaptiveMixing.lean`, `DelayAdaptiveRate.lean`, `ErrataSelectionBias.lean`, `ErrataCounterexamples.lean`)**:
  - Exact update-count lower bound `delayAdaptive_updateCount_ge` (`th:lemmaAtleast`), amended Lemma 9 (`delayAdaptive_drift_norm_le_norm`, `delayAdaptive_drift_norm_le`, `delayAdaptive_drift_norm_sq_le`), repaired initial bound `delayAdaptive_initial_dist_sq_le` (`6 σ²`), unconditional Lemma 10(i) (`expect_adaptJ1_le`), and pathwise Lemma 10(ii) (`adaptJ2_on_gate_le`).
  - Formalized two-state Markov-chain counterexamples showing that Theorem 3 (`thm:picky`) and `lemma:tavg` (i)–(iii) do not hold as stated under `Definition 1` and `Assumptions 1–4` (`counterexample_thm_picky`, `counterexample_lemma_tavg_i`, `counterexample_lemma_tavg_ii`, `counterexample_lemma_tavg_iii`), alongside counterexamples to the unamended forms of `lemma:lemmaSrikantOurs`, `eq:initial_cond`, and Appendix A's WLOG normalizations; see `## Formalization Notes`.
  - Amended Theorem 3 convergence results for three sound regimes in `DelayAdaptiveRate.lean`: deterministic operators (`delayAdaptive_deterministic_rate`), worst-case bounded noise (`delayAdaptive_boundedNoise_rate`), and exogenous delay-gated Markovian SA (`delayGatedSeq`, `delayGatedCount`, `delayGated_markov_rate`, `delayGated_markov_rate_unnormalized`).

## Module Inventory & Source Correspondence

| Module | Compiled source coverage (`main.tex`) | Principal declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2402_11800.lean`](Papers/arxiv_2402_11800/) | Umbrella export | Re-exports all 11 sub-modules |
| [`Basic.lean`](Papers/arxiv_2402_11800/Basic.lean) | Sections 2.1–2.3, Appendix A | `IsLipschitzGrowth`, `IsStronglyMonotone`, `IsMixingTime`, `mu_le_L`, `exists_isMixingTime_of_isIrreducible_isAperiodic`, `tdOperator`, `qLearningOperator`, `sgdOperator`, `exists_nontrivial_SA_system` |
| [`MarkovMixing.lean`](Papers/arxiv_2402_11800/MarkovMixing.lean) | Appendices A, B (`eq:mixingEq`) | `stronglyMeasurable_comp_op`, `integrable_op_norm_sq`, `markov_inner_mixing_le` |
| [`ConstantDelay.lean`](Papers/arxiv_2402_11800/ConstantDelay.lean) | Section 3, Appendix B.1 (`th:thm1_l1`, `th:thm1_l3`, `th:thm1_l4`, `lem:weights`) | `constDelaySeq`, `virtualIterate`, `constDelayGap`, `weightSeq_le_two_mul`, `weighted_constDelayGap_norm_sq_sum_le`, `virtualIterate_sub_norm_sq_le`, `expect_inner_mixing_virtualIterate_le` |
| [`ConstantDelayRate.lean`](Papers/arxiv_2402_11800/ConstantDelayRate.lean) | Section 3, Appendix B.1 (`thm1`, `eq:thm1main`, `eqn:Constbnd`) | `constDelay_virtual_step_le`, `constDelay_weighted_rate`, `constDelayOutPMF`, `constDelay_randomOut_rate`, `constDelay_rate_at_stepsize`, `*_unnormalized` |
| [`TimeVaryingDelay.lean`](Papers/arxiv_2402_11800/TimeVaryingDelay.lean) | Section 4, Appendix B.2 (`th:thm2_l1`, `th:thm2_l2`) | `timeVaryingDelaySeq`, `tvWindowSup`, `tv_drift_mix_norm_sq_le`, `tv_drift_delay_norm_sq_le`, `expect_tvJ1_le`, `expect_tvJ2_le`, `expect_neg_tvJ3_le` |
| [`TimeVaryingRate.lean`](Papers/arxiv_2402_11800/TimeVaryingRate.lean) | Section 4, Appendix B.2 (`th:baseCaseBounded`, `th:thm2_l3`, `thm2`, `eq:boundVanNoAlpha`) | `tv_step_dist_sq_le`, `tv_baseCase_dist_sq_le_of_step`, `tv_baseCase_dist_sq_le`, `tv_uniform_dist_sq_le`, `tv_convergence_rate`, `tv_convergence_rate_at_stepsize`, `*_unnormalized` |
| [`DelayAdaptive.lean`](Papers/arxiv_2402_11800/DelayAdaptive.lean) | Section 5, Appendix B.3 (`eq:algo`, `lemma:lemmaSrikantOurs`, `th:lemmaAtleast`) | `delayAdaptiveSeq`, `updateGate`, `updateCount`, `avgDelay`, `delayAdaptive_drift_norm_le_norm`, `delayAdaptive_drift_norm_sq_le`, `delayAdaptive_updateCount_ge` |
| [`DelayAdaptiveMixing.lean`](Papers/arxiv_2402_11800/DelayAdaptiveMixing.lean) | Appendix B.3 (`eq:initial_cond`, repaired `lemma:tavg`) | `delayAdaptive_initial_dist_sq_le`, `delayAdaptive_markov_quad_step_le`, `expect_adaptJ1_le`, `adaptJ2_on_gate_le` |
| [`DelayAdaptiveRate.lean`](Papers/arxiv_2402_11800/DelayAdaptiveRate.lean) | Section 5 (repaired `thm:picky`) | `delayAdaptive_deterministic_rate`, `delayAdaptive_boundedNoise_rate`, `delayGatedSeq`, `delayGatedCount`, `delayGated_markov_rate`, `delayGated_markov_rate_unnormalized` |
| [`ErrataSelectionBias.lean`](Papers/arxiv_2402_11800/ErrataSelectionBias.lean) | Section 5 (`thm:picky`) counterexample | `iidTwoMatrix`, `twoStatePMF`, `iid_zero_integral_eq`, `iid_prefix_integral_eq`, `counterexample_thm_picky` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2402_11800/ErrataCounterexamples.lean) | Appendices A, B.3 (`lemma:tavg`, `lemma:lemmaSrikantOurs`, `eq:initial_cond`) counterexamples | `counterexample_lemma_tavg_iii`, `counterexample_lemma_tavg_ii`, `counterexample_lemma_tavg_i`, `counterexample_lemma_srikant_ours_step`, `counterexample_lemma_srikant_ours_beta`, `counterexample_initial_cond`, `counterexample_appendixA_wlog` |

## Verification

All Lean modules compile with zero `sorry`s and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_11800'
lake exe axioms --module 'Papers.arxiv_2402_11800'
```
