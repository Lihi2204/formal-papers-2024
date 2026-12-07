# Learning the Mechanisms of Network Growth (`arXiv:2404.00793v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, dynamic network models, static and dynamic
feature constructions, branching-process supercriticality derivations, and asymptotic degree-tail
theorems of *Learning the mechanisms of network growth* (`arXiv:2404.00793v3`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in the Supplementary Material
(`supplementary.tex`) of Lourens Touwen, Doina Bucur, Remco van der
Hofstad, Alessandro Garavaglia, and Nelly Litvak, *"Learning the mechanisms of network growth"*,
`arXiv:2404.00793v3`, together with their compiling counterexamples and adjusted formulations in
`namespace Papers.arxiv_2404_00793`.

---

### 1. Existence of a Finite Malthusian Parameter When `0 < λ < a` in `F_exp AP`

- **Compiled location**: `supplementary.tex` (`arXiv:2404.00793v3`),
  Section A.3, lines 220–230 (Equations `(A.1)`–`(A.2)`) and lines
  250–253 (`F_exp AP`).
- **Source statement**: After rewriting the Malthusian integral `(A.1)` via integration by parts as
  `∫_0^∞ α e^{-α t} E[ξ(t)] dt = E[ξ(X)]` for `X ~ Exp(α)`, Section A.3 states: *"It follows that
  `α` in `(A.1)` exists if and only if `E[ξ(∞)] > 1`"*, and subsequently includes `F_exp AP` with
  `0 < λ < a` among the parameter regimes (including Table 3 of `main.tex`, where `a ∈ (1, 4)` and
  `λ ∈ (0.1, a + b / E[M])`).
- **Note**: While the forward implication `(∃ α > 0, E[ξ(X)] = 1) → E[ξ(∞)] > 1`
  holds unconditionally, the converse requires the Laplace transform `E[ξ(X)]` to become finite for
  sufficiently large `α > 0`. In `F_exp AP` with log-normal aging (`σ > 0`), `b > 0`, and
  `0 < λ < a`, the cumulative aging function `H(t) = ∫_0^t h(s) ds` approaches `1` as `t → ∞`, so
  there exists a finite threshold `t_0 > 0` (explicitly `t_0 = e^μ`, where `H(e^μ) = 1/2` whenever
  `λ ≤ a / 2`) such that `a H(t) ≥ λ` for all `t ≥ t_0`. Integrating the conditional Yule mean
  `(b / a) (e^{a η H(t)} - 1)` against `η ~ Exp(λ)` then yields `E[ξ(t)] = ∞` for every `t ≥ t_0`
  (explosive mean in finite age), which forces `∫_0^∞ α e^{-α t} E[ξ(t)] dt = ∞` for every `α > 0`.
  Thus no finite Malthusian parameter `α > 0` satisfies `(A.1)` in that sub-regime despite
  `E[ξ(∞)] = ∞ > 1`.
- **Counterexample & adjusted formulation in Lean**:
  - Counterexamples: `erratum_fexpAP_no_malthusianParam_of_lam_lt_a` and
    `erratum_sampleClassLaw_fexpAP_no_malthusianParam` in
    [`Supercriticality.lean`](Papers/arxiv_2404_00793/Supercriticality.lean) (witnessed on `sampleClassLaw .FexpAP` with
    `a = 2, b = 2, λ = 1, μ = 1, σ = 1` inside `InSyntheticRange 10.29`, proving
    `meanOffspringAt (Real.exp 1) = ⊤`, `1 < totalMeanOffspring`, and `¬ HasMalthusianMeanParam`).
  - Adjusted formulations: `one_lt_measure_Ioi_of_hasMalthusianParam` and
    `one_lt_iSup_of_hasMalthusianMeanParam` (unconditional forward direction), together with
    `hasMalthusianParam_iff_one_lt_measure_Ioi` and `hasMalthusianMeanParam_iff_one_lt_iSup`
    (equivalence under Laplace finiteness at some `α_0 > 0`) in
    [`Supercriticality.lean`](Papers/arxiv_2404_00793/Supercriticality.lean).

---

### 2. Constant-Batch Collapsed CTBP Mean Offspring Under Preferential Attachment

- **Compiled location**: `supplementary.tex` (`arXiv:2404.00793v3`),
  Section A.4, lines 261–265, Equation `(A.3)`.
- **Source statement**: *"When `M = m` is a constant, and the birth times of the vertices in CTBP
  are not adjusted, the supercriticality condition becomes `(1 / m) E[ξ(∞)] > 1`."*
- **Note**: In the collapsed CTBP (`main.tex`, Equation `(2)`), each CTBP
  vertex in a batch of size `m` produces offspring at rate `(1 / m) η h(t - T) f(k)`. When
  preferential attachment is absent (`f ≡ 1`), scaling the inhomogeneous Poisson intensity by
  `1 / m` scales the expected total offspring of each CTBP vertex linearly to `(1 / m) E[ξ(∞)]`.
  When preferential attachment is present with `a > 0` (`f(k) = a k + b`), however, the factor
  `1 / m` multiplies the feedback slope `a` inside the Yule differential equation
  `y'(t) = (1 / m) η h(t) (a y(t) + b)`, yielding conditional total mean offspring
  `(b / a) (e^{a η / m} - 1)` rather than `(1 / m) (b / a) (e^{a η} - 1)`. By strict convexity of
  the exponential function, `(b / a) (e^{a / m} - 1) < (1 / m) (b / a) (e^a - 1)` for every
  `a > 0`, `b > 0`, and `m ≥ 2`.
- **Counterexample & adjusted formulation in Lean**:
  - Counterexamples: `erratum_collapsed_ap_strict_lt` (for all `m ≥ 2` and `a, b, σ > 0`) and
    `erratum_collapsed_ap_counterexample` in [`Supercriticality.lean`](Papers/arxiv_2404_00793/Supercriticality.lean),
    showing that for `AP` with `(a, b, μ, σ) = (4, 2, 1, 1)` inside `InSyntheticRange 10.29` and
    constant batch size `m = 10`, `(1 / 10) E[ξ(∞)] = (e^4 - 1) / 20 > 1` whereas the unadjusted
    collapsed CTBP mean is `(e^{0.4} - 1) / 2 < 1`.
  - Adjusted formulation: `unadjustedCollapsedTotalMeanOffspring_noPA` and
    `one_lt_unadjustedCollapsedTotalMeanOffspring_noPA` in
    [`Supercriticality.lean`](Papers/arxiv_2404_00793/Supercriticality.lean), proving that `(1 / m) E[ξ(∞)] > 1` holds
    for all non-PA mechanism combinations (`¬ s.hasPA`), alongside exact evaluation
    `unadjustedCollapsedTotalMeanOffspring_AP` for `AP`.

---

### 3. Mixing Variable in Equation `(A.4)` / `(A.8)` in the Proof of Proposition A.1

- **Compiled location**: `supplementary.tex` (`arXiv:2404.00793v3`),
  Section A.5, lines 284–297, Equation `(A.4)` (when `supplementary.tex` is compiled standalone, or
  `(A.8)` when input after `main.tex`).
- **Source statement**: In the proof of Proposition A.1, with
  `"an aging random variable γ with density h"` and `X ~ Exp(α)` independent of `η`, the root
  offspring PMF at time `X` is written as
  `p_k = E[e^{-γ η X} (γ η X)^k / k!]`.
- **Note**: In a CTBP without preferential attachment (`f ≡ 1`), a root vertex
  with fitness `η` produces offspring according to an inhomogeneous Poisson process of rate
  `η h(s)` (`main.tex` Equation `(1)` and `supplementary.tex` Section A.3 lines 240–243), so its
  offspring count by age `X ~ Exp(α)` is mixed-Poisson with random cumulative intensity `η H(X)`
  where `H(x) = ∫_0^x h(s) ds`, i.e., `p_k = E[e^{-η H(X)} (η H(X))^k / k!]`, rather than the
  product `γ η X` with an independent random variable `γ ~ h`. Indeed, at the Malthusian parameter
  `α > 0` of `F_exp A` with `λ = 1/2` and log-normal aging `(μ, σ) = (1, 1)` (`sampleClassLaw .FexpA`
  in `InSyntheticRange 10.29`), the true root-offspring PMF at `X ~ Exp(α)` has mean `1` by
  definition of `α`, whereas the literal product mixture `E[e^{-γ η X} (γ η X)^k / k!]` has mean
  `E[γ] E[η] E[X] = e^{3/2} · 2 · (1 / α) > 2`. The qualitative conclusion of Proposition A.1(i)–(ii)
  remains valid because both `H(X)` and `γ X` (for log-normal `γ`) are nonnegative random variables
  with finite moments of all positive orders.
- **Counterexample & adjusted formulation in Lean**:
  - Counterexamples: `erratum_eq_fitness_only_ne` and `erratum_sampleClassLaw_fexpA_ne` (together
    with `tsum_natCast_mul_ctbpFitnessAgingPMF_eq_one` and `two_lt_tsum_natCast_mul_naiveProductPMF`)
    in [`MixedPoisson.lean`](Papers/arxiv_2404_00793/MixedPoisson.lean).
  - Adjusted formulations: Proposition A.1(i) and (ii) are proved in [`DegreeTail.lean`](Papers/arxiv_2404_00793/DegreeTail.lean)
    both for the true inhomogeneous-Poisson CTBP mixture `ctbpFitnessAgingPMF`
    (`prop_fitness_only_power_law_pmf`, `prop_fitness_only_power_law_tail`,
    `prop_fitness_only_exponential_pmf`, `prop_fitness_only_exponential_tail`, and `GrowthClass`
    specializations `hasPowerLawPMF_growthClass_fpl`, `hasPowerLawPMF_growthClass_fplA`,
    `hasRapidDecayPMF_growthClass_fexp`, `hasRapidDecayPMF_growthClass_fexpA`) and for the literal
    product mixture `naiveProductPMF` (`hasPowerLawPMF_naiveProductPMF_logNormal`,
    `hasRapidDecayPMF_naiveProductPMF_logNormal`).

## Source & Attribution

- **Title**: *Learning the mechanisms of network growth*
- **Author(s)**: Lourens Touwen, Doina Bucur, Remco van der Hofstad, Alessandro Garavaglia, Nelly Litvak
- **Copyright**: Copyright © 2024 Lourens Touwen, Doina Bucur, Remco van der Hofstad, Alessandro Garavaglia, Nelly Litvak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00793 (`arXiv:2404.00793v3`); DOI: https://doi.org/10.1038/s41598-024-61940-4 10.1038/s41598-024-61940-4; Scientific Reports, volume 14, Article number: 11866 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside in `namespace Papers.arxiv_2404_00793` and verify under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or
conjecture hypotheses.

Every mathematical definition, network construction, differential/integral equation,
supercriticality criterion, and proposition in `main.tex` and `supplementary.tex`
(`arXiv:2404.00793v3`) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`SimpleGraph`, `ProbabilityTheory.empiricalCdfOfFintype`, `ProbabilityTheory.pearsonCorr`,
`SimpleGraph.vertexClusteringCoeff`, `SimpleGraph.globalClusteringCoeff`, `SimpleGraph.degeneracy`,
`TauCeti.Probability.mixedPoissonMeasure`, `ProbabilityTheory.paretoMeasure`,
`ProbabilityTheory.expMeasure`, `TauCeti.Probability.logNormalMeasure`, and
`TauCeti.Probability.uniformMeasure`). Empirical Web of Science dataset summaries, scikit-learn
classifier accuracy/confusion tables, permutation-importance plots, and UMAP visualizations
(`main.tex` Sections 2.3–3 and `supplementary.tex` Sections A.1–A.2, A.6–A.11) are experimental
data reporting rather than mathematical claims. Three mathematical subtleties in `supplementary.tex`
Sections A.3–A.5 are documented with compiling counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Map

| Module | Source Sections | Main Mathematical Content |
|:--- |:--- |:--- |
| [`DynamicFeatures.lean`](Papers/arxiv_2404_00793/DynamicFeatures.lean) | `main.tex` §§2.2–2.3, 4.2 (eqs. `(3)`–`(4)`) | `DynamicNetwork`, active vertex/edge sets, terminal in-degree empirical CDF and quantile-group partition, `timeCohortPartition` and `sizeCohortPartition`, normalized `dynamicFeatureMatrix` (unit total sum and zero last column under `≥ 1/r` zero-in-degree mass), and ensemble `relDiffDFM`. |
| [`Models.lean`](Papers/arxiv_2404_00793/Models.lean) | `main.tex` §§2.1, 4.1 (Fig. 1, eqs. `(1)`–`(2)`, Table 3) | `GrowthClass` (`Fin 9` equivalence) and `MechanismCombination` (all 10 combinations, excluding aging-only `A` from `GrowthClass`), `paRate`, `logNormalAgingDensity`, `cumAging`, `paretoFitnessMeasure`, `ctbpOffspringRate`, `collapsedCtbpOffspringRate`, batch-collapsing genealogical trees (`collapsedDynamicNetwork`), and `InSyntheticRange`. |
| [`StaticFeatures.lean`](Papers/arxiv_2404_00793/StaticFeatures.lean) | `main.tex` §§2.2, 4.1 | `DynamicNetwork.undirectedGraph`, Newman degree `assortativity` via `ProbabilityTheory.pearsonCorr`, bridge identities for `SimpleGraph.vertexCliqueCount 3`, `SimpleGraph.vertexClusteringCoeff`, and `SimpleGraph.globalClusteringCoeff`, `k`-cores (`IsKCore`, `maxKCore`, `vertexCoreness`) and `SimpleGraph.degeneracy`, 36-feature `StaticFeatureVector`, and `sampleCitationNetwork`. |
| [`Supercriticality.lean`](Papers/arxiv_2404_00793/Supercriticality.lean) | `supplementary.tex` §§A.3–A.4 (eqs. `(A.1)`–`(A.3)`) | Malthusian integral `malthusianLIntegral` and exponential-sampling identity, sharp repaired `(A.1) ↔ (A.2)` equivalence plus `FexpAP` (`0 < λ < a`) counterexample, inhomogeneous Yule mean ODE (`yuleMeanSolution`), `totalMeanOffspring` characterizations across all 10 mechanism combinations and `InSyntheticRange`, collapsed CTBP `(1/m)` scaling without PA, PA convexity counterexample, and `sizeBiasedPMF` harmonic expectation `(E[M])⁻¹`. |
| [`MixedPoisson.lean`](Papers/arxiv_2404_00793/MixedPoisson.lean) | `supplementary.tex` §A.5 (Equation `(A.4)` / `(A.8)`) | Canonical bridge `mixedPoissonMeasureOfLaw` to `TauCeti.Probability.mixedPoissonMeasure`, inhomogeneous-Poisson CTBP root-offspring law `ctbpFitnessAgingPMF` vs. `naiveProductPMF`, cumulative aging moments, `GrowthClass.U` geometric `2^{-(k+1)}` benchmark, and `FexpA` counterexample to literal Equation `(A.4)` / `(A.8)`. |
| [`DegreeTail.lean`](Papers/arxiv_2404_00793/DegreeTail.lean) | `supplementary.tex` §A.5 (Proposition A.1) | Asymptotic predicates `HasPowerLawPMF`, `HasPowerLawTail`, `HasRapidDecayPMF`, `HasRapidDecayTail`, Breiman's product-tail theorem (`breiman_pareto_tail`), incomplete-Gamma mixed-Poisson tail asymptotics, and Proposition A.1(i)–(ii) for both `ctbpFitnessAgingPMF` (`Fpl`, `FplA`, `Fexp`, `FexpA`) and `naiveProductPMF`. |
