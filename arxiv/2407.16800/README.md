# Wasserstein Distributionally Robust Shallow Convex Neural Networks

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This note documents mathematical discrepancies in `main.tex`
(`arXiv:2407.16800v3`: Julien Pallage and Antoine Lesage-Landry, *"Wasserstein Distributionally
Robust Shallow Convex Neural Networks"*), together with the formal repairs, indexing/packing
conventions, and compiling counterexamples established under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `Papers/arxiv_2407_16800/`.

### 1. Vectorization orientation in Section 1.1 and Lemma 1

- **Source location**: Section 1.1 (Notation) and Section 3 (proof of Lemma 1).
- **Source statement**: Section 1.1 defines column-major vectorization `vec(A)` on
  matrices `A` by stacking columns. In the proof of Lemma 1, `U` is
  defined as the `P × d` matrix collecting `u_i^⊤` as rows, while `x_j d_j^⊤` is a `d × P`
  matrix, and the proof writes `(vec(U), -1)^⊤ (vec(x_j d_j^⊤), y_j)`. Because
  column-major `vec` on `U ∈ ℝ^{P × d}` orders coordinates feature-major (`(u_{11}, …, u_{P1},
  …, u_{1d}, …, u_{Pd})`) whereas `vec(x_j d_j^⊤)` orders coordinates neuron-major (`(x_{j1} d_{j1},
  …, x_{jd} d_{j1}, …, x_{j1} d_{jP}, …, x_{jd} d_{jP})`), matching `(U, -1)` requires
  `vec(U^⊤)` (neuron-major stacking), as in Example 1.
- **Counterexample and formalization**:
  - Counterexample: [`exists_colVec_rowWeightMatrix_ne_scnnPredict`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean)
    exhibits cone-feasible `(ν, ω)` on `P = 2, d = 2` where untransposed
    `colVec (rowWeightMatrix (ν - ω))` yields inner product `0 ≠ 1 = scnnPredict S ν ω (X 0)`.
  - Repair: [`flattenNeuronWeights`](Papers/arxiv_2407_16800/Defs.lean) defines
    `colVec (rowWeightMatrix u).transpose`, used throughout `scnnFeatureWeight` and
    `scnnRegWeight` so that [`dotProduct_scnnFeatureWeight_modifiedFeature`](Papers/arxiv_2407_16800/Defs.lean)
    and Lemma 1 ([`scnnOptVal_l1DatasetLoss_eq`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean))
    hold identically.

### 2. Appendix A conjugate finiteness condition

- **Source location**: Appendix A (Fenchel conjugate derivation for Proposition 1).
- **Source statement**: From `(1 - λ_B) β = θ` (`λ_B ≥ 0`) and `(1 + λ_A) β = θ` (`λ_A ≤ 0`),
  Appendix A deduces `|θ_i| ≤ |β_i|` for all `i`, and states that if `|θ_i| ≤ |β_i|` holds
  for all `i`, then both primals are finite, concluding
  `κ(β) = sup { ‖θ‖_* : |θ_i| ≤ β_i, ∀ i }`.
  1. The converse implication (`∀ i, |θ_i| ≤ |β_i|` implies finiteness of both dual primals)
     is false whenever `m ≥ 2` and `θ` is not a scalar multiple `α • β` (`α ∈ [-1, 1]`).
  2. The displayed set condition `|θ_i| ≤ β_i` omits the absolute value on `β_i`;
     for `β = scnnRegWeight ν ω`, the final entry is `β_{2Pd+1} = -1 < 0`, making `{θ | ∀ i, |θ_i| ≤
     β_i}` empty.
- **Counterexample and formalization**:
  - Counterexamples: [`exists_abs_le_scnnRegWeight_not_bddAbove`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean)
    exhibits `P = 1, d = 1`, cone-feasible `(ν, ω)`, and `θ` with `∀ k, |θ k| ≤ |β k|` where
    `z ↦ θ ⬝ᵥ z - |β ⬝ᵥ z|` is unbounded above; [`scnnRegWeight_coord_upper_set_empty`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean)
    proves `{θ | ∀ k, |θ k| ≤ scnnRegWeight ν ω k} = ∅`.
  - Repair: [`dualAFeasible_and_dualBFeasible_iff`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean) and
    [`fenchelConjugate_modAbsLossLp_lt_top_iff`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean) establish the exact
    necessary and sufficient characterization `∃ α ∈ Set.Icc (-1) 1, θ = α • β`, yielding
    `κ(β) = ‖WithLp.toLp q β‖` unconditionally in
    [`sSup_dualNorm_fenchelConjugate_lt_top_eq_norm`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean) and
    Proposition 1 ([`wdrScnnOptVal_one_eq_wdr1ScnnOptVal`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean),
    [`wdrScnnOptVal_two_eq_wdr2ScnnOptVal`](Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean)).

### 3. Section 4 out-of-sample Rademacher bounds for `WDR1-SCNNT`

- **Source location**: Section 4 (Proposition 2 and Proposition 3).
- **Source statement**: Proposition 2 claims that for weights `β^⋆` from *either* `WDR1-SCNNT`
  (constrained in dual norm `‖β‖_∞ ≤ B_*`) or `WDR2-SCNNT` (constrained in dual norm
  `‖β‖_2 ≤ B_*`), the out-of-sample bound holds with slack
  `2 B_* R̂ / √N + B_* R̂ √(8 ln(2/δ) / N)` on `𝔽^𝒮` under `‖ẑ‖_1 ≤ R̂` (for `WDR1-SCNNT`) or
  `‖ẑ‖_2 ≤ R̂` (for `WDR2-SCNNT`). Proposition 3 similarly states slack
  `2 ψ_l / √N + B_* R̂ √(8 ln(2/δ) / N)` with `ψ_1 = 2 B_* P R` for `l = 1` (`WDR1-SCNNT`).
  1. For `WDR2-SCNNT` (`ℓ_2` norm / dual norm), both Proposition 2 and Proposition 3 hold
     verbatim. However, for `WDR1-SCNNT` (`‖β‖_∞ ≤ B_*`, `‖ẑ‖_1 ≤ R̂`), the unit `ℓ_∞` ball in
     `ℝ^{2Pd+1}` has `ℓ_2` radius `√(2Pd + 1) B_*`, and its Rademacher complexity scales as
     `Θ(B_* R̂ √((2Pd + 1) / N))` rather than `O(B_* R̂ / √N)`. Both the un-repaired `WDR1-SCNNT`
     Proposition 2 (Parts 1 and 2) and Proposition 3 fail in high dimension (`2Pd + 1 ≫ N`).
  2. Independently, the intermediate Rademacher proof step in Proposition 3 replaces
     `sup_{g ∈ 𝒢} |(2 / N) ∑_j σ_j g(x_j, y_j)|` by `(2 / N) |∑_j σ_j ψ_l|`, even though
     `0 ≤ g(z_j) ≤ ψ_l` does not imply `|∑_j σ_j g(z_j)| ≤ |∑_j σ_j ψ_l|` when signs `σ_j`
     cancel (for instance when `∑_j σ_j = 0`).
- **Counterexample and formalization**:
  - Counterexamples: [`rademacher_signed_sum_upper_bound_counterexample`](Papers/arxiv_2407_16800/OutOfSampleCounterexamples.lean)
    refutes both the pointwise signed-sum inequality and its Rademacher
    expectation on `N = 2, P = 1, d = 2`;
    [`wdr1_outOfSample_unrepaired_counterexample`](Papers/arxiv_2407_16800/OutOfSampleCounterexamples.lean) constructs an
    intended-domain probability space (`N = 400, P = 1, d = 1000, δ = 1/2, ε = 1/2, ζ = 49/100`)
    satisfying Assumptions 1, 2 (`R̂ = 1`), 3 (`B_* = 1` achieved by `IsWDR1Optimal`), and 4
    (`p = 1, 2` with `R = 1/2, S_bd = 1/2, T = 0`), on which the un-repaired `WDR1-SCNNT`
    Proposition 2 Parts 1 & 2 and Proposition 3 fail almost surely (`μ.real = 0 < 1 - δ`).
  - Repair: Theorem 8 of Bartlett–Mendelson applies directly to `|g|` via Ledoux–Talagrand
    contraction and `ℓ_2` Hilbert-space orthogonality ([`empiricalRademacherComplexity_linear_ball_le`](Papers/arxiv_2407_16800/OutOfSampleBounds.lean)).
    For `WDR2-SCNNT`, Proposition 2 and Proposition 3 hold unconditionally with no change
    ([`wdr2_outOfSample_modified_pac`](Papers/arxiv_2407_16800/OutOfSampleBounds.lean),
    [`wdr2_outOfSample_original_pac`](Papers/arxiv_2407_16800/OutOfSampleBounds.lean),
    [`wdr2_outOfSample_original_mixed_pac`](Papers/arxiv_2407_16800/OutOfSampleBounds.lean)). For `WDR1-SCNNT`, the
    sharp `√(2Pd + 1)` Rademacher factor repairs both bounds
    ([`wdr1_outOfSample_modified_pac`](Papers/arxiv_2407_16800/OutOfSampleBounds.lean),
    [`wdr1_outOfSample_original_pac`](Papers/arxiv_2407_16800/OutOfSampleBounds.lean),
    [`wdr1_outOfSample_original_mixed_pac`](Papers/arxiv_2407_16800/OutOfSampleBounds.lean)).

### 4. Section 6 Big-M post-training certification notation and boundary ambiguity

- **Source location**: Section 6 (Proposition 5 and Equations (25)–(31)).
- **Source statement**:
  1. Equation (25) writes `x_ε^⊤ s_i ≤ M η` instead of `x_ε^⊤ s_i ≤ M η_i`.
  2. Proposition 5 claims that the mixed-integer convex program computes the
     exact worst-case local output deviation `L_ε = max |f(x_1) - f(x_1 + ε)|`. However,
     constraints (21)–(22) and (25)–(26) (`-M(1 - γ_i) ≤ x^⊤ s_i ≤ M γ_i`) admit both
     `γ_i = 0` and `γ_i = 1` whenever a feasible input lies on a sampling hyperplane
     `x^⊤ s_i = 0`, whereas `scnnPredict` evaluates `𝟙(x^⊤ s_i ≥ 0) = 1`. Consequently, the MICP
     in Equations (18)–(35) is a sound *upper bound* on `L_ε` in general, and can be strictly larger than
     `L_ε` when feasible inputs intersect `x^⊤ s_i = 0`.
- **Counterexample and formalization**:
  - Counterexample: [`ceWeights_coneFeasible_and_optimal`](Papers/arxiv_2407_16800/VerificationAndOutliers.lean),
    [`ceEpsStability_eq_one_fourth`](Papers/arxiv_2407_16800/VerificationAndOutliers.lean),
    [`ceMicpOptVal_eq_one`](Papers/arxiv_2407_16800/VerificationAndOutliers.lean), and
    [`ceEpsStability_lt_micpOptVal`](Papers/arxiv_2407_16800/VerificationAndOutliers.lean) construct an optimal `SCNNT`
    model on `[0, 1]^2` with perturbation box `[-1/4, 1/4]^2` and sampling vector `s_0 = (0, 1)`
    where `epsStability = 1 / 4 < 1 = micpBaseOptVal = micpLinearizedOptVal` for every `M ≥ 2`.
  - Repair: [`epsStability_scnnPredict_le_micpBaseOptVal`](Papers/arxiv_2407_16800/VerificationAndOutliers.lean) and
    [`epsStability_scnnPredict_le_micpLinearizedOptVal`](Papers/arxiv_2407_16800/VerificationAndOutliers.lean) prove
    unconditional upper-bound soundness; [`micpLinearizedOptVal_eq_epsStability_of_inner_ne_zero`](Papers/arxiv_2407_16800/VerificationAndOutliers.lean)
    proves exactness away from boundary hyperplanes; and [`micpMarginOptVal_eq_epsStability`](Papers/arxiv_2407_16800/VerificationAndOutliers.lean)
    restores exactness even at `⟪x, s_i⟫ = 0` using the shifted strict-margin indicator
    `-M(1 - γ_i) ≤ ⟪x, s_i⟫ ≤ (M + μ) γ_i - μ` (`0 < μ`).

### 5. Section 2.2 out-of-sample SNN–SCNN agreement remark and weight-packing convention

- **Source location**: Section 2.2 (following Equations (2)–(3) and the subsampled arrangement
  equivalence) and Section 5 (Proposition 4).
- **Source statement**: Section 2.2 remarks that if the optimality and hyperplane coverage
  conditions of Section 2.2 hold, then for a feature sample `x` not included in the training
  dataset `X`, the mapped non-convex SNN gives the same output as the convex SCNN when evaluated
  with the realized sampling vectors `S = {s_1, …, s_P}`.
  On the training samples `X_j`, cone feasibility `(2 actBit X_j s_i - 1) ⟪X_j, u_i⟫ ≥ 0` aligns
  ReLU signs with `actBit X_j s_i`. At an unseen query `x ∉ X`, however, `(2 actBit x s_i - 1)
  ⟪x, u_i⟫ ≥ 0` can fail even when `S` covers all hyperplane arrangements of `X` and `(ν, ω)` is
  globally optimal for `SCNNT` (for example, `⟪x, ν_i⟫ ≤ 0` while `⟪x, s_i⟫ ≥ 0`, giving SNN output
  `0` versus SCNN output `⟪x, ν_i⟫ < 0`).
- **Counterexample, packing convention, and formalization**:
  - Counterexample: [`exists_snnPredict_scnnToSNNOfWidth_ne_scnnPredict`](Papers/arxiv_2407_16800/PhysicsConstrained.lean)
    constructs `N = 1, P = 2, d = 2` with `X = ![(1, 0)]`, `S = ![(1, 0), (-1, 0)]`,
    `ν = ![(1, 1), 0]`, `ω = 0`, and unseen `x = (1, -2) ≠ X_0`, satisfying
    `CoversActivationPatterns X S`, `IsSCNNOptimal X S (fun ŷ ↦ ∑ j, (ŷ j - 1) ^ 2) ν ω`, and
    `activeConeCount ν ω ≤ 1`, where `snnPredict (scnnToSNNOfWidth ν ω hm) x = 0 ≠ -1 =
    scnnPredict S ν ω x`.
  - Repair: [`snnPredict_scnnToSNN2P_eq_scnnPredict`](Papers/arxiv_2407_16800/PhysicsConstrained.lean) and
    [`snnPredict_scnnToSNNOfWidth_eq_scnnPredict`](Papers/arxiv_2407_16800/PhysicsConstrained.lean) include the exact
    per-sample cone hypotheses `hν : ∀ i, 0 ≤ (2 * actBit x (S i) - 1) * ⟪x, ν i⟫_ℝ` and
    `hω : ∀ i, 0 ≤ (2 * actBit x (S i) - 1) * ⟪x, ω i⟫_ℝ` needed for pointwise out-of-sample
    agreement.
  - Weight-packing convention: in Equations (2)–(3) and Proposition 4, `scnnToSNNOfWidth` packs the
    `activeConeCount ν ω ≤ m` nonzero `(ν_i, ω_i)` neurons contiguously into `Fin m` without
    requiring an even `m* / 2` split between `ν` and `ω` indices, directly generalizing the
    two-block indexing `(i, i + P̄)` of Equations (2)–(3).

## Source & Attribution

- **Title**: *Wasserstein Distributionally Robust Shallow Convex Neural Networks*
- **Author(s)**: Julien Pallage, Antoine Lesage-Landry
- **Copyright**: Copyright © 2025 Julien Pallage, Antoine Lesage-Landry (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16800 (`arXiv:2407.16800v3`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Formalization Scope

This repository provides a complete, `sorry`-free Lean 4 formalization of the mathematical
definitions, lemmas, propositions, and proofs in `main.tex`
(`arXiv:2407.16800v3`). Every theorem is proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) using shared mathematical carriers from `Mathlib`, `TauCeti`,
and `PaperLib`.

- **Theoretical sections covered**: Notation & Section 1.1 (`colVec`), Section 2.2 (`SNNT`,
  `SCNNT`, activation cones, Pilanci–Ergen and Mishkin weight recovery), Section 3 (Assumption 1,
  Lemmas 1 and 2, Example 1, Proposition 1 for `WDR1-SCNNT` and `WDR2-SCNNT`, convexity, and bias
  augmentation), Appendix A (Fenchel conjugate duality and dual-norm regularizer), Section 4
  (Assumptions 2–4 and out-of-sample PAC/Markov bounds of Propositions 2 and 3), Section 5
  (`PCSCNNT`, physical constraint convexity, Proposition 4, regularized and WaDiRo extensions),
  Section 6 (Post-Training Certification Proposition 5, MICP linearization, exactness, and
  strict-margin repair), and Section 7 (Monte Carlo sliced-Wasserstein outlier generation).
- **Source discrepancies repaired**: Five mathematical discrepancies in `arXiv:2407.16800v3`
  (column-major matrix vectorization order, Appendix A dual-conjugate converse condition, missing
  `√(2Pd + 1)` Rademacher dimension factor in `WDR1-SCNNT` generalization bounds + signed-sum step,
  Section 6 hyperplane-boundary ambiguity in Big-M certification, and the Section 2.2 out-of-sample
  SNN–SCNN agreement remark) are documented with compiling counterexamples and exact formal repairs
  in [Formalization Notes](#formalization-notes).
- **Empirical / numerical material**: Sections 8 and 9, Appendices B and C, and benchmark/data
  plots (`Figure 1`–`Figure 10`, Tables 1–5) report computational experiments and datasets rather
  than mathematical theorems, and are omitted cleanly as non-mathematical empirical evaluations.

## Module Architecture

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2407_16800.lean` | Root entry point | Re-exports all six formalization modules |
| `Papers/arxiv_2407_16800/Defs.lean` | Notation §1.1, §2.2, §3 | `colVec`, `snnPredict`, `snnOptVal`, `actDiag`, `activationCone`, `scnnPredict`, `scnnOptVal`, `modifiedFeature`, `modifiedSample`, `scnnRegWeight`, `dotProduct_scnnRegWeight_modifiedSample` |
| `Papers/arxiv_2407_16800/LinearRegressionAndDRO.lean` | §3 (Assumption 1, Lemmas 1–2, Example 1, Proposition 1), Appendix A | `isIIDSample_pi_eval`, `scnnOptVal_l1DatasetLoss_eq`, `isIIDSample_modifiedSampleLp`, `sSup_dualNorm_fenchelConjugate_lt_top_eq_norm`, `wdrScnnOptVal_one_eq_wdr1ScnnOptVal`, `wdrScnnOptVal_two_eq_wdr2ScnnOptVal`, `convex_wdr1FeasibleSet`, `convex_wdr2FeasibleSet`, `augWdrScnnOptVal_eq_slack` |
| `Papers/arxiv_2407_16800/PhysicsConstrained.lean` | §2.2 (Equations (2)–(3)), §5 (Proposition 4) | `activeConeCount`, `scnnToSNNOfWidth`, `snnOptVal_eq_scnnOptVal_of_optimal`, `exists_snnPredict_scnnToSNNOfWidth_ne_scnnPredict`, `PCSCNNTrajFeasible`, `PCSCNNFeasible`, `boxPhysSet`, `rampPhysSet`, `linearHistoryPhysSet`, `nonnegPhysSet`, `pcsnnOptVal_eq_pcscnnOptVal_of_optimal`, `regPcsnnTrajOptVal_eq_regPcscnnTrajOptVal_of_optimal` |
| `Papers/arxiv_2407_16800/VerificationAndOutliers.lean` | §6 (Proposition 5), §7 (Outlier Generation) | `epsStability`, `MICPBaseFeasible`, `MICPLinearizedFeasible`, `convex_micpLinearizedContinuousSlice`, `micpLinearizedOptVal_eq_micpBaseOptVal`, `epsStability_scnnPredict_le_micpBaseOptVal`, `micpLinearizedOptVal_eq_epsStability_of_inner_ne_zero`, `micpMarginOptVal_eq_epsStability`, `ceEpsStability_lt_micpOptVal`, `mcSlicedWassersteinEDist`, `swOutlierStepSet`, `zExtra_notMem_swOutlierStepSet`, `swOutlierStepSet_univ_nonempty` |
| `Papers/arxiv_2407_16800/OutOfSampleBounds.lean` | §4 (Assumptions 2–4, Propositions 2–3) | `modifiedSampleDist`, `IsBoundedModifiedSample`, `IsBoundedOriginalSample`, `scnnLossClass`, `ospSlack`, `IsOspPacEvent`, `IsWDR1Optimal.norm_scnnRegWeight_le`, `IsWDR2Optimal.norm_scnnRegWeight_le`, `wdr2_outOfSample_modified_pac`, `wdr1_outOfSample_modified_pac`, `wdr2_outOfSample_original_pac`, `wdr1_outOfSample_original_pac` |
| `Papers/arxiv_2407_16800/OutOfSampleCounterexamples.lean` | §4 counterexamples & `WDR2-SCNNT` witness | `rademacher_signed_sum_upper_bound_counterexample`, `wdr1_outOfSample_unrepaired_counterexample`, `wdr2_outOfSample_intended_witness` |

## Compiled Source Statement Map

| Paper Statement | Source Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Vectorization notation | Section 1.1 (Notation) | `colVec`, `flattenNeuronWeights`, `exists_colVec_rowWeightMatrix_ne_scnnPredict` |
| `SNNT` / `SCNNT` / Weight Recovery | Section 2.2 (Equations (1)–(3)) | `snnOptVal`, `scnnOptVal`, `snnOptVal_eq_scnnOptVal_of_optimal`, `snnOptVal_eq_scnnOptVal_of_subsampled`, `exists_snnPredict_scnnToSNNOfWidth_ne_scnnPredict` |
| Assumption 1 | Section 3 | `ProbabilityTheory.IsIIDSample`, `isIIDSample_pi_eval` |
| Lemma 1 | Section 3 | `scnnOptVal_l1DatasetLoss_eq`, `lassoScnnOptVal_eq`, `ridgeScnnOptVal_eq`, `sum_separableLoss_scnnDatasetPredict` |
| Lemma 2 | Section 3 | `isIIDSample_modifiedSample`, `isIIDSample_modifiedSampleLp`, `map_pi_modifiedSampleLp` |
| Example 1 | Section 3 | `example1_expandedFeature_eq`, `example1_modifiedSample_eq`, `example1_actVec_witness` |
| Proposition 1 & Appendix A | Section 3 & Appendix A | `wdrScnnOptVal_one_eq_wdr1ScnnOptVal`, `wdrScnnOptVal_two_eq_wdr2ScnnOptVal`, `sSup_dualNorm_fenchelConjugate_lt_top_eq_norm`, `augWdrScnnOptVal_eq_slack`, `exists_abs_le_scnnRegWeight_not_bddAbove` |
| Assumptions 2, 3, 4 | Section 4 | `IsBoundedModifiedSample`, `IsWDR1Optimal.norm_scnnRegWeight_le`, `IsWDR2Optimal.norm_scnnRegWeight_le`, `IsBoundedOriginalSample` |
| Proposition 2 | Section 4 | `wdr2_outOfSample_modified_pac`, `wdr1_outOfSample_modified_pac`, `wdr1_outOfSample_unrepaired_counterexample` |
| Proposition 3 | Section 4 | `wdr2_outOfSample_original_pac`, `wdr2_outOfSample_original_mixed_pac`, `wdr1_outOfSample_original_pac`, `wdr1_outOfSample_original_mixed_pac`, `rademacher_signed_sum_upper_bound_counterexample` |
| Proposition 4 & constraints | Section 5 | `convex_pcscnnFeasibleSet`, `convexOn_pcscnnObj`, `boxPhysSet`, `rampPhysSet`, `linearHistoryPhysSet`, `nonnegPhysSet`, `pcsnnOptVal_eq_pcscnnOptVal_of_optimal`, `regPcsnnTrajOptVal_eq_regPcscnnTrajOptVal_of_optimal` |
| Proposition 5 (Post-Training Certification) | Section 6 (Equations (18)–(35)) | `epsStability`, `convex_micpLinearizedContinuousSlice`, `micpLinearizedOptVal_eq_micpBaseOptVal`, `epsStability_scnnPredict_le_micpBaseOptVal`, `micpMarginOptVal_eq_epsStability`, `ceEpsStability_lt_micpOptVal` |
| Monte Carlo SW Outlier Generation | Section 7 | `mcSlicedWassersteinEDist`, `mcSlicedWassersteinEDist_rpow`, `swOutlierStepSet`, `zExtra_notMem_swOutlierStepSet`, `swOutlierStepSet_antitone_threshold`, `swOutlierStepSet_univ_nonempty` |
