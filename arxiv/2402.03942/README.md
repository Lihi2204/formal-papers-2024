# Wasserstein Distributionally Robust Optimization and Tractable Regularization Formulations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Wasserstein distributionally robust optimization
and its tractable regularization formulations* by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh
(`arXiv:2402.03942v1`, submitted 2024-02-06). Every definition, lemma, proposition, theorem,
corollary, remark, and worked example in the preprint is formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without external megatheorem axioms or unproved
conjecture hypotheses, inside `namespace Papers.arxiv_2402_03942`.

## Formalization Notes

The notes below record statement and proof-step discrepancies identified while formalizing
*Wasserstein distributionally robust optimization and its tractable regularization formulations*
by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh (`arXiv:2402.03942v1`, submitted 2024-02-06;
`WDRO_reformulation_arxiv.tex`), together with the corresponding Lean 4 counterexamples and
amended statements in `namespace Papers.arxiv_2402_03942`.

---

### 1. Zero Dual-Norm Edge Case Under `0 · ∞ = 0` in Propositions 4.1–4.4

- **Source location (`arXiv:2402.03942v1`)**: Section 4.1 Proposition 4.1 (lines 889–925,
  specifically line 921), Section 4.2 Proposition 4.2 (lines 1118–1135), Section 4.4 Proposition
  4.3 (lines 1216–1223) and Appendix A.3 (line 1576), and Section 4.4 Proposition 4.4 (lines
  1250–1256) and Appendix A.4 (lines 1666–1671).
- **Description**: Section 1 (Notations, line 237) adopts the extended-arithmetic convention
  `0 · ∞ = 0`, which is used in the proof of Theorem 3.1(c) (line 611) to conclude that every
  `(0, d)`-weakly Lipschitz function is constant whenever `d` is finite or infinite. In the proofs
  of Propositions 4.1–4.4 (lines 921 and 1576), the bound `|φ(z' - z)| ≤ L_φ d(z', z)` is treated
  as automatic whenever `d(z', z) = ∞`. When `L_φ = 0` and the proper absolutely homogeneous
  function `⟦·⟧` takes the value `∞` outside a proper subspace `V` on which `φ` vanishes, `φ` need
  not vanish outside `V`: for instance, in Example 4.1(ii) on `ℝ¹ × ℝ` with
  `⟦(x, y)⟧ = |x| + δ_{0}(y)` and `φ(x, y) = y - ⟨0, x⟩ = y` (`β = 0`), all hypotheses
  (`⟦·⟧⁻¹(0) = {(0, 0)} ⊆ φ⁻¹(0)` and `L_φ = ‖0‖_* = 0 < ∞`) hold, yet at `z' = (0, 1)` and
  `z = (0, 0)` one has `|φ(z') - φ(z)| = 1` while `L_φ d(z', z) = 0 · ∞ = 0`.
- **Formal counterexample**:
  `Papers.arxiv_2402_03942.not_isWeakLipschitzAt_featureOnlyNorm_zero_counterexample` in
  `Papers/arxiv_2402_03942/LossClasses.lean`.
- **Amended statements**:
  - On finite-cost pairs (`ϒ (z' - z) ≠ ⊤`), the Cauchy–Schwarz inequality holds unconditionally
    for all `L_φ ≥ 0` (`abs_apply_le_extDualNorm_mul_of_ne_top`).
  - Globally on `Z`, `(L_φ, d)`-weak Lipschitzness holds under the sharp necessary and sufficient
    condition `0 < extDualNorm ϒ φ ∨ φ = 0` (`isWeakLipschitzAt_abs_linear_iff`,
    `isWeakLipschitzAt_abs_linear`, `isWeakLipschitzAt_hinge_linear`,
    `isWeakLipschitzAt_insensitive_linear`, `isWeakLipschitzAt_comp_linear`, and the binary
    classification analogues `isWeakLipschitzAt_abs_binaryLinear`,
    `isWeakLipschitzAt_hinge_binaryLinear`, `isWeakLipschitzAt_comp_binaryLinear`), which is
    automatic whenever `ϒ` is finite-valued (`extDualNorm_pos_or_eq_zero_of_ne_top`).
  - **Corollaries 4.1–4.4 hold unconditionally without any extra hypothesis** for all
    `extDualNorm ϒ φ ≥ 0` (`wdroWorstCaseReal_abs_linear_rpow`,
    `wdroWorstCaseReal_hinge_linear_rpow`, `wdroWorstCaseReal_insensitive_linear_rpow`,
    `wdroWorstCaseReal_comp_linear_one`, `wdroWorstCaseReal_abs_binaryLinear_rpow`,
    `wdroWorstCaseReal_hinge_binaryLinear_rpow`, `wdroWorstCaseReal_comp_binaryLinear_one`),
    because every distribution in a finite-radius Wasserstein ball admits a coupling concentrated
    on finite-cost pairs `d(z', z) < ∞`.

---

### 2. Empirical Label Domain in Example 4.5

- **Source location (`arXiv:2402.03942v1`)**: Section 4.4 Example 4.5 (lines 1236–1247,
  specifically line 1238) and Appendix B.7 (lines 2047–2058).
- **Description**: The first sentence of Example 4.5 defines
  `d((x', y'), (x, y)) = ‖x' - x‖_{ℝ^n} + δ_{0}(y' - y)` for `(x', y'), (x, y) ∈ ℝ^n × {-1, 1}`
  (matching Table 2 line 404, Corollary 4.3, and Example 4.6 line 1271), whereas the second
  sentence quantifies over "any empirical distribution `P_N` on `ℝ^n × ℝ`". If `P_N` assigns
  positive weight to a point `(x, y)` with `y ∉ {-1, 1}` — for example `n = 1`, `r = 1`, `δ = 1`,
  `β = ![1]`, and `P_N = δ_{(0, 0)}` — every finite-cost perturbation preserves `y' = 0`, so both
  `|1 - Y ⟨β, X⟩|^r` and `(1 - Y ⟨β, X⟩)_+^r` evaluate identically to `1` across the Wasserstein
  ball, whereas `E_{P_N}[ℓ(Z; β)] + ‖β‖_* δ = 1 + 1 = 2`.
- **Formal counterexamples**:
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_svm_featureOnlyCost_nonbinary_counterexample` and
  `Papers.arxiv_2402_03942.wdroWorstCaseReal_hinge_featureOnlyCost_nonbinary_counterexample` in
  `Papers/arxiv_2402_03942/Classification.lean`.
- **Amended statements**:
  - Unconditionally on `(Fin n → ℝ) × BinaryLabel` under `binaryFeatureCost e`:
    `wdroWorstCaseReal_svm_binaryFeatureCost` and `wdroWorstCaseReal_hinge_binaryFeatureCost`.
  - On the real ambient product `(Fin n → ℝ) × ℝ` under `featureOnlyCost e` whenever all empirical
    support labels lie in `{-1, 1}`: `wdroWorstCaseReal_svm_featureOnlyCost_of_binaryLabels` and
    `wdroWorstCaseReal_hinge_featureOnlyCost_of_binaryLabels`.

---

### 3. Transposed Branch Conditions in Appendix B.8(c)

- **Source location (`arXiv:2402.03942v1`)**: Appendix B.8 (part (c), lines 2093–2108).
- **Description**: In the main text, Example 4.6(c) (lines 1283–1287, matching Table 2 lines
  426–430) defines the truncated pinball loss with branches `1 - t` for `t ≤ 1`, `τ₁ (t - 1)` for
  `1 < t < τ₂ + 1`, and `τ₁ τ₂` otherwise, where `τ₁ ∈ [0, 1]` and `τ₂ ≥ 0`. In Appendix B.8(c),
  the displayed piecewise formula writes `1 - t` if `t ≥ 1`, `-τ₁ (1 - t)` if `-τ₂ < t < 0`, and
  `τ₁ τ₂` otherwise, followed on line 2101 by the statement that `h` is globally `1`-Lipschitz on
  `ℝ` (and on line 2105 by the `-∞` slope calculation using `h(-k + t₀) = 1 + k - t₀`). Taken
  literally at `τ₁ = 1 ∈ [0, 1]` and `τ₂ = 1 ≥ 0`, the Appendix B.8(c) display jumps from `1` on
  `[0, 1)` to `0` at `t = 1` and is therefore discontinuous and not `1`-Lipschitz on `ℝ`.
- **Formal counterexample**:
  `Papers.arxiv_2402_03942.not_lipschitzWith_appendixB8_truncatedPinball` in
  `Papers/arxiv_2402_03942/Classification.lean`.
- **Amended statements**: Using the Example 4.6(c) main-text definition `truncatedPinballLoss`,
  global `1`-Lipschitzness (`lipschitzWith_truncatedPinballLoss`), asymptotic unit-slope attainment
  (`isAsymptoticallyTightSlope_truncatedPinballLoss`), and the exact WDRO equivalence
  (`wdroWorstCaseReal_truncatedPinballLoss_binaryFeatureCost`) all hold for every `τ₁ ∈ [0, 1]`
  and `τ₂ ≥ 0`.

---

### 4. Concavelikeness Domain in Theorem 5.1

- **Source location (`arXiv:2402.03942v1`)**: Section 5 Theorem 5.1 (lines 1297–1360, specifically
  lines 1299 and 1347–1356).
- **Description**: Theorem 5.1 assumes that `(P, t) ↦ F(P, t)` is concavelike on the full domain
  `𝒫(𝒵) × ℝ`, and in its proof (lines 1347–1356) invokes Sion's minimax theorem on the restricted
  product `{P ∈ 𝒫(𝒵) : W_{d, r}(P, P_N) ≤ δ} × [t_N - Δ_N, t_N + Δ_N]`. Because concavelikeness
  asserts an existential dominating point `P` without requiring `P` to be a convex combination of
  `P₁` and `P₂`, concavelikeness on `𝒫(𝒵) × ℝ` does not restrict to subsets of `𝒫(𝒵)`: a
  dominating distribution `P ∈ 𝒫(𝒵)` for `P₁, P₂` inside the Wasserstein ball may lie outside the
  ball. On a four-point metric space `Fin 4`, there exist a metric cost `d`, a single-point
  empirical measure `P₀`, radius `δ = 1`, and an objective `F` satisfying all hypotheses of
  Theorem 5.1 (global concavelikeness on `𝒫(Fin 4) × ℝ`, convexity, lower semicontinuity, and
  coercivity in `t`, and `(1, W_{d, 1})`-weak Lipschitz continuity at `{P₀}`) for which
  `sup_{W_{d, 1}(P, P₀) ≤ 1} inf_t F(P, t) ≤ 4 / 5 < 1 ≤ inf_t sup_{W_{d, 1}(P, P₀) ≤ 1} F(P, t)`.
- **Formal counterexample**:
  `Papers.arxiv_2402_03942.exists_counterexample_unrepaired_exchange` in
  `Papers/arxiv_2402_03942/Minimax.lean`.
- **Formalized statement**: Assuming `IsConcavelikeOn (wassersteinBall d r P₀.toMeasure δ) Set.univ F`
  (which holds automatically for every functional concave in `P`, such as expectations and the
  Rockafellar–Uryasev excess-loss functionals in Corollary 5.1, because `wassersteinBall` is
  convex under mixtures) yields the exact minimax interchange
  `sSup_iInf_eq_iInf_sSup_wassersteinBall` (and `EReal` form
  `iSup₂_iInf_eq_iInf_iSup₂_wassersteinBall`), while Corollary 5.1(a)–(b) holds without any added
  hypotheses (`sSup_rvExpectedShortfall_wassersteinBall_eq`,
  `sSup_higherMomentRisk_wassersteinBall_eq`).

---

### 5. Binary Label Domain in Example 5.2 (`ν`-Support Vector Machine)

- **Source location (`arXiv:2402.03942v1`)**: Section 2 Table 2 (line 455), Section 5 Example 5.2
  (lines 1472–1481), and Appendix B.10 (lines 2125–2139).
- **Description**: Table 2 and Example 5.2 state the worst-case `CVaR_α` reformulation for the
  `ν`-support vector machine loss `G(X, Y) = -Y ⟨β, X⟩` over `(x, y) ∈ ℝ^n × ℝ` and arbitrary
  empirical distributions `P_N` on `ℝ^n × ℝ` under `d((x', y'), (x, y)) = ‖x' - x‖ + δ_{0}(y' - y)`.
  Appendix B.10 appeals to Corollary 4.3 (established for binary labels `y ∈ {-1, 1}`) and asserts
  that `G` is `(‖β‖_*, d)`-weakly Lipschitz at `ℝ^n × ℝ`. On `ℝ^n × ℝ`, scaling `y` scales the
  feature-space slope by `|y|`: for `n = 1` with the standard norm and `β = ![1]` (`‖β‖_* = 1`),
  evaluating at `z = (0, 2)` and `z' = (![1], 2)` yields `|G(z') - G(z)| = 2 > 1 = ‖β‖_* d(z', z)`,
  while for `P_N = δ_{(0, 0)}`, `α = 1 / 2`, and `δ = 1`, every finite-cost perturbation keeps
  `Y = 0` so the left-hand side equals `0` whereas the stated right-hand side equals `2`.
- **Formal counterexamples**:
  `Papers.arxiv_2402_03942.not_isWeakLipschitzAt_nuSvm_real_univ` and
  `Papers.arxiv_2402_03942.ne_sSup_rvExpectedShortfall_featureOnlyCost_real_counterexample` in
  `Papers/arxiv_2402_03942/RiskMeasures.lean`.
- **Amended statements**:
  - Unconditionally on `(Fin n → ℝ) × BinaryLabel` under `binaryFeatureCost e`:
    `sSup_rvExpectedShortfall_binaryFeatureCost_eq`.
  - On `(Fin n → ℝ) × ℝ` under `featureOnlyCost e` whenever all empirical support labels belong to
    `{-1, 1}`: `sSup_rvExpectedShortfall_featureOnlyCost_of_mem_binaryLabelSet`.

## Source & Attribution

- **Title**: *Wasserstein distributionally robust optimization and its tractable regularization formulations*
- **Author(s)**: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh
- **Copyright**: Copyright © 2024 Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03942 (`arXiv:2402.03942v1` / `arXiv:2402.03942`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Highlights

Given an empirical probability distribution $\mathbb{P}_N = \sum_{i=1}^N \mu_i \delta_{Z^{(i)}}$ on
a measurable space $\mathcal{Z}$, an exponent $r \ge 1$, a radius $\delta \ge 0$, and an extended
nonnegative cost function $d : \mathcal{Z} \times \mathcal{Z} \to [0, \infty]$ satisfying only
diagonal vanishing $d(z, z) = 0$ and measurability (without requiring symmetry, positive
definiteness, the triangle inequality, convexity, or local compactness), the preprint studies when
the Wasserstein worst-case expected loss

$$
\mathcal{S} = \sup_{\mathbb{P} : \mathcal{W}_{d, r}(\mathbb{P}, \mathbb{P}_N) \le \delta}
  \mathrm{E}_{\mathbb{P}}[\ell(Z; \beta)], \qquad \ell(z; \beta) = \psi_\beta(z)^r,
$$

coincides with the regularization upper bound

$$
\mathcal{U} = \Bigl(\bigl(\mathrm{E}_{\mathbb{P}_N}[\ell(Z; \beta)]\bigr)^{1/r}
  + L_\beta^{\mathcal{Z}_N} \delta\Bigr)^r.
$$

Key formalized components include:

1. **Optimal-transport discrepancy, weak Lipschitzness, and general bounds (`Defs.lean`)**:
   coupling-based Wasserstein discrepancy `wassersteinDiscrepancy` on `MeasureTheory.Measure Z` via
   `TauCeti.transportCost`, singleton evaluation `wassersteinDiscrepancy_dirac_right` (Lemma 3.1),
   ambiguity ball convexity under finite mixtures, weak duality `wdroWorstCase_le_wdroDualBound`
   ($\mathcal{S} \le \mathcal{I}$, Appendix A.1), automatic $L^r(\mathbb{P})$ integrability on
   Wasserstein balls under `IsWeakLipschitzAt` (Definition 3.2), and Theorem 3.1(a)–(c) together
   with zero-radius coincidence (`wdroLowerBound_le_wdroWorstCase`,
   `wdroWorstCaseReal_le_wdroRegBound`, `wdroWorstCaseReal_eq_of_isWeakLipschitzAt_zero`,
   `wdroWorstCase_zero_radius`).
2. **Constructive approximate worst-case distributions and exact equivalence (`Equivalence.lean`)**:
   radius continuity on $[0, \infty)$, explicit two-point and finitely supported approximate
   worst-case distributions (`exists_twoPointMixture_mem_wassersteinBall_one`,
   `exists_finiteSupport_mem_wassersteinBall_rpow`), exact equivalences for $r = 1$ (Theorem 3.2,
   `wdroWorstCaseReal_one_eq`) and $r > 1$ (Theorem 3.3, `wdroWorstCaseReal_rpow_eq_wdroRegBound`),
   and relaxed pointwise bounds for heterogeneous Lipschitz slopes (Remark 3.1 & Theorem C.1,
   `wdroWorstCaseReal_one_relaxed_bounds`).
3. **Non-Lipschitz and non-convex conditional regimes (`ConditionalLosses.lean`)**: Lemma B.1 for
   convex $C^1$ secant slopes on $(0, T)$ with $T \in (0, \infty]$
   (`iSup_abs_secantSlope_eq_max`), binary cross-entropy on $(0, 1)$ (Example 3.1, demonstrating
   failure of global Lipschitzness alongside conditional exact regularization for $0 < \delta <
   \hat{z}$ and saturation at $0$ for $\delta \ge \hat{z}$), and hard sigmoid / HardTanh on
   $\mathbb{R}^n$ under arbitrary norms (Example 3.2, demonstrating non-convexity, radius cutoffs,
   and strict separation in the relaxed Theorem C.1 bounds).
4. **Extended norms, dual norms, and infinite-dimensional $L^2[0, 1]$ costs (`ExtendedNorms.lean`,
   `FeatureCosts.lean`)**: absolutely homogeneous and proper extended functions (Definition 4.1),
   finite-dimensional dual norms via `e : E ≃ₗ[ℝ] (Fin n → ℝ)` (quantifying over arbitrary norms on
   $\mathbb{R}^n$ rather than fixing a single norm), joint, feature-only, binary-label,
   coordinate-subset, and range-quotient costs on $\mathbb{R}^n \times \mathbb{R}$, and the
   infinite-dimensional Hilbert space `L2Unit` ($L^2([0, 1], \text{Lebesgue})$) with second
   countability, Borel measurability, and `l2FeatureCost`.
5. **Regression and classification loss classes and models (`LossClasses.lean`, `Regression.lean`,
   `Classification.lean`)**: vector-space Propositions 4.1–4.4 and unconditional Corollaries
   4.1–4.4, specialized to finite-dimensional linear-type regression across all four cost families
   (Example 4.1), nonparametric and parametric scalar-on-function regression on
   $L^2[0, 1] \times \mathbb{R}$ (Example 4.2), log-cosh, Huber, and quantile regression
   (Example 4.3), Tikhonov ridge regression under the non-metric, non-convex cost
   $d(z', z) = \|z' - z\|_2 \|z' + z\|_2$ (Example 4.4), and higher-order SVM, hinge,
   log-exponential, smooth hinge, and truncated pinball binary classification (Examples 4.5–4.6).
6. **Minimax interchange and coherent risk measures (`Minimax.lean`, `RiskMeasures.lean`)**:
   one-dimensional Ky Fan / Sion minimax theorem (`sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn`),
   minimax interchange on Wasserstein balls (Theorem 5.1, `sSup_iInf_eq_iInf_sSup_wassersteinBall`),
   worst-case Expected Shortfall (`ProbabilityTheory.rvExpectedShortfall`) and higher-moment
   coherent risk measures (`higherMomentRisk`) in Corollary 5.1(a)–(b), and closed-form dual-norm
   regularizations for $\nu$-SVR (Example 5.1), $\nu$-SVM (Example 5.2), and linear-portfolio
   higher-moment coherent risk measures (Example 5.3).

## Section-to-Module Mapping

| Paper Section (`arXiv:2402.03942v1`) | Module | Principal Lean Declarations |
|:--- |:--- |:--- |
| Sections 1–2, Lemma 3.1, Definitions 3.1–3.2, Theorem 3.1, Appendices A.1–A.2 | `Papers/arxiv_2402_03942/Defs.lean` | `wassersteinDiscrepancy`, `wassersteinDiscrepancy_dirac_right`, `IsCostFunction`, `IsWeakLipschitzAt`, `wdroWorstCase_le_wdroDualBound`, `wdroLowerBound_le_wdroWorstCase`, `wdroWorstCaseReal_le_wdroRegBound`, `wdroWorstCaseReal_eq_of_isWeakLipschitzAt_zero`, `wdroWorstCase_zero_radius` |
| Section 3.1 continuity, Theorems 3.2 & 3.3, Remark 3.1, Appendix C Theorem C.1 | `Papers/arxiv_2402_03942/Equivalence.lean` | `continuous_wdroRegBound`, `IsApproxTightAtRadius`, `wdroWorstCaseReal_one_eq`, `wdroWorstCaseReal_one_relaxed_bounds`, `IsApproxTightRpow`, `wdroWorstCaseReal_rpow_eq_wdroRegBound` |
| Examples 3.1–3.2, Appendix B Lemma B.1, Appendices B.1–B.2 | `Papers/arxiv_2402_03942/ConditionalLosses.lean` | `secantSlope`, `iSup_abs_secantSlope_eq_max`, `binaryCrossEntropy`, `wdroWorstCaseReal_bceLoss_lt`, `wdroWorstCaseReal_bceLoss_ge`, `hardSigmoid`, `wdroWorstCaseReal_hardSigmoidLoss_zero_le`, `wdroWorstCaseReal_hardSigmoidLoss_zBar_le` |
| Definition 4.1, dual norms, finite-dimensional regression/classification costs | `Papers/arxiv_2402_03942/ExtendedNorms.lean` | `IsAbsHomogeneous`, `IsProperExtended`, `dualNorm`, `sSup_abs_dotProduct_sphere`, `jointNormCost`, `featureOnlyCost`, `binaryFeatureCost`, `subsetFeatureCost` |
| Range-quotient cost & functional $L^2[0, 1]$ cost (Examples 4.1(iv), 4.2) | `Papers/arxiv_2402_03942/FeatureCosts.lean` | `rangeQuotientCost`, `sSup_rangeQuotientNorm_eq`, `L2Unit`, `l2FeatureCost`, `sSup_l2FeatureNorm_eq` |
| Propositions 4.1–4.4, Corollaries 4.1–4.4, Appendices A.3–A.4 | `Papers/arxiv_2402_03942/LossClasses.lean` | `extDualNorm`, `IsAsymptoticallyTightSlope`, `isWeakLipschitzAt_abs_linear_iff`, `wdroWorstCaseReal_abs_linear_rpow`, `wdroWorstCaseReal_comp_linear_one`, `wdroWorstCaseReal_abs_binaryLinear_rpow`, `wdroWorstCaseReal_comp_binaryLinear_one` |
| Examples 4.1–4.4, Appendices B.3–B.6 | `Papers/arxiv_2402_03942/Regression.lean` | `wdroWorstCaseReal_jointNormCost_abs_rpow`, `wdroWorstCaseReal_rangeQuotientCost_insensitive_rpow`, `wdroWorstCaseReal_l2FeatureCost_abs_rpow`, `wdroWorstCaseReal_jointNormCost_logCoshLoss`, `wdroWorstCaseReal_ridgeQuadCost` |
| Examples 4.5–4.6, Appendices B.7–B.8 | `Papers/arxiv_2402_03942/Classification.lean` | `wdroWorstCaseReal_svm_binaryFeatureCost`, `wdroWorstCaseReal_hinge_binaryFeatureCost`, `wdroWorstCaseReal_logExpLoss_binaryFeatureCost`, `wdroWorstCaseReal_smoothHingeLoss_binaryFeatureCost`, `wdroWorstCaseReal_truncatedPinballLoss_binaryFeatureCost` |
| Section 5 Theorem 5.1 | `Papers/arxiv_2402_03942/Minimax.lean` | `IsConcavelikeOn`, `sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn`, `sSup_iInf_eq_iInf_sSup_wassersteinBall`, `exists_counterexample_unrepaired_exchange` |
| Corollary 5.1, Examples 5.1–5.3, Appendices B.9–B.11 | `Papers/arxiv_2402_03942/RiskMeasures.lean` | `higherMomentRisk`, `sSup_rvExpectedShortfall_wassersteinBall_eq`, `sSup_higherMomentRisk_wassersteinBall_eq`, `sSup_rvExpectedShortfall_jointNormCost_abs_eq`, `sSup_rvExpectedShortfall_binaryFeatureCost_eq`, `sSup_higherMomentRisk_coordExtendedNorm_eq` |
