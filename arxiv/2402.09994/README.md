# Approximating Competitive Equilibrium by Nash Welfare (`arXiv:2402.09994v3`)

Lean 4 formalization of Jugal Garg, Yixin Tao, and László A. Végh, *"Approximating Competitive
Equilibrium by Nash Welfare"* (`arXiv:2402.09994v3`).

## Source & Attribution

- **Title**: *Approximating Competitive Equilibrium by Nash Welfare*
- **Author(s)**: Jugal Garg, Yixin Tao, László A. Végh
- **Copyright**: Copyright © 2026 Jugal Garg, Yixin Tao, László A. Végh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.09994 (`arXiv:2402.09994v3`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Carriers

- **Namespace isolation**: All paper definitions, structures, theorems, and instances reside inside
  `namespace Papers.arxiv_2402_09994`.
- **Upstream carriers reused**: Convex subdifferentials and subgradient images from `TauCeti`
  (`TauCeti.Analysis.Convex.Subdifferential`, `TauCeti.Analysis.Convex.SubgradientImage`), LP
  duality and parametric right-hand-side supergradients from
  `PaperLib.Optimization.LinearProgramming.{StrongDuality,ParametricSubgradient}`, Farkas'
  lemma from `PaperLib.Optimization.IntegerProgramming.Basic`, finite generalized flow
  networks from `PaperLib.Optimization.GeneralizedFlow.Basic`, and Kakutani's fixed-point
  theorem from `PaperLib.Optimization.GameTheory.Kakutani`.
- **Scope notes**:
  - Formalizes every compiled theorem, proposition, lemma, definition, remark, Figure 1
    utility-class inclusion/separation (`fig:containment`), Figure 2 production network
    (`fig:utilities-production`), and Appendix E counterexample/tightness construction of
    `arXiv:2402.09994v3` (excluding uncompiled draft files `appendix-proofs.tex`,
    `bounded_linear_utility_equilibrium.tex`, `ce-efficiency.tex`, and `example_submodular.tex`).
  - Matching Definition 2.2 (`setting.tex`, lines 14--16) of `arXiv:2402.09994v3`, `IsUtilityFun`
    includes `continuousOn : ContinuousOn u (nonnegOrthant M)`. Consequently, maximum Nash welfare
    existence (`exists_isMaxNashWelfare` in [`GaleDuality.lean`](Papers/arxiv_2402_09994/GaleDuality.lean)) and both claims
    of Lemma 2.12 (`setting.tex`, lines 162--164) hold unconditionally for every `FisherMarket`:
    thrifty competitive equilibrium existence via Kakutani's fixed-point theorem
    (`exists_isThriftyCompetitiveEquilibrium` in [`ThriftyExistence.lean`](Papers/arxiv_2402_09994/ThriftyExistence.lean))
    and Pareto efficiency (`pareto_efficient_of_isThriftyCompetitiveEquilibrium` in
    [`Market.lean`](Papers/arxiv_2402_09994/Market.lean)). In addition,
    `exists_not_exists_isThriftyCompetitiveEquilibrium_discontinuous` in
    [`ThriftyExistence.lean`](Papers/arxiv_2402_09994/ThriftyExistence.lean) demonstrates why the continuity requirement in
    Definition 2.2 is essential.
  - Statement refinements identified during formalization (such as the $b \ge 0$ sequential demand
    attainment hypothesis in Assumption 1 / Theorem 1.4 and the orthant boundary inequality in
    Appendix D Lemma D.2) are documented with compiling Lean counterexamples and sharp repairs in
    [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Utility.lean`](Papers/arxiv_2402_09994/Utility.lean) | Sec. 2 (`setting.tex`), App. C `lem:univariate` | Orthant supergradients/subgradients, `IsUtilityFun` (with `continuousOn`), satiability, `demandSet`, `galeDemandSet`, `galePriceDomain`, `IsGaleSubstitutes`, `IsSigmaGaleSubstitutes` |
| [`Market.lean`](Papers/arxiv_2402_09994/Market.lean) | Sec. 2 (`setting.tex`) | `FisherMarket`, competitive / $\alpha$-approximate / thrifty equilibria, Pareto efficiency, Nash welfare, Eisenberg--Gale program, Gale dual, non-vacuity witnesses |
| [`PriceOfAnarchy.lean`](Papers/arxiv_2402_09994/PriceOfAnarchy.lean) | Sec. 3 (`setting.tex`, `sec:poa`, `ex:poa`) | Theorem 1.1 / 3.1 (`nashWelfare_ce_ge_rpow_mul_max`), log-sum inequality, Example 3.2 unique CE (`poaMarket_ce_unique`), tightness of PoA (`poa_bound_tight`) and PoS (`pos_bound_tight`) |
| [`GaleDemand.lean`](Papers/arxiv_2402_09994/GaleDemand.lean) | Sec. 4--5 (`setting.tex`), App. A (`Gale-demand-properties.tex`) | Lemma 4.1 (`exists_le_budget_gt_galeObj`), Lemma A.1 (`galePriceDomain` API), Lemma 2.4 (`nonempty_galeDemandSet`), Lemma 4.2 (`mem_galeDemandSet_iff_exists_orthantSupergrad`), Lemma 5.1 (`utility_ge_half_of_mem_galeDemandSet_of_mem_demandSet`) |
| [`GaleDuality.lean`](Papers/arxiv_2402_09994/GaleDuality.lean) | Sec. 2.3, Sec. 4 (`setting.tex`), App. B (`result_gale_substitutes.tex`) | MNW existence (`exists_isMaxNashWelfare`), Lemma B.2 strong duality (`exists_isGalePrice_and_egLogObj_eq`), Theorem 1.2 (`isApproxCompetitiveEquilibrium_two_of_isMaxNashWelfare`, `isBetaEnvyFree_two_of_isMaxNashWelfare`) |
| [`MainResult.lean`](Papers/arxiv_2402_09994/MainResult.lean) | Sec. 5 (`setting.tex`), App. B (`result_gale_substitutes.tex`) | Lemma 5.2 (`exists_mem_galeDemandSet_le_of_mem_demandSet`), Lemma B.1 (`exists_galeDemandSet_sum_le_one_of_eq`), Theorem 1.3 (`utility_ge_half_ce_of_isSigmaGaleSubstitutes`) |
| [`Separable.lean`](Papers/arxiv_2402_09994/Separable.lean) | Sec. 2.4, Sec. 6 (`setting.tex`), App. C (`SPLC_Gale_substitutes.tex`) | `IsSeparableUtility`, Lemma 6.1, Lemmas C.2--C.4, Theorem 1.4 (`isSigmaGaleSubstitutes_of_isSeparableUtility`), attainment counterexamples, Example 2.16 non-WGS benchmark (`sepNotWGSUtility_isSigmaGaleSubstitutes_and_not_wgs`) |
| [`NetworkUtility.lean`](Papers/arxiv_2402_09994/NetworkUtility.lean) | Sec. 2.1 (`setting.tex`, Fig. 2) | `GeneralizedNetwork`, `IsGeneralizedNetworkUtility`, Proposition 2.6 (`prop:gnuf-basic`, including `continuousOn_utility`), SPLC, Leontief-free, and production-network embeddings (`splcNetwork`, `leontiefFreeNetwork`, `productionNetwork`) |
| [`NetworkSubgradient.lean`](Papers/arxiv_2402_09994/NetworkSubgradient.lean) | App. D (`network-utilities.tex`) | Lemma D.1 (`paramLP_supergrad_iff`), `IsFittingPair`, Lemma D.2 (`mem_orthantSupergrad_networkUtility_iff`), Lemma D.6 (`mem_galeDemandSet_networkUtility_iff`) |
| [`NetworkFlow.lean`](Papers/arxiv_2402_09994/NetworkFlow.lean) | App. D (`network-utilities.tex`) | Auxiliary graph (`AuxStep`, `AuxReachable`), `Pullback-Flow` Lemma D.3 (`exists_isPullbackOptimal`), `Reroute-Flow` Lemma D.5 (`exists_isRerouteOptimal`) |
| [`NetworkGale.lean`](Papers/arxiv_2402_09994/NetworkGale.lean) | App. D (`network-utilities.tex`) | Lemmas D.7 (`network_galeBudgetDec`) & D.8 (`network_galePriceDec`), Theorem 1.5 (`isGaleSubstitutes_of_isGeneralizedNetworkUtility`), Theorem 1.6 (`utility_ge_half_thrifty_ce_of_networkUtility`) |
| [`DisconnectedEquilibria.lean`](Papers/arxiv_2402_09994/DisconnectedEquilibria.lean) | Sec. 1 Remark 1.7, App. E.1 (`examples.tex`) | Best-CE PTAS impossibility (`exists_eps_pos_not_exists_approx_best_thriftyCE`), isolated thrifty CE (`eg:1`), isolated non-thrifty CE (`eg:non-thrifty`) |
| [`EquilibriumGaps.lean`](Papers/arxiv_2402_09994/EquilibriumGaps.lean) | Sec. 4 (`setting.tex`), App. E.2--E.3 (`examples.tex`) | Gale non-monotonicity (`eg:mono`), $\Omega(n)$ CE gap (`eg:2`), tight 2-approx CE (`setting.tex:316--343`), unique CE vs MNW gap (`example::E4`) |
| [`SubstitutesCounterexamples.lean`](Papers/arxiv_2402_09994/SubstitutesCounterexamples.lean) | Sec. 2.4 Remark 2.15, Sec. 5 (`setting.tex`), App. E.4--E.6 (`examples.tex`) | MNW utility uniqueness (`eq_utility_of_isMaxNashWelfare`), non-Gale CE/MNW gap (`example:non-gale`), factor-$1/2$ tightness (`setting.tex:407--418`), Leontief-free $(\Sigma)$ failure (`exp:leontief-free-satiated`), matching utility counterexample (`exp:matching`) |
| [`ThriftyExistence.lean`](Papers/arxiv_2402_09994/ThriftyExistence.lean) | Sec. 2.2 (`setting.tex`, Lemma 2.12), Fig. 1 (`fig:containment`) | Thrifty CE existence (`exists_isThriftyCompetitiveEquilibrium`), boundary-discontinuity sharpness counterexample, bounded linear / WGS / positively homogeneous separations (`fig:containment`) |
| [`../arxiv-2402.09994.lean`](Papers/arxiv_2402_09994/) | Umbrella export | Re-exports all 15 paper modules |
| [Formalization Notes](#formalization-notes) | Statement discrepancies | Compiled source discrepancies with Lean counterexamples and repairs |

## Formalization Notes

The following discrepancies between literal statements in the compiled LaTeX source of
`arXiv:2402.09994v3` and what holds under standard mathematical definitions were identified
during formalization. Every item below includes a compiling Lean 4 counterexample on genuine
carriers satisfying all standing assumptions of the paper together with the repaired Lean
statement proved in the formalization.

---

### 1. Positive-budget Assumption 1 (`b > 0` vs. `b ≥ 0`) in Section 2.1, Lemma 2.4, and Theorem 1.4

- **Source locations (`arXiv:2402.09994v3`)**:
  - `setting.tex`, lines 33–35 (`Assumption 1`), lines
    51–52 (`\0 \in \operatorname{pdom}(u)` iff `u` is satiable), and lines 55–57 (Lemma 2.4, restated in `Gale-demand-properties.tex`, line 5).
  - `intro.tex`, lines 92–94, and `SPLC_Gale_substitutes.tex`, Appendix C (Theorem 1.4).
- **Discrepancy**: Assumption 1 in `setting.tex` explicitly quantifies over strictly positive
  budgets `b > 0` (`HasSequentialDemandAttainmentPos`). At `p = 0`, however, `⟨0, x^(k)⟩ = 0`
  cannot converge to `b > 0`, making Assumption 1 vacuous at `p = 0`. Consequently, a continuous
  non-satiable separable utility can satisfy every standing assumption of `setting.tex` (including
  continuity in Definition 2.2 and literal `b > 0` Assumption 1), yet still have
  `0 ∈ pdom(u)` (refuting `setting.tex` line 52), `galeDemandSet u 0 1 = ∅` (refuting Lemma 2.4 at
  `p = 0`), and fail `IsGaleSubstitutes` (refuting Theorem 1.4).
- **Lean counterexamples**:
  - `exists_isUtilityFun_isNonSatiable_zero_mem_galePriceDomain` in
    [`Market.lean`](Papers/arxiv_2402_09994/Market.lean): exhibits `u(x) = x₀ / (x₀ + 1)` on `Fin 1 → ℝ` satisfying
    `IsUtilityFun u`, `IsNonSatiable u`, and `HasSequentialDemandAttainmentPos u`, yet
    `0 ∈ galePriceDomain u`.
  - `exists_isSeparableUtility_posAttainment_not_isGaleSubstitutes` in
    [`Separable.lean`](Papers/arxiv_2402_09994/Separable.lean): shows the same `u` also satisfies
    `IsSeparableUtility u`, `galeDemandSet u 0 1 = ∅`, and `¬ IsGaleSubstitutes u`
    (taking `q = ![1/2]` and `q' = 0`).
  - `exists_isSeparableUtility_not_isSigmaGaleSubstitutes_without_attainment` in
    [`Separable.lean`](Papers/arxiv_2402_09994/Separable.lean): shows that without sequential demand attainment at all,
    `u(x) = x₀ + x₁ / (x₁ + 1)` on `Fin 2 → ℝ` satisfies `IsUtilityFun u` and
    `IsSeparableUtility u` while violating `IsGaleSubstitutes u`.
- **Repair**: Extending Assumption 1 to all nonnegative budgets `b ≥ 0`
  (`HasSequentialDemandAttainment` in [`Utility.lean`](Papers/arxiv_2402_09994/Utility.lean)) restores
  `zero_mem_galePriceDomain_iff_isSatiable` ([`Utility.lean`](Papers/arxiv_2402_09994/Utility.lean)),
  `nonempty_galeDemandSet` ([`GaleDemand.lean`](Papers/arxiv_2402_09994/GaleDemand.lean)), and
  `isSigmaGaleSubstitutes_of_isSeparableUtility` ([`Separable.lean`](Papers/arxiv_2402_09994/Separable.lean)), and holds
  unconditionally for all generalized network utilities
  (`hasSequentialDemandAttainment_of_isGeneralizedNetworkUtility` in
  [`NetworkUtility.lean`](Papers/arxiv_2402_09994/NetworkUtility.lean)).

---

### 2. Section 2.4 Remark 2.15 (`max` vs. `min` in Leontief-free utility)

- **Source location (`arXiv:2402.09994v3`)**: `setting.tex`, line 216 (Remark 2.15 following
  Definition 2.14).
- **Discrepancy**: The remark prints `u(x) = \max\{x_1 + x_2, 1\}` as a satiable Leontief-free
  utility violating `(\Sigma)`. However, `x ↦ max (x 0 + x 1) 1` evaluates to `1` at `0`
  (violating `u(0) = 0`) and is convex rather than concave on the nonnegative orthant.
- **Lean counterexample**: `sec2Remark_max_not_isUtilityFun` in
  [`SubstitutesCounterexamples.lean`](Papers/arxiv_2402_09994/SubstitutesCounterexamples.lean).
- **Repair**: Replacing `\max` by `\min` yields `sec2RemarkUtil x = min (x 0 + x 1) 1`, which is a
  genuine generalized network (and Leontief-free) utility violating `(\Sigma)` at `y = (1, 0)` and
  `q = (2, 1)` (`sec2Remark_min_not_isSigmaGaleSubstitutes` in
  [`SubstitutesCounterexamples.lean`](Papers/arxiv_2402_09994/SubstitutesCounterexamples.lean)).

---

### 3. Orthant boundary inequality in Appendix D Lemma D.2 (`lem:genflow-subgradient`)

- **Source location (`arXiv:2402.09994v3`)**: `network-utilities.tex`, lines 62–78 (Lemma D.2, and the following fitting-pair characterization).
- **Discrepancy**: On the nonnegative domain `nonnegOrthant M`, an orthant supergradient `g` at a
  boundary supply `x` with `x_j = 0` can strictly exceed `π_j` when an arc enters supply vertex `j`
  (because `y_j - x_j = y_j ≥ 0` on `nonnegOrthant M`), whereas Lemma D.2 asserts exact equality
  `g = π|_M`.
- **Lean counterexample**: `exists_orthantSupergrad_ne_fittingPair` in
  [`NetworkSubgradient.lean`](Papers/arxiv_2402_09994/NetworkSubgradient.lean) constructs a 2-good, 3-vertex, 2-arc
  `GeneralizedNetwork` (arcs `0 → sink` and `1 → 0` with unit gain and capacity `2`) satisfying
  `IsGeneralizedNetworkUtility GN.utility`, where `g = ![2, 1] ∈ orthantSupergrad GN.utility ![0, 1]`
  yet every fitting pair at `x = ![0, 1]` forces `pi 0 = 1 ≠ 2`.
- **Repair**:
  - `mem_orthantSupergrad_networkUtility_iff` in [`NetworkSubgradient.lean`](Papers/arxiv_2402_09994/NetworkSubgradient.lean)
    establishes the exact characterization `pi (GN.supplyVertex j) ≤ g j` with equality whenever
    `0 < x j`.
  - `mem_orthantSupergrad_networkUtility_eq_iff_of_no_in_supply` in
    [`NetworkSubgradient.lean`](Papers/arxiv_2402_09994/NetworkSubgradient.lean) shows that exact equality
    `pi (GN.supplyVertex j) = g j` holds whenever no arc enters any supply vertex.

---

### 4. Section 4 Tight example on demand-approximate CE: Slope parameter `β`

- **Source location (`arXiv:2402.09994v3`)**: `setting.tex`, lines 316–343 (specifically line 331).
- **Discrepancy**: The example chooses `β = (1 - 1/α) / (1 - 2/α)` and claims that
  `(x_1, x_2) = (1 - 1/α, 1/α)` maximizes Nash welfare with dual price `q = 1 / (1 - 1/α)`. For
  all `α ≥ 3`, this value of `β` strictly exceeds `q = 1 / (1 - 1/α)`, so `x_2 = 1/α` fails Gale
  demand optimality at `q` and the allocation does not maximize Nash welfare.
- **Lean counterexample**: `exA6_source_beta_counterexample` in
  [`EquilibriumGaps.lean`](Papers/arxiv_2402_09994/EquilibriumGaps.lean).
- **Repair**: Setting `β = 1 / (1 - 1/α)` (matching `q`) restores MNW optimality of `(1 - 1/α, 1/α)`
  with dual price `q = 1 / (1 - 1/α)` for every `α > 2` and achieves the asymptotic ratio
  `2 - 1 / (α - 1) → 2` (`exA6_tight_demand_approx_ce` and `exA6_approx_ratio_tendsto_two` in
  [`EquilibriumGaps.lean`](Papers/arxiv_2402_09994/EquilibriumGaps.lean)).

---

### 5. Appendix E Example E.5 (`example:non-gale`, Footnote 4): Intermediate algebraic inequality

- **Source location (`arXiv:2402.09994v3`)**: `examples.tex`, line 150, footnote 4 (Example E.5).
- **Discrepancy**: Footnote 4 claims that at `k = n^{-1/2}`,
  `(n + 1) k / (1 + k - k / n - k^2 / n) ≥ n k`. This intermediate inequality fails at `n = 9`,
  `k = 1/3`, where the left-hand side equals `135 / 52 < 3 = n k`. (The target derivative
  inequality and the `O(√n)` vs. `n + 1` equilibrium gap of Example E.5 remain true.)
- **Lean counterexample**: `exA8_footnote_intermediate_counterexample` in
  [`SubstitutesCounterexamples.lean`](Papers/arxiv_2402_09994/SubstitutesCounterexamples.lean).
- **Repair**: Proving the sign change of the log-objective derivative directly at `k = n^{-1/2}`
  gives `exists_exA8_mnw_witness` and `exA8_nonGale_thriftyCE_mnw_gap` in
  [`SubstitutesCounterexamples.lean`](Papers/arxiv_2402_09994/SubstitutesCounterexamples.lean).

---

### 6. Section 2.1 (`setting.tex:58`) and Appendix E Example E.3 (`eg:mono`, `examples.tex:73,77`): Non-singleton Gale demands and Gale dual objective monotonicity

- **Source locations (`arXiv:2402.09994v3`)**:
  - `setting.tex`, line 58 (prose following Lemma 2.4): states that increasing prices `p` may
    increase *"the Gale utility value `max_{y ∈ ℝ_≥0^M} b log u(y) - ⟨p, y⟩`"*.
  - `examples.tex`, lines 73 and 77 (Example E.3): writes singleton equalities
    `GD(q, b) = {(2 / 0.9, 0.01)}` and `GD(q', b) = {(0.01, 2 / 0.85)}`.
- **Discrepancy**:
  1. The Gale objective maximum `galeDualTerm u q b = sSup_{y ≥ 0, u(y) > 0} (b log u(y) - ⟨q, y⟩)`
     is always non-increasing (antitone) in `q`, and strictly decreases from `q` to `q'` in
     Example E.3; what increases from `q` to `q'` is the utility `u(y)` achieved at every bundle
     `y ∈ GD(q, 1)` versus every `y' ∈ GD(q', 1)`.
  2. Neither `GD(q, 1)` nor `GD(q', 1)` in Example E.3 is a singleton: `![1009 / 450, 0]` also
     belongs to `GD(q, 1)` and `![0, 4017 / 1700]` also belongs to `GD(q', 1)`.
- **Lean counterexamples**: `galeDualTerm_anti` and
  `nonMonoGale_not_singleton_and_dualTerm_decreases` in
  [`EquilibriumGaps.lean`](Papers/arxiv_2402_09994/EquilibriumGaps.lean).
- **Repair**: `nonMonoGaleUtility_eq_of_mem_galeDemandSet_low`,
  `nonMonoGaleUtility_eq_of_mem_galeDemandSet_high`, `nonMonoGaleBenchmark`, and
  `nonMonoGaleBenchmark_forall_lt` in [`EquilibriumGaps.lean`](Papers/arxiv_2402_09994/EquilibriumGaps.lean) prove that
  every `y ∈ GD(q, 1)` has `u(y) = 2 / 0.9 + 0.2 · 0.01`, every `y' ∈ GD(q', 1)` has
  `u(y') = 0.01 + 2 / 0.85`, and `u(y) < u(y')` holds uniformly for all such `y, y'`.
