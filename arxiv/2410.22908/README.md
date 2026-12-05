# Federated UCBVI: Communication-Efficient Federated Regret Minimization with Heterogeneous Agents

Lean 4 (`v4.36.0`) formalization of **Federated UCBVI: Communication-Efficient Federated Regret Minimization with Heterogeneous Agents** (`arXiv:2410.22908`) by Safwan Labbi, Daniil Tiapkin, Lorenzo Mancini, Paul Mangold, and Eric Moulines.

All definitions, intermediate lemmas, concentration inequalities, communication complexity bounds, and regret theorems in the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero custom axioms, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Federated UCBVI: Communication-Efficient Federated Regret Minimization with Heterogeneous Agents*
- **Author(s)**: Safwan Labbi, Daniil Tiapkin, Lorenzo Mancini, Paul Mangold, Eric Moulines
- **Copyright**: Copyright © 2024 Safwan Labbi, Daniil Tiapkin, Lorenzo Mancini, Paul Mangold, Eric Moulines (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.22908 (`arXiv:2410.22908`); arXiv:2410.22908
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2410_22908` and are exported via `Papers/arxiv_2410_22908.lean`.

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_22908/MDP.lean` | Finite-horizon episodic MDPs (`EpisodicMDP`), policies, Bellman value/Q equations, optimal policies, occupancy measures, trajectory distributions, and Bellman variance identity (**Lemma F.3**). |
| `Papers/arxiv_2410_22908/FederatedEnv.lean` | Heterogeneous federated MDP model (`FederatedMDP`, Assumptions **A-1** & **A-2**), performance-difference identities (**Lemma F.8**, **Corollary F.2**), kernel/occupancy heterogeneity (**Lemmas F.1–F.2**), federated/common regret reduction, and the `Ω(ε_p H²)` lower-bound construction (**Lemma F.9**). |
| `Papers/arxiv_2410_22908/VarianceAndKL.lean` | KL divergence, TV/ℓ₁ bridges (`Cslib`, `CslibFrontier`), Pinsker's inequality, variance-aware expectation deviation (**Lemma F.5**), variance transportation (**Lemma F.6**), KL-to-Bernstein correction (**Lemma C.2**), and monotonicity of the variance-regularized operator (**Lemma D.1**). |
| `Papers/arxiv_2410_22908/KLDeviation.lean` | Ville's maximal inequality, categorical Cramér transform, and anytime categorical KL concentration (**Lemma F.4**). |
| `Papers/arxiv_2410_22908/BernsteinMartingale.lean` | Anytime martingale Bernstein inequality (**Theorem F.1**) and Bernoulli deviation corollary (**Corollary F.1**). |
| `Papers/arxiv_2410_22908/EntropyTensorization.lean` | Entropy tensorization for product probability measures (`entropy_prod_le`, `entropy_pi_le`), reusing `MeasureTheory.Measure.entropy` from `TauCeti`. |
| `Papers/arxiv_2410_22908/EmpiricalBernstein.lean` | Entropy-method concentration and two-sided scaled empirical Bernstein inequality (**Lemma F.7**). |
| `Papers/arxiv_2410_22908/TapeModel.lean` | Pre-sampled product probability tape (`FedTape`, `tapePMF`, `tapeMeasure`), independence of transition draws, and fiberwise conditional expectations. |
| `Papers/arxiv_2410_22908/Algorithm.lean` | Logarithmic confidence radii (`betaKL`, `betaCommon`, `betaCount`, `betaStar`, `betaVar`, `betaAzuma`, `betaMax`), switching threshold `syncThreshold`, exploration bonus `fedBonus`, server-client backward value iteration (`fedQUpdate`, `fedVUpdate`, `fedPolicyUpdate`), and step-by-step online execution (`execAt`, `didSync`, `commCount`). |
| `Papers/arxiv_2410_22908/ExecutionInvariants.lean` | Exact tape-slot alignment invariant (`TapeInvariant`), causal filtration measurability (`execHistory_causal`), and conditional expectation identities for online execution. |
| `Papers/arxiv_2410_22908/ConcentrationEvents.lean` | High-probability concentration events `eventKL`, `eventCommon`, and `eventStar` (each failing with probability at most `δ / 6`). |
| `Papers/arxiv_2410_22908/MasterEvent.lean` | High-probability events `eventVar`, `eventCount`, and `eventAzuma` (reusing Azuma–Hoeffding from `TauCeti`), and the combined master event `masterEvent` (**Lemma C.1**, `P[G(δ)] ≥ 1 - δ`). |
| `Papers/arxiv_2410_22908/Communication.lean` | Two-phase synchronization analysis and high-probability communication complexity bound (**Lemma 4.1**). |
| `Papers/arxiv_2410_22908/OptimismAndPigeonhole.lean` | Approximate optimism (**Lemma D.2**) and federated pigeonhole bounds (**Lemma D.4**). |
| `Papers/arxiv_2410_22908/RegretDecomposition.lean` | Per-horizon value heterogeneity (`abs_agentValue_sub_commonValue_le_at`) and partial upper common regret decomposition (**Lemma D.3**). |
| `Papers/arxiv_2410_22908/VarianceBounds.lean` | Cumulative empirical variance bounds for `V^{c,⋆}` and `V̂_{t,h+1}` (**Lemma D.5**). |
| `Papers/arxiv_2410_22908/Regret.lean` | Bounds on `A^T_0`, `B^T_0`, `C^T_0` (**Lemma D.6**), main federated regret bound (**Theorem 4.1**), and concrete heterogeneous joint non-vacuity witness (`fedUCBVI_joint_nonvacuity`). |

## Upstream Library Reuse

This formalization builds directly on canonical types and theorems from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier`:

- **`Mathlib`**: `PMF`, `MeasureTheory.Measure`, `MeasureTheory.Filtration`, `ProbabilityTheory.iIndepFun`, `InformationTheory.klDiv`, and `Finset.sum_mul_sq_le_sq_mul_sq`.
- **`TauCeti`**: `MeasureTheory.Measure.entropy` (`TauCeti.MeasureTheory.Integral.Entropy`) and `TauCeti.Probability.measureReal_sum_range_ge_le_of_bounded_martingale_differences` (`TauCeti.Probability.Moments.Azuma`).
- **`Cslib`**: `Cslib.Probability.StatisticalDistance` (bridged to total variation via `pmfTVDist_eq_dist`).
- **`CslibFrontier`**: `CslibFrontier.Probability.PMF.Expect`, `CslibFrontier.Probability.StatisticalDistance.TotalVariation`, and `CslibFrontier.Probability.Divergence`.

## Source-to-Lean Mapping

Every numbered assumption, theorem, lemma, and corollary in `main.tex` (`arXiv:2410.22908`) is formalized in `namespace Papers.arxiv_2410_22908`:

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Assumptions **A-1**, **A-2** (`assum:lhg1`, L655; `assum:lhg2`, L664) | `FederatedMDP` (`FederatedEnv.lean`) | Faithful |
| **Lemma 4.1** (`lem:communication`, L835) | `commCount_le_of_eventCount`, `commCount_asymptotic_of_eventCount`, `commComplexity_bound` (`Communication.lean`) | Faithful |
| **Theorem 4.1** (`thm:regret`, L859) | `fedUCBVI_regret_bound_on_masterEvent`, `fedUCBVI_regret_bound`, `fedUCBVI_regret_bound_real`, `fedUCBVI_joint_nonvacuity` (`Regret.lean`) | Faithful (explicit constants matching the paper's rate; see Note 8) |
| **Lemma C.1** (`lem:proba_master_event`, L1368) | `masterEvent`, `masterEvent_compl_le`, `masterEvent_prob`, `masterEvent_prob_real` (`MasterEvent.lean`) + `eventKL_compl_le`, `eventCommon_compl_le`, `eventStar_compl_le` (`ConcentrationEvents.lean`) | Repaired (see Formalization Notes 3–4) |
| **Lemma C.2** (`lem:bernstein_kl_corr`, L1547) | `pmfExpect_sub_le_of_kl_bound`, `pmfL1Dist_le_of_kl_bound` (`VarianceAndKL.lean`) | Faithful |
| **Lemma D.1** (`lem:monotonicity`, L1630) | `monotoneOp`, `monotoneOp_mono` (`VarianceAndKL.lean`) | Faithful |
| **Lemma D.2** (`lem:optimism`, L1657) | `eventOptimism`, `masterEvent_subset_eventOptimism` (`OptimismAndPigeonhole.lean`) | Repaired (see Formalization Note 5) |
| **Lemma D.3** (`lem:rht_bound`, L1780) | `partialUpperCommonRegret`, `regretATerm`, `regretBTerm`, `regretCTerm`, `regretUTerm`, `partialUpperCommonRegret_le` (`RegretDecomposition.lean`) | Repaired split `K = max 2 M` & bonus constants (see Notes 5–6) |
| **Lemma D.4** (`lem:pigeon_hole_principle`, L1877) | `partialCnt`, `partialCnt_ratio_of_eventCount`, `pigeonhole_bounds` (`OptimismAndPigeonhole.lean`) | Repaired (see Formalization Note 6) |
| **Lemma D.5** (`lem:bound_sum_variance`, L1943) | `sum_var_opt_le`, `sum_var_est_le` (`VarianceBounds.lean`) | Repaired (exact `H⁴ T ε_p + H³ T ε_r` proof-derived heterogeneity terms, absorbed in Lemma D.6; see Note 7) |
| **Lemma D.6** (`lem:bound_abc_terms`, L2057) | `regret_abc_bounds` (`Regret.lean`) | Faithful rate (explicit constants) |
| **Lemma F.1** (`lem:tvbound`, L2203) | `l1_kernel_diff_le_two_mul`, `tv_kernel_diff_le`, `tv_agentKernel_diff_le` (`FederatedEnv.lean`) | Repaired (see Formalization Note 2) |
| **Lemma F.2** (`lem:diff_stat_dist`, L2219) | `diff_occMeasure_le` (`FederatedEnv.lean`) | Faithful |
| **Lemma F.3** (`lem:bellman_variance`, L2252) | `bellman_variance_eq`, `bellman_variance_zero_eq`, `varValueFunc_zero_le_sq` (`MDP.lean`) | Repaired (see Formalization Note 1) |
| **Lemma F.4** (`lem:kl_deviation_inequality`, L2267) | `kl_deviation_inequality`, `kl_deviation_inequality_fin` (`KLDeviation.lean`) | Faithful |
| **Lemma F.5** (`lem:talebi`, L2280) | `pmfExpect_sub_le_talebi` (`VarianceAndKL.lean`) | Faithful |
| **Lemma F.6** (`lem:transportation_measure`, L2289) | `pmfVar_le_two_mul_add_two_mul`, `pmfVar_le_add_three_mul_l1`, `pmfVar_le_add_three_mul_tv`, `pmfVar_min_add_le` (`VarianceAndKL.lean`) | Faithful |
| **Lemma F.7** (`lem:empiricalbernstein`, L2302) | `empirical_bernstein_one_sided_lower`, `empirical_bernstein_one_sided_upper`, `empirical_bernstein_two_sided`, `empirical_bernstein_two_sided_scaled` (`EmpiricalBernstein.lean`) | Faithful |
| **Theorem F.1** (`th:bernstein`, L2316) | `bernstein_martingale_cramer`, `bernstein_martingale` (`BernsteinMartingale.lean`) | Faithful |
| **Corollary F.1** (`cor:bernoulli-deviation`, L2332) | `bernoulli_deviation_inequality` (`BernsteinMartingale.lean`) | Faithful |
| **Lemma F.8** (`lem:performance-difference-russo`, L2348) | `EpisodicMDP.performance_difference` (`FederatedEnv.lean`) | Faithful |
| **Corollary F.2** (`cor:performance-difference-tv`, L2356) | `EpisodicMDP.performance_difference_l1`, `EpisodicMDP.abs_performance_difference_tv` (`FederatedEnv.lean`) | Faithful |
| **Lemma F.9** (`lem:performance-difference-lb`, L2368) | `exists_mdp_performance_difference_lb` (`FederatedEnv.lean`) | Faithful |

## Formalization Notes

During formalization of `arXiv:2410.22908`, several minor technical adjustments were required in intermediate appendix statements and implicit conventions; all are repairable while preserving the exact headline rates of **Lemma 4.1** and **Theorem 4.1**. Each intermediate discrepancy below (Notes 1–6) is accompanied by a compiling Lean 4 counterexample theorem proved under standard Lean axioms.

1. **Bellman variance identity notation (Lemma F.3, `main.tex` L2254–2256):** In the literal statement of the first identity of Lemma F.3 (`eq:bellman_var`, `main.tex` L2255), the right-hand side prints `Q_h^{i, π}(s, a)` rather than the conditional return variance `σ Q_h^{i, π}(s, a)`. On a deterministic 1-step MDP with constant reward `1`, the conditional return variance is `0` while `Q_1^π(s, a) = 1`, as witnessed by `Papers.arxiv_2410_22908.bellman_variance_literal_counterexample` (`MDP.lean`). The Law-of-Total-Variance Bellman recursion for `σ Q_h^π` and `σ V_h^π` and the resulting `0 ≤ Var(∑ r_h) = σ V_0^π(s_0) ≤ H²` bound are proved in `bellman_variance_eq`, `bellman_variance_zero_eq`, and `varValueFunc_zero_le_sq`.

2. **`ℓ₁`-norm vs. total variation distance (Lemma F.1, `main.tex` L2204–2205):** Under Assumption **A-1** (`P^i_h = (1 - ε_p) P^c_h + ε_p P^{ind, i}_h`), the literal statement claims `‖P^i_h - P^c_h‖₁ ≤ ε_p` and `‖P^i_h - P^j_h‖₁ ≤ ε_p`. Because `‖δ_true - δ_false‖₁ = 2` while `TV(δ_true, δ_false) = 1`, the exact `ℓ₁` bound is `2 ε_p`, whereas the total variation bound is `ε_p`. The literal `ℓ₁` bound `≤ ε_p` is refuted by `Papers.arxiv_2410_22908.l1_kernel_diff_literal_counterexample` (`FederatedEnv.lean`), and the sharp bounds are proved in `l1_kernel_diff_le_two_mul`, `tv_kernel_diff_le`, and `tv_agentKernel_diff_le`. Using total variation in **Corollary F.2** (`abs_performance_difference_tv`) keeps **Lemma F.2** (`diff_occMeasure_le`) and the exact switching threshold constants (`14`, `182`) unchanged.

3. **Event `E^c(δ)` in `ℓ₁` vs. total variation (Lemma C.1, `main.tex` L1352 & L1427):** Mirroring Note 2, bounding `‖P̂ - P̂^c‖₁` by `(9 / 8) ε_p + 11 β^c / N` misses the factor of `2` between `ℓ₁` and TV distance, as verified by `Papers.arxiv_2410_22908.eventCommon_literal_l1_counterexample` (`ConcentrationEvents.lean`). Formulating `eventCommon` in terms of `pmfTVDist` yields the exact bound `(9 / 8) ε_p + 11 β^c / N` with failure probability at most `δ / 6` (`eventCommon_compl_le`).

4. **Event `E^⋆(δ)` missing range factor `H` and union-bound factors (Lemma C.1, `main.tex` L1353–1354, L1358–1359, L1373–1374):**
   - In the literal statement of `E^⋆(δ)` (`main.tex` L1354), the linear Empirical Bernstein term is written `7 β^⋆(δ) / (N - 1)` without the value-range factor `H` (with `β^⋆(δ) = log(12 S A H / δ)` on L1374). On a 2-state, 1-action, `H = 1000, M = 1` MDP with uniform transitions at `h = 0` and absorbing rewards `{0, 1}` thereafter, at `N = 2` and `δ = 1 / 4` the empirical variance vanishes with probability `1 / 2` while `|(P̂^c_0 - P^c_0) V^{c,⋆}_1| = 499.5 > 7 β^⋆(δ)`, violating the literal bound with probability `1 / 2 > δ / 6`, as verified by `Papers.arxiv_2410_22908.eventStar_literal_counterexample` (`ConcentrationEvents.lean`). Restoring the `7 H β^⋆(δ) / (3 (N - 1))` term from **Lemma F.7** together with the two-sided and sample-size union-bound factor `β^⋆(δ) = log(18 S A H M T / δ)` yields `P[(E^⋆(δ))ᶜ] ≤ δ / 6` (`eventStar_compl_le`) without changing any asymptotic rate.
   - Similarly, in `eventCount`, `betaCount` includes the `M T` union-bound factor over agents and starting episodes (`log(6 S A H M T / δ) + log(6 e (2 n + 1))`), yielding `P[(E^{count}(δ))ᶜ] ≤ δ / 6` (`eventCount_compl_le`) while preserving the `Õ(S A H log T + M S A H log(1 + ε_p T))` communication bound.

5. **Optimism inclusion direction and exploration bonus horizon factor (Lemma D.2, `main.tex` L1652 & L1658):**
   - The literal statement of Lemma D.2 (`main.tex` L1658) reverses the inclusion as `E^{optimism} ⊆ G(δ)` instead of `G(δ) ⊆ E^{optimism}`, refuted by `Papers.arxiv_2410_22908.optimism_literal_inclusion_counterexample` (`OptimismAndPigeonhole.lean`).
   - In the exploration bonus (`main.tex` L1652), the term `11 β^c / N` omits the value-scale factor `H` (as well as the `6 H β^c / N` term arising when transporting `Var_{P̂^c}(V^{c,⋆})` to `Var_{P̂}(V^{c,⋆})` under `E^c(δ)`). Restoring `17 H β^c / N` in `fedBonus` (`Algorithm.lean`) and applying `monotoneOp_mono` to the truncated shifted estimator `min (V̂ + Δ) H` (whose variance is bounded by `pmfVar_min_add_le`) yields `masterEvent_subset_eventOptimism` with the exact margin `(2 ε_r + 3 ε_p H)(H - h)` and unchanged `Õ(H³ S² A)` lower-order regret.

6. **Federated pigeonhole split threshold (Lemma D.4, `main.tex` L1885):** The literal third inequality of Lemma D.4 claims `∑_{i, t, h} 1_{N̄^i_{t,h} ≤ 1} ≤ 4 H S A` independently of `M`. Because all `M` agents execute episode `t = 0` in parallel before the first synchronization, the indicator sum is at least `M` whenever `t = 0` is visited, refuted at `M = 5, H = 1, S = A = 1, T = 1` by `Papers.arxiv_2410_22908.pigeonhole_literal_counterexample` (`OptimismAndPigeonhole.lean`). Splitting at `K = max 2 M` ensures `Ñ ≤ 4 N̄` for `N̄ ≥ K` and `Ñ ≤ 3 K` for `N̄ < K` (`partialCnt_ratio_of_eventCount`), giving `∑ 1_{N̄ < K} ≤ 3 K H S A ≤ 6 M H S A` (`pigeonhole_bounds`). After dividing by `M` in **Lemma D.3** (`partialUpperCommonRegret_le`), the `M` factor cancels completely, yielding an `M`-independent `18 e H² S A` contribution and preserving **Theorem 4.1**'s exact asymptotic regret rate.

7. **Cumulative empirical variance heterogeneity scaling (Lemma D.5, `main.tex` L1943):** In the `.tex` proof of Lemma D.5, summing the per-step heterogeneity bound over `h ∈ [H]` omits a factor of `H`. Formalizing the proof directly yields `14 H⁴ T ε_p + 6 H³ T ε_r` for `V^{c,⋆}` (`sum_var_opt_le`) and `20 H⁴ T ε_p + 10 H³ T ε_r` for `V̂_{t,h+1}` (`sum_var_est_le`), together with the lower-order term `49 H³ B |S| √(|A| T / M)` (where `B = betaMax`). In **Lemma D.6** (`regret_abc_bounds`), these terms are absorbed into the `O(T H (H ε_p + ε_r))` heterogeneity scaling and `O(H³ |S|² |A|)` lower-order regret, leaving the headline rate of **Theorem 4.1** unchanged.

8. **Shared per-episode initial state convention (Theorem 4.1, `main.tex` L859):** While Eq. (4) (`main.tex`) writes per-agent initial states `s^i_{t,1}`, the occupancy-measure concentration and heterogeneity bounds (`E^{count}` and **Lemma F.2**, `diff_occMeasure_le`) require all agents to start episode `t` from a common initial state. The Lean formalization makes this implicit convention explicit via `s₀ : Fin T → S` in `fedUCBVI_regret_bound`, `fedUCBVI_regret_bound_real`, `fedUCBVI_regret_bound_on_masterEvent`, and `commComplexity_bound`.
