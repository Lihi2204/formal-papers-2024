# Optimal Decentralized Smoothed Online Convex Optimization (`arXiv:2411.08355v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Optimal Decentralized Smoothed Online Convex Optimization* by Neelkamal
Bhuyan, Debankur Mukherjee, and Adam Wierman (`arXiv:2411.08355v2`,
`main.tex`).

## Source & Attribution

- **Title**: *Optimal Decentralized Smoothed Online Convex Optimization*
- **Author(s)**: Neelkamal Bhuyan, Debankur Mukherjee, Adam Wierman
- **Copyright**: Copyright © 2024 Neelkamal Bhuyan, Debankur Mukherjee, Adam Wierman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08355 (`arXiv:2411.08355v2`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, propositions, theorems, corollaries, and
analytical remarks in `arXiv:2411.08355v2` are formalized inside `namespace Papers.arxiv_2411_08355`
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
custom axioms. Section 5 and the numerical experiments appendix describe empirical simulation
setups and plots (Figures 1–5), which are outside formal proof scope, whereas the analytical claim
in Remark 5.1 and all theoretical guarantees are formalized.

Seven statement and intermediate-bound discrepancies in `arXiv:2411.08355v2` are resolved with
repaired statements and formal counterexamples proved under standard Lean axioms, and two
additional scope notes clarify fixed-graph vs. `N`-independent spatial decay and asymptotic
origin bounds; none invalidate the paper's headline results under their intended scopes. See
[Formalization Notes](#formalization-notes) for details.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2411_08355/Defs.lean) | Multi-agent SOCO setup, `robdLambda`, `crStar`, `IsDissimilarityMatrix`, `totalCost`, `optTotalCost`, `HasAsymptoticCR` |
| [`Algorithm.lean`](Papers/arxiv_2411_08355/Algorithm.lean) | `coupledF`, `decoupledF`, `localAgentObj`, `IsAcordSeq`, `acordSigma`, `acordMaxDegSigma`, `acordKtSteps`, `networkCrawlVec` |
| [`DecoupledRobd.lean`](Papers/arxiv_2411_08355/DecoupledRobd.lean) | Multi-agent ROBD potential analysis, edge-midpoint elimination, `no_bias_competitive_ratio_of_decoupledF`, `general_lam_unscaled_cr_counterexample` |
| [`AltMinAcord.lean`](Papers/arxiv_2411_08355/AltMinAcord.lean) | Joint `acordSigma`-strong convexity, `4 * β * l` smoothness in `z`, per-round geometric convergence for nonsmooth hitting costs |
| [`ApproxFramework.lean`](Papers/arxiv_2411_08355/ApproxFramework.lean) | Single-agent and heterogeneous multi-agent approximate ROBD bounds, `singleAgent_approx_lam_one_counterexample` |
| [`AcordCr.lean`](Papers/arxiv_2411_08355/AcordCr.lean) | Finite-iteration and asymptotic CR of ACORD (Theorem 3.1), `O(log (1 / ε))` decay, `K_t → ∞` optimality, unbounded / Network Crawl bounds |
| [`GraphDependence.lean`](Papers/arxiv_2411_08355/GraphDependence.lean) | `D`-regular curvature bounds, `Θ(D log (N D^2 T^4))` iteration complexity, general-graph scaling |
| [`LowerBounds.lean`](Papers/arxiv_2411_08355/LowerBounds.lean) | Goel–Lin–Wierman variational limit, decentralized lower bounds, fixed-graph counterexample, naive baselines |
| [`LpcNeighborhoods.lean`](Papers/arxiv_2411_08355/LpcNeighborhoods.lean) | `rHopBall`, cycle-graph cardinality, LPC vs. ACORD resource comparison, regular-graph diameter bounds and counterexample |
| [`LpcComparison.lean`](Papers/arxiv_2411_08355/LpcComparison.lean) | Windowed LPC subproblem (`IsLpcSeq`), MPC collapse (`IsMpcSeq`), `(k*, r*)`-localized general and smooth lower bounds |
| [`MpcDescent.lean`](Papers/arxiv_2411_08355/MpcDescent.lean) | MPC window collapse, `totalCost` strong convexity, Euler–Lagrange optimality conditions, quadratic smoothness descent |
| [`LpcSuboptimality.lean`](Papers/arxiv_2411_08355/LpcSuboptimality.lean) | Discrete maximum principle, uniform-in-horizon `MPC(k)` upper bound (`mpc_uniform_cr_le`), and fixed-graph Corollary 4.1 (`corr_lpc_sub_opt`) |
| [`LpcSpatialDecay.lean`](Papers/arxiv_2411_08355/LpcSpatialDecay.lean) | `N`-independent exponential spatial perturbation decay (`lpc_spatial_decay_per_agent`, `lpc_spatial_decay_sum`) for `r < diam(G)` |
| [`LpcSubdiameterCr.lean`](Papers/arxiv_2411_08355/LpcSubdiameterCr.lean) | Uniform-in-`N`, uniform-in-`T` `LPC(k, r)` CR bounds (`lpc_uniform_cr_le_of_ball_card`, `lpc_cycleGraph_uniform_cr_le`), `IsLpcSeq` existence (`exists_isLpcSeq_of_strongConvexOn`), non-vacuity (`lpc_cycleGraph_strict_subdiam_witness`, `lpc_cycleGraph_uniform_cr_nonvacuous`) |
| [`PracticalDissimilarity.lean`](Papers/arxiv_2411_08355/PracticalDissimilarity.lean) | UAV swarm decoupling identities and dynamic multi-product pricing reformulation + counterexample |

Supporting paper-independent library modules built for this formalization:

* `PaperLib.Combinatorics.SpectralGraph.SignlessBlockIncidence` (signless block incidence and $2 \times 2$ coercivity)
* `PaperLib.Optimization.FirstOrder.BlockAlternating` (nonsmooth strongly convex two-block alternating minimization)

## Paper-to-Lean Result Correspondence

* **Section 2**: `IsDissimilarityMatrix` (`IsDissimilarityMatrix.rank_eq`,
  `edgeDissimCost_pos_of_ne`), `totalCost`, `optTotalCost`, `HasAsymptoticCR` (`Defs.lean`);
  Algorithm 1 (`IsAcordSeq`, `Algorithm.lean`).
* **Appendix B.1–B.2, C, and D.1–D.2 (Theorem B.1, Lemma C.1, Theorem C.2, Proposition B.2, Lemma B.3, Lemmas D.1–D.2, Proposition D.3)**:
  `strongConvexOn_coupledF`, `totalCost_le_crStar_mul_optTotalCost_of_isDecoupledRobdSeq`,
  `hasAsymptoticCR_decoupledRobd`, `isMinOn_decoupledF_iff_isMinOn_coupledF`,
  `no_bias_competitive_ratio_of_decoupledF` (`DecoupledRobd.lean`);
  `strongConvexOn_decoupledF_acordSigma`, `hasLipschitzGrad_snd_decoupledF`,
  `decoupledF_acord_sub_le_pow_pred`, `acord_altMin_nonsmooth_p3_witness` (`AltMinAcord.lean`).
* **Section 3.1, 3.4 & Appendix B.3, E (Theorem B.4, Theorem 3.1, Remark 3.2, Sub-routine 1)**:
  `singleAgentTotalCost_approx_robd_le_optCost`, `hasAsymptoticCR_singleAgent_approx_robd`,
  `hasAsymptoticCR_approx_coupledF` (`ApproxFramework.lean`);
  `totalCost_acord_bounded_le_optTotalCost`, `hasAsymptoticCR_acord_bounded`,
  `acordCrEpsKt_bigO_log_inv_eps`, `acord_cr_within_eps_of_steps`,
  `totalCost_acord_unbounded_le_optTotalCost`, `totalCost_acord_networkCrawl_le_optTotalCost`,
  `hasAsymptoticCR_acord_unbounded` (`AcordCr.lean`).
* **Section 3.2 & Appendix G, I (Theorem 3.3, Corollary 3.5, Theorems G.1–G.2, Corollaries I.1–I.2)**:
  `tendsto_acord_trajectory_of_tendsto_K`, `tendsto_totalCost_acord_of_tendsto_K` (`AcordCr.lean`);
  `tendsto_glwMinVal`, `crStar_le_of_homog_consensus_dissim`, `crStar_le_of_homog_fixed_graph`,
  `crStar_minMu_le_of_heterog_zero_dissim`, `crStar_minMu_le_of_adaptive_graph`,
  `fixed_graph_heterog_strictly_beats_crStar_minMu`, `localized_robd_uncountable_omega_beta`,
  `consensus_alg_unbounded_cr` (`LowerBounds.lean`).
* **Section 3.3 & Appendix F (Theorem 3.7, Remark 3.8)**:
  `exists_isRegularOfDegree_not_connected`, `acordSigma_homog_sandwich_of_isRegularOfDegree`,
  `acordSigma_tight_on_isRegularOfDegree`, `acordKtSteps_theta_of_isRegularOfDegree`,
  `acordKtEps_theta_of_isRegularOfDegree`, `acordSigma_eq_div_general`,
  `acordSigma_general_graph_lower_bound` (`GraphDependence.lean`).
* **Section 4, Section 5 (Remark 5.1) & Appendix A, H (Corollaries 4.1–4.2)**:
  `rHopBall`, `card_rHopBall_cycleGraph`, `lpc_vs_acord_resource_comparison`,
  `cycleGraph_diam_eq_div`, `completeGraph_dist_le_one`,
  `petersen_vs_circulant_diam_counterexample` (`LpcNeighborhoods.lean`);
  `IsLpcSeq`, `IsMpcSeq`, `isLpcSeq_iff_isMpcSeq_of_le`, `exists_kr_localized_cr_lb`,
  `exists_kr_localized_smooth_cr_lb` (`LpcComparison.lean`);
  `mpcWindowObj`, `isMinOn_mpcWindowObj_of_isLpcSeq`, `totalCost_sub_opt_le` (`MpcDescent.lean`);
  `mpc_uniform_cr_le`, `corr_lpc_sub_opt` (`LpcSuboptimality.lean`);
  `lpcSpatialDecayFactor`, `lpc_spatial_decay_per_agent`, `lpc_spatial_decay_sum` (`LpcSpatialDecay.lean`);
  `lpc_uniform_cr_le_of_ball_card`, `lpc_cycleGraph_uniform_cr_le`,
  `exists_isLpcSeq_of_strongConvexOn`, `lpc_cycleGraph_strict_subdiam_witness`,
  `lpc_cycleGraph_uniform_cr_nonvacuous` (`LpcSubdiameterCr.lean`);
  `uav_quad_dissim_decoupling`, `uav_norm_dissim_decoupling`, `dynamic_pricing_soc_reformulation`,
  `dynamic_pricing_reformulation_counterexample` (`PracticalDissimilarity.lean`).

## Formalization Notes

This document records statement, intermediate-bound, and scope clarifications identified while
formalizing Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed
Online Convex Optimization*, `arXiv:2411.08355v2` (`main.tex`). None of the paper's headline
theorems fail under their intended scopes; items 1–7 below are accompanied by constructive Lean 4
counterexamples and repaired statements, and items 8–9 document scope and spatial-decay details,
all proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2411_08355`.

1. **Missing `max_i (μ_i + λ_1^i)` factor and `32` vs. `128` constant in unbounded `K_t`**
   (`main.tex:272, 288`, Eq. (3.5) and
   Sub-routine 1, `arXiv:2411.08355v2`)
   - *Source statement*: Eq. (3.5) (`main.tex:272`) writes
     `128 β l F_t((x_t)_0, z_0)` in the numerator of the inner-loop count `K_t` without the
     factor `max_i (μ_i + λ_1^i)`, whereas Sub-routine 1 (`main.tex:288`)
     includes `max_i (μ_i + λ_1^i)` but replaces `128` by `32` (compare Eq. (3.1) at
     `main.tex:206` and the Appendix E derivation at `main.tex:1646, 1671–1672`, which use
     `128 * β * l * F_0 * max_i (μ_i + λ_1^i)`).
   - *Formal witness and repair*:
     `Papers.arxiv_2411_08355.acordKtUnbounded_paper_typo_counterexample` (`AcordCr.lean`)
     exhibits concrete parameters (`N = 1, T = 2, μ = ![4], β = 1, l = 2, σ = 1, M_f = 1, M_s = 0`)
     where omitting `max_i (μ_i + λ_1^i)` or substituting `32` for `128` yields strictly smaller
     iteration counts than `acordKt`. Using `acordKtUnbounded` and `acordKtUnboundedSteps`
     (`Algorithm.lean`) restores the full Theorem 3.1 competitive ratio in
     `totalCost_acord_unbounded_le_optTotalCost`, `totalCost_acord_networkCrawl_le_optTotalCost`,
     and `hasAsymptoticCR_acord_unbounded` (`AcordCr.lean`).

2. **Missing `1 / min_i λ_1^i` scaling in general-`λ` intermediate competitive ratio**
   (`main.tex:912, 916, 920, 924`, proof of Theorem C.2, `arXiv:2411.08355v2`)
   - *Source statement*: After dividing `main.tex:908` through by `min_i λ_1^i`, the displayed
     intermediate competitive ratios at `main.tex:912, 916, 920, 924` write
     `max { 1 / min_i λ_1^i, max_i { λ_1^i (1 + λ_1^i / μ_i) } }`, omitting division of the
     second branch by `min_i λ_1^i` (respectively `λ_1^i`).
   - *Formal witness and repair*:
     `Papers.arxiv_2411_08355.general_lam_unscaled_cr_counterexample` (`DecoupledRobd.lean`)
     constructs a two-round `1`-strongly convex quadratic instance (`N = 1, d = 1, T = 2, μ = 1,
     λ_1 = 4 / 5 ∈ (0, 1]`) for which the unscaled formula equals `36 / 25 < crStar 1` and is
     strictly exceeded by the exact `λ`-ROBD trajectory. Carrying the `1 / min_i λ_1^i` division
     through yields `robdGeneralCr`, satisfying `crStar_minMu_le_robdGeneralCr` and
     `totalCost_le_robdGeneralCr_mul_optTotalCost` (`DecoupledRobd.lean`). At the optimal choice
     `λ_1^i = robdLambda (μ_i)` (where `λ_1^i (1 + λ_1^i / μ_i) = 1`), Theorem C.2
     (`hasAsymptoticCR_decoupledRobd`) holds verbatim.

3. **`min`/`max` typo and unstabilized `(ε₁, ε₂)` condition for `robdLambda μ < λ_1 ≤ 1`**
   (`main.tex:1473, 1486-1493, 1624`, proof of Theorem B.4 and Appendix E,
   `arXiv:2411.08355v2`)
   - *Source statement*: At `main.tex:1490`, `CR_{ROBD}` is written with `min` instead of `max`
     (`min { 1 / λ_1, 1 + λ_1 / μ }`; compare `main.tex:916`). In addition, `main.tex:1473` and
     `main.tex:1624` assert the pointwise bound
     `((μ + λ_1)/2) ‖x_t - x_t^*‖_2^2 ≤ 2(H_t + λ_1 M_t + H_t^* + λ_1 M_t^*)`, which need not
     hold when `x_t` is far from the minimizer of `f_t`, and for `robdLambda μ < λ_1 ≤ 1` the
     unstabilized condition `2 ε_2 √(μ + λ_1) / λ_1 < 1` (`main.tex:1486-1493`) is insufficient.
   - *Formal witness and repair*:
     `Papers.arxiv_2411_08355.singleAgent_approx_lam_one_counterexample` (`ApproxFramework.lean`)
     exhibits a `d = 1` quadratic instance (`μ = 49 / 576, λ_1 = 1, ε_2 = 6 / 25, ε_1 = 1 / 32,
     T = 1500`) satisfying all stated assumptions (`2 ε_2 √(μ + λ_1) / λ_1 < 1`) whose cost
     strictly exceeds the unstabilized right-hand side of `main.tex:1492`. For all
     `0 < λ_1 ≤ robdLambda μ` (including `λ_1^i = robdLambda (μ_i)`), scaled-Lyapunov telescoping
     proves Theorem B.4 and the multi-agent approximate ROBD bound in Appendix E verbatim
     (`hasAsymptoticCR_singleAgent_approx_robd`, `hasAsymptoticCR_approx_coupledF`); for arbitrary
     `λ_1 ∈ (0, 1]`, `singleAgentTotalCost_approx_stabilized_le_optCost` establishes the
     repaired bound using the stabilized error coefficient
     `2 ε_2 √(μ + λ_1) max (1 / λ_1) ((μ + λ_1) / μ) < 1`.

4. **Adaptive vs. fixed connected graphs in the heterogeneous lower bound**
   (`main.tex:231-241, 1930-1966`, Theorem 3.3, Remark 3.4, and Appendix G,
   `arXiv:2411.08355v2`)
   - *Source statement*: Theorem 3.3 states a minimax competitive ratio
     lower bound of `CR_* = 1/2 + (1/2) √(1 + 4 / min_i μ_i)` with `β > 0` and heterogeneous
     curvatures `μ_i`. While this lower bound holds whenever `β = 0`
     (`crStar_minMu_le_of_heterog_zero_dissim`), when `μ_i = μ` is homogeneous on any fixed graph
     (`crStar_le_of_homog_fixed_graph`), and in the adaptive-graph setting where the adversary can
     select an edgeless round graph `G_t = ⊥` (`crStar_minMu_le_of_adaptive_graph`), on a **fixed
     connected** graph with `β > 0` and strictly heterogeneous `μ_i`, spatial coupling increases
     the joint strong-convexity modulus strictly above `min_i μ_i`.
   - *Formal witness*:
     `Papers.arxiv_2411_08355.fixed_graph_heterog_strictly_beats_crStar_minMu`
     (`LowerBounds.lean`) constructs the fixed connected graph `K_2` (`N = 2, d = 1, A = 1, β = 1`)
     with heterogeneous curvatures `μ = ![1, 2]`, proving joint strong-convexity modulus
     `μ_eff = (5 - √5) / 2 > 1 = min_i μ_i` and exhibiting a centralized causal online
     algorithm (`IsCausalOnlineAlg`, matching Theorem G.2's literal scope at
     `main.tex:1930-1935`, which omits the decentralized restriction) with asymptotic competitive
     ratio `crStar μ_eff < crStar 1`, whereas strictly decentralized algorithms such as
     `decoupledRobdOnlineAlg` only achieve `crStar (minMu μ)`.

5. **Omitted `1 / log(N D^2 T^4)` factor in Corollary 4.2**
   (`main.tex:316-318, 325, 1970-1974`, Corollary 4.2 and ring-graph remark, `arXiv:2411.08355v2`)
   - *Source statement*: Corollary 4.2 (`main.tex:316-318`) states
     that LPC is `Ω(|𝓝^r(D)|^3 k^3 / D)` times more computationally expensive than ACORD (and
     gives `(2 r + 1)^3 k^3` in the ring-graph remark at `main.tex:325`). Because ACORD uses
     `Θ(D log(N D^2 T^4))` inner iterations per round, the exact ratio contains the logarithmic
     denominator `log(N D^2 T^4)` (matching the `Õ(d^3 D)` discussion in `main.tex:1970`).
   - *Formal witness and repair*:
     `Papers.arxiv_2411_08355.lpc_acord_ratio_cycleGraph_counterexample` (`LpcNeighborhoods.lean`)
     proves that on the ring graph `cycleGraph N` (`D = 2, r = 1, k = 1`), the actual operation
     ratio `lpcRoundOps N (cycleGraph N) 1 1 d / acordRoundOps N d K` equals `27 / K` and, at
     ACORD's iteration scale `K = ⌈c₁ * 2 * log(4 * N * T^4)⌉₊`, is bounded above by
     `27 / (c₁ * 2 * log(4 * N * T^4))` and converges to `0` as `N → ∞` or `T → ∞`. The sharp
     bound including `1 / log(N D^2 T^4)` is proved in `lpc_vs_acord_resource_comparison`
     (`LpcNeighborhoods.lean`).

6. **Non-monotonicity of graph diameter `d_max` with regular degree `D` at fixed `N`**
   (`main.tex:384-386`, Remark 5.1, `arXiv:2411.08355v2`)
   - *Source statement*: Remark 5.1 states: "Fixing `N`, in a `D`-regular graph,
     `d_max ↓` as `D ↑`, with maximum being `⌊N/2⌋` for `D = 2` and minimum being `1` for
     `D = N - 1`." While the extremal `D = 2` cycle (`cycleGraph_diam_eq_div`) and `D = N - 1`
     complete graph (`completeGraph_dist_le_one`) diameters hold as stated, diameter is not
     monotone nonincreasing across arbitrary `D`-regular graphs on `N` vertices.
   - *Formal witness*:
     `Papers.arxiv_2411_08355.petersen_vs_circulant_diam_counterexample` (`LpcNeighborhoods.lean`)
     exhibits on `N = 10` vertices the `3`-regular connected Petersen graph (diameter `≤ 2`)
     alongside the `4`-regular connected circulant graph `C_10(1, 2)` (`dist 0 5 = 3`).

7. **Factor of `2` and additive constant terms in dynamic multi-product pricing reformulation**
   (`main.tex:641, 643`, Appendix A.2, `arXiv:2411.08355v2`)
   - *Source statement*: Completing the square in `- ∑_{t,i} x_t^i d_t^i` yields
     `ξ_t^i (x_t^i - a_t^i / (2 ξ_t^i))^2` rather than `ξ_t^i (x_t^i - a_t^i / ξ_t^i)^2`
     (`main.tex:641`), together with the `x`-independent offset
     `- ∑_{t,i} (a_t^i)^2 / (4 ξ_t^i) - ∑_i (b_1^i / 2) (x_0^i)^2` and the terminal convention
     `b_{T+1}^i = 0` in `ξ_T^i` (`main.tex:643`).
   - *Formal witness and repair*:
     `Papers.arxiv_2411_08355.dynamic_pricing_soc_reformulation` (`PracticalDissimilarity.lean`)
     proves the exact algebraic identity, and
     `Papers.arxiv_2411_08355.dynamic_pricing_reformulation_counterexample` exhibits a concrete
     `K_2` (`T = 1, N = 2`) instance with strictly positive parameters witnessing that
     `ξ_t^i (x_t^i - a_t^i / ξ_t^i)^2` differs from negated cumulative revenue even up to any
     `x`-independent additive constant.

8. **Fixed-graph Corollary 4.1 (`corr_lpc_sub_opt`) vs. `N`-independent spatial decay for `r < diam(G)`**
   (`main.tex:300, 308-310`, Section 4 and Corollary 4.1, `arXiv:2411.08355v2`)
   - *Context*: Corollary 4.1 (`corr_lpc_sub_opt` in `LpcSuboptimality.lean`) formalizes the quoted
     stationary-graph comparison from Lin et al. (2022) with `G : SimpleGraph (Fin N)` fixed
     before choosing `K_0, R_0`, where picking `R_0` large enough that `r ≥ N` reduces `LPC(k, r)` to
     full-graph `MPC(k)` (`isLpcSeq_iff_isMpcSeq_of_le`).
   - *`N`-independent sub-diameter spatial decay*: To capture genuine spatial localization for
     `r < diam(G)` independently of `N`, `LpcSpatialDecay.lean` and `LpcSubdiameterCr.lean` prove
     exponential spatial perturbation decay (`lpc_spatial_decay_per_agent`, `lpc_spatial_decay_sum`),
     a general neighborhood-bounded competitive-ratio upper bound (`lpc_uniform_cr_le_of_ball_card`),
     and an explicit uniform-in-`N`, uniform-in-`T` bound on cycle graphs `cycleGraph N`
     (`lpc_cycleGraph_uniform_cr_le`) with `N`-independent threshold `R₁ ≥ 2`, unconditional
     trajectory existence (`exists_isLpcSeq_of_strongConvexOn`), and non-vacuous sub-diameter
     inhabitation witnesses (`lpc_cycleGraph_strict_subdiam_witness`,
     `lpc_cycleGraph_uniform_cr_nonvacuous`).

9. **Uniform origin bounds `(M_f, M_s)` in `hasAsymptoticCR_acord_unbounded`**
   (`main.tex:170-176, 209-215, 268-294`, Definition 2.4 and Theorem 3.1, `arXiv:2411.08355v2`)
   - *Context*: The non-asymptotic finite-horizon bounds for ACORD without bounded domain
     assumptions (`totalCost_acord_unbounded_le_optTotalCost`,
     `totalCost_acord_unbounded_maxDeg_le_optTotalCost`, and `totalCost_acord_networkCrawl_le_optTotalCost`
     in `AcordCr.lean`) require no origin bounds on `f_t^i(0)` or `‖x_0^i‖`.
   - *Asymptotic wrapper*: Because Definition 2.4 (`HasAsymptoticCR` in `Defs.lean`) requires an
     instance-independent `o(1)` additive error term as `T → ∞`, the asymptotic wrapper
     `hasAsymptoticCR_acord_unbounded` includes uniform origin bounds `f_t^i(0) ≤ M_f` and
     `‖x_0^i‖ ≤ M_s`.

