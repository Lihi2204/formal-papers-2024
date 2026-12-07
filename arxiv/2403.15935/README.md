# Sample and Communication Efficient Fully Decentralized MARL Policy Evaluation via Local TD Update (`arXiv:2403.15935`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Standalone Lean 4 (`v4.36.0`) formalization of Fnu Hairi, Zifan Zhang, and Jia Liu, *"Sample and Communication Efficient Fully Decentralized MARL Policy Evaluation via a New Approach: Local TD update"* (`arXiv:2403.15935`). Every compiled definition, assumption, algorithm, supporting lemma, and main theorem in `main.tex` is proved without `sorry` under standard Lean axioms, with four minor statement-level precisions documented and witnessed in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Sample and Communication Efficient Fully Decentralized MARL Policy Evaluation via a New Approach: Local TD update*
- **Author(s)**: Fnu Hairi, Zifan Zhang, Jia Liu
- **Copyright**: Copyright (c) 2024 the author(s)
- **Source**: https://arxiv.org/abs/2403.15935 (`arXiv:2403.15935v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

The umbrella module `Papers/arxiv_2403_15935.lean` exports seven submodules in `namespace Papers.arxiv_2403_15935`:

- `Papers/arxiv_2403_15935/Defs.lean`: Definition 1 (`NetworkedMultiAgentMDP`), local and joint policies, induced state and state-action Markov kernels, trajectory probability law (`ProbabilityTheory.Kernel.trajMeasure`), Assumptions 1–4, spectral/operator matrix norm (`matL2Norm`), TD matrix/vector/fixed-point equations (Eqs. 5–7), and Algorithms 1–2 (Local TD and Single-Agent TD).
- `Papers/arxiv_2403_15935/MarkovChainMixing.lean`: Irreducibility and aperiodicity via `TauCeti.Probability.MarkovChain.Period`, unique positive stationary distribution via `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`, geometric mixing via `CslibFrontier.Probability.MarkovChain.Mixing`, Cesàro reward limit (Eq. 1), logarithmic mixing time (Eq. 7), negative definiteness of the TD matrix, and diagonal Lyapunov matrix for the augmented Hurwitz ODE system.
- `Papers/arxiv_2403_15935/ConsensusError.lean`: Doubly stochastic consensus contraction (`matL2Norm_pow_sub_uniformMat_le`), exact average-dynamics reduction (`localTDAvg_eq_singleAgent`), uniform reward-tracker bound (`localTDMu_abs_le`), and Lemma 1 (`consensusError_norm_bound`, Eq. 9).
- `Papers/arxiv_2403_15935/TrajectorySA.lean`: Conditional expectation tower property on `trajectoryLaw`, shifted finite-time Markov laws, centered stochastic-approximation step matrices and noise bounds, and deterministic lag-$\tau$ increment bounds.
- `Papers/arxiv_2403_15935/SingleAgentTD.lean`: Markovian drift-and-bias control and Theorem 2 (`singleAgentTD_joint_convergence` and `singleAgentTD_convergence`, Eq. 12).
- `Papers/arxiv_2403_15935/MainConvergence.lean`: Vanilla distributed TD reduction for $K = 1$ (`localTDW_vanilla_one_step`), Lemma 2 (`avgParam_convergence`, Eq. 10), Theorem 1 Part 1 (`localTD_convergence`, Eq. 11), and Theorem 1 Part 2 (`localTD_sample_communication_complexity`, both explicit $\epsilon$-bounds and Mathlib `Asymptotics.IsTheta` / `Asymptotics.IsBigO` complexity rates).
- `Papers/arxiv_2403_15935/WitnessesAndNotes.lean`: Intended-domain joint non-vacuity witness (`nonvacuity_theorem1_intended_domain`) and four compiling counterexamples corresponding to `## Formalization Notes`.

### Upstream Dependencies Reused

- **Mathlib**: `ProbabilityTheory.Kernel.trajMeasure`, `PMF`, `EuclideanSpace`, `Matrix.toEuclideanLin` (`Matrix.instL2OpNormedAddCommGroup`), `SimpleGraph.Connected`, `doublyStochastic`, `rowStochastic`, `Asymptotics.IsTheta`, `Asymptotics.IsBigO`.
- **TauCeti**: `TauCeti.Probability.MarkovChain.Period` (`IsIrreducible`, `IsAperiodic`, primitivity) and `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible` (unique positive Perron–Frobenius eigenvector).
- **CslibFrontier**: `CslibFrontier.Probability.MarkovChain.Mixing` (discrete-time `MarkovChain`, `isStationary`, Dobrushin total-variation contraction).

## Correspondence with Source Paper

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2403_15935.*`) | Notes |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:812`) | `NetworkedMultiAgentMDP`, `LocalPolicy`, `jointPolicy`, `trajectoryLaw` | Networked multi-agent MDP and trajectory law |
| Eq. (1) (`eq: steady_obj`, `main.tex:831–835`) | `steadyStateObj`, `tendsto_cesaro_avgReward_eq_steadyStateObj` | Cesàro limit equals stationary average reward $J_\pi$ |
| Assumption 1 (`main.tex:840`) | `IsIrreducibleAperiodic`, `exists_unique_stationaryDist`, `exists_geometric_mixing` | Irreducible, aperiodic induced Markov chain |
| Assumption 2 (`main.tex:845`) | `HasBoundedRewards` | Uniformly bounded rewards $\lvert r^i(s,a)\rvert \le r_{\max}$ |
| Assumption 3 (`main.tex:850`) | `IsConsensusWeightMatrix`, `matL2Norm_pow_sub_uniformMat_le` | Connected graph, doubly stochastic, positive-weight floor $\eta$ |
| Assumption 4 (`main.tex:856`) | `IsValidFeatureMap`, `dotProduct_tdMatrix_neg`, `isUnit_tdMatrix` | Bounded full-column-rank features excluding $\mathbf{1}$ |
| Algorithm 1 (`main.tex:884–942`, Eqs. 2–4) | `localTDInner`, `localTDRound`, `localTDW`, `localTDMu`, `localTDAvgW`, `localTDAvgMu` | Decentralized Local TD-update with period $K$ |
| $K=1$ Vanilla TD remark (`main.tex:912`) | `localTDW_vanilla_one_step` | Reduction to vanilla distributed TD when $K=1$ |
| Eqs. (5)–(7) (`main.tex:951–967`) | `tdMatrix`, `tdVector`, `tdFixedPoint`, `SatisfiesMixingTime`, `exists_mixingTime_log_bound` | See Note 1 on Eq. (5) transpose |
| Lemma 1 (`lem: con_err`, Eq. 9, `main.tex:984–993`) | `consensusError_norm_bound` | See Notes 2 and 3 on strict $\rho < 1$ and $\lvert \mu_0^i\rvert \le r_{\max}$ |
| Lemma 2 (`lem: ave_con`, Eq. 10, `main.tex:998–1010`) | `avgParam_convergence` | See Note 4 on $\beta \le \beta_0$ and $KL \ge \tau(\beta)$ |
| Theorem 1, Part 1 (`thm`, Eq. 11, `main.tex:1016–1027`) | `localTD_convergence` | Finite-time MSE bound Eq. (11); see Notes 2–4 |
| Theorem 1, Part 2 (`thm`, `main.tex:1028–1033`) | `localTD_sample_communication_complexity` | Sample $\mathcal{O}(\epsilon^{-1}\log^2(1/\epsilon))$, comm. $\mathcal{O}(\epsilon^{-1/2}\log(1/\epsilon))$ |
| Algorithm 2 (`alg: sa_average`, `main.tex:1335–1350`) | `singleAgentTD`, `singleAgentW`, `singleAgentMu` | Single-agent average-reward TD(0) |
| Theorem 2 (`thm: single_agent`, Eq. 12, `main.tex:1352–1361`, `1481–1483`) | `singleAgentTD_joint_convergence`, `singleAgentTD_convergence` | Joint and parameter MSE bounds (Eq. 12); see Note 4 |

## Formalization Notes

All standing assumptions and Theorem 1 hypotheses are jointly inhabited on a concrete, non-reversible 2-agent, 3-state, 2-feature, 2-action model with heterogeneous agent rewards in `Papers.arxiv_2403_15935.nonvacuity_theorem1_intended_domain`.

During formalization of `arXiv:2403.15935` (`main.tex`), four statement-level details required explicit clarification; each is paired below with a compiling counterexample theorem under standard Lean axioms on genuine models satisfying all standing paper assumptions, and the sharp repaired statements are proved in full across all downstream results.

1. **Transpose in Eq. (5) (`eq: Psi_def`, `main.tex:952`)**:
   The display in Eq. (5) writes $\Psi = \mathbb{E}_d[(\phi(s') - \phi(s))\phi(s)^\top]$, whereas the TD update rule (`main.tex:884`, `1345`), the matrix ODE (`eq: ODE`, `main.tex:1395`), and the stochastic-approximation step matrix (`eq: sde`, `main.tex:1380`, `1407`) all use $\Phi^\top D^s (P^\pi - I)\Phi = \mathbb{E}_d[\phi(s)(\phi(s') - \phi(s))^\top]$, which is the transpose of the displayed Eq. (5). On non-reversible Markov chains these two matrices and their fixed points $-\Psi^{-1}b$ differ: `Papers.arxiv_2403_15935.psi_eq5_ne_td_fixed_point_counterexample` exhibits a 3-state non-reversible chain satisfying Assumptions 1–4 where `tdMatrixEq5` (literal Eq. 5) and `tdMatrix` ($\Phi^\top D^s(P^\pi - I)\Phi$) have distinct fixed points. The formalization defines `tdMatrix` as $\Phi^\top D^s(P^\pi - I)\Phi$ matching the algorithm and ODE proof.

2. **Strict inequality in the consensus step-size condition (`lem: con_err` `main.tex:986`, `thm` `main.tex:1019`)**:
   Lemma 1 and Theorem 1 state the step-size bound with a non-strict inequality $\beta K \le \min\!\bigl(\tfrac{1}{2}, \tfrac{\eta^{N-1}}{4(1-\eta^{N-1})}\bigr)$ while asserting $0 < \rho < 1$ and dividing by $1 - \rho$ where $\rho = (1 + 4\beta K)(1 - \eta^{N-1})$. At exact equality $\beta K = \tfrac{\eta^{N-1}}{4(1-\eta^{N-1})}$ (whenever this is at most $1/2$), one obtains $\rho = 1$ and $1 - \rho = 0$, as witnessed by `Papers.arxiv_2403_15935.consensusError_boundary_rho_eq_one_counterexample`. Both `consensusError_norm_bound` and `localTD_convergence` use the sharp strict bound $\beta K < \min\!\bigl(\tfrac{1}{2}, \tfrac{\eta^{N-1}}{4(1-\eta^{N-1})}\bigr)$, which ensures $0 < \rho < 1$ and $1 - \rho > 0$.

3. **Initial reward-tracker bound in Lemma 1 (`lem: con_err`, Eq. 9, `main.tex:984–993`, proof `main.tex:1972`)**:
   The proof of Lemma 1 (`main.tex:1972`) uses $\lvert \mu^i_{l,k}\rvert \le r_{\max}$ to bound the noise matrix $G_{l,k}$ uniformly over all rounds $l \ge 0$ and inner steps $k$, but this holds inductively from $\mu^i_{l,k+1} = (1-\beta)\mu^i_{l,k} + \beta r^i_{l,k}$ only when the initial trackers satisfy $\lvert \mu^i_{0,0}\rvert \le r_{\max}$ (for example, $\mu^i_{0,0} = 0$). Without an initial bound on $\mu_0$, choosing $w_0 = 0$ and large opposite values $\mu_0 = (M, -M)$ produces an arbitrarily large consensus error $\Vert Q_{1,0}\Vert_2$ violating Eq. (9) (`eq: con_err`) of Lemma 1, as witnessed by `Papers.arxiv_2403_15935.consensusError_unbounded_init_mu_counterexample`. The formalization includes the minimal initial hypothesis `∀ i, |μ₀ i| ≤ rMax` in `consensusError_norm_bound`, `localTD_convergence`, and `localTD_sample_communication_complexity`.

4. **Small-step-size threshold and horizon condition in Theorem 2, Lemma 2, and Theorem 1 (`main.tex:1352–1361`, `998–1010`, `1016–1027`)**:
   The displayed statements of Theorem 2 (`thm: single_agent`, Eq. 12), Lemma 2 (`lem: ave_con`, Eq. 10), and Theorem 1 (`thm`, Eq. 11) quantify over step size $\beta$ and horizon $T$ (respectively $KL$) without recording the small-step-size threshold $\beta \le \beta_0$ and mixing-time horizon $T \ge \tau(\beta)$ (respectively $KL \ge \tau(\beta)$) required by Srikant–Ying Theorem 7 (`main.tex:1364`, `1479`). Without a step-size upper bound $\beta \le \beta_0$, Algorithm 2 can diverge exponentially: `Papers.arxiv_2403_15935.singleAgentTD_large_stepSize_diverges_counterexample` constructs a 2-state i.i.d. chain satisfying Assumptions 1, 2, and 4 where running Algorithm 2 at $\beta = 3$ yields $\mathbb{E}[\Vert w_T - w^*\Vert^2] \ge (3/2)^T$ for all $T \in \mathbb{N}$, refuting Eq. (12) (`eq: single_agent`) for every choice of $c_1, c_2, c_3 > 0$ and $\tau \in \mathbb{N}$. The formalization states and proves the sharp finite-time bounds with an explicit model-dependent threshold $\beta_0 \in (0, 1/2]$ and horizon $T \ge \tau(\beta)$ (respectively $KL \ge \tau(\beta)$), which are automatically satisfied in the small-$\epsilon$ regime of Theorem 1 Part 2 (`localTD_sample_communication_complexity`).
