# Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss (`arXiv:2409.10226v1`)

Lean 4 (`v4.36.0`) formalization of:

> Wenrui Yu, Richard Heusdens, Jun Pang, and Qiongxiu Li,
> *Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss*,
> `arXiv:2409.10226v1` (2024), <https://arxiv.org/abs/2409.10226>.

## Formalization Notes

Formalized source version: `arXiv:2409.10226v1` (*Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss*, Wenrui Yu, Richard Heusdens, Jun Pang, and Qiongxiu Li).

### 1. Honest-Node Quantifier for the No-Exchange Condition (Eq. (11)) in Theorem 1

- **Source location**: Section III.B, Theorem 1 vs. Appendix A, Proof of Theorem 1, step `(c)`.
- **Issue**: Theorem 1 states the privacy condition Eq. (11) ($z_{i|i'}^{(t)} + z_{i'|i}^{(t)} - 2c x_i^{(t+1)} + 2c s_i \le 0$ for all $t \in \mathcal{T}$) only for the single target honest node $i \in \mathcal{V}_h$. However, step `(c)` of the proof in Appendix A eliminates the auxiliary dual variables $\{z_{j|j'}^{(t)}\}_{j \in \mathcal{V}_h}$ across **all** honest nodes $j \in \mathcal{V}_h$ by invoking $z_{j|j'}^{(t)} - z_{j|j'}^{(t-1)} = c(x_j^{(t)} - x_j^{(t-1)})$ for every $j \in \mathcal{V}_h$ (corrupt nodes $j \in \mathcal{V}_c$ do not need Eq. (11) because $S_j, Z_{j|j'}^{(0)}, Z_{j'|j}^{(0)}$ are directly included in $\mathcal{O}$).
- **Counterexample**: Formalized in `Papers.arxiv_2409_10226.step_c_factorization_counterexample` (`Counterexample.lean`). On the 2-node connected graph $K_2$ with both nodes honest ($\mathcal{V}_h = \{0, 1\}$), $c = 1$, and $t_{\max} = 1$, when node $0$ satisfies Eq. (11) for all $t \le 1$ while node $1$ violates Eq. (11) at $t = 0$, the two secret profiles $s^{(A)} = (-4, 10)$ and $s^{(B)} = (-4, 20)$ produce the exact same reduced statistic $\mathcal{W}$ (`sufficientStatistic`) yet distinct adversary observations $\mathcal{O}$ (`adversaryObs`, where $x_1^{(2)} = 195/4 \ne 105/2$). Thus $\mathcal{O}$ is not a deterministic function of $\mathcal{W}$ under the single-node condition at node $0$ alone.
- **Formalization repair**: `reconstructObs_eq_adversaryObs` (`Dynamics.lean`) and `theorem_1_mutualInfo_eq` (`Privacy.lean`) explicitly assume `noExchangeCond G c s (dualIter G c s st₀ t) j` for all honest nodes `j` (`isCorrupt j = false`) and all `t ≤ tMax`.

### 2. Finite Second Moment (`MemLp (S i) 2 P`) for Gaussian Asymptotic Vanishing

- **Source location**: Section III.B, Theorem 1 and Appendix A.
- **Issue**: Theorem 1 concludes $\lim_{\sigma_z \to \infty} I(S_i; \mathcal{O}) = 0$ without explicitly stating a moment assumption on the private random variable $S_i$. If $S_i$ has infinite differential entropy or infinite variance (e.g. a heavy-tailed distribution with $\mathbb{E}[S_i^2] = \infty$), the Gaussian AWGN upper bound $\frac{1}{2}\log(1 + \mathrm{Var}(S_i)/(2\sigma_z/c)^2)$ is vacuous ($\infty$).
- **Formalization repair**: `mutualInfoRV_add_scaled_gaussianReal_le` and `theorem_1_tendsto_zero` (`Privacy.lean`) explicitly assume `MemLp (S i) 2 P` (finite variance $\mathrm{Var}_P[S_i] < \infty$).

### 3. Gaussian Law (`hlaw_i`) and Satisfiability of Deterministic No-Exchange (`hhonest`)

- **Source location**: Section III.B, Theorem 1, Section IV (Experimental setting), and Appendix A.
- **Gaussian law (`hlaw_i`)**: In the source paper, Theorem 1 states Eq. (12) ($\lim_{\sigma_z \to \infty} I(S_i; \mathcal{O}) = 0$) without specifying the distribution of $Z_{i|i'}^{(0)}$ inside the theorem statement, whereas Section IV specifies $Z_{i|i'}^{(0)} \sim \mathcal{N}(\mu_z, \sigma_z^2)$. `theorem_1_tendsto_zero` and `theorem_1_toReal_tendsto_zero` (`Privacy.lean`) explicitly include the Gaussian law hypothesis `hlaw_i : ∀ σ_z > 0, P.map (z₀_regDum σ_z i) = gaussianReal μ_z (Real.toNNReal (σ_z ^ 2))`.
- **Degree and horizon satisfiability constraint**: Combining an independent unbounded Gaussian `z₀_regDum σ_z i` (`hlaw_i` and `hindep`) with the deterministic no-exchange condition `hhonest` (requiring Eq. (11) for all $\omega \in \Omega$ and all $t \le t_{\max}$) is jointly satisfiable only when `G.degree i ≤ 1` and `tMax ≤ 1`. Indeed, at $t = 0$, $z_{i|i'}^{(0)}$ enters Eq. (11) with linear coefficient $1 - \frac{2}{d_i + 1} = \frac{d_i - 1}{d_i + 1}$, which vanishes for $d_i = 1$ (canceling from Eq. (11) at $t \le 1$), but is non-zero whenever `G.degree i ≥ 2` or `tMax ≥ 2`. This reflects the source paper's own juxtaposition of deterministic Eq. (11) with unbounded Gaussian noise.

## Source & Attribution

- **Title**: *Privacy-Preserving Distributed Maximum Consensus Without Accuracy Loss*
- **Author(s)**: Wenrui Yu, Richard Heusdens, Jun Pang, Qiongxiu Li
- **Copyright**: Copyright © 2024 Wenrui Yu, Richard Heusdens, Jun Pang, Qiongxiu Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.10226 (`arXiv:2409.10226`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All Lean declarations reside inside `namespace Papers.arxiv_2409_10226` and are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- [`Papers/arxiv-2409.10226.lean`](Papers/arxiv_2409_10226/): root export module importing all submodules.
- [`Papers/arxiv-2409.10226/Defs.lean`](Papers/arxiv_2409_10226/Defs.lean):
  - Maximum-consensus LP (Eq. (1)): `IsLPFeasible`, `maxSecret`, `maxSecret_le_of_isLPFeasible`, `isLPFeasible_const_maxSecret`, `eq_maxSecret_of_isLPFeasible_of_sum_eq` (optimality of $x^*_i = s_{\max}$ on connected graphs).
  - Virtual-dummy augmented graph $\mathcal{G}' = (\mathcal{V}', \mathcal{E}')$ (Fig. 1): `augmentedGraph`, `card_augmented_vertices` ($|\mathcal{V}'| = 2|\mathcal{V}|$), `augmentedGraph_degree_inr` ($d_{i'} = 1$), `augmentedGraph_degree_inl` ($d_{\mathcal{G}'}(i) = d_{\mathcal{G}}(i) + 1$), and antisymmetric weights `edgeSign` ($A_{ij} = -A_{ji} = 1$ for $i < j$).
  - `1/2`-averaged IEQ-PDMM updates (Algorithm 1, Eqs. (4)–(9)): `DualState`, `xNext`, `yRegDum`, `yDumReg`, `noExchangeCond`, `noExchangeCond_iff`, `stepDual`, `dualIter`, `primalIter`.
- [`Papers/arxiv-2409.10226/Dynamics.lean`](Papers/arxiv_2409_10226/Dynamics.lean):
  - Algebraic recurrences (Appendix A): `zReg_diff_eq` (Eq. (13)), `x_diff_eq` (Eq. (14)), `primalIter_add_two_eq`.
  - Adversary observation $\mathcal{O}$ (Eq. (10)) and reduced sufficient statistic $\mathcal{W}$: `AdversaryObs`, `adversaryObs`, `SufficientStatistic`, `sufficientStatistic`.
  - Measurable trajectory decoder and extractor: `reconstructObs`, `measurable_reconstructObs`, `reconstructObs_eq_adversaryObs`, `extractMaskedSecret`, `measurable_extractMaskedSecret`, `extractMaskedSecret_eq`.
- [`Papers/arxiv-2409.10226/Privacy.lean`](Papers/arxiv_2409_10226/Privacy.lean):
  - Theorem 1: `theorem_1_mutualInfo_eq` ($I_P(S_i; \mathcal{O}) = I_P(S_i; Z_{i|i'}^{(0)} + \frac{1}{2} c S_i)$), `mutualInfoRV_add_scaled_gaussianReal_le` (Gaussian upper bound), `theorem_1_tendsto_zero` and `theorem_1_toReal_tendsto_zero` ($\lim_{\sigma_z \to \infty} I_P(S_i; \mathcal{O}(\sigma_z)) = 0$).
- [`Papers/arxiv-2409.10226/Counterexample.lean`](Papers/arxiv_2409_10226/Counterexample.lean):
  - `theorem_1_nonvacuity_witness`: concrete 2-node connected-graph probability space witnessing all hypotheses and the conclusion of `theorem_1_mutualInfo_eq` with non-zero secret variance.
  - `step_c_factorization_counterexample`: concrete 2-node example showing why Eq. (11) must hold across all honest nodes $j \in \mathcal{V}_h$ rather than at the target honest node $i$ alone.
