# Joint Model Pruning and Resource Allocation for Wireless Time-Triggered Federated Learning (`arXiv:2408.01765v1`)

## Formalization Notes

The following discrepancies were identified while formalizing `conference_main.tex` (`arXiv:2408.01765v1`):

1. **Theorem 1 (`conference_main.tex`, lines 251–267, Eqs. (18)–(19)): Missing step-size upper bound and active-tier weight lower bound.**
   - **Note**: Theorem 1 states an upper bound on $\frac{\xi}{4 L} \sum_{k=1}^K \mathbb{E}\lVert \nabla F(w_G^k) \rVert^2$ assuming Assumptions 1–4 (Eqs. (14)–(17)) and $\frac{1}{4 L} > \delta$, without imposing any upper bound on the step-size parameter $\xi > 0$ or any lower bound on the weights $\alpha_m^k$ of active tiers ($k \bmod m = 0$). In fact, the heuristic tier-weight formula in Eq. (5), $\alpha_m^k = \lfloor k / (M + 1 - m) \rfloor / \sum_{j=1}^M \lfloor k / j \rfloor$, assigns $\alpha_m^k = 0$ to every active tier whenever $k + m \le M$.
   - **Formal counterexamples**: Both failure modes are proved in [`Convergence.lean`](Papers/arxiv_2408_01765/Convergence.lean) on the $1$-smooth quadratic objective $F(w) = \frac{1}{2} w^2$ ($L = 1$, $w^* = 0$, $w^0 = 1$, $\delta = 1/8 < 1/(4L)$):
     - `theorem1_counterexample_large_step`: with $K = 1$, $M = 1$, and $\xi = 10$, a single local gradient update yields $w_G^1 = 1 - \xi = -9$, giving LHS $= \frac{\xi}{4L} \lVert \nabla F(w_G^1) \rVert^2 = 202.5 > \text{RHS}$ (`theorem1UpperBound`).
     - `theorem1_counterexample_early_rounds`: with $K = 100$, $M = 201$, $\xi = 1/4$, and the exact heuristic weights `tierWeight 201 k m` (Eq. (5)), every active tier ($k \bmod m = 0$) in rounds $k \in \{1, \dots, 100\}$ satisfies $k + m \le 2k < 201$, hence receives weight $\alpha_m^k = 0$ (`tierWeight_eq_zero_of_add_le`), keeping $w_G^k = 1$ unchanged (`globalAggr_eq_prev_of_active_weight_zero`) so LHS $= 6.25 > \text{RHS}$.
   - **Formalization**: [`Convergence.lean`](Papers/arxiv_2408_01765/Convergence.lean) proves the $L$-smoothness descent lemma (`descent_lemma_of_lipschitz_gradient`), a general telescoping bound (`repaired_convergence_bound`), and the repaired multi-tier pruned convergence theorem (`ttfed_pruned_convergence_bound`) under the missing hypotheses: a positive lower bound $\alpha_{\min} > 0$ on active-tier weights (`tierActive k m → αmin ≤ α k m`) and the step-size condition $0 < \xi \le \alpha_{\min} / (6 L)$.

2. **Notation variations in `conference_main.tex` (silent alignment)**:
   - Eq. (13b) (line 189) writes $(1 - \rho_{k, m}) W_{k, m}^u (\zeta \frac{c_u}{f_u} + \frac{\hat{q}}{R_{m, u}^k}) \le m \Delta T$ dropping $W_{u, \mathrm{conv}}$, whereas Eq. (10) (line 157) and Theorem 2 (Eq. (20), line 278) explicitly include $W_{u, \mathrm{conv}} + (1 - \rho_{k, m}) W_{u, \mathrm{fully}}$. The formalization uniformly uses the exact pruned weight count $W_{u, \mathrm{conv}} + (1 - \rho_{k, m}) W_{u, \mathrm{fully}}$ (`prunedWeightCount`, `totalLatency`).
   - Theorem 1 (Eq. (18)) writes $S$ in the prose ("after $S$ iterations") and $K$ in the summation, $\rho_{m, k}$ vs. $\rho_{k, m}$, and Eqs. (11)–(12) vs. Eqs. (20)–(22) use $\zeta$ (local epochs) vs. $\xi$; in Eq. (22) (Theorem 3, line 304) the denominator writes $B W_{u,\mathrm{fully}} \xi c_u \log_2(1 + p g_{k, u} / N_0)$, and Eq. (20) defines $(x)^+ = \max(x, 0)$ (written with a typographical trailing `^+`). The formalization treats these notation variants consistently (`K`, `ζ`, `optimalPruningRatio`, `optimalBandwidth`).

## Source & Attribution

- **Title**: *Joint Model Pruning and Resource Allocation for Wireless Time-triggered Federated Learning*
- **Author(s)**: Xinlu Zhang, Yansha Deng, Toktam Mahmoodi
- **Copyright**: Copyright © 2024 Xinlu Zhang, Yansha Deng, Toktam Mahmoodi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01765 (`arXiv:2408.01765v1`); DOI: https://doi.org/10.1109/GLOBECOM52923.2024.10901166; GLOBECOM 2024-2024 IEEE Global Communications Conference
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, assumptions, lemmas, and theorems in Sections II–III of `conference_main.tex` (`arXiv:2408.01765v1`), together with a concrete two-tier parameter witness drawn from Section IV. All declarations are placed inside `namespace Papers.arxiv_2408_01765` and are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external axiomatized pillars.

Section IV (`conference_main.tex`, lines 322–348) evaluates empirical MNIST/Fashion-MNIST CNN training simulations (Figs. 2–3); those empirical benchmark runs are outside the scope of mathematical theorem proving, while the exact Section IV wireless parameter regime ($B = 20\text{ MHz}$, $p = 0.6\text{ W}$, $N_0 = 10^{-13}\text{ W}$, $\hat{q} = 64$, $\Delta T = 0.7\text{ s}$) is instantiated in `joint_nonvacuity_witness`. For statement discrepancies identified in Theorem 1 (Section III.A), see `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`SystemModel.lean`](Papers/arxiv_2408_01765/SystemModel.lean) | Section II (Eqs. (1)–(13)) | `numTiers`, `tierActive`, `broadcastTierActive`, `empiricalLoss`, `localUpdate`, `intraTierAggr`, `tierWeight`, `sum_tierWeight_eq_one`, `tierWeight_eq_zero_of_add_le`, `globalAggr`, `globalAggr_eq_split`, `pruningRatio`, `weightImportance`, `prunedParamCount`, `applyPruningMask`, `prunedWeightCount`, `compLatency`, `uplinkRate`, `payloadBits`, `commLatency`, `unitWeightDelay`, `totalLatency`, `IsJointlyFeasible` |
| [`Convergence.lean`](Papers/arxiv_2408_01765/Convergence.lean) | Section III.A (Eqs. (14)–(19), Theorem 1) | `IsLSmooth`, `BoundedGlobalDrift`, `BoundedLocalDrift`, `BoundedPruningNoise`, `omega1`, `omega2`, `theorem1UpperBound`, `theorem1_counterexample_large_step`, `theorem1_counterexample_early_rounds`, `descent_lemma_of_lipschitz_gradient`, `repaired_convergence_bound`, `ttfed_pruned_convergence_bound` |
| [`OptimalPruning.lean`](Papers/arxiv_2408_01765/OptimalPruning.lean) | Section III.B.1 (Eq. (20), Theorem 2) | `optimalPruningRatio`, `optimalPruningRatio_le_one_iff`, `optimalPruningRatio_le_of_latency_le`, `totalLatency_optimalPruningRatio_le`, `optimalPruningRatio_isUniqueMin`, `optimalPruningRatio_antitone_rate`, `optimalPruningRatio_antitone_bandwidth` |
| [`OptimalBandwidth.lean`](Papers/arxiv_2408_01765/OptimalBandwidth.lean) | Section III.B.2 (Eqs. (21)–(22), Lemma 1 & Theorem 3) & Section IV | `channelCapacityPerUnitBw`, `deltaScale`, `bandwidthTerm`, `bandwidthObjective`, `bandwidthFeasibleSet`, `bandwidthTerm_eq_inv_form`, `bandwidthTerm_strictConvexOn`, `bandwidthObjective_convexOn`, `optimalBandwidth`, `bandwidthTerm_hasDerivAt`, `optimalBandwidth_lagrangian_hasDerivAt_zero`, `bandwidthNonlinearProgram`, `optimalBandwidth_isKKTPoint`, `optimalBandwidth_isUniqueMin`, `existsUnique_optimalMultiplier`, `joint_nonvacuity_witness` |
