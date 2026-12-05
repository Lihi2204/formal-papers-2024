# Hypergame Theory for Decentralized Resource Allocation in Multi-user Semantic Communications (`arXiv:2409.17985v1`)

Lean 4 formalization of Christo Kurisummoottil Thomas and Walid Saad, *Hypergame Theory for Decentralized Resource Allocation in Multi-user Semantic Communications* (`arXiv:2409.17985v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and no external axioms.

**Scope Summary.** All well-posed mathematical definitions, constraints, utilities, **Lemma 1** (Gaussian reasoning-delay tail bound), **Definition 1** (second-level hypergame), **Definition 2** (Hyper Stackelberg Equilibrium, HSE, together with its two-stage and complete-information characterizations), and the misperception / swap-learning formulation are formalized in full. Under the paper's standing positivity, normalization, and feasibility assumptions, **Lemmas 2–5** and **Theorem 1** do not hold as stated: each is formally shown not to hold as stated via counterexample theorems in `StrategyDisproofs.lean` and `ConvergenceDisproofs.lean` under standard Lean axioms, and no conditional positive proof of Theorem 1 is asserted. See `## Refuted Key Results` below and `## Formalization Notes` for details.

## Formalization Notes

This document records mathematical statement discrepancies and refuted claims identified while formalizing Christo Kurisummoottil Thomas and Walid Saad, *Hypergame Theory for Decentralized Resource Allocation in Multi-user Semantic Communications* (`arXiv:2409.17985v1`). All positive theorems, repairs, counterexamples, and non-vacuity witnesses referenced below are verified in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Local Notational and Boundary Repairs (Formalized with Positive Theorems)

1. **Missing inner concept sum in local RX computing constraint (`eq_RX_strategy`, `main.tex:403`, `arXiv:2409.17985v1`)**:
   In `main.tex:403`, the local computing constraint is written $\sum_{k \in \mathcal{K}} \pi(a_{f,kj} = 1 \mid \widehat{C}_k^{(j)}) F_{kr}^{(j)} \le F_j^{\mathrm{max}}$ without the summation $\sum_{r=1}^D$ that appears in the adjacent CC constraint (`main.tex:405`) and in the local delay expression (`main.tex:440`). `Papers.arxiv_2409_17985.SemanticNetwork.IsRxFeasible` (`Papers/arxiv_2409_17985/Defs.lean`) sums $F_{kr}^{(j)}$ over $r \in \iota D$ consistently with `main.tex:405,440` (for $D = 1$, both coincide identically).

2. **Index typo ($P_i, h_i$ vs. $P_j, h_j$), likelihood notation, and $\beta_{kj}(1) < \tau^{\mathrm{max}}$ regime (`Lemma1`, `main.tex:465-482`, `eq_Wkj` `main.tex:722`, `eq_1` `main.tex:770`, `eq_der_RX_akj1` `main.tex:815`, `arXiv:2409.17985v1`)**:
   - `main.tex:468` and `main.tex:477` write $P_i$ and $h_i$ for RX $j$'s power $P_j$ and channel coefficient $h_j$ from `main.tex:359` and `eq_utility_delay` (`main.tex:440`). `SemanticNetwork.thresholdXkj` (`Papers/arxiv_2409_17985/ReasoningDelay.lean`) uses `net.rxPower j`.
   - The proof in `main.tex:474-481` assumes $\beta_{kj}(1) < \tau^{\mathrm{max}}$ so that division by $\tau^{\mathrm{max}} - \beta_{kj}(1) > 0$ is valid. Both this regime (`SemanticNetwork.lemma1_reasoningSuccessProb_le`) and the complementary impossible-deadline regime $\tau^{\mathrm{max}} < \beta_{kj}(1)$ (`SemanticNetwork.lemma1_reasoningSuccessProb_eq_zero_of_lt`) are proved in `ReasoningDelay.lean`.
   - `main.tex:722,770,777,815` print $p(\widehat{c}_{kr}^{(j)} \mid \widehat{c}_{kr}^{(j)})$ where $p(\widehat{c}_{kr}^{(j)} \mid c_{kr}^{(j)})$ (`main.tex:474,730`) is intended; all disproofs of Lemma 2 below cover both interpretations (`channelLik` and `1`).

3. **Codomain notation on `eq_misperception_func` (`main.tex:646-648`) and duplicate Appendix sections (`main.tex:791-794`, `main.tex:822-825`)**:
   `main.tex:646` writes $\mathcal{M}_{BA} : \mathcal{S} \times \mathcal{S} \to \mathbb{R}_{\ge 0}$ in prose before defining $\mathcal{M}_{BA}(\boldsymbol{\theta}_{BA})$ as a function of perception parameters $\boldsymbol{\theta}_{BA}$ in `eq_misperception_func` (`main.tex:648`). `Papers.arxiv_2409_17985.misperceptionBA` (`Papers/arxiv_2409_17985/Hypergame.lean`) follows `eq_misperception_func`. Note also that Appendices B (`main.tex:791-794`) and D (`main.tex:822-825`) duplicate the same proof of Theorem 1.

---

### 2. Refuted Claims Under Standing Assumptions

Each claim below is false under `SemanticNetwork.StandingAssumptions` and joint feasibility. Non-vacuity of all standing assumptions is established in `Papers.arxiv_2409_17985.exampleNetwork_standingAssumptions`, `Papers.arxiv_2409_17985.standingAssumptions_joint_nonvacuity`, and per-counterexample `_standingAssumptions` lemmas.

### 2.1 Lemma 2 (`lemma2`, `main.tex:614-618`; `eq_Wkj`, `main.tex:722`; `eq_bisection`, `main.tex:786`; Appendix A `eq_1`, `main.tex:768-773`)

- **Note**: `txUtility` (`eq_TX_utility`, `main.tex:416-420`) is linear in the TX mixed strategy $\pi_{l,k}$ because the semantic surprise $V_{l,k}$ depends only on RX strategies $\pi_{f,j}$ and the channel distribution (`txUtility_eq_linear_add_surprise`). Appendix A (`eq_1`, `main.tex:768-773`) nevertheless differentiates the TX Lagrangian as though $V_{l,k}$ contained the RX Gaussian rate-distortion factor $2^{-2\mathbb{E}[W]/T}$ from `main.tex:445`. Moreover, Appendix A (`main.tex:777`) swaps action expectation for a concept sum and omits a factor of `2` on $\sum_{d \neq r}$ in `eq_Wkj` (`main.tex:722`), leaving the RHS of `eq_Wkj` dependent on RX index $j$ while the LHS $\pi(a_{l,kr} \mid \mathcal{C}_k)$ is independent of $j$.
- **Lean 4 disproofs** (`Papers/arxiv_2409_17985/StrategyDisproofs.lean`):
  - `Papers.arxiv_2409_17985.lemma2_disproof_j_inconsistency`: on `lemma2Network2RX` (`StandingAssumptions`, 2 TXs, 2 RXs with relevances $1/2$ and $1$, jointly feasible), no $\pi_l$, `pLik`, or $\lambda \in \mathbb{R}$ satisfies `eq_Wkj` for both $j = 0$ and $j = 1$.
  - `Papers.arxiv_2409_17985.lemma2_disproof_no_nonneg_multiplier_singleRX`: even for $K = J = D = 1$ (`lemma2Network1RX`, `StandingAssumptions`, RX-feasible), `eq_Wkj` is strictly negative for all $\lambda \ge 0$ under both `pLik = channelLik 0 0 0` and `pLik = 1`.
  - `Papers.arxiv_2409_17985.lemma2_disproof_suboptimal_even_arbitrary_lambda`: even dropping $\lambda \ge 0$ on `lemma2Network1RX` (`StandingAssumptions`, `IsTxFeasible πlOpt`, `IsRxFeasible πf`), any strategy satisfying `eq_Wkj` is TX-feasible and allocates positive probability $(1/2) w_0 > 0$ to the strictly more expensive bit action `txBits 1 = 2`, yielding strictly worse `txUtility` than feasible `StdSimplex.single 0`.
  - `Papers.arxiv_2409_17985.lemma2_disproof_universal` and `Papers.arxiv_2409_17985.lemma2_disproof_eq1_appendixA`: universal negation over 2-TX, 2-RX networks and exact `HasDerivAt` refutation of `eq_1` (`hasDerivAt_txLagrangianLinear`) with explicit `StandingAssumptions` and joint feasibility.

### 2.2 Lemma 3 (`lemma3`, `main.tex:623-633`; `main.tex:627`; `eq_pi_akj_equi`, `main.tex:730`; `eq_pi_akj_3`, `main.tex:631`; Appendix C, `main.tex:804-820`)

- **Note**: Appendix C (`main.tex:807-819`) omits the failure-penalty term $(1 - P) P_q$ from `eq_QoTE` (`main.tex:458`) and all competing mode-error derivatives, leaves an unbound concept-indexed term $\gamma_{kj} F_{kr}^{(j)}$ in the numerator of `eq_pi_akj_equi` (`main.tex:730`), and divides by $x_{kj}$ and $x'_{kj}(\beta_{kj}(d)^0)$ (verified by `HasDerivAt` in `hasDerivAt_thresholdXkj_beta1` and `hasDerivAt_thresholdXkj_beta2`).
- **Lean 4 disproofs** (`Papers/arxiv_2409_17985/StrategyDisproofs.lean`):
  - `Papers.arxiv_2409_17985.lemma3_disproof_1D_nonneg_gamma`: on `lemma3Network1D` (`StandingAssumptions`, $K=J=D=1$), for every $\pi_f$, $\gamma \ge 0$, expansion point, and mode $d \in \{1, 2\}$, either `eqPiAkjDenom = 0` (which for `0 < err 0` forces `w₂ = 0` or `d = 0 ∧ β₂₀ = 0`, where `w₂ = 0` is strictly suboptimal for `rxUtility` under both exact Gaussian delay probabilities and the Lemma 1 Chernoff bound) or `100 < eqPiAkjEquiRhs`, contradicting probability bounds $\le 1$ and making `eq_pi_akj_3` strictly negative.
  - `Papers.arxiv_2409_17985.lemma3_disproof_2D_arbitrary_gamma`: on the two-concept network `lemma3Network2D`, `eq_pi_akj_equi` cannot hold for both $r = 0$ and $r = 1$ for any $\gamma \in \mathbb{R}$ of either sign without triggering the singular/suboptimal branch or violating $\le 1$.
  - `Papers.arxiv_2409_17985.lemma3_disproof_mode0_fixed_suboptimal`: under `StandingAssumptions`, `IsTxFeasible πl₀`, and `IsRxFeasible πfOpt`, fixing `w₀ = 1` per `main.tex:627` yields `rxUtility = 10` on `lemma3Network1D`, strictly worse than feasible `StdSimplex.single 2` (`rxUtility < 2`).

### 2.3 Lemma 4 (`lemma_monotonicity`, `main.tex:660-668`, eqs. 9–10 `main.tex:648-655`)

- **Note**: Under `eq_misperception_func` (`main.tex:648`), $\mathcal{M}_{BA}(\theta_{BA}) = \sum_i |u_{f,B}(s_i, \mathcal{G}_{BB}) - u_{f,B}(s_i, \mathcal{G}_{BA})|$ is non-smooth/piecewise-linear in linear utility parameters such as perceived semantic relevance $\widehat{w}$, so gradient descent (`eq_gradientdescent`, `main.tex:654`) with constant step size $\eta > 0$ can overshoot the optimum and increase $\mathcal{M}_{BA}$ for every $\eta > 0$. Furthermore, changing the hypergame outcome does not force $u_{f,B}(\boldsymbol{s}_j, \mathcal{G}_{BA})$ closer to $u_{f,B}(\boldsymbol{s}_j, \mathcal{G}_{BB})$ across all outcomes.
- **Lean 4 disproofs** (`Papers/arxiv_2409_17985/ConvergenceDisproofs.lean`):
  - `Papers.arxiv_2409_17985.lemma4_disproof_unprojected_and_projected` and `Papers.arxiv_2409_17985.lemma4_universal_disproof`: on `convNetwork (1 / 2) 1` (`StandingAssumptions`, `IsTxFeasible`, `IsRxFeasible`, exact Gaussian probability `1`, strictly rational improvement $s_0 \to s_1$, optimal RX `πf₁` and optimal TX `πl₀` intact), `misperceptionBA` equals $3 |1/2 - \theta|$ with verified `HasDerivAt` off $\theta = 1/2$, and for every $\eta > 0$ both unprojected and $[0, 1]$-projected gradient updates from $\theta_0 = 1/2 + \min(1/8, 3\eta/4) \in [0, 1]$ strictly increase `misperceptionBA`.

### 2.4 Lemma 5 (`lemma_conv_mis`, `main.tex:678-684`)

- **Note**: Because $\mathcal{M}_{BA}$ is not monotonically non-increasing under constant-step gradient descent (`Lemma 4` disproved), swap-learning iterates need not converge to a local minimum.
- **Lean 4 disproofs** (`Papers/arxiv_2409_17985/ConvergenceDisproofs.lean`):
  - `Papers.arxiv_2409_17985.lemma5_disproof_unprojected` and `Papers.arxiv_2409_17985.lemma5_disproof_projected`: on `convNetwork` (`StandingAssumptions`, `IsTxFeasible`, `IsRxFeasible`, exact Gaussian probability `1`, strictly rational improvement $s_0 \to s_1$, optimal RX/TX intact), for every $\eta > 0$, both unprojected swap learning (starting at $\theta_0 = \text{if } \eta \le 1/3 \text{ then } 1/2 + 3\eta/2 \text{ else } 0$, always in $[0, 1]$) and $[0, 1]$-projected swap learning (with $w_{\mathrm{true}} = \frac{1}{3} \min(1, 3\eta) \in [0, 1]$, starting at $\theta_0 = 0$) stay strictly away from the non-differentiable cusp (`HasDerivAt` holds at every step $t \in \mathbb{N}$) and enter permanent period-2 oscillations preventing `Filter.Tendsto` convergence.

### 2.5 Theorem 1 (`Theorem1`, `main.tex:686-689`; Appendices B & D, `main.tex:791-794, 822-825`)

- **Note**: Theorem 1 (`main.tex:686-689`) specifically asserts that the TX and RX strategies derived in Lemmas 2 and 3 converge to a local HSE under swap learning, and the proof (`main.tex:793, 824`) rests directly on Lemmas 2, 3, and 5—each of which fails under `StandingAssumptions`.
- **Lean 4 disproofs** (`Papers/arxiv_2409_17985/ConvergenceDisproofs.lean`):
  - `Papers.arxiv_2409_17985.theorem1_disproof_no_lemma2_3_hse_candidate` and `Papers.arxiv_2409_17985.theorem1_disproof_unique_hse_no_lemma2_convergence`: on the 2-TX, 2-RX network `thm1NoLemma2Network2RX` (`StandingAssumptions`, joint feasibility, complete-information hypergame under coupled constraints and the exact Gaussian reasoning-delay probability `(gaussianReal 0 1).real {h | ...}`), `(πl₀, πf₀)` satisfies `IsPerceivedStrategyHSE` and is the unique HSE (`H.IsHSE πl πf ↔ πl = πl₀ ∧ πf = πf₀`), yet no TX strategy `πl` and no multiplier `λ ∈ ℝ` satisfy Lemma 2's equation `eq_Wkj` across all RXs at `πf₀` (or at any RX profile with equal drop probabilities), and every Lemma-2 TX strategy at any single RX index `j` and any RX profile has fixed weights `(2/3, 1/3) ≠ (1, 0)` so no Lemma-2 sequence can converge to any HSE. Together with `lemma4_*` and `lemma5_*`, Theorem 1's convergence claim fails under standing assumptions.

## Source & Attribution

- **Title**: *Hypergame Theory for Decentralized Resource Allocation in Multi-user Semantic Communications*
- **Author(s)**: Christo Kurisummoottil Thomas, Walid Saad
- **Copyright**: Copyright © 2024 Christo Kurisummoottil Thomas, Walid Saad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.17985 (`arXiv:2409.17985v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Each refuted claim below is disproved under all standing positivity, simplex-weight, and capacity-hierarchy assumptions (`SemanticNetwork.StandingAssumptions`) together with explicit non-vacuity witnesses (`Papers.arxiv_2409_17985.exampleNetwork_standingAssumptions` and `Papers.arxiv_2409_17985.standingAssumptions_joint_nonvacuity`), strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes`.

1. **Lemma 2** (`lemma2`, `main.tex:614-618`; `eq_Wkj`, `main.tex:722`; `eq_bisection`, `main.tex:786`; Appendix A `eq_1`, `main.tex:768-773`, `arXiv:2409.17985v1`):
   Disproved by `Papers.arxiv_2409_17985.lemma2_disproof_j_inconsistency`, `Papers.arxiv_2409_17985.lemma2_disproof_no_nonneg_multiplier_singleRX`, `Papers.arxiv_2409_17985.lemma2_disproof_suboptimal_even_arbitrary_lambda`, `Papers.arxiv_2409_17985.lemma2_disproof_universal`, and `Papers.arxiv_2409_17985.lemma2_disproof_eq1_appendixA` (see `## Formalization Notes`).
   `txUtility` (`main.tex:416-420`) is linear in the TX mixed strategy with semantic surprise `V_{l,k}` independent of TX strategies (`txUtility_eq_linear_add_surprise`), so Appendix A's rate-distortion derivative `eq_1` fails; furthermore, the RHS of `eq_Wkj` depends on RX index `j` while its LHS does not (inconsistent across 2 RXs on a 2-TX, 2-RX network for any `λ : ℝ`), gives strictly negative weights for all `λ ≥ 0` on valid single-RX networks, and allocates positive probability to strictly higher-bit actions even when `λ` is unconstrained.
   *Downstream results not formalized (depend on refuted Lemma 2)*: **Theorem 1** (`Theorem1`, `main.tex:686-689`, positive convergence claim).

2. **Lemma 3** (`lemma3`, `main.tex:623-633`; `main.tex:627`; `eq_pi_akj_equi`, `main.tex:730`; `eq_pi_akj_3`, `main.tex:631`; Appendix C `proof_lemma3`, `main.tex:804-820`, `arXiv:2409.17985v1`):
   Disproved by `Papers.arxiv_2409_17985.lemma3_disproof_1D_nonneg_gamma`, `Papers.arxiv_2409_17985.lemma3_disproof_2D_arbitrary_gamma`, and `Papers.arxiv_2409_17985.lemma3_disproof_mode0_fixed_suboptimal` (see `## Formalization Notes`).
   On concrete standing-assumptions networks, the denominator of `eq_pi_akj_equi` vanishes whenever the CC-reasoning weight `w₂ = 0` (making every such RX strategy strictly suboptimal under both exact Gaussian success probabilities and the Lemma 1 tail bound), and whenever nonsingular, `eq_pi_akj_equi > 100 > 1` for every `γ ≥ 0` (forcing the drop weight in `eq_pi_akj_3` negative); in a two-concept network the unbound `γ F_{kr}^{(j)}` term rules out any `γ : ℝ` of either sign; and fixing mode `0` via `main.tex:627` is strictly suboptimal.
   *Downstream results not formalized (depend on refuted Lemma 3)*: **Theorem 1** (`Theorem1`, `main.tex:686-689`, positive convergence claim).

3. **Lemma 4** (`lemma_monotonicity`, `main.tex:660-668`, eqs. 9–10 at `main.tex:648-655`, `arXiv:2409.17985v1`):
   Disproved by `Papers.arxiv_2409_17985.lemma4_disproof_unprojected_and_projected` and `Papers.arxiv_2409_17985.lemma4_universal_disproof` (see `## Formalization Notes`).
   On a concrete semantic hypergame satisfying `StandingAssumptions`, joint feasibility, exact Gaussian delay probability `1`, strictly rational RX improvement `s₀ → s₁`, and optimal TX strategy intact, the misperception function `M_{BA}` is piecewise linear (`3 * |wTrue - θ|`) and differentiable everywhere off `wTrue`; for every step size `η > 0`, there exists `θ₀ ∈ [0, 1] \ {wTrue}` where both unprojected and `[0, 1]`-projected gradient steps strictly increase `M_{BA}`.
   *Downstream results not formalized (depend on refuted Lemma 4)*: **Lemma 5** (`lemma_conv_mis`, `main.tex:678-684`, positive convergence claim) and **Theorem 1** (`Theorem1`, `main.tex:686-689`, positive convergence claim).

4. **Lemma 5** (`lemma_conv_mis`, `main.tex:678-684`, `arXiv:2409.17985v1`):
   Disproved by `Papers.arxiv_2409_17985.lemma5_disproof_unprojected` and `Papers.arxiv_2409_17985.lemma5_disproof_projected` (see `## Formalization Notes`).
   For every step size `η > 0`, starting from initial beliefs `θ₀ ∈ [0, 1]` on the same standing-assumptions, jointly feasible, rational-improvement semantic hypergame, both unprojected and `[0, 1]`-projected swap-learning updates avoid the non-differentiability cusp at every step and enter a permanent period-2 oscillation (`Filter.Tendsto` fails for both the perception iterates and the misperception values).
   *Downstream results not formalized (depend on refuted Lemma 5)*: **Theorem 1** (`Theorem1`, `main.tex:686-689`, positive convergence claim).

5. **Theorem 1** (`Theorem1`, `main.tex:686-689`; duplicate proofs in Appendices B and D, `main.tex:791-794` and `main.tex:822-825`, `arXiv:2409.17985v1`):
   Disproved by `Papers.arxiv_2409_17985.theorem1_disproof_no_lemma2_3_hse_candidate` and `Papers.arxiv_2409_17985.theorem1_disproof_unique_hse_no_lemma2_convergence` (see `## Formalization Notes`).
   Theorem 1 claims convergence of the TX and RX strategies from **Lemma 2** (`eq_Wkj`) and **Lemma 3** (`eq_pi_akj_equi`, `eq_pi_akj_3`) to a local HSE under swap learning. On the 2-TX, 2-RX network `thm1NoLemma2Network2RX` (`StandingAssumptions`, joint feasibility, complete-information hypergame under coupled strategy constraints and the exact Gaussian reasoning-delay probability `(gaussianReal 0 1).real {h | ...}`), `(πl₀, πf₀)` satisfies `IsPerceivedStrategyHSE` and is the unique HSE (`H.IsHSE πl πf ↔ πl = πl₀ ∧ πf = πf₀`), yet no TX strategy `πl` and no multiplier `λ : ℝ` satisfy Lemma 2's closed-form equation `eqWkjRhs` across all RXs at `πf₀` (or at any RX profile with equal drop probabilities), and every Lemma-2 TX strategy at any single RX index `j` and any RX profile has fixed weights `(2 / 3, 1 / 3) ≠ (1, 0)` so no sequence of Lemma-2 strategies can converge to any HSE, while **Lemmas 4–5** refute constant-step swap-learning convergence.

## Module Map

| Module | Source Coverage (`main.tex`, `arXiv:2409.17985v1`) | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2409_17985/Defs.lean` | §§II–III-A (`347–462`), Assumption 1, `assumption_2`, `eq_interventions`, `eq_RX_strategy`, `eq_TX_utility`, `eq_recon_error`, `eq_utility_delay`, `eq_QoTE` | `SemanticNetwork`, `StandingAssumptions`, `linkRate`, `gaussianMinDistortion`, `IsOptimalIntervention`, `IsTxFeasible`, `IsRxFeasible`, `txUtility_eq_linear_add_surprise`, `reconError`, `reasoningDelay`, `rxUtility`, `exampleNetwork_standingAssumptions` |
| `Papers/arxiv_2409_17985/ReasoningDelay.lean` | §III-A (`465–482`), `Lemma1` | `gaussianReal_ge_le_half_exp`, `gaussianReal_abs_ge_le_exp`, `beta1`, `beta2`, `thresholdXkj`, `lemma1_reasoningSuccessProb_le`, `lemma1_reasoningSuccessProb_eq_zero_of_lt`, `exampleNetwork_lemma1_nonvacuous`, `lemma1_nontrivial_tail_witness` |
| `Papers/arxiv_2409_17985/Hypergame.lean` | §§III-B, IV, IV-A.2 (`531–656`), Definition 1, Definition 2 (`HSE`), `eq_HSE_leader`, `eq_HSE_follower`, `eq_misperception_func`, `eq_gradientdescent` | `coupledFeasible`, `SecondLevelHypergame`, `IsLeaderSubjNE`, `IsFollowerSubjNE`, `IsHSE`, `isHSE_iff_bestResponse`, `isHSE_iff_two_stage`, `isCompleteInfo_isHSE_implies_trueNE`, `SemanticPerception`, `semanticHypergame`, `IsPerceivedStrategyHSE`, `exists_inhabited_HSE_semanticHypergame`, `misperceptionBA`, `swapLearningStep`, `projectedSwapLearningStep` |
| `Papers/arxiv_2409_17985/StrategyDisproofs.lean` | §IV-A.1, Apps. A & C (`614–636`, `722`, `730`, `768–789`, `804–820`), `lemma2`, `lemma3` | Standard-Lean-axiom disproofs of Lemma 2 (`lemma2_disproof_*`) and Lemma 3 (`lemma3_disproof_*`) with verified `HasDerivAt` formulas for `thresholdXkj` |
| `Papers/arxiv_2409_17985/ConvergenceDisproofs.lean` | §§IV-A.2–IV-B, Apps. B & D (`648–689`, `791–794`, `822–825`), `lemma_monotonicity`, `lemma_conv_mis`, `Theorem1` | Standard-Lean-axiom disproofs of Lemma 4, Lemma 5, and Theorem 1 (`lemma4_*`, `lemma5_*`, `theorem1_disproof_no_lemma2_3_hse_candidate`, `theorem1_disproof_unique_hse_no_lemma2_convergence`), plus `standingAssumptions_joint_nonvacuity` |
| `Papers/arxiv_2409_17985.lean` | Top-level export | Re-exports all five formalized modules under `Papers.arxiv_2409_17985` |

Sections V (`main.tex:745-757`, numerical simulation plots `RxUtility`, `TxMisperception`, `CommReasoning`) and VI (`main.tex:758-761`, prose conclusion) contain empirical simulation commentary without additional mathematical claims.

## Verification

Verified on the repository root target `Papers.arxiv_2409_17985`:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2409_17985
lake exe axioms --module Papers.arxiv_2409_17985
```
