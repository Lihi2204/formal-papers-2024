# Tackling Prevalent Conditions in Unsupervised Combinatorial Optimization (`arXiv:2405.08424v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of
Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, and Kijung Shin,
*Tackling Prevalent Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum,
Covering, and More* (`arXiv:2405.08424v2`). Each entry cites the exact compiled source location,
points to a machine-checked counterexample in `namespace Papers.arxiv_2405_08424`, and identifies
the corresponding amended theorem proved under standard Lean axioms.

---

### 1. Strict inequality in iterative rounding quality guarantee
- **Source location**: `A02bkgrd.tex`, Appendix B.2, Theorem 4 (lines 38–46).
- **Note**: The conclusion states the strict inequality $f(p_{\mathrm{final}}) < \tilde{f}(p_{\mathrm{init}})$ (whereas the restatement and non-binary extension in `A07theor.tex`, Appendix D.1, lines 123 and 134, correctly use $\leq$). When $p_{\mathrm{init}}$ is already a feasible discrete configuration (or when $f$ is constant on $\mathcal{C}$), equality $f(p_{\mathrm{final}}) = \tilde{f}(p_{\mathrm{init}})$ holds and strict inequality fails.
- **Counterexample**: `Papers.arxiv_2405_08424.not_strict_lt_wang_entrywise_concave` (`Pipeline.lean`).
- **Formalization**: Non-strict inequality $f(p_{\mathrm{final}}) \leq \tilde{f}(p_{\mathrm{init}})$ proved in `wang_entrywise_concave_quality_guarantee` and `wang_entrywise_concave_quality_guarantee_nonbin` (`Pipeline.lean`).

---

### 2. Missing upper-bound and threshold hypotheses in random-sampling guarantees
- **Source location**: `A02bkgrd.tex`, Appendix B.2, Theorem 3 (lines 21–27), and `A07theor.tex`, Appendix D.1, Theorem 7 (lines 91–112).
- **Note**: Both theorems assume only $\beta > \max_{X \in \mathcal{C}} f(X; G)$, $\epsilon > 0$, $t \in (0, 1]$ with $(1 - t)\epsilon < \beta$, and $\tilde{f}(p; G) < \beta$, omitting:
  1. the probabilistic upper-bound condition $\tilde{f}(p) \geq \mathbb{E}_{X \sim p}[f(X)] + \beta \Pr_{X \sim p}[X \notin \mathcal{C}]$;
  2. the condition $\epsilon \leq \beta$ needed in the proof (lines 101–102, which also writes $\mathbb{1}(X \in \mathcal{C})$ in place of $\mathbb{1}(X \notin \mathcal{C})$) so that $f(X) + \beta \mathbb{1}(X \notin \mathcal{C}) < \epsilon$ implies $X \in \mathcal{C}$; and
  3. the Markov threshold $\tilde{f}(p) \leq (1 - t)\epsilon$ (note that $(1 - t)\epsilon < \beta$ goes in the opposite direction of $1 - \beta/\epsilon \geq t$).
  Without $\epsilon \leq \beta$ and $\tilde{f}(p) \leq (1 - t)\epsilon$, the claimed bound $\Pr_{X \sim p}[f(X) < \epsilon \land X \in \mathcal{C}] \geq t$ does not hold even when $\tilde{f}(p) = \mathbb{E}_{X \sim p}[f(X)] + \beta \Pr_{X \sim p}[X \notin \mathcal{C}]$.
- **Counterexamples**: `Papers.arxiv_2405_08424.egn_orig_counterexample_binary` and `egn_orig_counterexample_nonbin` (`Pipeline.lean`).
- **Formalization**: Sharp Markov-inequality guarantees assuming $\tilde{f}(p) \geq \mathbb{E}_{X \sim p}[f(X)] + \beta \Pr_{X \sim p}[X \notin \mathcal{C}]$, $\epsilon \leq \beta$, and $\tilde{f}(p) \leq (1 - t)\epsilon$ (yielding $\Pr_{X \sim p}[f(X) < \epsilon \land X \in \mathcal{C}] \geq t$) proved in `egn_quality_guarantee` and `egn_quality_guarantee_nonbin` (`Pipeline.lean`).

---

### 3. Omitted all-unselected boundary term in Lemma 5
- **Source location**: `040anlys.tex`, Section 4.2, Lemma 5 (lines 270–284, second displayed equation on lines 279–280).
- **Note**: For setting $p_{v_j} \gets 1$ in $\tilde{f}_{\mathrm{ms}}(p; i, h)$, the formula states $\Delta \tilde{f}_{\mathrm{ms}}(v_j, 1, p; i, h) = \sum_{j' > j} q_{j'} (d_j - d_{j'})$. Because $\hat{f}_{\mathrm{ms}}(\emptyset; i, h) = 0$, setting $X_{v_j} = 1$ also changes the empty-selection event ($V_X = \emptyset$, probability $\prod_{k=1}^n (1 - p_{v_k})$) from value $0$ to $d_j$. On $n = 2$, $j = 0$, $p = (1/2, 1/2)$, $d = (10, 20)$, the true increment is $0$ whereas the literal formula yields $-5/2$.
- **Counterexample**: `Papers.arxiv_2405_08424.minWrtSubsetIncreOne_literal_counterexample` (`Conditions.lean`).
- **Formalization**: Exact identity $\Delta \tilde{f}_{\mathrm{ms}}(v_j, 1, p; i, h) = \sum_{j' > j} q_{j'} (d_j - d_{j'}) + \left(\prod_{k=1}^n (1 - p_{v_k})\right) d_j$ proved in `minWrtSubsetIncreOne_eq` (`Conditions.lean`).

---

### 4. Reversed set-emptiness relation in Lemma 7
- **Source location**: `040anlys.tex`, Section 4.3, line 307 and Lemma 7 (lines 309–312).
- **Note**: Both line 307 and Lemma 7 write $\Pr_{X \sim p}[\{v_X \in V_X : (v_X, i) \in E\} \neq \emptyset] = \prod_{v : (v, i) \in E} (1 - p_v)$. The right-hand side is the probability that no neighbor of $i$ is selected (i.e., $\{v_X \in V_X : (v_X, i) \in E\} = \emptyset$, the uncovered event $X \notin \mathcal{C}$), whereas the covered probability ($\neq \emptyset$) equals $1 - \prod_{v : (v, i) \in E} (1 - p_v)$.
- **Counterexample**: `Papers.arxiv_2405_08424.coverObj_literal_counterexample` (`Conditions.lean`).
- **Formalization**: Uncovered expectation identity `coverProbObj_eq_bernoulliExp` and covered-event identity `bernoulliEventProb_covered_eq` (`Conditions.lean`).

---

### 5. Reversed factor sign in zero-update incremental difference of Lemma 8
- **Source location**: `040anlys.tex`, Section 4.3, Lemma 8 (lines 316–330, first displayed equation on line 325).
- **Note**: For $(i, j) \in E$, the first equation states $\Delta \tilde{f}_{\mathrm{cv}}(j, 0, p; i) = p_j \prod_{v \in N_i, v \neq j} (p_v - 1)$. Whenever $|N_i \setminus \{j\}|$ is odd, $\prod_{v \in N_i \setminus \{j\}} (p_v - 1)$ has the opposite sign to the true non-negative increment $p_j \prod_{v \in N_i \setminus \{j\}} (1 - p_v)$.
- **Counterexample**: `Papers.arxiv_2405_08424.coverIncre_literal_counterexample` (`Conditions.lean`).
- **Formalization**: Exact identity $\Delta \tilde{f}_{\mathrm{cv}}(j, 0, p; i) = p_j \prod_{v \in N_i \setminus \{j\}} (1 - p_v)$ proved in `coverIncreZero_eq` (`Conditions.lean`).

---

### 6. Sign discrepancy in zero-update incremental difference for Robust $k$-Clique
- **Source location**: `A04prblm.tex`, Appendix E.1 (Robust $k$-Clique), lines 37–38.
- **Note**: For $\tilde{f}_1(p) = -\sum_{(u, v) \in E} p_u p_v \log P_{uv}$, setting $p_i \gets 0$ changes $\tilde{f}_1$ by $\tilde{f}_1(\mathrm{der}(i, 0; p)) - \tilde{f}_1(p) = +p_i \sum_{v : (i, v) \in E} p_v \log P_{iv}$, whereas lines 37–38 print $-p_i \sum_{v : (i, v) \in E} p_v \log P_{iv}$.
- **Counterexample**: `Papers.arxiv_2405_08424.rqLogIncreZero_literal_counterexample` (`MoreProblems.lean`).
- **Formalization**: Exact identity `rqLogIncreZero_eq` (`MoreProblems.lean`).

---

### 7. Four formula discrepancies in Robust Dominating Set
- **Source location**: `A04prblm.tex`, Appendix E.2 (Robust Dominating Set), lines 61–85.
- **Note**:
  1. **Self-loop collapse (lines 62, 69)**: Adding self-loops $(i, i)$ with $P_{ii} = 1$ inside the neighborhood product $\sum_{i \in V \setminus V_X} \prod_{v \in N_i \cup \{i\}} (1 - P_{iv})$ multiplies every term by $1 - P_{ii} = 0$, collapsing the sum to $0$ even when $V_X = \emptyset$ (`rdsSelfLoop_collapse_counterexample`).
  2. **Omitted $v \in V_X$ filter and $P < 1$ non-tightness (lines 66, 69)**: Omitting the selection restriction $v \in V_X$ in $\sum_{i \in V \setminus V_X} \prod_{v \in N_i} (1 - P_{iv})$ can drop below $1$ on an infeasible configuration (on $K_2$ with $P \equiv 3/4$ and $V_X = \emptyset$, the literal sum is $1/2 < 1$), and even after restoring $v \in V_X$, the expected uncovered count is strictly positive on valid dominating sets when $P_{uv} < 1$, so deterministic domination feasibility requires either $P \equiv 1$ or an explicit deterministic domination penalty (`rdsLiteral_not_ge_indicator_counterexample`).
  3. **Omitted $p_v$ factor in expectation (lines 71–74)**: $\mathbb{E}_{X \sim p}[\hat{f}_2(X)] = \sum_{i \in V} (1 - p_i) \prod_{v \in N_G(i)} (1 - p_v P_{iv})$, whereas lines 72–74 omit $p_v$ inside the product (`rdsLiteral_exp_counterexample`).
  4. **Sign and missing neighbor-sensitivity terms in zero-update ID (lines 84–85)**: Setting $p_i \gets 0$ increases $(1 - p_i)$ by $+p_i$ and also increases $(1 - p_i P_{wi})$ in each neighbor $w \in N_G(i)$'s product, giving a counterexample to $-p_i \prod_{v \in N_i} (1 - P_{iv})$ (`rdsLiteral_increZero_counterexample`).
- **Counterexamples**: `rdsSelfLoop_collapse_counterexample`, `rdsLiteral_not_ge_indicator_counterexample`, `rdsLiteral_exp_counterexample`, and `rdsLiteral_increZero_counterexample` (`DominatingSetProblems.lean`).
- **Formalization**: Repaired discrete expected uncovered count `rdsDiscreteUncoveredObj`, tight upper bound for $P \equiv 1$ (`rdsDiscreteUncoveredObj_tightUB_of_prob_one`), exact expectation `rdsUncoveredProbObj_eq_bernoulliExp`, exact incremental differences `rdsUncoveredIncreZero_eq` and `rdsUncoveredIncreOne_eq`, deterministic-edge minimizer preservation `rdsProbObj_min_eq_feasible_min_of_prob_one`, and full general-$P$ penalized objective `rdsFullProbObj` with minimizer preservation `rdsFullProbObj_min_eq_feasible_min` (`DominatingSetProblems.lean`).

---

### 8. Non-emptiness term in Clique Cover objective breaks tight upper bound
- **Source location**: `A04prblm.tex`, Appendix E.3 (Clique Cover), lines 109–121.
- **Note**: Applying the union bound $\Pr[\text{not empty} \land \text{not a clique}] \leq \Pr[\text{not empty}] + \Pr[\text{not a clique}]$ yields $\tilde{f}_{\mathrm{CC}}(p) = \sum_{r=0}^{c-1} \left(1 - \prod_{i \in V}(1 - p_{ir}) + \tilde{f}_{\mathrm{cq}}(p_{\cdot, r})\right)$. Because every nonempty group contributes $+1$ even when it is a valid clique, the discrete objective $\hat{f}_{\mathrm{CC}}(X)$ evaluates to the number of nonempty groups on any feasible clique cover (at least $1$ whenever $V \neq \emptyset$) rather than $0$, so it is not a tight upper bound of $\mathbb{1}[X \notin \mathcal{C}_{\mathrm{CC}}]$: it strictly penalizes valid multi-clique covers relative to fewer-group covers (e.g., $\hat{f}_{\mathrm{CC}}(X_1) = 1 < 3 = \hat{f}_{\mathrm{CC}}(X_3)$ on $K_3$ with $c = 3$), ties an infeasible 1-group assignment with one missing edge at value $2$ against a valid 2-clique cover, and strictly prefers it over a valid 3-clique cover of value $3$.
- **Counterexamples**: `Papers.arxiv_2405_08424.not_isTightUB_cliqueCoverObj_of_nonempty` and `cliqueCover_literal_nonempty_minimizer_counterexample` (`CliqueCoverProblems.lean`).
- **Formalization**: Dropping the redundant non-emptiness term gives `cliqueCoverViolationObj` and `cliqueCoverPureProbObj`, which is a tight upper bound of $\mathbb{1}[X \notin \mathcal{C}_{\mathrm{CC}}]$ (`cliqueCoverViolationObj_tightUB`) and preserves feasible clique covers as exact minimizers (`cliqueCoverPureProbObj_min_eq_feasible_min`, `CliqueCoverProblems.lean`); the exact expectation and incremental difference of the literal objective are also formalized (`cliqueCoverProbObj_eq_catExp`, `cliqueCoverIncre_eq`).

---

### 9. Self-choice and non-neighbor weights in Minimum Spanning Tree parent-weight objective
- **Source location**: `A04prblm.tex`, Appendix E.4 (Minimum Spanning Tree, condition (c2)), lines 167–174.
- **Note**: Evaluating $\tilde{f}_2(p) = \sum_{i \in V} \sum_{\ell = 1}^{c - 1} p_{i\ell} \tilde{f}_{\mathrm{ms}}(p_{\cdot, \ell - 1}; i, W)$ directly on the unprojected column $p_{\cdot, \ell - 1}$ and raw weight matrix $W$ ignores that conditioning on $X_i = \ell > 0$ implies $X_i \neq \ell - 1$ (so node $i$ has probability $0$ of belonging to layer $\ell - 1$) and that only edges in $E$ are valid parent connections. On $K_2$ with $c = 2$, unit edge weights $W(0, 1) = W(1, 0) = 1$, zero diagonal $W(0, 0) = W(1, 1) = 0$, and $p \equiv 1/2$, the unprojected formula yields $1/4$ because of the self-term $W(i, i) = 0$, whereas the true conditional expectation is $1/2$.
- **Counterexample**: `Papers.arxiv_2405_08424.mst_literal_f2_counterexample` (`TreeCoverProblems.lean`).
- **Formalization**: Effective neighbor weight `mstEffectiveWeight` (assigning a strict upper penalty to non-adjacent pairs) together with coordinate projection `Function.update (fun v ↦ p v (prevLayer ℓ hℓ)) i 0` in `mstWeightProbObj`, establishing the exact expectation identity `mstWeightProbObj_eq_catExp`, exact incremental differences `mstWeightIncre_eq`, and full minimizer preservation `mstProbObj_min_eq_feasible_min` (`TreeCoverProblems.lean`).

## Source & Attribution

- **Title**: *Tackling Prevalent Conditions in Unsupervised Combinatorial Optimization: Cardinality, Minimum, Covering, and More*
- **Author(s)**: Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, Kijung Shin
- **Copyright**: Copyright © 2024 Fanchen Bu, Hyeonsoo Jo, Soo Yong Lee, Sungsoo Ahn, Kijung Shin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.08424 (`arXiv:2405.08424v2`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the mathematical theory, condition derivations,
incremental difference formulas, and combinatorial optimization applications in `arXiv:2405.08424v2`
(published at ICML 2024). All declarations reside strictly inside `namespace Papers.arxiv_2405_08424`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
additional axioms and zero `sorry`s.

The formalization builds on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- `SimpleGraph`, `IsClique`, `IsIndepSet`, `IsAcyclic`, `IsTree` (`Mathlib.Combinatorics.SimpleGraph`)
- `SimpleGraph.IsDominatingSet` (`PaperLib.Combinatorics.Domination.Basic`)
- `evalReal` and `mobiusCoeff` (`PaperLib.Optimization.PseudoBoolean.Basic`)
- `poissonBinomialWeight` (`TauCeti.Probability.Distributions.PoissonBinomial.Basic`)
- `ProbabilityTheory.poissonBinomialElemPoly` (`PaperLib.Probability.Distributions.PoissonBinomialCond`)

## Scope

All mathematical definitions, theorems, lemmas, proofs, and problem formulations in Sections 2–5
and Appendices A–E of `arXiv:2405.08424v2` are formalized. Empirical benchmarks, plots, timing
tables, and training discussions in Section 6, Appendix F, and Appendix G are experimental rather
than mathematical theorems and are outside the theorem scope. Where the source preprint contains
verbatim formula or statement discrepancies (9 items across Appendices B, D, E and Section 4),
this formalization commits machine-checked counterexamples refuting the literal source statements
alongside proofs of the sharp amended results; see `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2405_08424.lean`](Papers/arxiv_2405_08424/) | Umbrella export | Re-exports all 9 leaf modules below |
| [`Defs.lean`](Papers/arxiv_2405_08424/Defs.lean) | §§2, 3, App. D.1 | `chosenSet`, `bernoulliProb`, `bernoulliExp`, `bernoulliEventProb`, `localDer`, `IsEntrywiseConcave`, `GreedyDerStep`, `isRowStochastic`, `catProb`, `catExp`, `localDerNonbin`, `IsEntrywiseConcaveNonbin`, `GreedyDerStepNonbin`, `IsTightUB` |
| [`Pipeline.lean`](Papers/arxiv_2405_08424/Pipeline.lean) | §§3.1–3.2, App. A, B.2, D.1 | `differentiable_bernoulliExp`, `isEntrywiseConcave_bernoulliExp`, `penalizedProbObj_min_eq_feasible_min`, `exists_greedyDer_reach_discrete_localMin`, non-binary counterparts (`differentiable_catExp`, `isEntrywiseConcaveNonbin_catExp`, `exists_greedyDerNonbin_reach_discrete_localMin`), `wang_entrywise_concave_quality_guarantee`, `wang_entrywise_concave_quality_guarantee_nonbin`, `egn_quality_guarantee`, `egn_quality_guarantee_nonbin` |
| [`Conditions.lean`](Papers/arxiv_2405_08424/Conditions.lean) | §§4.1–4.4, App. A, B.3, C.1 | Cardinality (`cardTightUB`, `cardProbObj_eq_bernoulliExp`, `cardIncreZero_eq`, `cardIncreOne_eq`, `poissonBinomialElemPoly_dft`, `poissonBinomialElemPoly_dft_re`), minimum w.r.t. subset (`minWrtSubset_tightUB`, `minWrtSubsetProbObj_eq_bernoulliExp`, `minWrtSubsetIncreZero_eq`, `minWrtSubsetIncreOne_eq`), covering (`cover_tightUB`, `coverProbObj_eq_bernoulliExp`, `coverIncreZero_eq`, `coverIncreOne_eq`, `max_zero_one_sub_sum_le_prod_one_sub`), cliques (`clique_tightUB`, `cliqueProbObj_eq_bernoulliExp`, `cliqueIncreZero_eq`, `cliqueIncreOne_eq`) |
| [`Problems.lean`](Papers/arxiv_2405_08424/Problems.lean) | §§5.1–5.2 | Facility location (`facilityLocationProbObj_min_eq_feasible_min`, `exists_greedyDer_facilityLocation`, `facilityLocationIncreZero_eq`, `facilityLocationIncreOne_eq`, `facilityLocation_nondegenerate_witness`) and maximum coverage (`maxCover_argmax_iff_uncovered_argmin`, `maxCoverProbObj_min_eq_feasible_min`, `exists_greedyDer_maxCover`, `maxCoverIncreZero_eq`, `maxCoverIncreOne_eq`, `maxCover_nondegenerate_witness`) |
| [`RobustColoring.lean`](Papers/arxiv_2405_08424/RobustColoring.lean) | §5.3, App. A | `rcHardTightUB`, `rcSoftTightUB`, `rcHardProbObj_eq_catExp`, `rcSoftProbObj_eq_catExp`, `rcHardIncre_eq`, `rcSoftIncre_eq`, `rcProbObj_min_eq_feasible_min`, `exists_greedyDerNonbin_rc`, `robustColoring_nondegenerate_witness` |
| [`MoreProblems.lean`](Papers/arxiv_2405_08424/MoreProblems.lean) | App. E.1 | Robust $k$-clique (`rqLogProbObj_eq_bernoulliExp`, `rqLogIncreOne_eq`, `rqLogIncreZero_eq`, `rqProbObj_min_eq_feasible_min`, `exists_greedyDer_rq`, `rq_nondegenerate_witness`) |
| [`DominatingSetProblems.lean`](Papers/arxiv_2405_08424/DominatingSetProblems.lean) | App. E.2 | Robust dominating set on `SimpleGraph.IsDominatingSet` (`rdsDiscreteUncoveredObj_tightUB_of_prob_one`, `rdsUncoveredProbObj_eq_bernoulliExp`, `rdsUncoveredIncreZero_eq`, `rdsUncoveredIncreOne_eq`, `rdsProbObj_min_eq_feasible_min_of_prob_one`, `rdsFullProbObj_min_eq_feasible_min`, `exists_greedyDer_rdsFull`, `rds_nondegenerate_witness`) |
| [`CliqueCoverProblems.lean`](Papers/arxiv_2405_08424/CliqueCoverProblems.lean) | App. E.3, E.5, B.3 | Clique cover (`isIndepSet_iff_isClique_compl`, `cliqueCoverViolationObj_tightUB`, `cliqueCoverPureProbObj_min_eq_feasible_min`, `cliqueCoverPureIncre_eq`, `cliqueCoverProbObj_eq_catExp`, `cliqueCoverIncre_eq`, `cliqueCover_nondegenerate_witness`), cycles/TSP (`tspPositionObj_tightUB`, `tspPositionProbObj_min_eq_feasible_min`, `tspPosition_nondegenerate_witness`), and iterative re-scaling counterexample (`cardNN_rescale_counterexample`) |
| [`TreeCoverProblems.lean`](Papers/arxiv_2405_08424/TreeCoverProblems.lean) | App. E.4, E.5 | Minimum spanning tree layered formulation (`mstLayerViolationCount_tightUB`, `mstLayerProbObj_eq_catExp`, `mstLayerProbObj_eq_sub_form`, `mstLayerIncre_eq`, `mstParentGraph_le`, `mstParentGraph_isAcyclic`, `mstParentGraph_sum_weights`, `mstParentGraph_isTree_of_unique_root`, `mstWeightProbObj_eq_catExp`, `mstWeightIncre_eq`, `mstProbObj_min_eq_feasible_min`, `exists_greedyDerNonbin_mst`, `mst_nondegenerate_witness`) |

## Verification

Build and check under Lean 4 (`v4.36.0`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2405_08424
lake exe axioms --module Papers.arxiv_2405_08424
```
