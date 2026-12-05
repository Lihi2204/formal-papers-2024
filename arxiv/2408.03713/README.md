# Mixed Hegselmann-Krause Dynamics on Infinite Graphs (`arXiv:2408.03713v1`)

Lean 4 formalization of Hsin-Lun Li, *Mixed Hegselmann-Krause Dynamics on infinite graphs* (`arXiv:2408.03713v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Hsin-Lun Li, *Mixed Hegselmann-Krause Dynamics on infinite graphs* (`main.tex`, `arXiv:2408.03713v1`), together with compiling counterexamples to the literal unconditioned statements and sharp amended theorems under standard Lean axioms.

### 1. Pair-Interaction Selection Graph Notation (`main.tex`, line 82)

- **Source statement**: In Section 1 (`main.tex`, line 82), the random update graph $U_t$ for pair interaction is written both as
  $$U_t = \{(i, j) \in (\mathbb{Z}^+)^2 : i \neq j \text{ and } (\alpha_i(t) < 1 \text{ or } \alpha_j(t) < 1)\}$$
  and as having support $S \subset \{\text{all matchings in } (\mathbb{Z}^+)^2\}$.
- **Note**: Whenever at least one vertex $i$ satisfies $\alpha_i(t) < 1$, the set-builder graph above joins $i$ to every vertex $j \neq i$ (for instance, connecting vertex $1$ simultaneously to $2$ and $3$), so it is not a matching and does not produce pairwise interactions.
- **Counterexample & formalization**: `Papers.arxiv_2408_03713.not_isEdgeMatching_activePairGraph_pnat` (`Papers/arxiv_2408_03713/Model.lean`) proves that whenever $\alpha_1 < 1$, the set-builder graph on $\mathbb{N}^+$ fails `IsEdgeMatching`. Following lines 79–80, 82, 94, and 101 of `main.tex`, pair-interaction selections are formalized as graphs $U_t$ satisfying `IsEdgeMatching (U t)` with update social graph $U_t \sqcap G$.

### 2. One-Dimensional Path Asymptotic Stability (Theorem 1; `main.tex`, lines 103–105 & 224–238)

- **Source statement**: Theorem 1 states that on the one-sided path $G$ with edges $(i, i+1)$ ($i \ge 1$) in $\mathbb{R}$ under group interaction, if $G \cap \mathscr{G}(s) = G$ at some time $s$ with $(x_i(s))_{i \ge 1}$ nonincreasing and $(\Delta x_i(s))_{i \ge 1}$ nondecreasing, then $x_i(t)$ is asymptotically stable for all $i \ge 1$. Its proof (lines 228–231) also asserts that $(x_i(t))_{t \ge s}$ is nondecreasing for all $i > 1$ and bounded below by $x_2(s)$.
- **Discrepancies**:
  1. **Unbounded initial opinions**: If $(x_i(s))_{i \ge 1}$ is not bounded below, opinions need not converge to any finite limit. For $x_i(0) = -i$, $\varepsilon = 1$, and $\alpha_i(t) = 0$, every literal hypothesis holds ($G \cap \mathscr{G}(0) = G$, $x(0)$ is nonincreasing, and $\Delta x_i(0) = -1$ is constant hence nondecreasing), yet $x_i(t) \le -i$ for all $t$ and $x_1(t) \to -\infty$.
  2. **Non-vanishing update weights for common-limit consensus**: While an agent with $\alpha_i(t) = 1$ for all $t$ trivially converges individually (remaining fixed at $x_i(s)$), common-limit consensus ($x_1(t) - x_2(t) \to 0$) fails if stubbornness is not bounded away from $1$ (for example, if $\alpha_1(t) = 1$ for all $t$ or $\alpha_i(t) = 1$ for $i \ge 2$, then $x_1(t)$ can remain strictly above $x_2(t)$). Bounding $\alpha_i(t) \le 1 - \delta_i < 1$ ensures that all agents converge to the common limit $c = \inf_{t \ge s} x_1(t)$.
  3. **Non-monotonicity in time for $i > 1$**: Even for the paper's benchmark $x_i(0) = 1/i$, $\varepsilon = 1/2$, $\alpha_i(t) = 0$ (lines 233–238), $(x_2(t))_{t \ge 0}$ is not monotone in $t$: $x_2(0) = 1/2$, $x_2(1) = 11/18$, and $x_2(2) = 31/54 < 11/18$.
- **Counterexamples & amended theorem** (`Papers/arxiv_2408_03713/PathStability.lean`):
  - `not_tendsto_mixedHKTrajectory_pnatPathGraph_neg_nat` proves that $x_i(0) = -i$, $\varepsilon = 1$, $\alpha_i(t) = 0$ satisfies all literal hypotheses of Theorem 1 while $x_1(t)$ has no finite limit.
  - `mixedHKTrajectory_oneDivPNat_two_lt` verifies $x_2(2) = 31/54 < 11/18 = x_2(1)$ on the $x_i(0) = 1/i$ trajectory.
  - `tendsto_mixedHKTrajectory_pnatPathGraph_of_antitone_bddBelow` establishes the sharp amended theorem: assuming `Antitone (x s)`, `BddBelow (Set.range (x s))`, $G \cap \mathscr{G}(s) = G$, $\alpha_i(t) \in [0, 1]$, and $\forall i,\ \exists \delta > 0,\ \forall t \ge s,\ \alpha_i(t) \le 1 - \delta$ (without even requiring $(\Delta x_i(s))_{i \ge 1}$ to be nondecreasing), every $x_i(t)$ converges as $t \to \infty$ to $c = \inf_{t \ge s} x_1(t)$.

### 3. Countable Quadratic Energy Decay and Vanishing Step Differences (Lemmas 9 & 10; `main.tex`, lines 208–222)

- **Source statement**: Lemma 9 asserts that in any system of countable individuals there exists a nonnegative nonincreasing sequence $Z_t$ satisfying $Z_t \ge Z_{t+1} + 4 \sum_{i \ge 1} \|x_i(t) - x_i(t+1)\|^2$, and Lemma 10 deduces $x_i(t) - x_i(t+1) \to 0$ as $t \to \infty$ without any finite-energy or summability assumption on $x(0)$.
- **Note**: Without a finite initial $\ell^2$-energy assumption, the spatial series $\sum_{i \ge 1} \|x_i(t) - x_i(t+1)\|^2$ can diverge to $+\infty$ at every time $t$, so no finite real sequence $Z_t$ exists. Specifically, for $x_i(0) = (-1)^i$, $\varepsilon = 2$, and $\alpha_i(t) = 0$ under group interaction on either the bi-infinite path $\mathbb{Z}$ or the one-sided path $\mathbb{N}^+$, $\|x_i(0) - x_i(1)\|^2 = 16/9$ for all $i \in \mathbb{Z}$ (and all $i \ge 2$ in $\mathbb{N}^+$).
- **Counterexamples & amended theorems** (`Papers/arxiv_2408_03713/EnergyConsensus.lean` and `Papers/arxiv_2408_03713/PathStability.lean`):
  - `not_summable_norm_sub_succ_intPathGraph_alt`, `not_exists_real_lyapunov_intPathGraph_alt` (`EnergyConsensus.lean`), and `not_exists_real_lyapunov_pnatPathGraph_alt` (`PathStability.lean`) prove that $\sum_i \|x_i(t) - x_i(t+1)\|^2$ diverges and no finite real Lyapunov sequence $Z_t$ exists.
  - `countablePairEnergy_lyapunov` and `tendsto_mixedHKTrajectory_sub_succ_pair` prove quadratic energy dissipation and $x_i(t) - x_i(t+1) \to 0$ under pair interaction whenever $\sum_i \|x_i(0) - c\|^2 < \infty$ for some $c \in E$; `countableGroupEnergy_lyapunov` and `tendsto_mixedHKTrajectory_sub_succ_group` establish the corresponding results under group interaction whenever $\sum_{(i,j)} \mathrm{groupEdgeEnergy}(G, \varepsilon, x_0)(i, j) < \infty$.

### 4. Pair-Interaction Consensus Hypotheses (Theorem 3; `main.tex`, lines 113–115 & 243–245)

- **Source statement**: Theorem 3 states that under pair interaction on a connected social graph $G$, if all interacting pairs approach each other equally at their rate, $\bigcup_{a \in S} a \supset E$, and $\sup_{t \ge 0} \sup\{\alpha_i(t) : i \ge 1,\, \alpha_i(t) < 1\} < 1$, then $\|x_i(t) - x_j(t)\| \to 0$ as $t \to \infty$ for all $i, j \ge 1$.
- **Discrepancies**:
  1. **Confidence-threshold interaction condition**: In line 244, the proof uses $x_i(s_k + 1) - x_i(s_k) = \mu(s_k)(x_j(s_k) - x_i(s_k))$, which holds only when $\|x_i(s_k) - x_j(s_k)\| \le \varepsilon$. If $\|x_i(0) - x_j(0)\| > \varepsilon$ for all $(i, j) \in E$, no interactions ever occur and $x_i(t) = x_i(0)$ for all $t$. Assuming initial $\varepsilon$-triviality (`IsHKDeltaTrivial ε x₀`, as in line 106) guarantees $\|x_i(t) - x_j(t)\| \le \varepsilon$ for all $t \ge 0$.
  2. **Finite initial $\ell^2$ energy & stochastic regularity**: As in Item 3, applying Lemma 10 requires finite initial $\ell^2$ energy ($\exists c,\ \sum_i \|x_i(0) - c\|^2 < \infty$). Furthermore, upgrading subsequential edge convergence along active times $(s_k)$ to full convergence $t \to \infty$ requires either uniform boundedness of inter-selection gaps along every edge (`tendsto_norm_sub_mixedHKTrajectory_pair_of_connected`) or the i.i.d. / adapted measurability and independence assumptions used in the Borel–Cantelli argument (`ae_tendsto_norm_sub_mixedHKTrajectory_pair_of_iIndep`).
- **Formalization** (`Papers/arxiv_2408_03713/PairConsensus.lean`):
  - `tendsto_subseq_norm_sub_mixedHKTrajectory_pair_of_frequently` formalizes subsequential edge consensus along infinitely many active selections.
  - `tendsto_norm_sub_mixedHKTrajectory_pair_of_connected` formalizes deterministic pathwise consensus under uniformly bounded edge-selection windows.
  - `ae_frequently_edge_and_subseq_tendsto_norm_sub_pair` and `ae_tendsto_norm_sub_mixedHKTrajectory_pair_of_iIndep` formalize almost-sure edge recurrence via the second Borel–Cantelli lemma and almost-sure full consensus on countable locally finite connected graphs.

## Source & Attribution

- **Title**: *Mixed Hegselmann-Krause Dynamics on infinite graphs*
- **Author(s)**: Hsin-Lun Li
- **Copyright**: Copyright © 2024 Hsin-Lun Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03713 (`arXiv:2408.03713v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, reductions, counterexamples, and theorems in this formalization live inside `namespace Papers.arxiv_2408_03713` and rely strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every compiled result in `main.tex` (`arXiv:2408.03713v1`) is formalized. Where a literal statement in `arXiv:2408.03713v1` omits necessary hypotheses (such as lower-boundedness and non-vanishing update rates in 1D path stability, finite initial $\ell^2$ energy in countable Lyapunov decay, or initial $\varepsilon$-triviality in pair-interaction consensus), the formalization proves explicit compiling counterexamples to the unconditioned statement alongside sharp amended theorems; see `## Formalization Notes` for full details.

## Module Structure

- [`Papers/arxiv_2408_03713.lean`](Papers/arxiv_2408_03713/): Root umbrella module importing all six formalization modules.
- [`Papers/arxiv_2408_03713/Model.lean`](Papers/arxiv_2408_03713/Model.lean): Opinion graphs (`hkOpinionGraph`), profile graphs (`hkProfileGraph`), $\delta$-triviality (`IsHKDeltaTrivial`), closed social and update neighborhoods (`closedSocialNeighbors`, `hkUpdateNeighbors`), edge matchings (`IsEdgeMatching` and `not_isEdgeMatching_activePairGraph_pnat`), deterministic updates and trajectories (`mixedHKStep`, `mixedHKTrajectory`), reductions to synchronous HK (`mixedHKStep_synchronous`), asynchronous HK (`mixedHKStep_asynchronous`), and Deffuant (`mixedHKStep_deffuant`), and convex-hull invariance (`mixedHKTrajectory_apply_mem_convexHull`).
- [`Papers/arxiv_2408_03713/DeltaTriviality.lean`](Papers/arxiv_2408_03713/DeltaTriviality.lean): Zero-sum positive/negative weight matching (`exists_nonneg_weights_finset_sum_smul_sub_of_sum_eq_zero`), preservation of $\delta$-triviality (`IsHKDeltaTrivial.mixedHKStep`, `IsHKDeltaTrivial.mixedHKTrajectory`, `hkProfileGraph_mixedHKTrajectory_eq_of_isHKDeltaTrivial`), and the stationary non-consensus benchmark on the bi-infinite integer line (`intPathGraph`, `mixedHKTrajectory_intPathGraph_intCast`).
- [`Papers/arxiv_2408_03713/PathStability.lean`](Papers/arxiv_2408_03713/PathStability.lean): One-sided infinite path `pnatPathGraph` on $\mathbb{N}^+$, exact algebraic edge-difference expansions (`mixedHKStep_pnatPathGraph_one_sub_two`, `mixedHKStep_pnatPathGraph_succ_sub`), path-profile preservation (`hkProfileGraph_mixedHKStep_pnatPathGraph`), order preservation (`monotone_mixedHKStep_pnatPathGraph`, `antitone_mixedHKTrajectory_pnatPathGraph`), the $x_i(0) = -i$ divergence counterexample (`not_tendsto_mixedHKTrajectory_pnatPathGraph_neg_nat`), the repaired 1D asymptotic stability theorem (`tendsto_mixedHKTrajectory_pnatPathGraph_of_antitone_bddBelow`), the $x_i(0) = 1/i$ benchmark (`tendsto_mixedHKTrajectory_pnatPathGraph_oneDivPNat`, `mixedHKTrajectory_oneDivPNat_two_lt`), and the one-sided path countable Lyapunov counterexample (`not_exists_real_lyapunov_pnatPathGraph_alt`).
- [`Papers/arxiv_2408_03713/RegularConsensus.lean`](Papers/arxiv_2408_03713/RegularConsensus.lean): Common closed neighborhoods (`commonClosedNeighbors`), edge-wise opinion spread (`edgeOpinionSpread`), one-step profile preservation and contraction on $(r - 1)$-regular locally finite graphs (`hkProfileGraph_mixedHKStep_regular`, `edgeOpinionSpread_mixedHKStep_regular_le`), and asymptotic consensus along group-interaction trajectories (`tendsto_edgeOpinionSpread_mixedHKTrajectory_regular`, `tendsto_norm_sub_mixedHKTrajectory_regular_of_connected`).
- [`Papers/arxiv_2408_03713/EnergyConsensus.lean`](Papers/arxiv_2408_03713/EnergyConsensus.lean): Finite-graph quadratic energies (`finitePairEnergy`, `finiteGroupEnergy`) and dissipation bounds (`finitePairEnergy_sub_step_ge`, `finiteGroupEnergy_sub_step_ge`), bi-infinite path counterexamples to unconditioned countable Lyapunov decay (`not_summable_norm_sub_succ_intPathGraph_alt`, `not_exists_real_lyapunov_intPathGraph_alt`), and repaired $\ell^2$-summable energy decay and vanishing increments (`countablePairEnergy_lyapunov`, `tendsto_mixedHKTrajectory_sub_succ_pair`, `countableGroupEnergy_lyapunov`, `tendsto_mixedHKTrajectory_sub_succ_group`).
- [`Papers/arxiv_2408_03713/PairConsensus.lean`](Papers/arxiv_2408_03713/PairConsensus.lean): Subsequential edge consensus (`tendsto_subseq_norm_sub_mixedHKTrajectory_pair_of_frequently`), deterministic pathwise consensus under bounded inter-selection windows (`tendsto_norm_sub_mixedHKTrajectory_pair_of_connected`), and Borel–Cantelli almost-sure consensus on countable locally finite connected graphs (`ae_frequently_edge_and_subseq_tendsto_norm_sub_pair`, `ae_tendsto_norm_sub_mixedHKTrajectory_pair_of_iIndep`).

## Source Correspondence

| Source Result (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Mixed HK model & reductions (equation (1), lines 77–95) | `mixedHKStep`, `mixedHKTrajectory`, `mixedHKStep_synchronous`, `mixedHKStep_asynchronous`, `mixedHKStep_deffuant` |
| Integer-line stationary non-consensus example (line 96) | `intPathGraph`, `mixedHKTrajectory_intPathGraph_intCast` |
| Theorem 1 (lines 103–105, 224–238) | `not_tendsto_mixedHKTrajectory_pnatPathGraph_neg_nat`, `tendsto_mixedHKTrajectory_pnatPathGraph_of_antitone_bddBelow`, `tendsto_mixedHKTrajectory_pnatPathGraph_oneDivPNat` |
| Theorem 2 (lines 108–111, 239–241) | `tendsto_edgeOpinionSpread_mixedHKTrajectory_regular`, `tendsto_norm_sub_mixedHKTrajectory_regular_of_connected` |
| Theorem 3 (lines 113–115, 243–245) | `tendsto_subseq_norm_sub_mixedHKTrajectory_pair_of_frequently`, `tendsto_norm_sub_mixedHKTrajectory_pair_of_connected`, `ae_tendsto_norm_sub_mixedHKTrajectory_pair_of_iIndep` |
| Lemma 4 & $\delta$-triviality (lines 106, 118–124) | `exists_nonneg_weights_finset_sum_smul_sub_of_sum_eq_zero`, `exists_nonneg_weights_euclidean_sum_smul_sub_of_sum_eq_zero`, `IsHKDeltaTrivial.mixedHKStep`, `IsHKDeltaTrivial.mixedHKTrajectory` |
| Lemma 5 (lines 127–161) | `hkProfileGraph_mixedHKStep_pnatPathGraph`, `hkProfileGraph_mixedHKTrajectory_pnatPathGraph` |
| Lemma 6 (lines 164–170) | `monotone_mixedHKStep_pnatPathGraph`, `antitone_mixedHKStep_pnatPathGraph`, `antitone_mixedHKTrajectory_pnatPathGraph` |
| Lemma 7 (lines 173–190) | `hkProfileGraph_mixedHKStep_regular`, `edgeOpinionSpread_mixedHKStep_regular_le` |
| Lemma 8 (lines 193–201) | `finitePairEnergy_sub_step_ge`, `finiteGroupEnergy_sub_step_ge` |
| Lemma 9 (lines 208–210) | `not_exists_real_lyapunov_intPathGraph_alt`, `not_exists_real_lyapunov_pnatPathGraph_alt`, `countablePairEnergy_lyapunov`, `countableGroupEnergy_lyapunov` |
| Lemma 10 (lines 213–222) | `tendsto_mixedHKTrajectory_sub_succ_pair`, `tendsto_mixedHKTrajectory_sub_succ_group` |
