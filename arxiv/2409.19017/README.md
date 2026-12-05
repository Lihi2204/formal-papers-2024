# Repetition Effects in a Sequential Monte Carlo Sampler (`arXiv:2409.19017v1`)

Lean 4 formalization of the mathematical definitions, combinatorial descendancy-diagram bounds, coalescent Markov chain formulas, non-uniform weight inequalities, graph-partition redundancy bridge, and weak central limit theorems from *Repetition effects in a Sequential Monte Carlo sampler* (`arXiv:2409.19017v1`).

## Formalization Notes

The notes below record two index-convention discrepancies identified during the Lean 4 formalization of Sarah Cannon, Daryl DeFord, and Moon Duchin, *Repetition effects in a Sequential Monte Carlo sampler* (`arXiv:2409.19017v1`, `aoas-template.tex`).

### 1. Transposed State Indices in the Absorbing Markov Chain Matrix $M$ (Section 2.1, Line 314)

- **Source location**: `aoas-template.tex`, Section 2.1, line 314 (`arXiv:2409.19017v1`).
- **Note**: Lemma 2.1 (`\label{lem:onestep}`, line 302) defines $P(v, t, S)$ as the probability that generation $i + 1$ has $v$ active nodes given that generation $i$ has $t$ active nodes. On line 314, the transition matrix $M$ on $\{1, \dots, s\}$ is written as
  $$M_{i, j} = \begin{cases} P(i, j, s) & i \ge j, \\ 0 & i < j, \end{cases}$$
  and used on the right of a row distribution in $A(S, k) = \begin{bmatrix} 0 & \cdots & 0 & 1 \end{bmatrix} M^{k - 2} \begin{bmatrix} 1 & 2 & \cdots & S \end{bmatrix}^T$. When $i > j$, $P(i, j, s) = 0$ because $j$ active nodes cannot activate $i > j$ parents (`oneStepProb_eq_zero_of_lt`), whereas the displayed matrix for $S = 3$ on lines 316–320 has rows $[1, 0, 0]$, $[1/3, 2/3, 0]$, and $[1/9, 6/9, 2/9]$, matching $M_{i, j} = P(j, i, s)$ for $i \ge j$.
- **Compiling counterexample**: In `Papers/arxiv_2409_19017/CoalescentMarkovChain.lean`, `literalTransitionMatrix` implements $M_{i, j} = P(i, j, S)$ for $i \ge j$. For $S = 3, k = 3$, `literalTransitionMatrix_three_two_zero_ne` proves $M_{3, 1} = 0 \ne 1/9$, and `literalTransitionMatrix_three_vecMul_dotProduct_ne` proves
  $$\begin{bmatrix} 0 & 0 & 1 \end{bmatrix} M_{\mathrm{lit}}^{3 - 2} \begin{bmatrix} 1 \\ 2 \\ 3 \end{bmatrix} = \frac{2}{3} \ne \frac{19}{9} = A(3, 3).$$
- **Formalized statement**: Defining `transitionMatrix S r c` with $(i, j)$ entry $P(j, i, S)$ for $i \ge j$ and $0$ for $i < j$ yields row stochasticity (`sum_transitionMatrix_row`), the $S = 3$ matrix (`transitionMatrix_three_eq`), the general identity $A(S, k) = [0, \dots, 0, 1]\, M^{k - 2}\, [1, \dots, S]^T$ (`expectedSurvivingAncestors_eq_vecMul_dotProduct`), and $A(3, 3) = 19/9$ (`expectedSurvivingAncestors_three_three`).

### 2. Two-Step Generation Offset in Proposition 2.3 (Section 2.2, Line 412)

- **Source location**: `aoas-template.tex`, Section 2.2, Proposition 2.3 (`\label{prop:exact_exp_limit}`, line 412; proof lines 415–432) (`arXiv:2409.19017v1`).
- **Note**: Proposition 2.3 states $A(S, k) \le a_k S$, where $a_0 = 1$ and $a_{i + 1} = 1 - (1 - 1/S)^{a_i S}$. In the proof, level $1$ (the bottom layer of a $k$-district descendancy diagram, which has $k - 1$ levels) satisfies $X_1 \equiv S = a_0 S$, so induction on the generation index gives $\mathbb{E}[X_i] \le a_{i - 1} S$ for $1 \le i \le k - 1$ and hence $A(S, k) = \mathbb{E}[X_{k - 1}] \le a_{k - 2} S$. Because $(a_i)_{i \ge 0}$ is strictly decreasing for $S > 1$ (`coeffSeq_strictAnti`), $a_k S < a_{k - 2} S$, and the unshifted inequality $A(S, k) \le a_k S$ fails.
- **Compiling counterexample**: In `Papers/arxiv_2409_19017/LimitingBehavior.lean`, `not_expectedSurvivingAncestors_le_coeffSeq_three_three` proves that for $S = 3$ and $k = 3$,
  $$A(3, 3) = \frac{19}{9} = a_{3, 1} \cdot 3 > a_{3, 3} \cdot 3,$$
  so $\neg (A(3, 3) \le a_{3, 3} \cdot 3)$.
- **Formalized statement**: `expectedActiveCount_le_coeffSeq` proves $\mathbb{E}[X_{m + 1}] \le a_{S, m} S$ for all $1 < S$ and $m + 1 \le k - 1$, and `expectedSurvivingAncestors_le_coeffSeq` proves $A(S, k) \le a_{S, k - 2} S$ for all $1 < S$ and $2 \le k$, which still yields $\lim_{k \to \infty} A(S, k) = 1$ (`tendsto_expectedSurvivingAncestors_atTop`).

## Source & Attribution

- **Title**: *Repetition effects in a Sequential Monte Carlo sampler*
- **Author(s)**: Sarah Cannon, Daryl DeFord, Moon Duchin
- **Copyright**: Copyright © 2024 Sarah Cannon, Daryl DeFord, Moon Duchin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19017 (`arXiv:2409.19017v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2409_19017` and its supporting `PaperLib` modules are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical results**: Every formalizable definition, lemma, proposition, and proof in Sections 1–3 and Appendix A of `arXiv:2409.19017v1` is formalized, including descendancy diagrams $\mathcal{D}(S, k)$, active and descendant counts $X_i(D)$, $d(i, w)$, $A(D)$, $A(S, k)$, $G(D, j)$, and $F(D, \varphi)$; Wright–Fisher lineage distinctness and scaled exponential coalescence limits; one-step transition expectations and inclusion-exclusion probabilities (Lemma 2.1); the absorbing Markov chain matrix $M$ and exact $S = 3, k = 3$ calculation $A(3, 3) = 19/9$; recursive bounds $a_{S, i}$ and $b_i$, Equation (1), Lemma 2.2 ($\lim_{i \to \infty} a_{S, i} = 1/S$), Proposition 2.3 ($A(S, k) \le a_{S, k - 2} S$ and $\lim_{k \to \infty} A(S, k) = 1$); weighted descendancy diagrams and Lemma 2.6 (uniform parent weights minimize ancestor collapse); connected $k$-district labeled and unlabeled graph partitions on `SimpleGraph V`, spanning-tree products $\tau(\xi)$, edge-cut sizes $|\partial \xi|$, and the genealogical redundancy bridge; Proposition 3.1 (McCartan–Imai Proposition 4.2 weak CLT for weighted SMC approximations); and Example 3.2 and Proposition A.1 (weak CLT for the Controlled Repetition Sampler for all $0 < \alpha < 1/2$).
- **Empirical simulations**: Numerical Monte Carlo experiments, summary tables (Tables 1–3), histograms, and court-case empirical runs in Sections 1, 2.2–2.3, and 4 are computational illustrations rather than mathematical theorems and are outside the scope of this formalization.

## Module Structure

### Paper Formalization (`Papers.arxiv_2409_19017`)

- `Papers/arxiv_2409_19017.lean`: Root export module importing all four paper components.
- `Papers/arxiv_2409_19017/DescendancyDiagrams.lean`: Descendancy diagrams $\mathcal{D}(S, k)$, active node sets and counts $X_i(D)$, descendant counts $d(i, w)$, surviving ancestors $A(D)$, diagram-level shared-district counts $G(D, j)$, mega-ancestor level $F(D, \varphi)$, prefix-truncation decompositions, and the uniform diagram law and expectation $A(S, k)$ (Sections 1.1 and 2.2).
- `Papers/arxiv_2409_19017/CoalescentMarkovChain.lean`: Wright–Fisher pairwise and $\ell$-lineage non-coalescence probabilities, scaled exponential coalescence limit, exact one-step conditional expectation $S - S(1 - 1/S)^t$ and inclusion-exclusion transition probabilities $P(v, t, S)$ (Lemma 2.1), absorbing Markov transition matrix $M$, exact $S = 3, k = 3$ evaluation $A(3, 3) = 19/9$, and the Section 2.1 matrix-index counterexample (Section 2.1).
- `Papers/arxiv_2409_19017/LimitingBehavior.lean`: Recursive sequences $a_{S, i}$ and $b_i$, Equation (1), Lemma 2.2 ($\lim_{i \to \infty} a_{S, i} = 1/S$), Proposition 2.3 upper bound $A(S, k) \le a_{S, k - 2} S$, large-$k$ limit $\lim_{k \to \infty} A(S, k) = 1$, the $S = 3, k = 3$ counterexample to literal $A(S, k) \le a_{S, k} S$, weighted descendancy diagrams, and Lemma 2.6 showing uniform parent selection minimizes ancestor collapse (Sections 2.2 and 2.3).
- `Papers/arxiv_2409_19017/SequentialMonteCarlo.lean`: Connected $k$-district labeled and unlabeled graph partitions (`ConnectedGraphPartition`, `UnlabeledGraphPlan`), spanning-tree product $\tau(\xi)$ and edge-cut size $|\partial \xi|$, intergenerational and target Gibbs weights, the genealogical redundancy bridge from `DescendancyDiagram` to plan-level shared districts, Proposition 3.1 (McCartan–Imai Proposition 4.2 weak CLT), Example 3.2 and Proposition A.1 (Controlled Repetition Sampler weak CLT for all $0 < \alpha < 1/2$), and a non-degenerate $2 \times 3$ grid 3-district witness (Sections 1, 2.3, 3, 4, and Appendix A).

### Reusable Probability Foundations (`ProbabilityTheory`)

- `PaperLib/Probability/Filtering/ParticleModel.lean`: Sequential Ionescu–Tulcea trajectory probability space, prediction empirical measures $\eta_t^S$, Boltzmann–Gibbs updated empirical measures $\widehat{\eta}_t^S$, step and generation filtrations, and conditional genealogical/transition laws for multinomial Feynman–Kac particle systems.
- `PaperLib/Probability/Filtering/ParticleConvergence.lean`: Martingale local sampling $L^2$ variance identity, uniform-in-horizon $O(S^{-1})$ $L^2$ error bound under $m$-step mixing, and unconditional $L^2$ and in-probability laws of large numbers.
- `PaperLib/Probability/Filtering/ParticleCLT.lean`: Backward-propagated test functions, asymptotic variances $\sigma_t^2(h)$ and $\widehat{\sigma}_t^2(h)$, and Del Moral's central limit theorem for prediction, terminal Boltzmann–Gibbs reweighted, and model-updated multinomial Feynman–Kac particle measures.
- `PaperLib/Probability/Filtering/MixtureCLT.lean`: Weak-CLT stability under sub-$\sqrt{S}$ repeated-draw mixture perturbations (including $r(S) = \lceil S^\alpha \rceil$ for $0 < \alpha < 1/2$, allowing degenerate zero variance), two-state Feynman–Kac positive-variance non-vacuity witness, and sharpness counterexample at $\alpha = 1/2$.

## Source-to-Lean Correspondence

| Source Location (`aoas-template.tex`, `arXiv:2409.19017v1`) | Lean Declaration(s) (`Papers.arxiv_2409_19017`) |
|:--- |:--- |
| Section 1 & 1.1 | `DescendancyDiagram`, `activeNodes`, `activeCount`, `descendantCount`, `survivingAncestorCount`, `expectedSurvivingAncestors`, `diagramSharedPlans`, `megaAncestorLevel`, `ConnectedGraphPartition`, `UnlabeledGraphPlan`, `ensembleSharedPlans`, `diagramSharedPlans_le_ensembleSharedPlans` |
| Section 2.1 Setup (Wright–Fisher coalescence) | `uniformDiagramProb_injective_ancestorAt`, `uniformDiagramProb_ancestorAt_ne`, `tendsto_lineage_coalescence_exp`, `tsum_collision_time_two_eq` |
| Section 2.1, Lemma 2.1 | `oneStepProb`, `sum_card_image_div_card_eq`, `card_filter_card_image_eq_div_card`, `uniformCondExpActiveCount_succ`, `uniformCondProb_activeCount_succ`, `expectedActiveCount_succ_eq` |
| Section 2.1, Markov chain & $S = 3, k = 3$ example | `transitionMatrix`, `sum_transitionMatrix_row`, `transitionMatrix_zero_row`, `uniformDiagramProb_activeCount_eq_transitionMatrix_pow`, `expectedSurvivingAncestors_eq_vecMul_dotProduct`, `transitionMatrix_three_eq`, `expectedSurvivingAncestors_three_three` |
| Section 2.2, sequences $a_{S, i}, b_i$ & Equation (1) | `coeffSeq`, `expCoeffSeq`, `one_sub_inv_pow_lt_exp_neg_one`, `tendsto_one_sub_inv_pow_exp_neg_one`, `neg_one_sub_inv_mul_log_pow_lt_one` |
| Section 2.2, Lemma 2.2 | `one_div_le_coeffSeq`, `coeffSeq_strictAnti`, `tendsto_coeffSeq` |
| Section 2.2, Proposition 2.3 & $\lim_{k \to \infty} A(S, k) = 1$ | `expectedActiveCount_le_coeffSeq`, `expectedSurvivingAncestors_le_coeffSeq`, `tendsto_expectedSurvivingAncestors_atTop` |
| Section 2.3, weights & Lemma 2.6 | `LevelParentWeights`, `diagramWeight`, `sum_one_sub_one_sub_pow_le`, `weightedCondExpActiveCount_succ_le_uniform`, `districtSpanningTreeCount`, `planSpanningTreeProd`, `planEdgeCutSize`, `smcIntergenWeight` |
| Section 3, Proposition 3.1 & Example 3.2 | `smc_weak_clt_tendstoInDistribution`, `smc_weak_clt_probabilityMeasure`, `crsRepeatCount`, `crsWeightedEval` |
| Appendix A, Proposition A.1 | `crs_weak_clt_tendstoInDistribution`, `crs_weak_clt_probabilityMeasure`, `generalized_crs_weak_clt_tendstoInDistribution` |

## Source Formalization Notes

Two index-convention discrepancies in `arXiv:2409.19017v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`:
1. Section 2.1 (line 314) writes $M_{i,j} = P(i, j, s)$ for $i \ge j$ instead of $P(j, i, s)$.
2. Section 2.2, Proposition 2.3 (line 412) states $A(S, k) \le a_k S$ instead of $a_{k - 2} S$.
