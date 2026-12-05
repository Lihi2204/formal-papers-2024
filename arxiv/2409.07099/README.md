# Lean 4 Formalization of `arXiv:2409.07099`

Formalization of *New boundes for Sombor index of Graphs* by Maryam Mohammadi and Hasan Barzegar (`arXiv:2409.07099v1`, `Main.tex`) in Lean 4.

## Scope & Status

All proofs in `Papers.arxiv_2409_07099` are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

- Every sound definition, remark, inequality, and theorem in Sections 1–9 of `Main.tex` is formalized on canonical shared carriers (`SimpleGraph`, `EuclideanSpace ℝ (Fin 2)`, `SimpleGraph.{somborIndex,reducedSomborIndex,averageSomborIndex,forgottenIndex,degreeTopologicalIndex,geometricArithmeticIndex,symmetricDivisionDegIndex}`, `SimpleGraph.agWeight`, `ProbabilityTheory.{sampleMean,sampleVariance,sampleStdDev}`, and `Real.eulerMascheroniConstant`).
- Three compiled claims in `arXiv:2409.07099` do not hold as stated and have been formally disproved under standard Lean axioms (see [Formalization Notes](#formalization-notes) and **Refuted Key Results** below):
  1. **Theorem 5.3** (`Main.tex:543-548`): the inequalities and "if" equality condition hold, while the "only if" equality characterization is disproved on $T_9 \sqcup K_{1,3}$ and replaced by a sharp necessary-and-sufficient characterization.
  2. **Theorem 5.4** (`Main.tex:584-628`): the ratio bounds $0 \le r_m(z) \le 1$ hold, while the claimed asymptotic limit $\lim_{m \to \infty} r_m(z) = e^{-\gamma}$ is refuted on connected cycle graphs $C_m$ ($m \ge 3$).
  3. **Theorem 8.4** (`Main.tex:855-897`): the lower bound $\sqrt{2}\delta GA(G) \le SO(G)$ holds, while the upper bound $SO(G) \le \sqrt{2}(n - 1) GA(G)$ is refuted on $K_{1,6}$ and $K_{2,14}$ (even with $\delta \ge 2$) and replaced by a sharp upper bound in terms of $\delta$ and $\Delta$.
- Section 10 (*Conclusion*) is prose-only and introduces no additional mathematical claims.

## Refuted Key Results

- **Theorem 5.4** (`Main.tex:584-600`, `arXiv:2409.07099`): The claimed limit $\lim_{m \to \infty} \frac{m R_g}{SO(G)} = e^{-\gamma}$ is formally disproved in `Papers.arxiv_2409_07099.theorem_5_4_limit_refuted` and `Papers.arxiv_2409_07099.not_forall_connected_tendsto_somborRatio_exp_neg_gamma` (with standing-hypothesis witness `Papers.arxiv_2409_07099.cycleGraph_standing_witness` showing $C_m$ is connected with $m$ vertices and $m$ edges for every $m \ge 3$, and `Papers.arxiv_2409_07099.somborRatio_cycleGraph` proving $r_m(C_m) = 1$). See `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted Theorem 5.4): None.
- **Theorem 8.4, right inequality** (`Main.tex:855-866`, `arXiv:2409.07099`): The claimed upper bound $SO(G) \le \sqrt{2}(n - 1) GA(G)$ is formally disproved on $K_{1,6}$ (`Papers.arxiv_2409_07099.theorem_8_4_right_refuted_K1_6`) and on the connected $\delta = 2$ graph $K_{2,14}$ (`Papers.arxiv_2409_07099.theorem_8_4_right_refuted_K2_14`, `Papers.arxiv_2409_07099.not_theorem_8_4_right`), with adjusted formulation `Papers.arxiv_2409_07099.theorem_8_4_right_repaired`. See `## Formalization Notes`.
  - Downstream results not formalized (depend on refuted Theorem 8.4 right inequality): None.
- **Theorem 5.3, "only if" equality claim** (`Main.tex:543-548`, `arXiv:2409.07099`): Disproved for both inequalities on $T_9 \sqcup K_{1,3}$ in `Papers.arxiv_2409_07099.theorem_5_3_left_only_if_counterexample` and `Papers.arxiv_2409_07099.theorem_5_3_right_only_if_counterexample`, with sharp iff characterizations in `Papers.arxiv_2409_07099.theorem_5_3_left_eq_iff` and `Papers.arxiv_2409_07099.theorem_5_3_right_eq_iff`. See `## Formalization Notes`.

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2409_07099/Defs.lean` | §§1–6 | `dPoint`, `dualDPoint`, `reducedDPoint`, `averageDPoint`, `dRadius`, `geomMean`, `harmMean`, `somborArithMean`, `somborGeomMean`, `somborHarmMean`, `somborVariance`, `somborSqrtVariance`, `somborStdDev`, `somborRatio` |
| `Papers/arxiv_2409_07099/TriangleForgotten.lean` | §§2, 3, 6, 7 | `sqrt_two_mul_norm_dPoint_ge_add`, `sum_norm_reducedDPoint_eq_reducedSomborIndex`, `sum_norm_averageDPoint_eq_averageSomborIndex`, `theorem_2_4`, `geomMean_le_sampleMean`, `weighted_geom_le_power_mean_le_arith`, `card_mul_somborGeomMean_le_somborIndex`, `somborIndex_le_sqrt_forgottenIndex_mul_card`, `theorem_6_1`, `theorem_7_1`, `theorem_7_1_of_strictAnti` |
| `Papers/arxiv_2409_07099/VarianceStdDev.lean` | §§4, 5 | `aldaz_2009_theorem_1`, `theorem_4_1`, `cartwright_field_1978`, `theorem_4_2`, `rodin_lemma_1_1`, `rodin_corollary_1`, `theorem_5_2` |
| `Papers/arxiv_2409_07099/WeightedAndLimit.lean` | §5 | `aldaz_2011_theorem_2_1`, `theorem_5_3`, `theorem_5_3_eq_of_const_or_uniform`, `theorem_5_3_left_eq_iff`, `theorem_5_3_right_eq_iff`, `theorem_5_3_left_only_if_counterexample`, `theorem_5_3_right_only_if_counterexample`, `somborRatio_mem_Icc`, `cycleGraph_standing_witness`, `somborRatio_cycleGraph`, `theorem_5_4_limit_refuted`, `not_forall_connected_tendsto_somborRatio_exp_neg_gamma` |
| `Papers/arxiv_2409_07099/IndexComparisons.lean` | §§8, 9 | `agIndex_eq_sum_sqrt_div`, `geometricArithmeticIndex_eq_sum`, `geometricArithmeticIndex_le_agIndex`, `agIndex_le_somborIndex`, `theorem_8_2_maxDegree`, `theorem_8_2`, `theorem_8_3`, `theorem_8_4_left`, `theorem_8_4_right_refuted_K1_6`, `theorem_8_4_right_refuted_K2_14`, `not_theorem_8_4_right`, `theorem_8_4_right_repaired`, `symmetricDivisionDegIndex_eq_sum_div_add_div`, `theorem_9_2_maxDegree`, `theorem_9_2` |
| `Papers/arxiv_2409_07099.lean` | Umbrella | Publicly re-exports all five modules above. |

## Formalization Notes

Source: Maryam Mohammadi and Hasan Barzegar, *New boundes for Sombor index of Graphs*, `arXiv:2409.07099v1` (`Main.tex`).

All refutations and repairs below are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 5, Theorem 5.3 — Necessity in the equality characterization (`Main.tex:543-548`)

- **Compiled statement**: For a graph $G$ with $m$ edges, edge degree-radii $|z_1|, \dots, |z_m|$, and positive weights $\beta_1, \dots, \beta_m$ summing to $1$:
  $$\frac{1}{\beta_{\max}}\Big(\sum_{i=1}^m \beta_i |z_i| - \prod_{i=1}^m |z_i|^{\beta_i}\Big) + m R_g \le SO(G) \le \frac{1}{\beta_{\min}}\Big(\sum_{i=1}^m \beta_i |z_i| - \prod_{i=1}^m |z_i|^{\beta_i}\Big) + m R_g,$$
  with the claim (`Main.tex:543-548`) that equality holds in each inequality *if and only if* $|z_1| = \dots = |z_m|$ or $\beta_{\max} = 1/m$ (respectively $\beta_{\min} = 1/m$).
- **Note**: Both inequalities and the sufficiency ("if") direction hold unconditionally (`Papers.arxiv_2409_07099.theorem_5_3`, `Papers.arxiv_2409_07099.theorem_5_3_eq_of_const_or_uniform`). However, the necessity ("only if") direction is false for both inequalities: equality can hold with non-constant edge degree-radii and non-uniform weights $\beta$ whenever the degree-radii are constant on the non-extremal weight set and match the weighted/uniform geometric mean on the extremal weight set.
- **Counterexamples**: Let $G = T_9 \sqcup K_{1,3}$ (`Papers.arxiv_2409_07099.counterexample53Graph`, 13 vertices and 11 edges), where $T_9$ (`Papers.arxiv_2409_07099.subdividedStarFour`) is the subdivided star $S(K_{1,4})$ (4 edges of radius $\sqrt{20}$ and 4 edges of radius $\sqrt{5}$) and $K_{1,3}$ has 3 edges of radius $\sqrt{10}$.
  - Assigning $\beta_e = 1/10$ on the 8 edges of $T_9$ and $\beta_e = 1/15$ on the 3 edges of $K_{1,3}$ gives exact equality in the lower bound while $|z_e|$ is non-constant and $\beta_{\max} = 1/10 \ne 1/11$ (`Papers.arxiv_2409_07099.theorem_5_3_left_only_if_counterexample`).
  - Assigning $\beta_e = 1/12$ on the 8 edges of $T_9$ and $\beta_e = 1/9$ on the 3 edges of $K_{1,3}$ gives exact equality in the upper bound while $|z_e|$ is non-constant and $\beta_{\min} = 1/12 \ne 1/11$ (`Papers.arxiv_2409_07099.theorem_5_3_right_only_if_counterexample`).
- **Formalization**:
  - Lower equality holds if and only if $\beta_{\max} = 1/m$ or there exists $v \in \mathbb{R}$ such that $|z_e| = v$ for every edge with $\beta_e < \beta_{\max}$ and $\prod_{e} |z_e|^{\beta_e} = v$ (`Papers.arxiv_2409_07099.theorem_5_3_left_eq_iff`).
  - Upper equality holds if and only if $\beta_{\min} = 1/m$ or there exists $v \in \mathbb{R}$ such that $|z_e| = v$ for every edge with $\beta_{\min} < \beta_e$ and $R_g(G) = v$ (`Papers.arxiv_2409_07099.theorem_5_3_right_eq_iff`).

### 2. Section 5, Theorem 5.4 — Asymptotic limit $\lim_{m \to \infty} r_m(z) = e^{-\gamma}$ (`Main.tex:584-628`)

- **Compiled statement**: For a graph $G$ with $n$ vertices and $m$ edges, $r_m(z) = \frac{m R_g}{SO(G)}$ satisfies $0 \le r_m(z) \le 1$ and $\lim_{m \to \infty} r_m(z) = e^{-\gamma}$, where $\gamma$ is the Euler–Mascheroni constant (`Main.tex:594, 626`).
- **Note**: The bounds $0 \le r_m(z) \le 1$ hold for every finite graph (`Papers.arxiv_2409_07099.somborRatio_mem_Icc`). The claimed limit $\lim_{m \to \infty} r_m(z) = e^{-\gamma}$ is false. The proof (`Main.tex:602-610`) misapplies Glaser's almost-sure limit for i.i.d. exponential/gamma random samples as if it held deterministically for arbitrary vectors $x \in \mathbb{R}^m \setminus \{0\}$ and graph degree-radius sequences.
- **Refutation & non-vacuity**: For every integer $m \ge 3$, the cycle graph $C_m$ (`SimpleGraph.cycleGraph m`) is a connected simple graph with $m$ vertices and $m$ edges (`Papers.arxiv_2409_07099.cycleGraph_standing_witness`), and every edge has degree-radius $2\sqrt{2}$, yielding $r_m(C_m) = 1$ (`Papers.arxiv_2409_07099.somborRatio_cycleGraph`). Since $\gamma > 1/2 > 0$, $e^{-\gamma} < 1$, so $r_m(C_m) \to 1 \ne e^{-\gamma}$ (`Papers.arxiv_2409_07099.theorem_5_4_limit_refuted`, `Papers.arxiv_2409_07099.not_forall_connected_tendsto_somborRatio_exp_neg_gamma`). No downstream theorem in `Main.tex` depends on this limit claim.

### 3. Section 8, Theorem 8.4 — Upper bound $SO(G) \le \sqrt{2}(n - 1) GA(G)$ (`Main.tex:855-897`)

- **Compiled statement**: For a graph $G$ with $n$ vertices, $m$ edges, and minimum degree $\delta$,
  $$\sqrt{2}\,\delta\, GA(G) \le SO(G) \le \sqrt{2}(n - 1) GA(G).$$
- **Note**: The lower bound $\sqrt{2}\,\delta\, GA(G) \le SO(G)$ holds for every finite graph (`Papers.arxiv_2409_07099.theorem_8_4_left`). The upper bound $SO(G) \le \sqrt{2}(n - 1) GA(G)$ is false. In the proof (`Main.tex:876-881`), the partial derivative $\partial_x \big((x^2+y^2)(x+y)^2 / (4xy)\big)$ contains a negative $-y^4$ term and becomes negative when $x \ll y$, so the ratio is not increasing in $x$ and need not attain its maximum at $(n - 1, n - 1)$.
- **Counterexamples**:
  - On the connected star $K_{1,6}$ ($n = 7$, $m = 6$, $\delta = 1$, $\Delta = 6$), $SO(K_{1,6}) = 6\sqrt{37} > 6\sqrt{2} \cdot \frac{12\sqrt{6}}{7} = \sqrt{2}(7 - 1) GA(K_{1,6})$ (`Papers.arxiv_2409_07099.theorem_8_4_right_refuted_K1_6`).
  - Even under the proof's stronger hypothesis $2 \le \delta$ (`Main.tex:873`), the connected complete bipartite graph $K_{2,14}$ ($n = 16$, $m = 28$, $\delta = 2$, $\Delta = 14$) satisfies $SO(K_{2,14}) = 28\sqrt{200} > 15\sqrt{2} \cdot \frac{7\sqrt{28}}{2} = \sqrt{2}(16 - 1) GA(K_{2,14})$ (`Papers.arxiv_2409_07099.theorem_8_4_right_refuted_K2_14`, `Papers.arxiv_2409_07099.not_theorem_8_4_right`).
- **Formalization**: For every finite graph $G$ with $\delta = \text{minDegree}(G) > 0$ and $\Delta = \text{maxDegree}(G)$, convexity of $x \mapsto (x^2 + \Delta^2)(x + \Delta)^2 / (4x\Delta)$ on $[\delta, \Delta]$ gives the sharp upper bound
  $$SO(G) \le \max\!\left(\sqrt{2}\Delta,\; \frac{(\delta + \Delta)\sqrt{\delta^2 + \Delta^2}}{2\sqrt{\delta\Delta}}\right) GA(G)$$
  (`Papers.arxiv_2409_07099.theorem_8_4_right_repaired`). No downstream theorem in `Main.tex` depends on the un-repaired right bound.

## Source & Attribution

- **Title**: *New boundes for Sombor index of Graphs*
- **Author(s)**: Maryam Mohammadi, Hasan Barzegar
- **Copyright**: Copyright © 2024 Maryam Mohammadi, Hasan Barzegar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07099v1 (`arXiv:2409.07099v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
