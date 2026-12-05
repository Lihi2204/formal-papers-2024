# Formalization of `arXiv:2411.11850v1`

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

- **Title**: *Extremal Values of the Atom-Bond Connectivity Index for Trees with Given Roman Domination Numbers*
- **Authors**: Waqar Ali, Mohamad Nazri Bin Husin, Muhammad Faisal Nadeem
- **Source**: https://arxiv.org/abs/2411.11850 (`arXiv:2411.11850v1`, submitted 2024-10-31; `math.GM`)

## Formalization Notes

All notes below refer to the compiled manuscript `Manuscript.tex` (`arXiv:2411.11850v1`). Every mathematical discrepancy identified below is formalized and proved as a compiling Lean theorem under standard Lean axioms in `Papers/arxiv-2411.11850/Errata.lean` (and `Papers/arxiv-2411.11850/TreeSurgery.lean`).

### 1. Monotonicity Direction of $q_b(a)$ in Lemma 2.2 (lines 120–127)

- **Source statement**: Lemma 2.2 defines
  $$q(a) = \sqrt{\frac{a + b - 2}{ab}} - \sqrt{\frac{a + b - 3}{(a - 1)b}}$$
  for $a \ge 3$ and $b \ge 2$, and states that $q(a)$ is a *decreasing* function of $a$.
- **Note**: In the proof (line 125), the negative factor $-b + 2 \le 0$ in
  $$q'(a) = \frac{-b + 2}{2\sqrt{b}\,a^{3/2}\sqrt{a + b - 2}} - \frac{-b + 2}{2\sqrt{b}\,(a - 1)^{3/2}\sqrt{a + b - 3}}$$
  was dropped without reversing the inequality sign. In fact, $q_2(a) \equiv 0$ is constant for $b = 2$ (`edgeShift_eq_zero_of_eq_two`), while for every $b > 2$, $q_b(a)$ is strictly *increasing* on $[3, \infty)$ (`lem2_strictMonoOn`), and $q_b(a) \le 0$ (`edgeShift_nonpos`).
- **Lean witness**: `Papers.arxiv_2411_11850.erratum_lem2_increasing` proves $q_3(3) < q_3(4)$ at $b = 3$.
- **Impact on downstream proofs**: Because $q_b(a)$ is increasing in $a \ge 3$ and $q_b(a) \le 0$, the lower bound $q_b(a) \ge q_b(3) > 1/\sqrt{3} - 1/\sqrt{2}$ (`edgeShift_ge_three`, `edgeShift_gt_limit`) remains valid and suffices for Lemma 2.3 (`lem3_gt`).

### 2. Boundary Domain of Lemma 2.5 (lines 141–146)

- **Source statement**: Lemma 2.5 states that
  $$m(a) = \sqrt{a - b - 1}\sqrt{a - b - 2} - \sqrt{a - b + 1}\sqrt{a - b}$$
  satisfies $-\sqrt{6} \le m(a) < -2$ for all $a \ge 4$ and $b \le \lceil 2a / 3 \rceil$.
- **Note**: When $a = 4$ and $b = 3 = \lceil 8 / 3 \rceil$ (or $a = 5$ and $b = 4 = \lceil 10 / 3 \rceil$), one has $a - b = 1$, so the radicand $a - b - 2 = -1$ is negative (and under real square-root totalization $\sqrt{-1} = 0$, giving $m_3(4) = m_4(5) = -\sqrt{2} \approx -1.414 > -2$). The strict inequality $-\sqrt{6} \le m_b(a) < -2$ holds whenever $a - b \ge 2$ (`lem6_bounds`), which is guaranteed for all $a \ge 6$ and $b \le \lceil 2a / 3 \rceil$ (`lem6_bounds_of_nat`), as well as for $a = 5$ with $b \le 3$ and $a = 4$ with $b \le 2$.
- **Lean witness**: `Papers.arxiv_2411_11850.erratum_lem6_boundary` proves $-2 < m_3(4)$.

### 3. Omitted Statement and Typo in Lemma 3.1 (lines 168–178)

- **Source statement**: Line 169 ends with a colon (`If we take T'=T-{y_{1}}, we have:`) with the conclusion formula omitted before `\end{lemma}`, and line 177 of the proof writes $\mathbb{f}_{\max}(n, \Gamma_R)$ in place of $\mathbb{f}_{\min}(n, \Gamma_R)$.
- **Additional precision on Roman domination invariance**: In the proof of Lemma 3.1 (and Case 1 of Theorem 3.3, line 247), deleting one leaf $w$ adjacent to a vertex $v$ of degree $m \ge 3$ preserves $\Gamma_R$ unconditionally when $m \ge 4$ (so $v$ has at least three leaf neighbors, `romanDominationNumber_induce_compl_singleton_eq`), whereas for $m = 3$ (two leaf neighbors at $v$) deleting one leaf can decrease $\Gamma_R$ by $1$ (e.g. on `SimpleGraph.doubleStar 2 2` of order $6$, `exists_tree_two_leaves_romanDominationNumber_ne`). Even when $m = 3$ and $\Gamma_R$ drops by $1$, the step bound `fMin_sub_step_shift` together with $\Xi(3, j) > 3/4 > 1/\sqrt{2}$ still preserves the inductive lower-bound step (`lem4_step`).
- **Lean formalization**: `Papers.arxiv_2411_11850.lem4_recursion` and `Papers.arxiv_2411_11850.lem4_step`.

### 4. Boundary Order $n = 2$ and Unstated Structural Hypotheses in Theorems 3.2 & 3.4 (lines 180–218, 261–267)

- **Small-order discrepancy ($n = 2$)**: On the 2-vertex tree $P_2$, $ABC(P_2) = 0$ and $\Gamma_R(P_2) = 2$, whereas
  $$f_{\min}(2, 2) = \frac{1}{\sqrt{2}} > 0 = ABC(P_2).$$
  - **Lean witness**: `Papers.arxiv_2411_11850.erratum_them2_order_two`.
- **Proof-case numerical/substitution discrepancies**:
  - In Case 2.1 (line 190), substituting the upper bound $b_\alpha \le 2$ into $\sqrt{\frac{m + b_\alpha - 2}{m}} - \sqrt{\frac{m + b_\alpha - 4}{m - 2}}$ gives $0$ (`case21_true_margin_pos`, positive for all $m \ge 4$ and $3 \le k \le m$), whereas the printed formula with $b_\alpha = 3$ (`case21_margin_pos`) is positive for $m \ge 5$ and $3 \le k \le m$ (at $m = 4$ it is negative: $\approx -0.0072$ for $k = 3$ and $\approx -0.0403$ for $k = 4$).
  - In Case 2.2.2 (line 207), the printed bound $\beta(k, u) > -0.013$ fails for $k = 5, u \ge 3$ (where $\beta(5, u) \to 1/\sqrt{5} - 1/2 \approx -0.0528$), though the sharp asymptotic lower bound `edgeShift_gt_of_five_le` still proves `case222_margin_pos` for all $k \ge 5, u \ge 2$.
  - In the proof of Theorem 3.4 (line 266), the text misprints $\mathbb{f}_{\max}(n, \Gamma_R)$ in place of $\mathbb{f}_{\min}(n, \Gamma_R)$.
- **Unstated structural hypotheses in Cases 2.1–2.3 and counterexample at $n = 13$**:
  - Cases 2.1, 2.2.2, and 2.3 assume that $x_3$ or $x_4$ possesses an extra leaf neighbor ($w_1$ or $y_1$) and that auxiliary neighbors have degree $\le 5$. Without such structural restrictions, let $T_{13}$ be the 13-vertex tree consisting of a 3-vertex path $0 - 1 - 2$ with two pendant $P_3$ legs attached to $0$, one pendant $P_3$ leg attached to $1$, and two pendant $P_3$ legs attached to $2$. Then $T_{13}$ has order $13$, $\Gamma_R(T_{13}) = 10$, and
    $$ABC(T_{13}) = \frac{10}{\sqrt{2}} + \frac{4}{3} \approx 8.4044 < 8.4424 \approx f_{\min}(13, 10).$$
  - **Lean witness**: `Papers.arxiv_2411_11850.counterexampleTree13` and `Papers.arxiv_2411_11850.erratum_them2_counterexample_order_thirteen`.
  - **Formalization scope**: `LowerExtremal.lean` formalizes all five inductive steps of Theorem 3.2 (`them2_case1`–`them2_case23`) and establishes Theorems 3.2 and 3.4 (`them2_of_reducible`, `them4_of_reducible`) on the inductive tree family closed under those reductions, as well as unconditionally on paths $P_n$ ($n \ge 3$) and stars $S_n$ ($n \ge 3$).

### 5. Boundary Order $n = 1$, Numerical Misprint, and Degree-5 Hypothesis in Theorems 3.3 & 3.5 (lines 240–259, 268–273)

- **Small-order discrepancy ($n = 1$)**: On the 1-vertex tree $P_1$, $ABC(P_1) = 0$ and $\Gamma_R(P_1) = 1$, whereas
  $$f_{\max}(1, 1) = \frac{1}{2} - \frac{3}{\sqrt{5}} \approx -0.8416 < 0 = ABC(P_1).$$
  - **Lean witness**: `Papers.arxiv_2411_11850.erratum_them3_order_one`.
- **Numerical misprint in proof of Theorem 3.3 (line 245)**: Line 245 writes $\mathbb{f}_{\max}(4, 3) = 2.44$, whereas
  $$f_{\max}(4, 3) = \sqrt{2} - \frac{1}{2} + \frac{3}{\sqrt{5}} \approx 2.2559 \ne 2.44$$
  (the value $\sqrt{6} \approx 2.4495$ is $f_{\max}(4, 2) = ABC(S_4)$).
  - **Lean witness**: `Papers.arxiv_2411_11850.erratum_them3_fMax_four_three`.
- **Removal of the degree-5 assumption in Case 2 (line 256)**: Line 256 bounds $\sum_{i=1}^{m-2} q_{b_i}(m)$ by assuming $b_i \le 5$. Because $q_b(m) \le 0$ for all $b \ge 2$ (`edgeShift_nonpos`) and $(m - 2) q_1(m) < 1 - \sqrt{2/3}$ (`sum_edgeShift_lt_of_leaf_and_nonleaf`), Theorems 3.3 and 3.5 (`them3`, `them5`) hold unconditionally for **every** finite tree of order $n \ge 2$ with no upper bound on vertex degrees.

## Source & Attribution

- **Title**: *Extremal Values of the Atom-Bond Connectivity Index for Trees with Given Roman Domination Numbers*
- **Author(s)**: Waqar Ali, Mohamad Nazri Bin Husin, Muhammad Faisal Nadeem
- **Copyright**: Copyright © 2024 Waqar Ali, Mohamad Nazri Bin Husin, Muhammad Faisal Nadeem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.11850 (`arXiv:2411.11850v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Structure

All paper-specific definitions and theorems live inside `namespace Papers.arxiv_2411_11850` and are stated directly on canonical `Mathlib` and `PaperLib` graph-theoretic carriers (`SimpleGraph V`, `SimpleGraph.IsTree`, `SimpleGraph.pathGraph`, `SimpleGraph.starGraph`, `SimpleGraph.abcIndex`, `SimpleGraph.IsRomanDomination`, `SimpleGraph.romanDominationNumber`).

### Reusable Library Foundations (`PaperLib/`)

- `PaperLib/Combinatorics/TopologicalIndex/AtomBondConnectivity.lean`: General theory of the atom-bond connectivity index `SimpleGraph.abcIndex` (Estrada et al. 1998), including basic bounds, isomorphism invariance, disjoint-union additivity, regular/complete/cycle/star/path formulas, and concrete `Fin 4` witnesses.
- `PaperLib/Combinatorics/Domination/RomanDominationFamilies.lean`: Disjoint-union additivity $\gamma_R(G \oplus H) = \gamma_R(G) + \gamma_R(H)$, star evaluation $\gamma_R(S_n) = 2$, and Cockayne–Dreyer–Hedetniemi–Hedetniemi's path formula $\gamma_R(P_n) = \lfloor (2n + 2) / 3 \rfloor = \lceil 2n / 3 \rceil$, extending `PaperLib/Combinatorics/Domination/RomanDomination.lean` (`SimpleGraph.IsRomanDomination`, `SimpleGraph.romanDominationNumber`).

### Paper Modules (`Papers/arxiv-2411.11850/`)

- `Papers/arxiv-2411.11850.lean`: Root export module importing all paper modules below.
- `Papers/arxiv-2411.11850/CalculusLemmas.lean`: Section 2 increment definitions (`leafDelta`, `edgeShift`, `xiFunc`, `maxStepOne`, `maxStepTwo`), exact bridges to `SimpleGraph.abcWeight`, and monotonicity and sharp interval bounds for Lemmas 2.1, 2.2, 2.3, 2.4, and 2.5 (`lem1_strictMonoOn`, `leafDelta_lt_one`, `lem2_strictMonoOn`, `edgeShift_gt_limit`, `lem3_gt`, `lem3_lt_one`, `lem5_strictMonoOn`, `lem5_bounds`, `lem6_strictMonoOn`, `lem6_bounds`).
- `Papers/arxiv-2411.11850/InductiveMargins.lean`: Section 3 extremal bound functions `fMin` and `fMax`, order-decrement step identities (`fMin_sub_step`, `fMax_sub_step_one`, `fMax_sub_step_two`), and all real-analytic margin inequalities needed in Section 3 (`xi_sub_three_quarters_pos`, `case21_true_margin_pos`, `case21_margin_pos`, `case221_margin_pos`, `case222_margin_pos`, `case23_margin_pos`, `star_abc_gt_fMin`, `them3_case2_general_neg`, `them3_case2_double_general_neg`, `sum_edgeShift_lt_of_leaf_and_nonleaf`).
- `Papers/arxiv-2411.11850/TreeSurgery.lean`: Graph-surgery results under single-leaf deletion `G.induce ({w}ᶜ)` and pendant-$P_3$ deletion `G.induce ({w, v}ᶜ)` (tree preservation, degree updates, exact `abcIndex` increments, and exact/two-sided `romanDominationNumber` transitions, including a two-leaf counterexample on `doubleStar 2 2`).
- `Papers/arxiv-2411.11850/UpperExtremal.lean`: Section 2 Theorem 2.6 (`th1`), Section 3 Lemma 3.1 (`lem4_recursion`, `lem4_step`), Theorem 3.3 (`them3`, proved unconditionally for all finite trees of order $n \ge 2$), and Theorem 3.5 (`them5`, characterizing equality $ABC(T) = f_{\max}(n, \Gamma_R(T))$ iff $T$ is a star for all $n \ge 2$).
- `Papers/arxiv-2411.11850/LowerExtremal.lean`: Section 3 Theorems 3.2 & 3.4 (`them2_case1`–`them2_case23`, `them2_of_reducible`, `them4_of_reducible`, `them2_pathGraph`, `them2_starGraph`) and concrete non-vacuity witnesses on $P_3, P_4, P_5, S_4$.
- `Papers/arxiv-2411.11850/Errata.lean`: Compiling Lean counterexamples documenting boundary cases, typographical misprints, and missing structural hypotheses in `arXiv:2411.11850v1` (see `## Formalization Notes`).
