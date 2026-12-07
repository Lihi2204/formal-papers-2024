# Formalization of `arXiv:2402.01346v2`: The Extremal Generalised Randić Index for a Given Degree Range

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of John Haslegrave's note *The extremal
generalised Randić index for a given degree range* (`arXiv:2402.01346v2`).

## Formalization Notes

Discrepancies and formalization notes observed in
`randic-short-v2.tex`
(John Haslegrave, *The extremal generalised Randić index for a given degree range*,
[`arXiv:2402.01346v2`](https://arxiv.org/abs/2402.01346v2)) are documented below together with exact
source locations, mathematical explanations, compiling Lean 4 counterexamples on finite simple
graphs, and the amended theorems.

---

### 1. Threshold-Reversal Statement Discrepancy in Theorem 3 (1)–(3) (Section 2, lines 61–66)

1. **Source location**: `arXiv:2402.01346v2`, `randic-short-v2.tex`,
   Section 2, Theorem 3 (lines 60–70, numbered Theorem 3 since Theorem and Corollary share a counter), items (1)–(3) (lines 61–66).
2. **Explanation**:
   At line 61, Theorem 3 fixes integers $\Delta > \delta > 0$ and defines $c = \Delta / \delta > 1$.
   Items (1)–(3) then state the three lower-bound regimes using $\log_c\bigl(\frac{1+c}{2c}\bigr)$ as
   the lower threshold and $\log_c\bigl(\frac{2}{1+c}\bigr)$ as the upper threshold:
   - item (1): $\alpha \le \log_c\bigl(\frac{1+c}{2c}\bigr)$ $\implies$ $R_\alpha(G) \ge \frac{\Delta^{1+2\alpha}}{2}|G|$;
   - item (2): $\log_c\bigl(\frac{1+c}{2c}\bigr) \le \alpha \le \log_c\bigl(\frac{2}{1+c}\bigr)$ $\implies$ $R_\alpha(G) \ge \frac{(\delta\Delta)^{1+\alpha}}{\delta+\Delta}|G|$;
   - item (3): $\log_c\bigl(\frac{2}{1+c}\bigr) \le \alpha$ $\implies$ $R_\alpha(G) \ge \frac{\delta^{1+2\alpha}}{2}|G|$.

   Because $c = \Delta / \delta > 1$, we have $\frac{2}{1+c} < \frac{1}{\sqrt{c}} < \frac{1+c}{2c}$,
   and therefore
   $$
   \log_c\Bigl(\frac{2}{1+c}\Bigr) < -\frac{1}{2} < \log_c\Bigl(\frac{1+c}{2c}\Bigr).
   $$
   In the proof (line 72), the paper locally writes $c = \delta / \Delta < 1$ (the reciprocal of
   line 61's $c = \Delta / \delta > 1$), which exchanges $\frac{1+c}{2c}$ and $\frac{2}{1+c}$
   relative to base $c$ and base $c^{-1}$:
   $$
   \log_{\delta/\Delta}\Bigl(\frac{1 + \delta/\Delta}{2(\delta/\Delta)}\Bigr)
   = \log_{\Delta/\delta}\Bigl(\frac{2}{1 + \Delta/\delta}\Bigr),
   \qquad
   \log_{\delta/\Delta}\Bigl(\frac{2}{1 + \delta/\Delta}\Bigr)
   = \log_{\Delta/\delta}\Bigl(\frac{1 + \Delta/\delta}{2(\Delta/\delta)}\Bigr).
   $$
   Consequently, under the theorem statement's definition $c = \Delta / \delta > 1$:
   - the stated middle interval in item (2) is empty for every $0 < \delta < \Delta$;
   - both the stated item (1) inequality and the stated item (3) inequality fail for $\delta = 1$,
     $\Delta = 2$ ($c = 2$), $\alpha = -1/2$, and the bipartite graph $G = K_{1,2}$
     (`completeBipartiteGraph (Fin 1) (Fin 2)`), which has $\delta(K_{1,2}) = 1$,
     $\Delta(K_{1,2}) = 2$, $|V| = 3$, and
     $R_{-1/2}(K_{1,2}) = \sqrt{2} < \frac{3}{2} = \frac{2^0}{2} \cdot 3 = \frac{1^0}{2} \cdot 3$,
     even though $-1/2 \le \log_2(3/4)$ and $\log_2(2/3) \le -1/2$.
3. **Compiling Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2402_01346/ErrataCounterexamples.lean)):
   - `Papers.arxiv_2402_01346.not_literal_theorem3_middle_regime_nonempty`: proves $\log_c(2/(1+c)) < \log_c((1+c)/(2c))$ and emptiness of the stated item (2) interval for all $0 < \delta < \Delta$.
   - `Papers.arxiv_2402_01346.counterexample_literal_theorem3_part1` and `Papers.arxiv_2402_01346.not_literal_theorem3_part1`: explicit counterexample $K_{1,2}$ at $\delta = 1, \Delta = 2, \alpha = -1/2$ and universal refutation of literal item (1).
   - `Papers.arxiv_2402_01346.counterexample_literal_theorem3_part3` and `Papers.arxiv_2402_01346.not_literal_theorem3_part3`: explicit counterexample $K_{1,2}$ at $\delta = 1, \Delta = 2, \alpha = -1/2$ and universal refutation of literal item (3).
4. **Amended theorems** ([`GeneralRandicKernel.lean`](Papers/arxiv_2402_01346/GeneralRandicKernel.lean), [`GeneralRandicExtremal.lean`](Papers/arxiv_2402_01346/GeneralRandicExtremal.lean)):
   With $c = \Delta / \delta > 1$, the lower threshold is
   `Papers.arxiv_2402_01346.randicLowerThreshold δ Δ = Real.logb (Δ / δ) (2 / (1 + Δ / δ)) < -1 / 2` and the
   upper threshold is
   `Papers.arxiv_2402_01346.randicUpperThreshold δ Δ = Real.logb (Δ / δ) ((1 + Δ / δ) / (2 * (Δ / δ))) > -1 / 2`,
   yielding the complete repaired lower-bound classification in
   `Papers.arxiv_2402_01346.generalRandicIndex_lower_of_le_threshold`,
   `Papers.arxiv_2402_01346.generalRandicIndex_lower_of_between_thresholds`,
   `Papers.arxiv_2402_01346.generalRandicIndex_lower_of_threshold_le`, and
   `Papers.arxiv_2402_01346.haslegrave_generalRandicIndex_classification`.

---

### 2. Larger-Coordinate Non-Convexity in the Proof of Theorem 3 (Section 2, lines 78–81)

1. **Source location**: `arXiv:2402.01346v2`, `randic-short-v2.tex`,
   Section 2, proof of Theorem 3, line 80 referencing line 78.
2. **Explanation**:
   For $-1 \le \alpha \le -1/2$ (line 78), the reciprocal kernel $g(x, y) = \frac{x+y}{(xy)^{1+\alpha}}$
   is indeed increasing in the larger coordinate and convex in the smaller coordinate on $[\delta, \Delta]$,
   since for $x \le y$ and $-1 \le \alpha \le -1/2$ we have $2 + \alpha \ge -\alpha \ge 0$, making
   $\frac{\partial^2 g}{\partial x^2} = \frac{\alpha(1+\alpha)x + (1+\alpha)(2+\alpha)y}{x^{3+\alpha} y^{1+\alpha}} \ge 0$.

   At line 80, the proof asserts that the case $-1/2 \le \alpha \le 0$ is similar "with inequalities
   reversed and $\delta, \Delta$ exchanged", which in context appeals to convexity of $g(x, y)$ in
   the larger coordinate on $[x, \Delta]$. While $g(x, y)$ is symmetric in becoming decreasing in the
   smaller coordinate on $-1/2 \le \alpha \le 0$, convexity in the larger coordinate fails whenever
   $-1/2 < \alpha < 0$ and $\Delta / x > \frac{2+\alpha}{-\alpha}$: because $\alpha(1+\alpha) < 0$
   while $(1+\alpha)(2+\alpha) > 0$, $\frac{\partial^2 g}{\partial y^2} < 0$ for large $y$. At
   $\delta = 1$, $\Delta = 27$, $x = 1$, and $\alpha = -1/3$ (which satisfies
   $-1/2 \le -1/3 < \mathrm{randicUpperThreshold}(1, 27)$),
   $$
   g\!\left(1, \frac{125}{8}\right) = \frac{133}{50}
   > \frac{14203}{5472}
   = \frac{91}{152}\, g(1, 8) + \frac{61}{152}\, g(1, 27),
   $$
   so $y \mapsto g(1, y)$ is not convex on $[1, 27]$.
3. **Compiling Lean counterexample** ([`ErrataCounterexamples.lean`](Papers/arxiv_2402_01346/ErrataCounterexamples.lean)):
   - `Papers.arxiv_2402_01346.not_convexOn_randicInvKernel_right`
4. **Repaired proof** ([`GeneralRandicKernel.lean`](Papers/arxiv_2402_01346/GeneralRandicKernel.lean)):
   For every $-1 < \alpha < 0$ and $y > 0$, the first derivative
   $\frac{\partial g}{\partial x}(x, y) = \frac{-\alpha x - (1+\alpha)y}{x^{2+\alpha} y^{1+\alpha}}$
   shows that $t \mapsto g(t, y)$ is strictly unimodal on $(0, \infty)$ — strictly decreasing on
   $(0, \frac{1+\alpha}{-\alpha}y]$ and strictly increasing on $[\frac{1+\alpha}{-\alpha}y, \infty)$
   — so any maximum on a closed interval occurs only at the endpoints without needing convexity.
   This yields `Papers.arxiv_2402_01346.randicKernel_delta_Delta_le_of_between`,
   `Papers.arxiv_2402_01346.randicKernel_self_delta_le_of_upper_le`, and all strict equality characterizations
   for every $0 < \delta < \Delta$.

---

### 3. Formalization Note: Mixed-Graph Boundary Equality Cases (Section 2, line 67)

1. **Source location**: `arXiv:2402.01346v2`, `randic-short-v2.tex`,
   Section 2, line 67.
2. **Explanation**:
   Line 67 states that uniqueness holds unless $\alpha$ lies on the boundary between two regimes, in
   which case both equality classes apply. In the formalization we make explicit the exact
   necessary and sufficient edge-degree characterization at each boundary: equality holds if and only
   if every edge attains one of the two minimizing degree configurations (allowing disconnected
   unions and connected mixed graphs combining both edge types). For $\delta = 1$ and $\Delta = 2$:
   - at the lower boundary $\alpha = \log_2(2/3)$, the $4$-vertex path $P_4$ (`pathGraph 4`) has
     minimum degree $1$, maximum degree $2$, and $R_\alpha(P_4) = 16/9$, matching both the
     $2$-regular and $(1, 2)$-biregular bounds even though $P_4$ is neither $2$-regular nor
     $(1, 2)$-biregular;
   - at the upper boundary $\alpha = \log_2(3/4)$, $K_2 \sqcup K_{1,2}$ has minimum degree $1$,
     maximum degree $2$, and $R_\alpha(K_2 \sqcup K_{1,2}) = 5/2$, matching both the $1$-regular and
     $(1, 2)$-biregular bounds even though it is neither $1$-regular nor $(1, 2)$-biregular.
3. **Formalized theorems and witnesses** ([`GeneralRandicExtremal.lean`](Papers/arxiv_2402_01346/GeneralRandicExtremal.lean), [`ErrataCounterexamples.lean`](Papers/arxiv_2402_01346/ErrataCounterexamples.lean)):
   - `Papers.arxiv_2402_01346.generalRandicIndex_eq_lower_at_lower_threshold`
   - `Papers.arxiv_2402_01346.generalRandicIndex_eq_lower_at_upper_threshold`
   - `Papers.arxiv_2402_01346.lower_boundary_witness_pathGraph_four`
   - `Papers.arxiv_2402_01346.upper_boundary_witness_top_two_sum_completeBipartite_one_two`

## Source & Attribution

- **Title**: *The extremal generalised Randić index for a given degree range*
- **Author**: John Haslegrave (Lancaster University, UK)
- **Copyright**: Copyright © 2024 John Haslegrave (retained by the author under the license)
- **Source**: [`arXiv:2402.01346v2`](https://arxiv.org/abs/2402.01346v2)
  (`https://arxiv.org/abs/2402.01346v2`; staged verbatim in
  `randic-short-v2.tex`;
  arXiv `math.CO`, submitted 2024-02-02, v2 updated 2024-04-02; no journal DOI supplied)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  canonical URL `https://creativecommons.org/licenses/by/4.0/`, legal code
  `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Disclaimer of Warranties**: The source work and this formalization are provided without
  warranties (see Section 5 of CC BY 4.0 at
  `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules
  ([`Papers/arxiv-2402.01346.lean`](Papers/arxiv_2402_01346/) and `Papers/arxiv_2402_01346/*.lean`),
  and this `README.md` are an AI-generated formalization adapted from
  the source preprint (distributed under the Apache-2.0 license), translating the definitions,
  theorem statements, and proofs into Lean 4 and documenting threshold and proof-step
  discrepancies in `## Formalization Notes`. No endorsement by or affiliation with John Haslegrave
  is implied.

## Scope

- **Scope**: Formalizes all formalizable compiled definitions, theorems, corollaries, and proofs in
  `arXiv:2402.01346v2` (`randic-short-v2.tex`), including the
  generalised and classical Randić indices (Section 1), `(r, s)`-biregularity, the general
  degree-range bound for symmetric degree-based topological indices, the O–Shi bounds on the
  classical Randić index, and the full three-regime lower-bound and two-regime upper-bound
  classification for $R_\alpha(G)$ (Section 2), together with concrete intended-domain
  non-vacuity and sharpness witnesses.
- **Shared library foundations**: General graph-theoretic concepts (`SimpleGraph.edgeDegreeSum`,
  `SimpleGraph.IsComponentRegular`, `SimpleGraph.IsBiregularOfDegrees`,
  `SimpleGraph.generalRandicIndex`, `SimpleGraph.randicIndex`, and complete bipartite evaluations)
  live in [`PaperLib/Combinatorics/TopologicalIndex/`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Combinatorics/TopologicalIndex/).
- **Source discrepancies**: Two discrepancies in `arXiv:2402.01346v2` (swapped regime thresholds
  in Theorem 3 (1)–(3) for $c = \Delta / \delta > 1$, and non-convexity in the larger coordinate for
  $-1/2 < \alpha < 0$ in the proof) are proved via compiling counterexamples and repaired cleanly
  via strict first-derivative unimodality; see `## Formalization Notes`.

## Module Architecture

| Module | Lines | Mathematical Role |
|:--- | ---: |:--- |
| [`PaperLib/Combinatorics/TopologicalIndex/Randic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/TopologicalIndex/Randic.lean) | 928 | `SimpleGraph.IsComponentRegular`, `SimpleGraph.IsBiregularOfDegrees`, `SimpleGraph.generalRandicIndex`, `SimpleGraph.randicIndex`, regular/biregular/complete-bipartite evaluations |
| [`DegreeRange.lean`](Papers/arxiv_2402_01346/DegreeRange.lean) | 1,057 | Reciprocal-degree dart-sum identity, Theorem 1 (main theorem) lower and dual upper bounds with equality characterizations, Corollary 2 (O–Shi bounds), and $K_{2,3}$, $K_3$, $K_2 \sqcup K_3$ witnesses |
| [`GeneralRandicKernel.lean`](Papers/arxiv_2402_01346/GeneralRandicKernel.lean) | 1,066 | Real-analytic kernel `Papers.arxiv_2402_01346.randicKernel`, reciprocal `Papers.arxiv_2402_01346.randicInvKernel`, amended thresholds `Papers.arxiv_2402_01346.randicLowerThreshold` / `Papers.arxiv_2402_01346.randicUpperThreshold`, unimodality, and global optimization on $0 < \delta \le x \le y \le \Delta$ |
| [`GeneralRandicExtremal.lean`](Papers/arxiv_2402_01346/GeneralRandicExtremal.lean) | 853 | Amended Theorem 3 lower bounds across all three regimes, strict-interior uniqueness, exact boundary characterizations, both upper-bound regimes ($\alpha < -1/2$ and $\alpha > -1/2$), unified classification, and regime witnesses |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2402_01346/ErrataCounterexamples.lean) | 440 | Refutations of the literal swapped-threshold inequalities of Theorem 3 on $K_{1,2}$, non-convexity of $y \mapsto \mathrm{randicInvKernel}(-1/3, 1, y)$ on $[1, 27]$, and mixed-graph boundary witnesses $P_4$ and $K_2 \sqcup K_{1,2}$ |
| [`../arxiv-2402.01346.lean`](Papers/arxiv_2402_01346/) | 135 | Pure-import umbrella module `Papers.arxiv_2402_01346` |

## Source Correspondence

All line numbers refer to
`randic-short-v2.tex`
(`arXiv:2402.01346v2`).

| Source Item | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Randić index, eq. (1) (line 23) & $R_\alpha(G)$ (line 28) | `SimpleGraph.randicIndex`, `SimpleGraph.generalRandicIndex` | `Randic` | Connected to `edgeDegreeSum` and `randicWeight` |
| $(r, s)$-biregularity (line 32) | `SimpleGraph.IsBiregularOfDegrees`, `isBiregularOfDegrees_self_iff`, `IsBiregularOfDegrees.generalRandicIndex_eq` | `Randic` | Equivalent to $r$-regularity when $r = s$; bipartite when $r \neq s$ |
| Degree-based index, eq. (2) (line 33) | `SimpleGraph.edgeDegreeSum` | `Degree` | Symmetric edge sum over `G.edgeFinset` |
| Dart-sum identity (lines 38–39) | `Papers.arxiv_2402_01346.edgeWeightSum_inv_degree_add_inv_degree_eq_card` | `DegreeRange` | $\sum_{uv \in E(G)} (d(u)^{-1} + d(v)^{-1}) = \lvert V \rvert$ for $\delta(G) \ge 1$ |
| **Theorem 1** (Section 2, lines 36–45) & upper bound remark (line 34) | `Papers.arxiv_2402_01346.edgeDegreeSum_ge_of_minDegree_le_maxDegree`, `edgeDegreeSum_eq_of_isBiregularOfDegrees`, `edgeDegreeSum_eq_iff_adj_kernel_eq`, `isBiregularOfDegrees_of_edgeDegreeSum_eq`, `edgeDegreeSum_eq_iff_isBiregularOfDegrees_of_unique`, `edgeDegreeSum_le_of_minDegree_le_maxDegree`, `edgeDegreeSum_le_eq_iff_isBiregularOfDegrees_of_unique`, `Papers.arxiv_2402_01346.haslegrave_degreeRange_bound`, `Papers.arxiv_2402_01346.exists_haslegrave_degreeRange_bound` | `DegreeRange` | Includes both lower and dual upper bounds and existential minimizer |
| **Corollary 2** (O–Shi, lines 46–52) | `Papers.arxiv_2402_01346.randicIndex_lower_of_minDegree_le_maxDegree`, `randicIndex_eq_lower_iff_isBiregularOfDegrees`, `randicIndex_le_half_card_of_one_le_minDegree`, `randicIndex_eq_half_card_iff_isComponentRegular`, `randicIndex_eq_half_card_iff_forall_toSimpleGraph_isRegular`, `Papers.arxiv_2402_01346.o_shi_randic_bounds` | `DegreeRange` | Upper bound equality phrased via both `IsComponentRegular` and regularity of every `c.toSimpleGraph` |
| Kernel optimization & thresholds (lines 71–85) | `Papers.arxiv_2402_01346.randicKernel`, `Papers.arxiv_2402_01346.randicInvKernel`, `Papers.arxiv_2402_01346.randicLowerThreshold`, `Papers.arxiv_2402_01346.randicUpperThreshold`, `randicKernel_self_Delta_le_of_le_lower`, `randicKernel_delta_Delta_le_of_between`, `randicKernel_self_delta_le_of_upper_le`, `randicKernel_le_self_delta_of_lt_neg_half`, `randicKernel_le_self_Delta_of_neg_half_lt` | `GeneralRandicKernel` | Proved via first-derivative unimodality |
| **Theorem 3** (repaired, lines 60–70) | `Papers.arxiv_2402_01346.generalRandicIndex_lower_of_le_threshold`, `generalRandicIndex_eq_lower_iff_isRegularOfDegree_of_lt_threshold`, `generalRandicIndex_eq_lower_at_lower_threshold`, `generalRandicIndex_lower_of_between_thresholds`, `generalRandicIndex_eq_lower_iff_isBiregularOfDegrees_of_between_thresholds`, `generalRandicIndex_lower_of_threshold_le`, `generalRandicIndex_eq_lower_iff_isRegularOfDegree_of_threshold_lt`, `generalRandicIndex_eq_lower_at_upper_threshold`, `generalRandicIndex_upper_of_lt_neg_half`, `generalRandicIndex_eq_upper_iff_isRegularOfDegree_of_lt_neg_half`, `generalRandicIndex_upper_of_neg_half_lt`, `generalRandicIndex_eq_upper_iff_isRegularOfDegree_of_neg_half_lt`, `Papers.arxiv_2402_01346.haslegrave_generalRandicIndex_classification` | `GeneralRandicExtremal` | Uses amended threshold ordering `randicLowerThreshold < randicUpperThreshold` for $c = \Delta / \delta > 1$ |
| Literal-statement refutations & boundary witnesses (lines 61–67, 80) | `Papers.arxiv_2402_01346.not_literal_theorem3_middle_regime_nonempty`, `counterexample_literal_theorem3_part1`, `not_literal_theorem3_part1`, `counterexample_literal_theorem3_part3`, `not_literal_theorem3_part3`, `not_convexOn_randicInvKernel_right`, `lower_boundary_witness_pathGraph_four`, `upper_boundary_witness_top_two_sum_completeBipartite_one_two` | `ErrataCounterexamples` | See `## Formalization Notes` |

## Verification

Run from the repository root:

```bash
lake build --no-ansi -q PaperLib.Combinatorics.TopologicalIndex 'Papers.arxiv_2402_01346'
lake exe runLinter --no-build PaperLib.Combinatorics.TopologicalIndex 'Papers.arxiv_2402_01346'
lake exe module-system PaperLib Papers
lake exe axioms --module PaperLib.Combinatorics.TopologicalIndex.Randic
lake exe axioms --module 'Papers.arxiv_2402_01346'
```
