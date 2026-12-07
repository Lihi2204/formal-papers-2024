# A Note on the Probability of a Groupoid Having Deficient Sets (`arXiv:2407.16766v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carles Cardó, *"A note on the probability of a groupoid having deficient
sets"*, `arXiv:2407.16766v1` (`arXiv:2407.16766v1`, submitted `2024-07-23`), inside
`namespace Papers.arxiv_2407_16766`.

## Formalization Notes

The notes below record compiled statement and proof discrepancies encountered while formalizing Carles
Cardó, *"A note on the probability of a groupoid having deficient sets"*, `arXiv:2407.16766v1`
(`arXiv:2407.16766v1`, submitted `2024-07-23`), in `anotedef.tex`.
Every item below is accompanied by a compiling counterexample or disproof on the canonical
finite-groupoid carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with the amended theorem.

---

### 1. Section 2, Remark 2.6 (`\label{Remark1}`, `anotedef.tex`, lines 222--223): Realizability of the Concrete Triangle Diagram

- **Compiled statement (`arXiv:2407.16766v1`, Section 2, Remark 2.6 / `\label{Remark1}`, lines 222--223)**:
  Considers the 3-vertex triangle diagram $G = (V, E, <, \ell)$ on $V = \{a, b, c\}$ with
  $a < b < c$, $E = \{\{a, b\}, \{b, c\}, \{a, c\}\}$, and edge labels printed as
  $\ell(\{a, b\}) = T_1$, $\ell(\{a, b\}) = T_4$, $\ell(\{a, b\}) = T_7$ (intended for the three
  edges $\{a, b\}, \{b, c\}, \{a, c\}$ respectively), asserting that $G$ is not the diagram of any
  configuration.
- **Discrepancy and counterexample**:
  With $\ell(\{a, b\}) = T_1$, $\ell(\{b, c\}) = T_4$, and $\ell(\{a, c\}) = T_7$, the 3-element
  groupoid `remark1Op` on `Fin 3` defined by $0 \cdot 0 = 2 \cdot 2 = 0$ and $i \cdot j = 1$
  otherwise gives $\{0, 1\}$ Cayley submatrix $\begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}$ ($T_1$),
  $\{1, 2\}$ submatrix $\begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$ ($T_4$), and $\{0, 2\}$
  submatrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($T_7$), realizing `remark1Diagram`
  (`Papers.arxiv_2407_16766.remark1_example_realizable` in
  `Papers/arxiv_2407_16766/DiagramCount.lean`).
- **Formalization**:
  The qualitative conclusion of Remark 2.6 holds: labelling $\{a, b\}$ and $\{b, c\}$ with $T_7$
  (forcing $a \cdot a = b \cdot b = c \cdot c$) and $\{a, c\}$ with $T_1$ (requiring
  $a \cdot a \ne c \cdot c$) yields a 3-edge triangle diagram `nonRealizableTriangleDiagram` that
  is not realizable on `Fin n` for any $n \in \mathbb{N}$
  (`Papers.arxiv_2407_16766.not_realizable_triangle_aux` and
  `Papers.arxiv_2407_16766.exists_nonRealizable_threeEdgeDiagram` in
  `Papers/arxiv_2407_16766/DiagramCount.lean`).

---

### 2. Section 2, Lemma 2.9 (`\label{Lemma3}`, `anotedef.tex`, lines 240--260): Definition of $\alpha(C)$ and Spanning-Path Step

- **Compiled statement (`arXiv:2407.16766v1`, Section 2, Lemma 2.9 / `\label{Lemma3}`, lines 240--250 & proof lines 255--260)**:
  Sets $\alpha(C) = |(\bigcup C) \cdot (\bigcup C)|$ and states (i) $\alpha(C) \le k(G) + c(G)$ and
  (ii) $\alpha(C) = 2 k(G)$ when $C$ is disjoint, using in the proof of Theorem 2.11 (line 291) that
  $\alpha(C)$ is invariant under configuration equivalence, and asserting in the proof of
  Lemma 2.9(i) (line 256) that every connected diagram is obtained by adding edges to a spanning
  path diagram.
- **Discrepancy and counterexamples**:
  1. Under the literal formula `literalAlpha op C` $= |(\bigcup C) \cdot (\bigcup C)|$, off-edge
     products between distinct deficient 2-sets in $C$ are unconstrained. On `Fin 12`, a disjoint
     2-configuration $C = \{\{0, 1\}, \{2, 3\}\}$ ($k = c = 2$) admits a realizing groupoid `op`
     whose $4 \times 4$ subtable on $\{0, 1, 2, 3\}$ takes $12$ distinct values, giving
     `literalAlpha op C = 12 > 4 = 2 * k = k + c`
     (`Papers.arxiv_2407_16766.lemma3_literalAlpha_counterexample` in
     `Papers/arxiv_2407_16766/ConfigAsymptotics.lean`).
  2. Replacing $(\bigcup C) \cdot (\bigcup C)$ by $\bigcup_{D \in C} (D \cdot D)$ (`unionEdgeAlpha`)
     can also violate Lemma 2.9(ii) and diagram-equivalence invariance when distinct edges share
     output values: on `Fin 4`, two groupoids realizing the same disjoint 2-configuration give
     `unionEdgeAlpha` equal to $2 \ne 4 = 2k$ and $4$ respectively
     (`Papers.arxiv_2407_16766.lemma3_unionEdgeAlpha_counterexample` and
     `Papers.arxiv_2407_16766.lemma3_unionEdgeAlpha_not_invariant` in
     `Papers/arxiv_2407_16766/ConfigAsymptotics.lean`).
  3. In the proof of Lemma 2.9(i), the connected 4-vertex star diagram $K_{1, 3}$ (`starK13Diagram`,
     realized on `Fin 4` via `starK13Diagram_realizable`) has no Hamiltonian path and no spanning
     subgraph isomorphic to `SimpleGraph.pathGraph 4`
     (`Papers.arxiv_2407_16766.starK13_no_hamiltonian_path` in
     `Papers/arxiv_2407_16766/ConfigAsymptotics.lean`).
- **Formalization**:
  Matching Remark 2.10 (line 251: *"the number of necessary parameters to describe the partial
  groupoid"*), `paramAlpha G` (`Config.alpha C`) is defined as the number of equivalence classes of
  the partial-groupoid domain $\bigcup_{D \in C} (D \times D)$ under the equivalence relation
  `paramRel G` generated by the type-equality constraints of the labelled edges. Under `paramAlpha`
  (proved by spanning-forest / cycle-rank induction rather than spanning paths), diagram-equivalence
  invariance, Lemma 2.9(i)--(v), the realization upper bound `card_realizes_le`, and Theorem 2.11
  hold in full (`Papers.arxiv_2407_16766.paramAlpha_le_k_add_c`,
  `Papers.arxiv_2407_16766.Config.IsDisjoint.alpha_eq`, and
  `Papers.arxiv_2407_16766.GroupoidDiagram.Equiv.paramAlpha_eq` in
  `Papers/arxiv_2407_16766/PartialGroupoid.lean`).

---

### 3. Section 2, Proof of Theorem 2.11 (`\label{TheoremProb}`, `anotedef.tex`, lines 280--282): Bonferroni Inequality Directions

- **Compiled statement (`arXiv:2407.16766v1`, Section 2, proof of Theorem 2.11, lines 280--282)**:
  For $1 < 2K \le \binom{n}{2}$, displays
  $\sum_{k=1}^{2K-1} (-1)^{k+1} S_k \le \bigl|\bigcup_D \mathcal{G}_D^n\bigr| \le
  \sum_{k=1}^{2K} (-1)^{k+1} S_k$.
- **Discrepancy and counterexample**:
  Because $(-1)^{k+1}$ is $+1$ for odd $k$ (e.g. $K = 1$ gives the union sum $S_1$) and $-1$ for
  even $k$, both printed inequality directions are reversed whenever a groupoid admits at least
  three deficient 2-element subsets. Specifically, at $n = 4, K = 1$ (satisfying
  $1 < 2 \cdot 1 \le \binom{4}{2} = 6$), the groupoid `bonferroniCounterOp` defined by
  $a \cdot b = 0$ if $a = b = 0$ and $1$ otherwise makes $\{0, 1\}, \{0, 2\}, \{0, 3\}$ deficient of
  type $T_1$, forcing strict reverse inequalities $S_1 - S_2 < \bigl|\bigcup_D \mathcal{G}_D^4\bigr|
  < S_1$ both for the literal deficient-set family $\mathcal{G}_D^4$
  (`Papers.arxiv_2407_16766.bonferroni_paper_deficient_counterexample`) and for the proper-type
  `intersectionSum` family (`Papers.arxiv_2407_16766.bonferroni_paper_proper_counterexample` in
  `Papers/arxiv_2407_16766/MainTheorem.lean`).
- **Formalization**:
  The odd partial sum up to $2K - 1$ is an upper bound and the even partial sum up to $2K$ is a
  lower bound (`Papers.arxiv_2407_16766.bonferroni_even_le`,
  `Papers.arxiv_2407_16766.bonferroni_le_odd`,
  `Papers.arxiv_2407_16766.bonferroni_proper_even_le`, and
  `Papers.arxiv_2407_16766.bonferroni_proper_le_odd` in
  `Papers/arxiv_2407_16766/MainTheorem.lean`). Because both partial sums converge to
  $1 - e^{-7/2}$, Theorem 2.11 itself is unaffected.

---

### 4. Section 3 (`anotedef.tex`, lines 321--323): 2-Element Deficient Sets for Arity $d > 2$

- **Compiled statement (`arXiv:2407.16766v1`, Section 3, lines 321--323)**:
  States that for a random $d$-ary operation with $d > 2$, the limiting probability of having a
  2-element deficient set is $1 - \exp\bigl(-\frac{1}{2}\genfrac{\{}{\}}{0pt}{}{2^d}{2}\bigr) =
  1 - \exp\bigl(\frac{1 - 2^{2^d - 1}}{2}\bigr)$.
- **Discrepancy and disproof**:
  For a fixed 2-element subset $X \subseteq \mathrm{Fin}\,n$, fixing a 2-block partition of its
  $2^d$ Cayley-table entries leaves $n(n - 1)$ ordered value pairs out of $n^{2^d}$ possibilities,
  so the expected number of 2-element deficient sets is $\binom{n}{2} \cdot O(n^{2 - 2^d}) =
  O(n^{4 - 2^d})$. Whenever $d > 2$, we have $2^d \ge 8 > 4$, so the probability tends to $0$,
  whereas $1 - \exp\bigl((1 - 2^{2^d - 1}) / 2\bigr) > 0$
  (`Papers.arxiv_2407_16766.paper_ary_two_formula_pos_of_gt_two` and
  `Papers.arxiv_2407_16766.not_tendsto_paper_ary_two_formula` in
  `Papers/arxiv_2407_16766/AryGeneralization.lean`).
- **Formalization**:
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_deficientAry_two_of_gt_two` proves that for all
  $d > 2$, the probability that a random $d$-ary operation on `Fin n` admits a 2-element deficient
  set converges to $0$ as $n \to \infty$ (while at $d = 2$ the formula evaluates to
  $1 - e^{-7/2}$, matching Theorem 2.11).

---

### 5. Section 3 (`anotedef.tex`, lines 337--345): 3-Element Sets of Exceedance 3

- **Compiled statements (`arXiv:2407.16766v1`, Section 3, lines 337--345)**:
  1. States the disjoint 3-hypergraph recurrence $|\mathcal{D}_{k, n}^3 / {\sim}| =
     2646 \frac{(3k - 1)(3k - 2)}{2} |\mathcal{D}_{k - 1, n}^3 / {\sim}|$ for $n \ge 3k$
     (lines 337--338).
  2. Writes the closed form $|\mathcal{D}_{k, n}^3 / {\sim}| =
     2646^k \frac{1}{2^k} \frac{(3(k - 1))!}{(3(k - 1))!\!!\!!}$ (line 339) and substitutes it into
     the alternating series $\sum_{k=1}^\infty (-1)^{k+1} \bigl(\frac{2646}{2}\bigr)^k
     \frac{(3(k - 1))!}{(3(k - 1))!\!!\!!} \frac{1}{(3k)!} = 1 - e^{-441}$ (lines 342--345).
  3. Conjectures (line 340) that the non-disjoint configuration sum tends to $0$ as $n \to \infty$,
     yielding limiting probability $1 - e^{-441}$ for having a 3-element set of exceedance at most
     $3$.
- **Discrepancies and disproofs**:
  1. **Order threshold $n \ge 6$ at $k = 1$**: A 3-element set $X$ of exceedance $3$ satisfies
     $|X \cdot X| = 6$, which is impossible when $n < 6$; thus for $3 \le n < 6$ and $k = 1$,
     $|\mathcal{D}_{1, n}^3 / {\sim}| = 0 \ne 2646$
     (`Papers.arxiv_2407_16766.disjointHyperConfig3_paper_recurrence_ne_at_one` in
     `Papers/arxiv_2407_16766/HypergraphAsymptotics.lean`).
  2. **Shifted index $3(k - 1)$ vs. $3k$**: At $k = 1$ and $n \ge 6$,
     $|\mathcal{D}_{1, n}^3 / {\sim}| = 2646$, whereas $2646^1 \cdot \frac{1}{2} \cdot \frac{0!}{0!\!!\!!}
     = 1323$ (`Papers.arxiv_2407_16766.disjointHyperConfig3_paper_formula_ne_at_one`), and the
     printed series has $k = 1$ term $441 / 2 \ne 441$ and does not sum to $1 - e^{-441}$
     (`Papers.arxiv_2407_16766.paper_exceedanceThree_series_term_ne_at_one` and
     `Papers.arxiv_2407_16766.not_hasSum_paper_exceedanceThree_series`).
  3. **Divergence of the $k = 2$ non-disjoint sum**: Unlike Lemma 2.9 for 2-element deficient sets,
     two 3-element subsets $e_1 = \{a, b, c\}$ and $e_2 = \{a, b, d\}$ sharing a 2-element
     intersection $S = \{a, b\}$ on which $S \cdot S = \{x\}$ (type $T_0$) use $1 + 5 + 5 = 11$
     distinct output values across $14$ Cayley-table cells; summing over the
     $\binom{n}{2}\binom{n - 2}{2} = \Theta(n^4)$ such pairs contributes $\Theta(n^{4 + 11 - 14}) =
     \Theta(n) \to +\infty$ to the $k = 2$ non-disjoint sum
     (`Papers.arxiv_2407_16766.tendsto_nonDisjointThreePairSum_atTop` in
     `Papers/arxiv_2407_16766/HypergraphAsymptotics.lean`).
- **Repairs**:
  For $3k \le n$ and ($k = 0$ or $6 \le n$), the recurrence holds
  (`Papers.arxiv_2407_16766.card_disjointHyperConfig3Quotient_succ`), the repaired closed form
  $|\mathcal{D}_{k, n}^3 / {\sim}| = (2646 / 2)^k \frac{(3k)!}{(3k)!\!!\!!}$ holds
  (`Papers.arxiv_2407_16766.card_disjointHyperConfig3Quotient_eq`), and the repaired disjoint
  Poisson series converges to $1 - e^{-441}$
  (`Papers.arxiv_2407_16766.hasSum_repaired_exceedanceThree_series`). Furthermore, by Section 3's
  general Paley--Zygmund bound at $s = 3, \varepsilon = 3 = 3^2 - 2 \cdot 3$, the probability of
  admitting a 3-element subset of exceedance $3$ (or $\le 3$) is bounded away from zero by at least
  $1 / 8$ for all sufficiently large $n$
  (`Papers.arxiv_2407_16766.eventually_probReal_exists_exceedance_ge`).

---

### 6. Section 3 (`anotedef.tex`, line 346): Upper Bound $\varepsilon \le s^2 - s$ for Exact Exceedance

- **Compiled statement (`arXiv:2407.16766v1`, Section 3, line 346)**:
  States that for $s > 1$, the probability of a random groupoid having an $s$-element subset with
  exceedance $\varepsilon \ge s^2 - 2s$ is not null.
- **Discrepancy and counterexample**:
  Under the exact exceedance definition $|X \cdot X| = |X| + \varepsilon$ (lines 326--327), every
  $s$-element subset satisfies $|X \cdot X| \le s^2$, so $\varepsilon \le s^2 - s$
  (`Papers.arxiv_2407_16766.opExceedance_le_sq_sub`). Whenever $\varepsilon > s^2 - s$ (for
  example $s = 2, \varepsilon = 3$), the exact-exceedance probability is identically $0$ for every
  $n \in \mathbb{N}$ (`Papers.arxiv_2407_16766.probReal_exists_exceedance_eq_zero_of_gt` and
  `Papers.arxiv_2407_16766.tendsto_probReal_exists_exceedance_two_three_eq_zero` in
  `Papers/arxiv_2407_16766/ExceedanceGeneral.lean`).
- **Repairs**:
  1. For **exact exceedance** (`opExceedance op X = ε`) across the full feasible range
     $s^2 - 2s \le \varepsilon \le s^2 - s$, the probability is eventually at least $1 / (2 + s!)$
     and therefore does not tend to $0$
     (`Papers.arxiv_2407_16766.eventually_probReal_exists_exceedance_ge` and
     `Papers.arxiv_2407_16766.not_tendsto_probReal_exists_exceedance_eq_zero`).
  2. Under the **exceedance-at-most** reading (`opExceedance op X ≤ ε`, matching line 341), the
     probability is eventually at least $1 / (2 + s!)$ for all $\varepsilon \ge s^2 - 2s$ without an
     upper cap (`Papers.arxiv_2407_16766.eventually_probReal_exists_exceedance_le` and
     `Papers.arxiv_2407_16766.not_tendsto_probReal_exists_exceedance_le_zero`).

## Source & Attribution

- **Title**: *A note on the probability of a groupoid having deficient sets*
- **Author(s)**: Carles Cardó
- **Copyright**: Copyright © 2024 Carles Cardó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.16766 (`arXiv:2407.16766v1` / `arXiv:2407.16766v1`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, theorems, and generalizations from the compiled preprint
`anotedef.tex` (`arXiv:2407.16766v1`) are formalized under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
megatheorems and zero open-conjecture hypotheses. Where the preprint contains minor statement or
proof discrepancies (notably the concrete 3-edge example in Remark 2.6, the formula for $\alpha(C)$
and spanning-path step in Lemma 2.9, the reversed Bonferroni inequality signs in the proof of
Theorem 2.11, and three boundary or asymptotic claims in Section 3's exploratory generalizations),
both explicit finite-carrier counterexamples/disproofs and the sharp amended theorems are
formalized; see `## Formalization Notes` for details. Note that Section 3 (line 340)
explicitly phrases the vanishing of the general $k$-hypergraph non-disjoint sum for 3-element sets
of exceedance $3$ as a conjecture; `HypergraphAsymptotics.lean` disproves that conjecture at $k = 2$
while `ExceedanceGeneral.lean` establishes positive asymptotic lower bounds via the second-moment
method.

## Module Architecture

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2407_16766.lean` | Top-level umbrella re-exporting all 12 paper modules. |
| `Papers/arxiv_2407_16766/Defs.lean` | Magma and $d$-ary deficiency (`IsDeficient`, `IsDeficientOp`, `IsDeficientAry`), subset exceedance (`exceedance`, `HasExceedance`, `opExceedance`), uniform probability measures (`uniformGroupoidMeasure`, `uniformAryOpMeasure`), Definition 1.1 Cayley-table types $T_0, \dots, T_7$, uniqueness of the type decomposition, and count random variables $X_{t, n}$ and $X_n$. |
| `Papers/arxiv_2407_16766/Observations.lean` | Section 1 Observations (i) and (ii): exact single-pair probabilities $1 / n^3$ and $(n - 1) / n^3$, vanishing of type-$T_0$ deficient sets, asymptotic equivalence of $X_n$ and $\sum_{t=1}^7 X_{t, n}$, and the $1 / 2$ union bound. |
| `Papers/arxiv_2407_16766/Diagram.lean` | Section 2 Definitions 2.1, 2.2, and 2.4 and Lemma 2.3: $k$-configurations (`Config`), disjoint sums, labelled groupoid diagrams (`GroupoidDiagram`), diagram equivalence and `Fin` normalization, bijection with `TauCeti.PerfectMatching`, count $7^k (2k - 1)!!$, and disjointness characterization via perfect matchings. |
| `Papers/arxiv_2407_16766/DiagramCount.lean` | Section 2 Example 2.5 (6 unlabelled 2-edge graphs and 294 labelled 2-edge diagrams), Remark 2.6 (`\label{Remark1}`: realizability of all 2-edge diagrams, realizability of the paper's 3-edge example, and repaired non-realizable 3-edge witness), and Lemma 2.7 quotient bounds, disjoint counts, and binomial class sizes. |
| `Papers/arxiv_2407_16766/PartialGroupoid.lean` | Section 2 Definition 2.8 partial groupoid graph $X^*$, diagram domain, parameter equivalence closure `paramRel` and `paramAlpha`, entry count `configBeta`, Remark 2.10 interpretation, equivalence invariance, and amended Lemma 2.9(i)--(v). |
| `Papers/arxiv_2407_16766/ConfigAsymptotics.lean` | Counterexamples for Lemma 2.9's literal/union-of-squares $\alpha$ formulas and spanning-path claim, realization bounds `card_realizes_le` and `card_realizes_disjoint`, and the $k$-th inclusion-exclusion limit $(7 / 2)^k / k!$. |
| `Papers/arxiv_2407_16766/MainTheorem.lean` | Finite Bonferroni inequalities, exponential partial-sum bounds, numerical enclosures $1 - 1 / \sqrt{e^7} \in (0.9698, 0.9699)$ and $1 - 1 / \sqrt{e} \in (0.3934, 0.3935)$, and Theorem 2.11 (`\label{TheoremProb}`: `theorem_prob_exists_deficient_two`, `tendsto_probReal_countDeficientTwo_pos`). |
| `Papers/arxiv_2407_16766/PoissonIndependence.lean` | Joint and marginal $\mathrm{Poisson}(1 / 2)$ limits of $(X_{1, n}, \dots, X_{7, n})$, single-type existence probability $1 - 1 / \sqrt{e}$, mutual asymptotic independence (`tendsto_probReal_joint_eq_prod_marginals`), and 7-fold Cauchy product convolution recovering $\mathrm{Poisson}(7 / 2)$ (`tendsto_probReal_countDeficientTwo_eq`). |
| `Papers/arxiv_2407_16766/AryGeneralization.lean` | Section 3 $d$-ary generalization: finite-$n$ union bound $\binom{n}{s}^2 (s / n)^{s^d}$, vanishing for $s \ge 3$ (`tendsto_probReal_exists_deficientAry_ge_three`), Stirling identities for $\genfrac{\{}{\}}{0pt}{}{2^d}{2}$, and repaired zero limit for $d > 2$, $s = 2$. |
| `Papers/arxiv_2407_16766/HypergraphDiagrams.lean` | Section 3 3-element exceedance $\le 2$ vanishing ($18002 [n]_5 n^{-9} \binom{n}{3} \to 0$), $\genfrac{\{}{\}}{0pt}{}{9}{6} = 2646$, 3-uniform hypergraph diagrams (`HyperDiagram3`, `HyperConfig3` via `TauCeti.UniformHypergraph`), quotient bound $2646^k 2^{\binom{3k}{3}}$, and disjoint recurrence. |
| `Papers/arxiv_2407_16766/HypergraphAsymptotics.lean` | Section 3 triple factorial (`tripleFactorial`), repaired disjoint closed form $(2646 / 2)^k \frac{(3k)!}{(3k)!\!!\!!}$, repaired alternating series summing to $1 - e^{-441}$, and divergence to $+\infty$ of `nonDisjointThreePairSum`. |
| `Papers/arxiv_2407_16766/ExceedanceGeneral.lean` | Section 3 general subset exceedance: universal upper bound $|X \cdot X| - |X| \le |X|^2 - |X|$, Paley--Zygmund lower bound $1 / (2 + s!)$ for exact exceedance in $s^2 - 2s \le \varepsilon \le s^2 - s$, and non-vanishing exceedance-at-most for all $\varepsilon \ge s^2 - 2s$. |

## Main Formalized Results

- **Theorem 2.11** (`Papers.arxiv_2407_16766.theorem_prob_exists_deficient_two` and
  `Papers.arxiv_2407_16766.tendsto_probReal_countDeficientTwo_pos`):
  $$\lim_{n \to \infty} \Pr(X_n \ge 1) = 1 - \frac{1}{\sqrt{e^7}} \in (0.9698, 0.9699).$$
- **Asymptotic $\mathrm{Poisson}(1 / 2)$ marginals, mutual independence, and $\mathrm{Poisson}(7 / 2)$ convolution**
  (`tendsto_probReal_joint_countProperType_eq`, `tendsto_probReal_countProperType_pos`,
  `tendsto_probReal_joint_eq_prod_marginals`, `tendsto_probReal_countDeficientTwo_eq`):
  $$\lim_{n \to \infty} \Pr(X_{t, n} \ge 1) = 1 - \frac{1}{\sqrt{e}} \in (0.3934, 0.3935) \quad (1 \le t \le 7),$$
  $$\lim_{n \to \infty} \Pr(X_n = m) = e^{-7/2} \frac{(7 / 2)^m}{m!}.$$
- **Higher-arity vanishing** (`tendsto_probReal_exists_deficientAry_ge_three`,
  `tendsto_probReal_exists_deficientAry_two_of_gt_two`):
  for $d \ge 2, s \ge 3$ and for $d > 2, s = 2$, a random $d$-ary algebra on `Fin n` admits an
  $s$-element deficient set with probability tending to $0$.
- **General subset exceedance** (`eventually_probReal_exists_exceedance_ge`,
  `eventually_probReal_exists_exceedance_le`):
  for every $s \ge 2$ and every integer $\varepsilon$ with $s^2 - 2s \le \varepsilon \le s^2 - s$,
  the probability that a random groupoid of order $n$ admits an $s$-element subset of exact
  exceedance $\varepsilon$ is eventually at least $1 / (2 + s!)$.
