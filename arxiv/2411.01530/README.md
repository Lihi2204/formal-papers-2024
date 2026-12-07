# Extremizing Antiregular Graphs by Modifying Total $\sigma$-Irregularity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)
of:

> Martin Knor, Riste Škrekovski, Slobodan Filipovski, Darko Dimitrov,
> *"Extremizing antiregular graphs by modifying total $\sigma$-irregularity"*,
> `arXiv:2411.01530`.

## Formalization Notes

The items below document the six statement discrepancies found while formalizing the compiled
preprint `irreg-revision.tex` (`arXiv:2411.01530`, dated
2024-11-03). Each entry cites the compiled `.tex` location, supplies a
Lean counterexample on genuine domain objects satisfying the paper's standing assumptions, and
records the sharp repaired Lean theorem.

---

### 1. Modified Erdős–Gallai criterion (`\label{te-erdos-gallai-modified}`, `irreg-revision.tex:143-149`)

- **Source statement**: For any integer $n \ge 1$ and non-increasing sequence
  $d_1 \ge d_2 \ge \dots \ge d_n$ (of non-negative integers, per line 141), there exists a simple
  graph on $n$ vertices with degrees $d_1, \dots, d_n$ if and only if $\sum_{i=1}^n d_i$ is even
  and $d_1 + \dots + d_k \le k(k - 1) + \sum_{i=k+1}^n \min(k, d_i)$ for all $1 \le k \le n - 1$.
- **Note**: At $n = 1$, the prefix range $1 \le k \le n - 1 = 0$ is empty, so condition (2)
  holds vacuously. Taking $d = (2)$ gives a non-increasing non-negative integer sequence with even
  sum $2$ satisfying both (1) and (2), yet no simple graph on $1$ vertex can have a vertex of degree
  $2$.
- **Lean counterexample**: `Papers.arxiv_2411_01530.erdos_gallai_modified_n_eq_one_counterexample`
  in `Papers/arxiv_2411_01530/GeneralGraphs.lean` proves for `![2] : Fin 1 → ℕ` that it is
  antitone, has even sum, vacuously satisfies `1 ≤ k → k ≤ 1 - 1 → IsErdosGallaiPrefix ![2] k`,
  and satisfies `¬ IsGraphical ![2]`.
- **Lean repairs**:
  - `Papers.arxiv_2411_01530.erdos_gallai_modified_of_two_le` establishes the exact two-condition
    characterization for all `2 ≤ n` (where $k = 1$ forces $d_1 \le n - 1$ and $k = n$ follows).
  - `Papers.arxiv_2411_01530.erdos_gallai_modified_of_one_le` establishes the characterization for
    all `1 ≤ n` when extending the prefix bound to `1 ≤ k ≤ n`.

---

### 2. Figure 1 caption irregularity values (`\label{fig-different}`, `irreg-revision.tex:161-163`)

- **Source statement**: The prose (`irreg-revision.tex:155-156`) cites Figure 1
  as two distinct graphs with the same degree sequence $1, 1, 1, 2, 2, 2, 3$ and different
  $\sigma$-irregularity. The caption (`irreg-revision.tex:161-163`) states that $G_1, G_2$ have
  degree sequence $1, 1, 1, 2, 2, 2, 3$, Albertson irregularities $\mathrm{irr}(G_1) = 10$ and
  $\mathrm{irr}(G_2) = 8$, and total irregularity $\mathrm{irr}_t(G_1) = \mathrm{irr}_t(G_2) = 22$
  (evaluated directly from the compiled degree-sequence specification in lines 155–163).
- **Note**: For *any* 7-vertex simple graph $G$ with degree sequence $(1, 1, 1, 2, 2, 2, 3)$
  (three vertices of degree $1$, three of degree $2$, one of degree $3$):
  1. Total irregularity $\mathrm{irr}_t(G)$ depends only on the degree counts and equals
     $3 \cdot 3 \cdot |1 - 2| + 3 \cdot 1 \cdot |2 - 3| + 3 \cdot 1 \cdot |1 - 3| = 9 + 3 + 6 = 18$,
     never $22$ (meanwhile $\sigma_t(G) = 9 \cdot 1 + 3 \cdot 1 + 3 \cdot 4 = 24$).
  2. Every edge incident to the unique degree-$3$ vertex has imbalance at most $2$, and every edge
     not incident to it joins degrees in $\{1, 2\}$ and has imbalance at most $1$. Since
     $|E(G)| = 12/2 = 6$ with $3$ edges at the degree-$3$ vertex, $\mathrm{irr}(G) \le 3 \cdot 2 + 3 \cdot 1 = 9$,
     so $\mathrm{irr}(G_1) = 10$ is impossible.
  By contrast, the two 7-vertex trees `sameDegTree₁` and `sameDegTree₂` with degree sequence
  $(1, 1, 1, 2, 2, 2, 3)$ realize $\sigma(T_1) = 10$ and $\sigma(T_2) = 8$ (while sharing
  $\mathrm{irr}(T_1) = \mathrm{irr}(T_2) = 6$, $\mathrm{irr}_t = 18$, and $\sigma_t = 24$),
  indicating that the caption likely swapped $\sigma$ with $\mathrm{irr}$ and miscalculated
  $\mathrm{irr}_t$.
- **Lean counterexample**: `Papers.arxiv_2411_01530.albertsonIrregularity_le_nine_and_irrTotal_eq_eighteen_of_degCounts`
  in `Papers/arxiv_2411_01530/GeneralGraphs.lean` proves for every 7-vertex simple graph `G` with
  degree counts `(3, 3, 1)` on `{1, 2, 3}` that `G.albertsonIrregularity ≤ 9` and
  `pairPowerDeviation 1 (fun v ↦ G.degree v) = 18`.
- **Formalization**: `Papers.arxiv_2411_01530.same_deg_seq_distinct_sigmaIrregularity_witness`
  constructs the non-isomorphic trees `sameDegTree₁` and `sameDegTree₂` realizing the prose claim
  with $\sigma(T_1) = 10 \ne 8 = \sigma(T_2)$, $\sigma_t = 24$, $\mathrm{irr}_t = 18$, and
  $\mathrm{irr} = 6$.

---

### 3. Converse direction of binary-gap sequence characterization (`\label{cor:se:bin}`, `irreg-revision.tex:259-263`)

- **Source statement**: For $n \ge 4$, $f(n) = \log_{n-2}\!\left(\frac{\binom{n}{2} - 1}{\binom{n}{2} - 2}\right)$,
  and a sequence $S = \{a_i\}_{i=1}^n$ of integers with $1 \le a_i \le n - 1$, $\sigma_t^{f(n)}(S)$
  is maximal if and only if $\{a_1, a_2, \dots, a_n\} = \{1, 2, \dots, n - 1\}$.
- **Note**: While achieving the full set $\{1, \dots, n - 1\}$ is necessary for maximality,
  the converse fails whenever $n \ge 4$: any such sequence repeats one value $r \in \{1, \dots, n - 1\}$
  twice, and the repeated value maximizes its contribution iff $r = 1$ or $r = n - 1$. At $n = 4$
  and $f(4) = \log_2(5/4)$, $S = (1, 2, 2, 3)$ satisfies $1 \le a_i \le 3$ and $\{1, 2, 2, 3\} = \{1, 2, 3\}$,
  yet attains $\sigma_t^{f(4)}(S) = 21/4 < 11/2 = \sigma_t^{f(4)}(1, 2, 3, 3)$.
- **Lean counterexample**: `Papers.arxiv_2411_01530.cor_se_bin_converse_counterexample` in
  `Papers/arxiv_2411_01530/IntegerSequences.lean`.
- **Formalization**: `Papers.arxiv_2411_01530.cor_se_bin_only_if` proves the forward implication as
  stated, and `Papers.arxiv_2411_01530.cor_se_bin_iff` proves the sharp equivalence: maximality
  holds if and only if `Finset.univ.image S = Finset.Icc 1 (n - 1)` and either `1` or `n - 1`
  occurs with multiplicity `2`.

---

### 4. Converse direction of linear-gap sequence characterization (`\label{thm:se_lin}`, `irreg-revision.tex:269-273`)

- **Source statement**: For $n \ge 4$, $f(n) = \log_{n-2}\frac{n - 1}{n - 2}$, and a sequence
  $S = \{a_i\}_{i=1}^n$ of integers with $1 \le a_i \le n - 1$, $\sigma_t^{f(n)}(S)$ is maximal if
  and only if $\{a_1, a_2, \dots, a_n\} = \{1, 2, \dots, n - 1\}$ or ($n = 4$ and $S = (1, 1, 3, 3)$).
- **Note**: For the same reason as in Corollary `\label{cor:se:bin}`, achieving
  $\{1, \dots, n - 1\}$ is not sufficient for maximality when the repeated element lies strictly
  between $1$ and $n - 1$. At $n = 4$ and $f(4) = \log_2(3/2)$, $S = (1, 2, 2, 3)$ satisfies
  $1 \le a_i \le 3$ and $\{1, 2, 2, 3\} = \{1, 2, 3\}$, yet attains
  $\sigma_t^{f(4)}(S) = 11/2 < 6 = \sigma_t^{f(4)}(1, 1, 2, 3) = \sigma_t^{f(4)}(1, 1, 3, 3)$.
  (Additionally, in the $n = 4$ exceptional case, any permutation of $(1, 1, 3, 3)$, i.e. two $1$s
  and two $3$s, achieves the maximum $6$.)
- **Lean counterexample**: `Papers.arxiv_2411_01530.thm_se_lin_converse_counterexample` in
  `Papers/arxiv_2411_01530/IntegerSequences.lean`.
- **Formalization**: `Papers.arxiv_2411_01530.thm_se_lin_only_if` proves the forward implication,
  and `Papers.arxiv_2411_01530.thm_se_lin_iff` proves the sharp equivalence: maximality holds if
  and only if either `Finset.univ.image S = Finset.Icc 1 (n - 1)` with `1` or `n - 1` occurring
  twice, or `n = 4` with two `1`s and two `3`s.

---

### 5. Asymptotic remark on $(n - 2)^{1/n}$ (`irreg-revision.tex:312`)

- **Source statement**: The remark following Problem `\label{prob:1/n}` states that
  $\lim_{n \to \infty} (n - 2)^{f(n)} = 1$ when $f(n) = \log_{n-2}\frac{n-1}{n-2}$, while
  $\lim_{n \to \infty} (n - 2)^{f(n)} = \infty$ when $f(n) = \frac{1}{n}$.
- **Note**: When $f(n) = 1/n$, we have $n - 2 < 2^n$ for all $n \ge 3$, so
  $(n - 2)^{1/n} < 2$ identically and $(n - 2)^{1/n} \not\to \infty$. The actual limit is $1$.
- **Lean counterexample**: `Papers.arxiv_2411_01530.rpow_one_div_sub_two_lt_two` and
  `Papers.arxiv_2411_01530.not_tendsto_atTop_rpow_one_div_sub_two` in
  `Papers/arxiv_2411_01530/GeneralGraphs.lean`.
- **Formalization**: `Papers.arxiv_2411_01530.tendsto_rpow_one_div_sub_two` proves
  `Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1)` (alongside
  `Papers.arxiv_2411_01530.tendsto_rpow_logb_sub_one` for the logarithmic threshold exponent).

---

### 6. Tree prose remark for $f(n) = 1/n$ ($n \ge 5$) (`irreg-revision.tex:368`)

- **Source statement**: After Theorem `\label{thm:min_tree}`, the remark observes that $S_n$ need
  not attain the second smallest value of $\sigma_t^{f(n)}$ when
  $f(n) > \log_{n-2}\!\left(\frac{2n - 4}{n - 1}\right)$, and illustrates this by claiming that
  for $f(n) = 1/n$ and $n \ge 5$, one has $\sigma_t^{f(n)}(Y_n) < \sigma_t^{f(n)}(S_n)$, where
  $Y_n$ is obtained from the claw $S_4$ by subdividing one edge $n - 4$ times.
- **Note**: Both parts of the $f(n) = 1/n$ example reverse for every $n \ge 5$:
  1. Since $\frac{2n - 4}{n - 1} \ge \frac{3}{2}$ and $n - 2 < (3/2)^n$ for all $n \ge 5$, we have
     $\frac{1}{n} < \log_{n-2}\!\left(\frac{2n - 4}{n - 1}\right)$, so $f(n) = 1/n$ lies in the
     sub-threshold regime (where $S_n$ is strictly minimal and $P_n$ is strictly second-minimal).
  2. Moreover, $n - 2 < (7/4)^n$ for $n \ge 5$ yields $(n - 2)^{1/n} < 7/4 \le \frac{4n - 13}{n - 1}$,
     whence $\sigma_t^{1/n}(S_n) = (n - 1)(n - 2)^{1/n} < 4n - 13 < (4n - 16) + 3 \cdot 2^{1/n} = \sigma_t^{1/n}(Y_n)$.
     (At $n = 5$, $\sigma_t^{1/5}(S_5) = 4 \cdot 3^{1/5} < 4 + 3 \cdot 2^{1/5} = \sigma_t^{1/5}(Y_5)$.)
- **Lean counterexample**: `Papers.arxiv_2411_01530.one_div_lt_treeThreshold`,
  `Papers.arxiv_2411_01530.starGraph_lt_subdividedClawFin_one_div`, and
  `Papers.arxiv_2411_01530.remark_one_over_n_counterexample` in
  `Papers/arxiv_2411_01530/Trees.lean`.
- **Formalization**: `Papers.arxiv_2411_01530.subdividedClawFin_lt_starGraph_of_one_le` (and
  `subdividedClawFin_lt_starGraph_one` at $p = 1$) proves the intended super-threshold inequality:
  for every $n \ge 5$ and $p \ge 1$, both `treeThreshold n < p` and
  `(subdividedClawFin n).sigmaTotalPowerIrregularity p < (starGraph ⟨0, _⟩).sigmaTotalPowerIrregularity p`
  hold (e.g., at $n = 5, p = 1$, $\sigma_t^1(P_5) = 6 < \sigma_t^1(Y_5) = 10 < \sigma_t^1(S_5) = 12$).

## Source & Attribution

- **Title**: *Extremizing antiregular graphs by modifying total $\sigma$-irregularity*
- **Author(s)**: Martin Knor, Riste Škrekovski, Slobodan Filipovski, Darko Dimitrov
- **Copyright**: Copyright © 2024 Martin Knor, Riste Škrekovski, Slobodan Filipovski, Darko Dimitrov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01530 (`arXiv:2411.01530v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upfront Boundaries

- **Source**: `irreg-revision.tex` (`arXiv:2411.01530`, dated
  `2024-11-03`; licensed under CC BY 4.0 per `SOURCE_LICENSE.txt`).
- **Proved results**: Every formalizable theorem, corollary, graph/sequence identity, asymptotic
  comparison, and structural witness across Section 1 and Sections 2.1–2.3 is proved under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  subject to six compiled-source statement discrepancies proved false by counterexample and sharply
  repaired in `## Formalization Notes`.
- **Open problems and conjectures**: The paper's five open problems and conjectures are formalized as
  `Prop` predicates rather than proved theorems:
  - `ProblemOneOverN` (`\label{prob:1/n}`, verified analytically at `n = 4` in
    `problemOneOverN_fin_four`)
  - `ProblemConstC` / `ProblemConstCAll`
  - `ProblemMaxTree` (`\label{prob:max_tree}`, with existence via finiteness in
    `exists_problemMaxTree`)
  - `ConjectureChemicalOneOverN` and `ConjectureChemicalConst` (with
    the implication `forall_conjectureChemicalConst_imp_oneOverN`)
  The passing prose follow-up question (`irreg-revision.tex:313-314`) asking whether a negative
  answer to `ProblemOneOverN` persists for $f(n) = \log_{n-2}(c)$ ($c > 1$) is not given a separate
  `Prop` predicate, and the paper's computer search verifying `ProblemOneOverN` for $f(n) = 1/n$
  with $n \le 11$ (`irreg-revision.tex:303`) is not replicated computationally beyond the analytic
  $n = 4$ proof.

## Reusable Mathematical Modules

Shared graph-theoretic infrastructure lives in `PaperLib/`:

- `PaperLib.Combinatorics.SimpleGraph.Antiregular`: antiregularity predicate
  `SimpleGraph.IsAntiregular`, the canonical threshold graph `SimpleGraph.antiregularGraph`, exact
  degrees/multiplicities, complement and isomorphism classification
  (`isAntiregular_iff_nonempty_iso_or_compl`), and witnesses.
- `PaperLib.Combinatorics.SimpleGraph.ErdosGallai`: the Erdős–Gallai criterion
  (`SimpleGraph.isErdosGallai_iff_isGraphical`), `n ≥ 2` prefix reduction, `n = 1` counterexample
  (`not_isErdosGallai_fin1_two`), and connected graphical realizations
  (`exists_connected_degree_of_isGraphical`).
- `PaperLib.Combinatorics.TopologicalIndex.PowerIrregularity`: $p$-power pair deviation
  `SimpleGraph.pairPowerDeviation` and total $p$-power $\sigma$-irregularity
  `SimpleGraph.sigmaTotalPowerIrregularity`, degree-class decompositions, distinct-pair lower
  bounds, and closed forms on path graphs, star graphs, and the subdivided claw `subdividedClawFin`
  ($Y_n$).

## Paper Architecture (`Papers.arxiv_2411_01530`)

Umbrella module: [`Papers/arxiv_2411_01530.lean`](Papers/arxiv_2411_01530/), re-exporting five
paper modules under `namespace Papers.arxiv_2411_01530`:

| Module | Source section (`irreg-revision.tex`) | Main contents |
|:--- |:--- |:--- |
| [`GeneralGraphs.lean`](Papers/arxiv_2411_01530/GeneralGraphs.lean) | §1 (lines 71–217), §2.1 (lines 222–250, 302–320) | Positivity iff non-regular, $\sigma_t = n M_1 - 4m^2$, Erdős–Gallai $n = 1$ formalization note & repairs, Figure 1 trees `sameDegTree₁` / `sameDegTree₂` & $\mathrm{irr} \le 9$, $\mathrm{irr}_t = 18$ proof, $n = 2, 3$ trivial cases, `thm_gr_bin` ($n \ge 4$), $n \ge 6$ exponent comparison, $\lim_{n \to \infty}(n - 2)^{1/n} = 1$, and `ProblemOneOverN` / `ProblemConstC` |
| [`IntegerSequences.lean`](Papers/arxiv_2411_01530/IntegerSequences.lean) | §2.1 (lines 252–301) | `HasRangeInOneTo`, `cor_se_bin_converse_counterexample`, `cor_se_bin_only_if`, `cor_se_bin_iff`, `strictAntiOn_logb_add_one_div`, `logb_bin_lt_logb_lin`, `thm_se_lin_converse_counterexample`, `thm_se_lin_only_if`, `thm_se_lin_iff` |
| [`Trees.lean`](Papers/arxiv_2411_01530/Trees.lean) | §2.2 (lines 322–377) | `treeThreshold`, structural tree lower bound, `thm_min_tree_gt`, `thm_min_tree_eq`, `thm_min_tree_lt`, `thm_min_tree_second_min`, minimizer existence, $f(n) = 1/n$ counterexample & $p \ge 1$ repair for `subdividedClawFin`, and `ProblemMaxTree` |
| [`ChemicalGraphs.lean`](Papers/arxiv_2411_01530/ChemicalGraphs.lean) | §1 (line 152), §2.3 (lines 378–433) | `IsChemical`, `degCount`, connected realization `exists_isChemical_with_counts_of_seven_le`, `thm_chem_max_iff`, `thm_chem_max`, `Fin 7` / `Fin 8` & connectedness-essentiality witnesses, regular minimizers `cycleGraph` & `fourRegularCirculantFin` |
| [`ChemicalConjectures.lean`](Papers/arxiv_2411_01530/ChemicalConjectures.lean) | §2.3 (lines 434–460) | Antiregular multiplicity analogy (`degCount_eq_one_or_two_of_isAntiregular`, `chemMaxCountsMatch_abs_sub_le_one`), `ConjectureChemicalOneOverN`, `ConjectureChemicalConst`, continuous objective `chemContObj`, optimum `(chemOptX1, chemOptX2)`, and $(1/8)\ln 3$ asymptotic limit |

## Verification Scope

All modules in `Papers.arxiv_2411_01530` and the supporting `PaperLib.Combinatorics` modules
compile with zero warnings and zero `sorry`s under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
