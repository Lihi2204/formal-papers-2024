# Formalization of `arXiv:2405.18162v2` — Locating-Dominating Sets in Twin-Free Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A note on locating-dominating sets in twin-free graphs* by Nicolas Bousquet,
Quentin Chuet, Victor Falgas–Ravry, Amaury Jacques, and Laure Morelle (`rev.tex`,
`arXiv:2405.18162v2` — the revised preprint corresponding to the published *Discrete Mathematics*
version, DOI `10.1016/j.disc.2024.114297`, 2025).

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing the compiled source
`rev.tex` (`arXiv:2405.18162v2`, the revised preprint corresponding to the published *Discrete
Mathematics* version, DOI `10.1016/j.disc.2024.114297`, 2025) of Nicolas Bousquet, Quentin Chuet,
Victor Falgas–Ravry, Amaury Jacques, and Laure Morelle, *A note on locating-dominating sets in
twin-free graphs*. Theorem 1.2 holds unconditionally for all finite twin-free graphs (including
$n = 0$), and Remark 1.3 holds for all nonempty finite twin-free graphs ($n \ge 1$), with the
`k = 0` case handled separately in the proof.

### 1. Conjecture 1.1 (Location-Domination Conjecture, `rev.tex:62-64`): Omitted Isolate-Free Hypothesis

- **Compiled statement**: *"If $G$ is a twin-free graph on $n$ vertices, then
  $LD(G) \leq \frac{n}{2}$."*
- **Note**: Under the paper's definition of twin-free graphs (`rev.tex:96`), a twin-free
  graph may contain a single isolated vertex (as permitted in Theorem 1.2 and used explicitly in
  $K_1 \oplus P_{n-1}$ in Section 3). Without excluding isolated vertices, the half-order bound fails
  for $K_1$ ($n = 1$, $LD(K_1) = 1 > 1/2$) and for $K_1 \oplus P_4$ ($n = 5$,
  $LD(K_1 \oplus P_4) = 1 + 2 = 3 > 5/2$). In the cited literature (Garijo–González–Márquez 2014;
  Foucaud–Henning–Löwenstein–Sasse 2016), the conjecture assumes $G$ has no isolated vertices.
- **Formalized counterexamples and repair**:
  - Disproof of the unrestricted statement: `SimpleGraph.not_unrestrictedLocationDominationConjecture`
    (`PaperLib/Combinatorics/Domination/Locating.lean`) and
    `Papers.arxiv_2405_18162.unit_sum_pathGraph_four_refutes_unrestricted_satisfies_main`
    (`Papers/arxiv_2405_18162/MainBound.lean`), using $K_1 \oplus P_4$.
  - Amended formulation: `SimpleGraph.LocationDominationConjecture` (adding
    `∀ v, (G.neighborSet v).Nonempty`) and conditional comparison
    `Papers.arxiv_2405_18162.locatingDominationNumber_le_ceil_five_eighths_of_conjecture`.

### 2. Claim 2.4 (`rev.tex:211-223`), Equation (2.4) (`rev.tex:252`), and `2L(G) ≤ n + 2k - 1` (`rev.tex:256`): The Case `k = 0`

- **Compiled statements**: Section 2 fixes a good set $A$ maximizing $k = k(A)$ (`rev.tex:154-157`)
  without requiring $k \ge 1$. Claim 2.4 (`rev.tex:211-223`) states there exists $Z \subseteq A$
  with $|Z| \le k - 1$ inducing the same partition of $B$ as $A$ (starting its proof with
  *"Initially $Z = \emptyset$, and there are $k_Z = 1$ classes in the $Z$-partition of $B$"*),
  Equation (2.4) (`rev.tex:252`) states $L(G) \le c + 3k - 1$, and `rev.tex:256` states
  $2L(G) \le n + 2k - 1$.
- **Note**: When a maximizing good set $A$ is already a locating set, we have $B = \emptyset$
  and $k = 0$. In that case, $B$ has $0$ equivalence classes rather than $1$, $|Z| \le -1$ is
  impossible, and both Equation (2.4) and $2L(G) \le n + 2k - 1$ fail. Specifically, on the
  $4$-vertex twin-free path $P_4$ with good set $A = \{0, 3\}$, we have $n = 4$, $k = 0$, $c = 2$,
  and $L(P_4) = 2$, so Equation (2.4) reads $2 \le 1$ and `rev.tex:256` reads $4 \le 3$.
- **Formalized counterexamples and repair**:
  - Counterexamples on `pathGraph 4` with `A = {0, 3}` in `Papers/arxiv_2405_18162/MainBound.lean`:
    `not_exists_subset_zcard_le_pred_pathGraph_four`, `not_eq4_pathGraph_four`, and
    `not_two_mul_locatingNumber_le_pathGraph_four`.
  - Amended statements and proof: Claim 2.4
    (`exists_subset_goodNontrivialPart_locatingPartition_eq`), Equation (2.4)
    (`locatingNumber_le_eq4`, `locatingNumber_le_eq4_int`), and
    `two_mul_locatingNumber_le_add_two_mul_count_sub_one` include `1 ≤ goodNontrivialCount G A`
    (with an unconditional `ℕ`-truncated version `exists_subset_goodNontrivialPart_locatingPartition_eq_nat`),
    and the main bound `eight_mul_locatingNumber_le_five_mul_card_sub_one` handles `k = 0` separately
    via `HasLocatingBipartition.two_mul_locatingNumber_le` ($2L(G) \le n$).

### 3. Section 3 Identity `s_n(n) = 2n - 1` (`rev.tex:288`): Small Orders `n ≤ 4`

- **Compiled statement**: *"It is easily seen that $s_k(n) \leq (k - 1)n$, and that
  $s_n(n) = 2n - 1$."*
- **Note**: For $n = 1$ ($K_1$), the single part $V$ has locating power $0$, so
  $s_1(1) = 0 \ne 1$. For $n \in \{2, 3\}$, no twin-free simple graph exists, so the minimum
  over $n$-vertex twin-free graphs is over an empty set. For $n = 4$ (where $P_4$ is twin-free), no
  vertex of a $4$-vertex twin-free graph has degree $0$ or $3$, so every singleton has locating power
  $2$ and $s_4(4) = 8 \ne 7$. The identity $s_n(n) = 2n - 1$ holds precisely for $n \ge 5$.
- **Formalized counterexamples and repair**:
  - Small-order characterizations in `Papers/arxiv_2405_18162/PartitionSums.lean`:
    `minMaxKPartitionLocatingPower_one_one_eq_zero` ($s_1(1) = 0$),
    `not_exists_isTwinFreeGraph_fin_two`, `not_exists_isTwinFreeGraph_fin_three`, and
    `minMaxKPartitionLocatingPower_four_four_eq_eight` ($s_4(4) = 8$).
  - Amended theorem: `minMaxKPartitionLocatingPower_self_eq_two_mul_sub_one`, proving
    $s_n(n) = 2n - 1$ for all $n \ge 5$ (attained by both $K_1 \oplus P_{n-1}$ and the connected
    graph $K_1 \vee \overline{P_{n-1}}$).

### 4. Remark 1.3 (`rev.tex:69-71`): Empty Graph Boundary `n = 0`

- **Compiled statement**: *"In fact, we prove the slightly stronger statement that a twin-free graph
  on $n$ vertices contains a locating set of size at most $\lfloor \frac{5n-1}{8}\rfloor$, from which
  Theorem 1.2 follows immediately."*
- **Note**: On the empty graph (`Empty`, $n = 0$), which is vacuously twin-free, we have
  $L(\mathrm{Empty}) = 0$, whereas $\lfloor (5 \cdot 0 - 1) / 8 \rfloor = \lfloor -1/8 \rfloor = -1 < 0$.
  (Theorem 1.2 remains valid at $n = 0$ because $LD(\mathrm{Empty}) = 0 \le \lceil 0 \rceil = 0$, and
  the cleared/truncated natural-number bounds hold at $n = 0$ via $5 \cdot 0 - 1 = 0$ in `ℕ`.)
- **Formalized counterexample and repair**:
  - Counterexample on `Empty` in `Papers/arxiv_2405_18162/MainBound.lean`:
    `not_locatingNumber_le_floor_empty`.
  - Repaired integer-floor statements: `locatingNumber_le_floor_five_mul_sub_one_div_eight` and
    `exists_isLocatingSet_card_le_floor_five_mul_sub_one_div_eight` add `[Nonempty V]`, while
    `eight_mul_locatingNumber_le_five_mul_card_sub_one` and
    `locatingNumber_le_five_mul_sub_one_div_eight` state the unconditional natural-number bounds.

## Source & Attribution

- **Title**: *A note on locating-dominating sets in twin-free graphs*
- **Author(s)**: Nicolas Bousquet, Quentin Chuet, Victor Falgas–Ravry, Amaury Jacques, Laure Morelle
- **Copyright**: Copyright © 2025 Nicolas Bousquet, Quentin Chuet, Victor Falgas–Ravry, Amaury Jacques, Laure Morelle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18162v2 (`arXiv:2405.18162v2`, submitted 2024-05-28, revised 2024-11-06); DOI: https://doi.org/10.1016/j.disc.2024.114297; *Discrete Mathematics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate claims, equations, extremal partition bounds, and main theorems in
`rev.tex` (together with the set decomposition illustrated in
`good.pdf`) are formalized and machine-checked under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or axiomatized external
theorems.

- **Main results (proved unconditionally under standard Lean axioms)**:
  - **Theorem 1.2** (`locatingDominationNumber_le_ceil_five_eighths`,
    `exists_isLocatingDominatingSet_card_le_ceil_five_eighths`,
    `locatingDominationNumber_le_five_mul_add_seven_div_eight`): every finite twin-free graph $G$ on
    $n$ vertices satisfies $\mathrm{LD}(G) \le \lceil 5n / 8 \rceil$.
  - **Remark 1.3** (`eight_mul_locatingNumber_le_five_mul_card_sub_one`,
    `locatingNumber_le_five_mul_sub_one_div_eight`, and for nonempty vertex types
    `locatingNumber_le_floor_five_mul_sub_one_div_eight` /
    `exists_isLocatingSet_card_le_floor_five_mul_sub_one_div_eight`): every nonempty finite
    twin-free graph on $n$ vertices contains a locating set of size at most
    $\lfloor (5n - 1)/8 \rfloor$ (the natural-number division bound `(5n - 1) / 8` holds for all
    finite vertex types including `n = 0`).
  - **Section 2 claims and bounds**: Claims 2.1–2.5, good-set duality, $|A'| \le k$, Equations
    (2.1)–(2.4), and the linear bounds $2L(G) \le n + 2k - 1$ and $3L(G) \le 2n - k$.
  - **Section 3 extremal partition identities**: equivalence between Question 1.4 and Question 3.1
    ($S(G) = n$ for all twin-free graphs), $s_2(G) = S(G)$ for $n \ge 2$,
    $s_k(n) \le (k - 1)n$ (`minMaxKPartitionLocatingPower_le`), $s_n(n) = 2n - 1$ for $n \ge 5$
    (`minMaxKPartitionLocatingPower_self_eq_two_mul_sub_one`, realized both by $K_1 \oplus P_{n-1}$
    and by the connected graph $K_1 \vee \overline{P_{n-1}}$), and bounds
    $2n - 1 \le \max_{2 \le k \le n} s_k(n) \le (n - 1)n$ for $n \ge 4$ (`maxMinMaxKPartitionLocatingPower`).
- **Open problems**: Conjecture 1.1 (`SimpleGraph.LocationDominationConjecture`), Questions 1.4,
  3.1, and 3.2 (`PartitionLocatingSetsQuestion`, `minMaxBipartitionLocatingPower`,
  `minMaxKPartitionLocatingPower`), and the Section 3 linear-vs-superlinear growth problem for
  $\max_{2 \le k \le n} s_k(n)$ (`maxMinMaxKPartitionLocatingPower`,
  `MaxMinMaxKPartitionLocatingPowerLinear`, `MaxMinMaxKPartitionLocatingPowerSuperlinear`) are
  formalized as explicit `Prop` predicates and extremal functions; conditional implications such as
  `locatingDominationNumber_le_ceil_five_eighths_of_conjecture`,
  `partitionLocatingSetsQuestion_implies_two_mul_locatingNumber_le`, and
  `maxMinMaxKPartitionLocatingPowerLinear_implies_theta` take the relevant conjecture or question
  as an explicit hypothesis.
- **Statement discrepancies**: Four small-case omissions in `rev.tex` (the isolate-free hypothesis
  in Conjecture 1.1, the $k \ge 1$ condition in Claim 2.4 / Equation (2.4) / $2L \le n + 2k - 1$,
  the $n \ge 5$ bound in $s_n(n) = 2n - 1$, and the $n \ge 1$ requirement for the integer floor in
  Remark 1.3) are documented with compiling counterexamples and amended statements in
  `## Formalization Notes`.

## Module Map

### Paper Formalization (`namespace Papers.arxiv_2405_18162`)

- [`Papers/arxiv_2405_18162.lean`](Papers/arxiv_2405_18162/): top-level export module.
- [`Papers/arxiv_2405_18162/GoodSets.lean`](Papers/arxiv_2405_18162/GoodSets.lean): bipartition locating power `s(A) + s(Aᶜ)`,
  maximum bipartition locating power `S`, good locating sets, Claim 2.1 (thinning), Claim 2.2
  (existence of good sets), and concrete witnesses on `P_4` and `K_3`.
- [`Papers/arxiv_2405_18162/GoodDecomposition.lean`](Papers/arxiv_2405_18162/GoodDecomposition.lean): good-set
  decomposition into `B` (`goodNontrivialPart`), `C` (`goodTrivialPart`), `k(A)`
  (`goodNontrivialCount`), representative sets `R_B`, good-set duality, `|A'| ≤ k`, and Claim 2.3
  (`A ∪ C` is locating).
- [`Papers/arxiv_2405_18162/MainBound.lean`](Papers/arxiv_2405_18162/MainBound.lean): Claim 2.4 (greedy separation),
  Claim 2.5 (`A' ∪ Z ∪ R_B ∪ C` is locating), Equations (2.1)–(2.4), Remark 1.3, Theorem 1.2,
  $k = 0$ counterexamples on `P_4`, and comparison with Conjecture 1.1.
- [`Papers/arxiv_2405_18162/PartitionSums.lean`](Papers/arxiv_2405_18162/PartitionSums.lean): Questions 1.4, 3.1, and 3.2,
  `s_k(G)` (`maxKPartitionLocatingPower`), `s_k(n)` (`minMaxKPartitionLocatingPower`),
  $s_2(G) = S(G)$ for $n \ge 2$, $s_k(n) \le (k - 1)n$, $s_n(n) = 2n - 1$ for $n \ge 5$, exact
  values for $n = 1, 2, 3, 4$, and $\max_{2 \le k \le n} s_k(n)$ with the linear-vs-superlinear
  growth question.
- [Formalization Notes](#formalization-notes): statement discrepancies, counterexamples, and
  adjusted formulations.

### Shared Reusable Foundations (`PaperLib`)

- `PaperLib/Combinatorics/SimpleGraph/TwinFree.lean`: twin pairs (`SimpleGraph.IsTwinPair`),
  twin-free graphs (`SimpleGraph.IsTwinFreeGraph`), modular/neighborhood characterizations,
  small-order obstructions ($n = 2, 3$), extremal degree bounds, $P_n$ ($n \ge 4$), and
  single-vertex sum/join extensions.
- `PaperLib/Combinatorics/Domination/Locating.lean`: distinction (`SimpleGraph.Distinguishes`),
  locating sets (`SimpleGraph.IsLocatingSet`), locating-dominating sets
  (`SimpleGraph.IsLocatingDominatingSet`), $L(G)$ and $\mathrm{LD}(G)$, Slater's inequality
  $\mathrm{LD}(G) \le L(G) + 1$, disjoint-union additivity, locating bipartitions, and the
  Location-Domination Conjecture (`SimpleGraph.LocationDominationConjecture`).
- `PaperLib/Combinatorics/Domination/LocatingPartition.lean`: neighborhood equivalence
  (`SimpleGraph.locatingRel`), equivalence classes (`SimpleGraph.locatingClass`), $X$-partitions
  (`SimpleGraph.locatingPartition`), nontrivial classes, cardinality rigidity, and representative
  transversals (`SimpleGraph.IsLocatingRepSet`).
- `PaperLib/Combinatorics/Domination/LocatingPower.lean`: subset locating power
  (`SimpleGraph.locatingPower`), thinning monotonicity, transversal replacement, greedy class
  separation, singleton locating powers, and `Finpartition` locating-power sums
  (`SimpleGraph.finpartitionLocatingPower`).
