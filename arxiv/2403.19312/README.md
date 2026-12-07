# Formalization of *On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bin Chen, Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, and
Yacong Zhou, *On the $k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`, compiled source
`main.tex`). All theorems and counterexamples in
`Papers.arxiv_2403_19312` are proved strictly under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatizations.

## Source & Attribution

- **Title**: *On the $k$-anti-traceability Conjecture*
- **Author(s)**: Bin Chen, Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, Yacong Zhou
- **Copyright**: Copyright © 2024 Bin Chen, Stefanie Gerke, Gregory Gutin, Hui Lei, Heis
  Parker-Cox, Yacong Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19312 (`arXiv:2403.19312v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the
  source preprint (`arXiv:2403.19312v1`). No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope & Main Results

All compiled mathematical results in `main.tex` are formalized inside
`namespace Papers.arxiv_2403_19312`, building on reusable directed-graph, Grünbaum tournament,
directed Szemerédi regularity, and matching-factorization infrastructure in `PaperLib`:

1. **Preliminaries, extremal join family, and minimum total degree** (`Defs.lean`,
   `JoinExample.lean`):
   - `graphT4`: the $4$-vertex oriented graph $T_4$ (`main.tex:143–158`, `fig:t4`), together with
     `isOriented_graphT4`, `isKAntiTraceable_graphT4_three`, `isAntiTraceable_graphT4`,
     `not_hasAntiDirectedHamiltonCycle_graphT4`, and `iso_compose_graphT4`.
   - `indepSetTournamentJoin`, `indepNum_indepSetTournamentJoin`,
     `isKAntiTraceable_indepSetTournamentJoin`, and
     `exists_oriented_isKAntiTraceable_indepNum_eq_ceil_half` (`main.tex:78–80`): for all
     `16 ≤ k ≤ n`, there exists an `n`-vertex $k$-anti-traceable oriented graph with independence
     number `⌈k / 2⌉ = (k + 1) / 2`.
   - `minTotalDegree_ge_of_isKAntiTraceable` (`main.tex:297`): every $k$-anti-traceable oriented
     graph (`2 ≤ k`) has minimum total degree at least `Fintype.card V + 1 - k`.

2. **Exact threshold `f(3) = 3`** (`OrderThree.lean`):
   - `isTrans_of_isKAntiTraceable_three` and `common_out_or_in_of_nonadj_of_isKAntiTraceable_three`
     (`main.tex:116–127`, Claims `cl:1` and `cl:2`).
   - `isKAntiTraceable_three_iff_card_and_extendedTransitiveTournament` and
     `isKAntiTraceable_three_iff_extendedTransitiveTournament_of_three_le` (`main.tex:110–133`,
     Theorem `prop:1` with the missing order guard `|V(D)| ≥ 3`, accompanied by the `Fin 1`
     counterexample `not_isKAntiTraceable_three_of_extendedTransitiveTournament_fin_one`).
   - `isAntiTraceable_and_cycle_iff_not_iso_graphT4_of_card_four` (`main.tex:136–141`,
     Observation `obs:order4`).
   - `hasAntiDirectedHamiltonCycle_of_isKAntiTraceable_three_of_even`,
     `containsAntiDirectedCycle_sub_one_and_isAntiTraceable_of_isKAntiTraceable_three_of_odd`, and
     `antiTraceableThreshold_three` (`main.tex:160–169`, `f(3) = 3`).

3. **Exact threshold `f(4) = 8`** (`OrderFourLemmas.lean`, `OrderFourCase1.lean`,
   `OrderFour.lean`):
   - `eight_le_antiTraceableThreshold_four` (`main.tex:174–179`, via `paleyTournament (ZMod 7)`).
   - Four-vertex `4`-AT forbidden patterns (`obser_one`, `obser_two`, `obser_three`,
     `main.tex:181–189`) and longest anti-directed path observations
     (`obser2_endpoints_not_same_dir`, `obser2_head_triangle`, `obser2_last_triangle`,
     `main.tex:190–203`).
   - `longest_antiDirectedPath_endpoints_adj` (`main.tex:204–217`, Lemma `lem:v1simvs`),
     `longest_antiDirectedPath_even_length` (`main.tex:219–226`, Lemma `lem:4at1`), and
     `isKAntiTraceable_two_mul_of_isKAntiTraceable_four` (`main.tex:227–236`, Proposition
     `prop:4to2kat`).
   - Case 1 (`case1_contradiction`, `OrderFourCase1.lean`) and Case 2 (`case2_w_adj_endpoints`,
     `case2_eight_arcs`, `case2_skip_arcs`, `OrderFour.lean`), concluding
     `isAntiTraceable_of_isKAntiTraceable_four` and `antiTraceableThreshold_four`
     (`main.tex:237–294`, Theorem `main4`: `f(4) = 8`).

4. **Almost-spanning anti-directed paths via directed regularity** (`RegularPairs.lean`,
   `AlmostSpanning.lean`):
   - `IsPaperDirRegular`, `IsPaperDirRegularPartition`, bridges to `Digraph.IsDirUniform`, and
     `exists_dirRegularPartition` (`main.tex:307–326`, Theorem `thm:szem` for `0 < ε`), together
     with witnesses `exists_prime_not_dirRegularPartition_zero` (disproving `ε = 0`) and
     `exists_upperTriangular_regular_no_dense_pair` (disproving the `1 ≤ i < j ≤ k` restriction).
   - `card_filter_in_lt_of_isPaperDirRegular` and `card_filter_out_lt_of_isPaperDirRegular`
     (`main.tex:330–331`, Lemma `lem:degree`).
   - `exists_antiDirectedPath_in_dirRegularPair` and
     `exists_antiDirectedPath_in_dirRegularPair_of_one_le` (`main.tex:335–344`, Lemma
     `lem:long_path_in_regular_pairs`).
   - `almost_spanning_antiDirectedPath_of_minTotalDegree_le`,
     `almost_spanning_antiDirectedPath_of_isLittleO`,
     `almost_spanning_antiDirectedPath_order_of_isLittleO`, and the $k$-anti-traceable
     corollaries `almost_spanning_antiDirectedPath_of_isKAntiTraceable_fixed`,
     `almost_spanning_antiDirectedPath_order_of_isKAntiTraceable_fixed`,
     `almost_spanning_antiDirectedPath_of_isKAntiTraceable_isLittleO`, and
     `almost_spanning_antiDirectedPath_order_of_isKAntiTraceable_isLittleO` (`main.tex:350–364`).

### Cited Background Definitions & Results Reused from `PaperLib`

- `Digraph.TraceabilityConjecture` (`PaperLib.Combinatorics.Digraph.AntiTraceable`,
  `main.tex:57–59`, Conjecture `conj`)
- `Digraph.IsTournament.isAntiTraceable_iff_not_iso_grunbaum` and
  `Digraph.IsTournament.isAntiTraceable_of_eight_le`
  (`PaperLib.Combinatorics.Digraph.Grunbaum`, `main.tex:71–73`, Theorem `tournament`)
- `Digraph.antiTraceableThreshold` (`PaperLib.Combinatorics.Digraph.AntiTraceable`) and
  `Digraph.antiTraceableThreshold_two` (`PaperLib.Combinatorics.Digraph.Grunbaum`,
  `main.tex:85–88`: `f(2) = 8`)

## Module Structure

- `Papers/arxiv_2403_19312.lean`: top-level umbrella re-exporting all eight leaf modules.
- `Papers/arxiv_2403_19312/Defs.lean`: $T_4$, independent-set and tournament joins, and minimum
  total degree lower bound.
- `Papers/arxiv_2403_19312/JoinExample.lean`: $k$-anti-traceable oriented graphs with
  independence number `⌈k / 2⌉`.
- `Papers/arxiv_2403_19312/OrderThree.lean`: characterization of $3$-AT oriented graphs and
  `f(3) = 3`.
- `Papers/arxiv_2403_19312/OrderFourLemmas.lean`: `8 ≤ f(4)`, four-vertex `4`-AT patterns,
  longest-path lemmas, and reduction to `2k`-AT.
- `Papers/arxiv_2403_19312/OrderFourCase1.lean`: Case 1 (`v₁ → vₛ`) elimination for `f(4) = 8`.
- `Papers/arxiv_2403_19312/OrderFour.lean`: Case 2 (`vₛ → v₁`) elimination and `f(4) = 8`.
- `Papers/arxiv_2403_19312/RegularPairs.lean`: directed regularity pairs/partitions, directed
  Szemerédi regularity lemma, degree counting, and long paths in regular pairs.
- `Papers/arxiv_2403_19312/AlmostSpanning.lean`: almost-spanning anti-directed paths via the
  reduced graph, matching decomposition, and cluster bridging.
- `README.md#formalization-notes`: source statement discrepancies, compiling counterexamples,
  and sharp formal repairs.

## Formalization Notes

Three source statement discrepancies in `arXiv:2403.19312v1` are documented with compiling
counterexamples and sharp repairs in `README.md#formalization-notes`:

1. **Theorem `prop:1` (`main.tex:110–112`)** omits the order requirement `|V(D)| ≥ 3`, which fails
   on `Fin 1` (`not_isKAntiTraceable_three_of_extendedTransitiveTournament_fin_one`).
2. **Theorem `thm:szem` (`main.tex:325–326`)** states `ε ≥ 0` instead of `0 < ε`, which fails
   at `ε = 0` on primes `p > max M 2` (`exists_prime_not_dirRegularPartition_zero`).
3. **The `ε`-regular partition definition (`main.tex:319`)** counts irregular pairs only over
   `1 ≤ i < j ≤ k`, missing irregular dense reverse pairs (`exists_upperTriangular_regular_no_dense_pair`);
   `IsPaperDirRegularPartition` bounds irregular pairs over all distinct ordered pairs `parts.offDiag`.

This document records mathematical statement discrepancies identified while formalizing Bin Chen,
Stefanie Gerke, Gregory Gutin, Hui Lei, Heis Parker-Cox, and Yacong Zhou, *On the
$k$-anti-traceability Conjecture* (`arXiv:2403.19312v1`, `main.tex`).

### 1. Missing vertex-order bound `|V(D)| ≥ 3` in Theorem `prop:1` (`main.tex:110–112`)

- **Compiled statement (`arXiv:2403.19312v1`, `main.tex:110–112`)**: *"An oriented graph $D$ is
  3-anti-traceable if and only if $D$ is an extended transitive tournament $T[I_1, I_2, \dots, I_t]$
  for some positive integer $t$, where $I_i$ is an independent set with size at most two for all
  $i \in [t]$."*
- **Discrepancy**: Earlier (`main.tex:77`), a digraph is defined to be $k$-anti-traceable only if
  its order is at least $k$, and the proof of Theorem `prop:1` (`main.tex:132`) writes *"It is
  trivially true when $n \le 2$"*, implicitly requiring $|V(D)| \ge 3$ for the characterization.
  Without $|V(D)| \ge 3$, every oriented graph on $1$ or $2$ vertices of the form $T[I_1]$
  with $|I_1| \le 2$ satisfies the right-hand side while failing the order requirement $|V(D)| \ge 3$.
- **Compiling witness (`Papers/arxiv_2403_19312/OrderThree.lean`)**:
  `Papers.arxiv_2403_19312.not_isKAntiTraceable_three_of_extendedTransitiveTournament_fin_one`
  exhibits `(⊥ : Digraph (Fin 1))` as an oriented extended transitive tournament with part sizes
  at most `2` that is not `3`-anti-traceable.
- **Sharp repairs (`Papers/arxiv_2403_19312/OrderThree.lean`)**:
  - `Papers.arxiv_2403_19312.isKAntiTraceable_three_iff_card_and_extendedTransitiveTournament`
    states the equivalence with `3 ≤ Fintype.card V ∧ D.IsExtendedTransitiveTournamentOfCardLe 2`.
  - `Papers.arxiv_2403_19312.isKAntiTraceable_three_iff_extendedTransitiveTournament_of_three_le`
    establishes the characterization under the hypothesis `3 ≤ Fintype.card V`.

### 2. Non-strict regularity parameter `ε ≥ 0` in Theorem `thm:szem` (`main.tex:325–326`)

- **Compiled statement (`arXiv:2403.19312v1`, `main.tex:325–326`)**: *"If $\varepsilon \ge 0$ and
  $m \in \mathbb{N}$, then there exists $M \in \mathbb{N}$ such that if $G$ is an oriented graph of
  order at least $M$ then there exists an $\varepsilon$-regular partition of $G$ with $k$ parts
  $\{V_1, V_2, \dots, V_k\}$, where $m \le k \le M$."*
- **Discrepancy**: When $\varepsilon = 0$, the exceptional-set condition $|V_0| \le \varepsilon |V|$
  (`main.tex:317`) forces $V_0 = \emptyset$. Because the remaining clusters $V_1, \dots, V_k$ have
  equal cardinality, $k$ must divide $|V(G)|$. For any $M \in \mathbb{N}$ and any prime
  $p > \max(M, 2)$, no partition into $k$ equal nonempty parts with $2 \le k \le M$ can leave
  $V_0 = \emptyset$, so no $0$-regular partition with $2 \le k \le M$ exists on $p$ vertices.
- **Compiling witness (`Papers/arxiv_2403_19312/RegularPairs.lean`)**:
  `Papers.arxiv_2403_19312.exists_prime_not_dirRegularPartition_zero` proves that for every
  `M : ℕ`, there exist a prime `p > max M 2` and an oriented graph `(⊥ : Digraph (Fin p))` with
  no `0`-regular partition having `2 ≤ #parts ≤ M`.
- **Sharp repair (`Papers/arxiv_2403_19312/RegularPairs.lean`)**:
  `Papers.arxiv_2403_19312.exists_dirRegularPartition` proves the directed Szemerédi regularity
  lemma under the strict hypothesis `0 < ε`.

### 3. Ordered-pair symmetry restriction `1 ≤ i < j ≤ k` in `ε`-regular partitions (`main.tex:313–321`)

- **Compiled definition (`arXiv:2403.19312v1`, `main.tex:319`)**: requires that *"all but at most
  $\varepsilon k^2$ of ordered pairs $(V_i, V_j)$ with $1 \le i < j \le k$ are
  $\varepsilon$-regular."*
- **Discrepancy**: Directed $\varepsilon$-regularity is asymmetric:
  $d(X, Y)$ counts arcs from $X$ to $Y$, so $(V_i, V_j)$ being $\varepsilon$-regular does not
  imply that $(V_j, V_i)$ is $\varepsilon$-regular. In Section 3 (`main.tex:353–359`), the reduced
  graph joins $V_i$ and $V_j$ when at least one of $(V_i, V_j)$ or $(V_j, V_i)$ is
  $\varepsilon'$-regular of density at least $1/2 - \varepsilon'$; if only pairs with $i < j$
  were bounded, all dense pairs $(V_j, V_i)$ with $j > i$ could be irregular while every pair
  with $i < j$ is empty (hence $\varepsilon$-regular with density $0$).
- **Compiling witness (`Papers/arxiv_2403_19312/RegularPairs.lean`)**:
  `Papers.arxiv_2403_19312.exists_upperTriangular_regular_no_dense_pair` constructs a `4`-vertex
  oriented graph on `Fin 4` with `V₁ = {0, 1}` and `V₂ = {2, 3}` (arcs `2 → 0`, `2 → 1`) in
  which `(V₁, V₂)` is `(1/8)`-regular with density `0`, whereas `(V₂, V₁)` has density `1/2` and
  is not `(1/8)`-regular (`1 > (1/8) * 2^2 = 1/2`), so `(∅, {V₁, V₂}, 2)` fails
  `IsPaperDirRegularPartition (1/8)` while passing the `i < j` count.
- **Sharp repair (`Papers/arxiv_2403_19312/RegularPairs.lean`)**:
  `Papers.arxiv_2403_19312.IsPaperDirRegularPartition` counts irregular pairs over all distinct
  ordered pairs `parts.offDiag`, and `Papers.arxiv_2403_19312.exists_dirRegularPartition`
  establishes existence under this full ordered-pair bound.

### 4. Minor source notes (`arXiv:2403.19312v1`)

- **`main.tex:199` (proof of `obser2`(i))**: the second sentence repeats
  $\{w, v_2\} \subseteq N^-(v_1)$ where $\{w, v_{s-1}\} \subseteq N^-(v_s)$ is intended (the
  statement at `main.tex:193` is already stated with $v_{s-1}$ and $v_s$).
- **`main.tex:336` vs. `main.tex:343, 362` (`lem:long_path_in_regular_pairs`)**: the bound
  $(1 - \frac{\varepsilon}{d - \varepsilon} - 3\varepsilon)(|X| + |Y|)$ holds unconditionally for
  the vertex count $|P|$ (`exists_antiDirectedPath_in_dirRegularPair`), while for the edge count
  $|P| - 1$ (`exists_antiDirectedPath_in_dirRegularPair_of_one_le`) the step
  `main.tex:340, 343` uses $1 \le \varepsilon n$ so that the chosen neighborhood subset has size
  $\lceil \varepsilon n \rceil \ge \varepsilon n$.
