# Connectivity of $3$-Distance Graphs (`arXiv:2403.06132v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of S. R. Musawi and S. H. Jafari, *Connectivity of $3$-distance graphs* (`arXiv:2403.06132v1`).

All definitions, lemmas, theorems, and corollaries of `arXiv:2403.06132v1` are formalized inside `namespace Papers.arxiv_2403_06132` (exported via `Papers/arxiv_2403_06132.lean`) using canonical `SimpleGraph` carriers (`SimpleGraph.distGraph`, `SimpleGraph.graphPower`, `SimpleGraph.IsTree`, `SimpleGraph.IsUnicyclic`, and `SimpleGraph.cycleGraph`). Every proof relies solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems or conditional conjecture hypotheses.

## Formalization Notes

**Source**: S. R. Musawi and S. H. Jafari, *Connectivity of $3$-distance graphs*, `arXiv:2403.06132v1` (`main.tex`).

The notes below record the four places where a statement or intermediate proof step in `arXiv:2403.06132v1` requires a mathematical refinement, together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2403_06132`.

---

### 1. Lemma 2.3 (`\label{lem24}`, `main.tex`, line 149): Printed $\gcd(t, 3) \ne 1$ vs. $\gcd(t, 3) = 1$

- **Compiled statement (`main.tex`, lines 132–151)**: For the tree $H_t$ ($t \ge 1$) formed by two end-stars $a_1, u_0, a_2$ and $b_1, u_t, b_2$ joined across a path $u_0 u_1 \cdots u_t$ of length $t$ with pendant leaves at $u_0$ and $u_t$, Lemma 2.3 states: *"If $\gcd(t, 3) \ne 1$, then $D_3(H_t)$ is connected."*
- **Note**: Because $3$ is prime, $\gcd(t, 3) \ne 1$ is equivalent to $3 \mid t$ ($\gcd(t, 3) = 3$). Both the proof of Lemma 2.3 (`main.tex`, lines 152–156, which analyzes $t = 3k + 1$ and $t = 3k + 2$) and its invocation in Theorem 2.4 (`\label{the27}`, lines 185–186) use $3 \nmid t$, i.e., $\gcd(t, 3) = 1$. When $3 \mid t$ (for instance $t = 3$, $\gcd(3, 3) = 3 \ne 1$), the vertex subset $\{x \in V(H_t) : 3 \mid d_{H_t}(u_0, x)\}$ is closed under adjacency in $D_3(H_t)$, contains $u_0$, and omits $a_1$ ($d_{H_t}(u_0, a_1) = 1$), so $D_3(H_t)$ is disconnected.
- **Counterexample & amended Lean declarations (`Papers/arxiv_2403_06132/Basic.lean`)**:
  - Disproof for $3 \mid t$: `not_connected_distGraph_three_htGraph_of_dvd`.
  - Sufficiency for $\gcd(t, 3) = 1$: `distGraph_three_htGraph_connected`.
  - Sharp equivalence $(D_3(H_t)\text{ connected}) \leftrightarrow \gcd(t, 3) = 1$: `distGraph_three_htGraph_connected_iff`.

---

### 2. Theorem 2.6 (`\label{the29}`, `main.tex`, lines 221–224): Intermediate $H_t$-Subgraph Claim in Case 1

- **Compiled proof step (`main.tex`, lines 221–224)**: In the proof of Theorem 2.6, Case 1 considers a unicyclic graph $G$ with induced cycle $C_n$ ($n \ge 6$, $\gcd(n, 3) = 3$) and two inner nodes $a, b$ at distance $3k + 1$ or $3k + 2$ that both lie on $C_n$. When $n > 6$, the proof asserts that deleting a vertex from the longer $a$–$b$ arc of $C_n$ leaves an induced subgraph of $G$ isomorphic to $H_t$ with $\gcd(t, 3) = 1$.
- **Note**: While a unicyclic graph in Case 1 may contain a non-induced subgraph isomorphic to $H_t$, it need not contain any **induced** (or **$3$-induced**) subgraph isomorphic to $H_t$ with $\gcd(t, 3) = 1$. Explicitly, on the $11$-vertex unicyclic graph `c9TwoLeavesGraph` obtained from $C_9$ (`0..8`) by attaching one pendant leaf `9` to `0` and one pendant leaf `10` to `4`, vertices `0` and `4` are inner nodes on $C_9$ at distance $d_G(0, 4) = 4 = 3 \cdot 1 + 1$ along `0–1–2–3–4`, while the complementary $0$–$4$ arc `0–8–7–6–5–4` of $C_9$ has only $4$ internal vertices (`8, 7, 6, 5`). Any copy of $H_4$ ($\lvert V(H_4)\rvert = 11 = \lvert V(G)\rvert$) must place its $P_2$-branch leaves at `7` and `6`, which are adjacent in $C_9$ ($d_G(7, 6) = 1 \le 3$, violating both inducedness and $3$-inducedness; equivalently, any induced embedding `htGraph 4 ↪g c9TwoLeavesGraph` would be an isomorphism between a tree and a unicyclic graph), and smaller $t \in \{1, 2\}$ fail on `c9TwoLeavesGraph` by spine-degree constraints. Consequently, `c9TwoLeavesGraph` admits no induced embedding (`↪g`) and no $3$-induced copy of $H_t$ for any $t$ with $\gcd(t, 3) = 1$.
- **Counterexample & proof in Lean (`Papers/arxiv_2403_06132/LargeCycleUnicyclic.lean`)**:
  - Refutation of the intermediate induced / $3$-induced $H_t$ claim on $C_9$: `c9TwoLeavesGraph`, `not_exists_htGraph_embedding_c9TwoLeavesGraph`, and `not_exists_hasThreeInducedCopy_htGraph_c9TwoLeavesGraph`.
  - Unmodified theorem proved directly by merging the three mod-$3$ distance cosets along $C_n$: `distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three`, `distGraph_three_connected_iff_of_isUnicyclic_of_gcd_eq_three`, and `distGraph_three_connected_iff_of_isUnicyclic_simpleCycle_gcd_eq_three`.

---

### 3. Lemma 2.8 (`\label{lem211}`, `main.tex`, lines 333–335): Exclusion of $k = 0$ ($u = x_1$) When $d(u, x_1) = 3k$

- **Compiled statement (`main.tex`, lines 333–335)**: Let $G$ be a unicyclic graph with $5$-cycle $x_1 x_2 x_3 x_4 x_5 x_1$ such that $\deg_G(x_1) \ge 3$ and $\deg_G(x_3) \ge 3$, and let $T$ be the connected component of $G - \{x_2, x_3, x_4, x_5\}$ containing $x_1$. Lemma 2.8 states that if $T$ contains an inner node $u$ with $d_G(u, x_1) = 3k$ or $3k + 2$, then $D_3(G)$ is connected.
- **Note**: In the case $d_G(u, x_1) = 3k$, the proof (`main.tex`, lines 338–354) writes a path $x_1 y_1 y_2 \cdots y_{3k-1} u$ of positive length and assumes $k \ge 1$ ($u \ne x_1$). When $k = 0$ ($u = x_1$), take the $7$-vertex unicyclic graph `c5TwoNonadjLeavesGraph` consisting of $C_5$ (`0..4`) with single pendant leaves `0 - 5` and `2 - 6`. Then $\deg_G(0) = \deg_G(2) = 3$, vertex $0 = x_1$ belongs to $V(T)$ and is an inner node of $G$ (having neighbors `1` and `4` of degree $\ge 2$ together with `5`, hence satisfying `IsInnerNode G 0`) with $d_G(0, 0) = 0 = 3 \cdot 0$, while $D_3(G)$ is disconnected (every vertex lies at distance at most $2$ from vertex `1` in $G$, so `1` is isolated in $D_3(G)$).
- **Counterexample & amended Lean declarations (`Papers/arxiv_2403_06132/UnicyclicFivePatterns.lean`)**:
  - Counterexample at $k = 0$: `c5TwoNonadjLeavesGraph`, `not_connected_distGraph_three_c5TwoNonadjLeavesGraph`.
  - Amended statement requiring $1 \le k$ in the $3k$ branch: `distGraph_three_connected_of_c5_nonadj_innerNode`.

---

### 4. Theorem 2.10 (`\label{the213}`, `main.tex`, lines 405–423): Boundary Conditions for $C_5$-Unicyclic Disconnection

- **Compiled statement (`main.tex`, lines 405–423)**: Theorem 2.10 characterizes unicyclic graphs $G$ with induced $5$-cycle $H = x_1 x_2 x_3 x_4 x_5 x_1$ for which $D_3(G)$ is disconnected via four cases (`1(i)`, `1(ii)`, `2(i)`, `2(ii)`, `3`, `4` up to dihedral symmetry of $H$), where $T$ is the component of $G - \{x_2, x_3, x_4, x_5\}$ containing $x_1$.
- **Discrepancies**:
  1. *Edgeless off-cycle case ($\mathrm{height}(T) \le 1$) in items 1(i) and 2(i) (`main.tex`, lines 412, 416)*: Items 1(i) and 2(i) require $\deg_G(x_1) = 3$. In the proof (`main.tex`, lines 431–433), $\deg_G(x_1) \ge 4$ yields a copy of the sixth pattern graph of Lemma 2.7 (`c5Pat6`) only when $T$ has a path of length $2$ from $x_1$. When every vertex $w \in V(T)$ satisfies $d_G(w, x_1) \le 1$ (so $x_1$ carries only pendant leaves) and $G - V(T)$ is $P_4$ plus isolated leaves at $x_4$, $D_3(G)$ remains disconnected for arbitrary $\deg_G(x_1) \ge 3$ and $\deg_G(x_4) \ge 3$. For example, `c5TwoNonadjDoubleLeavesGraph` ($9$ vertices: $C_5$ with two pendant leaves at $x_1$ and two pendant leaves at $x_4$, so $\deg_G(x_1) = \deg_G(x_4) = 4$ and no cycle vertex has degree $3$) has disconnected $D_3(G)$.
  2. *Root vertex $u = x_1$ in items 1(i) and 2(i) (`main.tex`, lines 412, 416)*: Items 1(i) and 2(i) state that for every inner node $u$ in $T$, $d_G(u, x_1) = 3k + 1$. Whenever $\deg_G(x_1) \ge 3$, $x_1$ itself lies in $V(T)$ and satisfies `IsInnerNode G x_1` (via its two cycle neighbors of degree $\ge 2$ and its off-cycle neighbor), while $d_G(x_1, x_1) = 0 \ne 3k + 1$; thus the congruence $d_G(u, x_1) = 3k + 1$ applies to inner nodes $u \in V(T)$ with $u \ne x_1$.
  3. *Ambient vs. intrinsic inner nodes in items 1(i), 1(ii), 2(i), and 2(ii) (`main.tex`, lines 412–418)*: The phrasing *"for any inner node $u$ of $T$"* must be interpreted as an ambient inner node of $G$ belonging to $V(T)$ (`InC5RootComp G f u` and `IsInnerNode G u`), matching the proof's application of Lemmas 2.8 and 2.9 (`main.tex`, lines 435–437). Interpreting it intrinsically as `IsInnerNode T u` fails on the $10$-vertex unicyclic graph `c5AmbientInnerCounterexampleGraph` ($C_5$ `0..4` with root tree `0 - 5 - 6 - 9`, `5 - 7` and leaf `4 - 8`), where $T \cong \mathrm{GDS}(1, 2, 1)$ has no intrinsic inner nodes (`¬IsInnerNode T u` for all $u$), vertex `5` is an ambient inner node of $G$ at distance $1 \not\equiv 0 \pmod 3$ from `0`, and $D_3(G)$ is connected.
- **Counterexamples & amended Lean declarations (`Papers/arxiv_2403_06132/UnicyclicFive.lean`)**:
  - Height-$1$ counterexample with $\deg_G(x_1) = \deg_G(x_4) = 4$: `c5TwoNonadjDoubleLeavesGraph`, `not_connected_distGraph_three_c5TwoNonadjDoubleLeavesGraph`.
  - Root $u = x_1$ witness at distance $0$: `c5TwoNonadjLeavesGraph_root_innerNode_dist_zero`.
  - Ambient vs. intrinsic inner-node counterexample: `c5AmbientInnerCounterexampleGraph`, `c5AmbientInnerCounterexampleGraph_props`.
  - Repaired characterization predicate & equivalences: `IsDisconnectedC5Unicyclic`, `not_connected_distGraph_three_c5_iff`, and `not_connected_distGraph_three_c5_iff_of_isCycle`.

## Source & Attribution

- **Title**: *Connectivity of $3$-distance graphs*
- **Author(s)**: S. R. Musawi, S. H. Jafari
- **Copyright**: Copyright © 2024 S. R. Musawi, S. H. Jafari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.06132 (`arXiv:2403.06132v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

For a simple graph $G = (V, E)$, the $k$-distance graph $D_k(G)$ (`G.distGraph k`) has vertex set $V$ and makes two distinct vertices adjacent iff their shortest-path distance in $G$ equals $k$. The paper introduces **inner nodes** (`IsInnerNode G u`, characterized for finite graphs by having degree at least $3$ with at least two neighbors of degree at least $2$, `isInnerNode_iff_degree`) and **generalized double stars** $\mathrm{GDS}(l, m, n)$ (`generalizedDoubleStar`, shown to have no inner nodes via `not_isInnerNode_generalizedDoubleStar`), and establishes complete characterizations of when $D_3(G)$ is connected for trees and unicyclic graphs, culminating in the sharp minimum order $7$ and uniqueness of $C_7$:

| Source item (`arXiv:2403.06132v1`) | Primary Lean 4 declaration(s) | Module |
|:--- |:--- |:--- |
| Intro definitions ($d_G(x, H)$, $G^k$, $t$-induced subgraph, $\mathrm{GDS}(l, m, n)$, inner node, $N_3(a)$) | `edistToSubgraph`, `distToSubgraph`, `edgeSet_distGraph_eq_sdiff_graphPower`, `IsTInduced`, `generalizedDoubleStar`, `IsInnerNode`, `distThreeSet` | `Basic.lean`, `C3Patterns.lean` |
| Lemma 2.1: $3$-induced subgraph connectivity transfer | `distGraph_three_connected_of_isTInduced`, `distGraph_three_connected_of_isTInducedCopy` | `Basic.lean` |
| Corollary 2.2: transfer from a $3$-induced subgraph of diameter $\ge 5$ | `distGraph_three_connected_of_five_le_dist`, `distGraph_three_connected_of_dist_eq_five` | `Basic.lean` |
| Lemma 2.3: connectivity of $D_3(H_t)$ iff $\gcd(t, 3) = 1$ | `htGraph`, `distGraph_three_htGraph_connected`, `not_connected_distGraph_three_htGraph_of_dvd`, `distGraph_three_htGraph_connected_iff` | `Basic.lean` |
| Theorem 2.4: trees $G$ with connected $D_3(G)$ | `distGraph_three_connected_iff_not_dvd_of_isTree`, `distGraph_three_connected_iff_of_isTree` | `Trees.lean` |
| Theorem 2.5: unicyclic graphs with cycle $C_n$, $n \ge 7$, $\gcd(n, 3) = 1$ | `distGraph_three_cycleGraph_connected`, `distGraph_three_connected_of_isUnicyclic_of_gcd_eq_one`, `distGraph_three_connected_of_isUnicyclic_simpleCycle_gcd_eq_one` | `LargeCycleUnicyclic.lean` |
| Theorem 2.6: unicyclic graphs with cycle $C_n$, $n \ge 6$, $\gcd(n, 3) = 3$ | `distGraph_three_connected_iff_not_dvd_of_isUnicyclic_of_gcd_eq_three`, `distGraph_three_connected_iff_of_isUnicyclic_of_gcd_eq_three`, `distGraph_three_connected_iff_of_isUnicyclic_simpleCycle_gcd_eq_three` | `LargeCycleUnicyclic.lean` |
| Lemma 2.7: seven $C_5$ pattern subgraphs forcing connected $D_3(G)$ | `c5Pat1`–`c5Pat7`, `HasC5PatternSubgraph`, `distGraph_three_connected_of_hasC5PatternSubgraph` | `UnicyclicFivePatterns.lean` |
| Lemma 2.8: inner node in $T$ for non-adjacent degree-$\ge 3$ vertices on $C_5$ | `distGraph_three_connected_of_c5_nonadj_innerNode`, `not_connected_distGraph_three_c5TwoNonadjLeavesGraph` | `UnicyclicFivePatterns.lean` |
| Lemma 2.9: inner node in $T$ for adjacent degree-$\ge 3$ vertices on $C_5$ | `distGraph_three_connected_of_c5_adj_innerNode` | `UnicyclicFivePatterns.lean` |
| Theorem 2.10: characterization of disconnected $D_3(G)$ for $C_5$-unicyclic $G$ | `IsDisconnectedC5Unicyclic`, `not_connected_distGraph_three_c5_iff`, `not_connected_distGraph_three_c5_iff_of_isCycle` | `UnicyclicFive.lean` |
| Lemma 2.11: adjacent degree-$\ge 3$ inner-node criterion on $C_4$ | `hasThreeInducedCopy_htGraph_of_c4_adj_innerNode`, `distGraph_three_connected_of_c4_adj_innerNode` | `UnicyclicFour.lean` |
| Theorem 2.12: characterization of connected $D_3(G)$ for $C_4$-unicyclic $G$ | `c4G1Graph`, `c4G2Graph`, `c4G3Graph`, `distGraph_three_connected_c4_iff` | `UnicyclicFour.lean` |
| Theorem 2.13: characterization of connected $D_3(G)$ for $C_3$-unicyclic $G$ | `c3F1Graph`, `c3FtGraph`, `distGraph_three_c3FtGraph_connected_iff`, `distGraph_three_connected_c3_iff` | `C3Patterns.lean`, `UnicyclicThree.lean` |
| Final Corollary (`main.tex:562-565`): $|V(G)| \ge 7$ and uniqueness of $C_7$ at order $7$ | `seven_le_card_of_distGraph_three_connected`, `not_distGraph_three_connected_of_card_le_six`, `nonempty_iso_cycleGraph_seven_of_card_eq_seven`, `distGraph_three_connected_card_eq_seven_iff` | `MinimumOrder.lean` |

## Module Structure

- `Papers/arxiv_2403_06132.lean` — Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2403_06132/Basic.lean` — Subgraph distances, $t$-induced subgraphs, connectivity transfer, model trees $H_t$ and $\mathrm{GDS}(l, m, n)$, inner nodes, and unicyclic projection `unicyclicProj`.
- `Papers/arxiv_2403_06132/Trees.lean` — Acyclic Y-junction projection and complete tree characterization.
- `Papers/arxiv_2403_06132/LargeCycleUnicyclic.lean` — Exact cycle metric and characterizations for unicyclic graphs with cycles of length $n \ge 7$ ($\gcd(n, 3) = 1$) and $n \ge 6$ ($\gcd(n, 3) = 3$).
- `Papers/arxiv_2403_06132/UnicyclicFivePatterns.lean` — Isometric unicyclic-copy transfer, the seven $C_5$ pattern subgraphs, and $C_5$ inner-node sufficiency lemmas.
- `Papers/arxiv_2403_06132/UnicyclicFive.lean` — Necessary and sufficient disconnection characterization for $C_5$-unicyclic graphs and boundary counterexamples.
- `Papers/arxiv_2403_06132/SmallCycleProjection.lean` — Cycle embeddings, projection-fiber deletion, and small-cycle $H_t$ / pattern-copy transfer.
- `Papers/arxiv_2403_06132/UnicyclicFour.lean` — Pattern graphs $G_1, G_2, G_3$ and complete $C_4$-unicyclic characterization.
- `Papers/arxiv_2403_06132/C3Patterns.lean` — $3$-distance neighborhoods $N_3(a)$ and pattern graphs $F_1, F_t$ for $C_3$-unicyclic graphs.
- `Papers/arxiv_2403_06132/UnicyclicThree.lean` — Complete $C_3$-unicyclic connectivity characterization.
- `Papers/arxiv_2403_06132/MinimumOrder.lean` — Minimum order $|V(G)| \ge 7$ and uniqueness up to isomorphism of $C_7$ among $7$-vertex graphs with connected $D_3(G)$.

## Formalization & Source Notes

- Standard nontriviality hypotheses (`[Nontrivial V]`) are stated explicitly where empty or $1$-vertex graphs would make `SimpleGraph.Connected` hold vacuously (notably in the tree characterization `distGraph_three_connected_iff_of_isTree` and the lower bound `seven_le_card_of_distGraph_three_connected`).
- Four mathematical statement/proof discrepancies in `arXiv:2403.06132v1` (in Lemma 2.3, Case 1 of Theorem 2.6, Lemma 2.8 at $k = 0$, and boundary cases of Theorem 2.10), together with compiling finite counterexamples and amended statements, are detailed in `## Formalization Notes`.
