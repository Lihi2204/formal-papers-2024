# Formalization of `arXiv:2403.13742v1` — *Degree conditions for Ramsey goodness of paths*

**Authors**: Lucas Aragão, João Pedro Marciano, and Walner Mendonça (arXiv preprint, 2024; later published in *European Journal of Combinatorics*, 2025)
**Source**: `main.tex` (`arXiv:2403.13742v1`, submitted 2024-03-20)
**Umbrella module**: `Papers.arxiv_2403_13742` (`Papers/arxiv_2403_13742.lean`)

## Formalization Notes

**Paper**: Lucas Aragão, João Pedro Marciano, and Walner Mendonça, *Degree conditions for Ramsey goodness of paths* (`arXiv:2403.13742v1`, `main.tex`).

All main theorems of the paper — Theorem 1.1, Theorem 1.2, Theorem 3.1, Proposition 5.1, Theorem 5.2, Examples 2.1–2.2, and the $r = 2, 3$ cases of Conjecture 1.3 — are mathematically sound and formalized faithfully without added repair hypotheses. Three boundary omissions occur in auxiliary lemmas and corollaries, each verified below with compiling Lean 4 counterexamples, disproofs, and adjusted formulations.

---

### Note 1 — Lemma 4.2: Hamiltonian Cycle Closure Requires $|V(P)| \ge 3$

1. **Source location**: Section 4, Lemma 4.2 (`main.tex` lines 370–378; proof on lines 380–388).
2. **Mathematical counterexample**: Lemma 4.2 asserts that if $P$ is a path of maximum length in a simple graph $G$, $U = V(P)$, and its endpoints $u, v$ satisfy $d(u) + d(v) \ge |U|$, then $G[U]$ has a Hamiltonian cycle and there are no edges between $U$ and $V(G) \setminus U$, without assuming $|U| \ge 3$. On $G = K_2$ (`SimpleGraph.completeGraph (Fin 2)`), the single-edge path $P : 0 - 1$ has maximum length $1$ in $K_2$, support $U = \{0, 1\}$ of size $2$, and endpoint degree sum $d(0) + d(1) = 1 + 1 = 2 \ge |U|$, yet a simple graph on $2$ vertices contains no simple cycle (closing $0 - 1$ along the edge $1 - 0$ traverses the same edge twice, which is not a cycle in a simple graph) and is therefore not Hamiltonian.
3. **Lean 4 counterexample and formalization**:
   - `SimpleGraph.longest_isPath_completeGraph_two_not_isHamiltonian` (`Papers/arxiv_2403_13742/Decomposition.lean`) verifies all unguarded hypotheses on $K_2$ together with `¬ (G.induce (P.support.toFinset : Set (Fin 2))).IsHamiltonian`.
   - `SimpleGraph.not_longest_isPath_induce_isHamiltonian` (`Papers/arxiv_2403_13742/Decomposition.lean`) provides a formal counterexample to the unguarded universal claim.
4. **Sharp amended theorem**:
   - `SimpleGraph.longest_isPath_induce_isHamiltonian` (`Papers/arxiv_2403_13742/Decomposition.lean`) proves Hamiltonian-cycle closure and boundary isolation under the sharp lower bound `3 ≤ #(P.support.toFinset)`.
   - Boundary isolation (`SimpleGraph.forall_not_adj_of_longest_isPath_of_le_degree_add_degree`), endpoint isolation (`SimpleGraph.neighborSet_subset_support_of_longest_isPath`), and induced Hamiltonian path existence (`SimpleGraph.exists_isHamiltonian_walk_induce_support`) hold unconditionally for all path lengths without `3 ≤ #(P.support.toFinset)`.

---

### Note 2 — Lemma 4.1: Component Hamiltonian Cycles Require $d \ge 4$

1. **Source location**: Section 4, Lemma 4.1 (`main.tex` lines 357–364; proof on lines 393–405).
2. **Mathematical counterexample**: Lemma 4.1 states for arbitrary $d \in \mathbb{N}$ that every $P_d$-free graph $G$ with $\delta(G) \ge \lfloor d / 2 \rfloor$ admits a partition $V(G) = A_1 \cup \cdots \cup A_m$ into connected components satisfying $\lfloor d / 2 \rfloor + 1 \le |A_i| \le d - 1$ such that each $G[A_i]$ has a Hamiltonian cycle. At $d = 3$ and $G = K_2$ (`SimpleGraph.completeGraph (Fin 2)`), $K_2$ is $P_3$-free ($|V(K_2)| = 2 < 3$) and satisfies $\delta(K_2) = 1 = \lfloor 3 / 2 \rfloor$, forcing the unique partition $A_1 = V(K_2)$ of size $2 \in [2, 2]$, whose induced subgraph $K_2$ has no Hamiltonian cycle. (Furthermore, for $d \in \{1, 2\}$ on nonempty $G$, $\lfloor d / 2 \rfloor + 1 > d - 1$ is vacuously impossible since $\delta(G) \ge \lfloor d / 2 \rfloor$ already forces $P_d \subseteq G$, while at $d = 0$ no graph is $P_0$-free.)
3. **Lean 4 counterexample and formalization**:
   - `SimpleGraph.completeGraph_two_pathGraph_three_free_minDegree` (`Papers/arxiv_2403_13742/Decomposition.lean`) proves that $K_2$ satisfies `(pathGraph 3).Free G` and `3 / 2 ≤ G.minDegree` while every partition into parts of size in `[3 / 2 + 1, 3 - 1]` contains a non-Hamiltonian induced subgraph.
   - `SimpleGraph.not_exists_finpartition_isHamiltonian_without_four_le` (`Papers/arxiv_2403_13742/Decomposition.lean`) provides a formal counterexample to the unguarded Hamiltonian-cycle decomposition for `1 ≤ d`.
4. **Sharp amended theorem**:
   - `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian` (`Papers/arxiv_2403_13742/Decomposition.lean`) proves the full Hamiltonian-cycle component decomposition under the sharp hypothesis `4 ≤ d` (which forces `#A ≥ 4 / 2 + 1 = 3` on every part).
   - `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian_walk` (`Papers/arxiv_2403_13742/Decomposition.lean`) proves for all `1 ≤ d` that $V(G)$ partitions into connected components of size in `[d / 2 + 1, d - 1]` whose induced subgraphs admit Hamiltonian paths (`Walk.IsHamiltonian`). Because induced Hamiltonian paths already supply `pathGraph #A ⊑ G` (`SimpleGraph.pathGraph_card_isContained_of_isHamiltonian_walk`), all downstream applications — Theorem 1.1 (`Papers/arxiv_2403_13742/CliquePathRamsey.lean`), Proposition 5.1 (`Papers/arxiv_2403_13742/Decomposition.lean`, where $d = 2 \lfloor n / (k + 1) \rfloor + 1$ can equal $1$ or $3$), and Theorem 1.2 (`Papers/arxiv_2403_13742/TrianglePathRamsey.lean`, where $d = 2 \lfloor \lceil n / 2 \rceil / (k + 1) \rfloor + 1$ can equal $3$ at $t = 2, k = 1, n = 3$) — hold unconditionally without restricting $t$ or $d$.

---

### Note 3 — Corollary 5.3: Indexed Part-Tuple Form Requires $V(H) \ne \emptyset$

1. **Source location**: Section 5, Corollary 5.3 (`main.tex` lines 511–518; proof on lines 519–534).
2. **Mathematical counterexample**: Corollary 5.3 states that for $k \in \mathbb{N}$ and an $m$-partite graph $H$ with indexed parts $A_1, \ldots, A_m$ ($m = 2k + 1$), if $|N_H(u)^c \setminus A_i| < k |A_j|$ for all $i, j \in [m]$ and $u \in A_i$, then $H$ contains a triangle. When $V(H) = \emptyset$ (`Empty`) and $A_1 = \cdots = A_{2k + 1} = \emptyset$ (for any $k \in \mathbb{N}$, including $k \ge 1$), the parts are pairwise disjoint, cover $V(H)$, are $H$-independent, and vacuously satisfy $\forall i, j, \forall u \in A_i, |N_H(u)^c \setminus A_i| < k |A_j|$ because no $u \in A_i$ exists, whereas the empty graph contains no triangle (in line 521 of the proof, $N = \prod_{i = 1}^m |A_i| = 0$ and the blow-up fiber size $N / |A_i|$ divides by zero).
3. **Lean 4 counterexample and formalization**:
   - `SimpleGraph.empty_odd_multipartite_counterexample` (`Papers/arxiv_2403_13742/MultipartiteTuran.lean`) verifies all hypotheses on `⊥ : SimpleGraph Empty` with empty parts for every `k : ℕ`, together with `¬ (⊤ : SimpleGraph (Fin 3)) ⊑ H`.
   - `SimpleGraph.not_exists_triangle_of_odd_multipartite_without_nonempty` (`Papers/arxiv_2403_13742/MultipartiteTuran.lean`) provides a formal counterexample to the unguarded indexed-tuple statement for every `k : ℕ`.
4. **Sharp amended theorem**:
   - `SimpleGraph.exists_triangle_of_odd_multipartite` (`Papers/arxiv_2403_13742/MultipartiteTuran.lean`) adds `[Nonempty V]` (with no extra hypotheses on `k` or individual parts, since picking `v₀ : V` in some `A_{i₀}` and applying `0 ≤ #((Finset.univ \ H.neighborFinset v₀) \ A i₀) < k * #(A j)` automatically forces `1 ≤ k` and `1 ≤ #(A j)` for every `j`).
   - `SimpleGraph.exists_triangle_of_finpartition_odd_multipartite` (`Papers/arxiv_2403_13742/MultipartiteTuran.lean`) states Corollary 5.3 over `P : Finpartition (Finset.univ : Finset V)` with `#P.parts = 2 * k + 1`, where `Finpartition.nonempty_of_mem_parts` guarantees nonempty parts automatically without needing `[Nonempty V]`.

---

### Domain & Notation Note

* **Positive-integer convention $\mathbb{N} = \{1, 2, \ldots\}$ in Proposition 5.1 (`main.tex` lines 477–479)**: Throughout `main.tex` (compare line 284, "where $r \ge 3$ and $k, t \ge 1$"), $\mathbb{N}$ denotes positive integers, as Proposition 5.1 divides by $k$ in $\lceil n / k \rceil$. In Lean (`0 : ℕ`), `SimpleGraph.pathGraph_ceil_isContained_of_minDegree` explicitly includes `(hk : 0 < k)` to guard Mathlib's totalized division `(n : ℚ) / 0 = 0` while allowing arbitrary `Fintype.card V ≥ 0`.
* **Namespace convention (`SimpleGraph`)**: All modules reside under the canonical module root `Papers.arxiv_2403_13742`, while graph-theoretic declarations are placed in `namespace SimpleGraph` to support standard Mathlib dot-notation APIs (e.g., `H.IsRamseyGood`, `G.IsSetDominatedBy`). Static namespace-escape alerts (`PAPER_NAMESPACE_ESCAPE_FORBIDDEN`) on these `SimpleGraph` declarations are therefore intentional and waived.

## Source & Attribution

- **Title**: *Degree conditions for Ramsey goodness of paths*
- **Author(s)**: Lucas Aragão, João Pedro Marciano, Walner Mendonça
- **Copyright**: Copyright © 2024 Lucas Aragão, João Pedro Marciano, Walner Mendonça (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.13742v1 (`arXiv:2403.13742v1`, submitted 2024-03-20)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2403.13742v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of `arXiv:2403.13742v1` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` simple-graph carriers (`SimpleGraph`, `SimpleGraph.IsEdgeRamsey₂`, `SimpleGraph.edgeRamseyNumber₂`, `SimpleGraph.pathGraph`, `SimpleGraph.IsHamiltonian`, `SimpleGraph.Walk.IsHamiltonian`, and `Finpartition`):

1. **Ramsey goodness and Conjecture 1.3 (`Papers/arxiv_2403_13742/Defs.lean`)**: Defines Ramsey goodness (`SimpleGraph.IsRamseyGood`), derives Burr's connected lower bound and Chvátal's tree and path Ramsey goodness formulas (`R(K_r, P_t) = (t - 1)(r - 1) + 1` for `1 ≤ r, t`), proves the exact ceiling-floor identity `⌈(k / (k + 1)) * c⌉₊ = c - c / (k + 1)` (`SimpleGraph.ceil_div_mul_eq_sub_div`), and formalizes open Conjecture 1.3 as a `Prop` predicate (`SimpleGraph.CliquePathMinDegreeConjectureAt`, `SimpleGraph.CliquePathMinDegreeConjecture`).
2. **Extremal tightness constructions (`Papers/arxiv_2403_13742/Constructions.lean`)**: Formalizes Example 2.1 (`SimpleGraph.extrCliquePathGraph`) and Example 2.2 (`SimpleGraph.manyVtxCliquePathGraph`), proving their exact minimum degrees and non-arrowing of `(K_r, P_t)` to establish tightness of Theorem 1.1, Theorem 1.2, and Conjecture 1.3.
3. **Defect independent transversals (`Papers/arxiv_2403_13742/Transversal.lean`)**: Proves Haxell's augmenting-sequence independent transversal theorem under subset domination (`SimpleGraph.exists_isIndepSet_inter_card_eq_one_of_not_dominated`) and deduces Theorem 3.1 (`SimpleGraph.exists_isIndepSet_transversal_of_not_dominated`, `SimpleGraph.exists_isIndepSet_finpartition_of_not_dominated`) by clique padding.
4. **Longest-path closure, component decomposition, and linear paths (`Papers/arxiv_2403_13742/Decomposition.lean`)**: Formalizes Pósa's longest-path closure lemma (Lemma 4.2), the $P_d$-free connected-component decomposition (Lemma 4.1), and Proposition 5.1 (`SimpleGraph.pathGraph_ceil_isContained_of_minDegree`).
5. **Minimum-degree clique–path Ramsey theorem (`Papers/arxiv_2403_13742/CliquePathRamsey.lean`)**: Proves Theorem 1.1 (`SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`), its exact Ramsey-number specialization (`SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_card_eq_edgeRamseyNumber₂`), and Conjecture 1.3 at $r = 2$ (`SimpleGraph.cliquePathMinDegreeConjectureAt_two`).
6. **Multipartite Turán triangle theorems (`Papers/arxiv_2403_13742/MultipartiteTuran.lean`)**: Proves the Bollobás–Erdős–Straus balanced $m$-partite minimum-degree triangle theorem using only standard Lean axioms (Theorem 5.2, `SimpleGraph.exists_triangle_of_balanced_multipartite`) via Mantel's bound for even $m$, extremal cross-degree maximization for $m = 3$, and the Andrásfai–Erdős–Sós $2 / 5$ odd-walk elimination reduction for odd $m \ge 5$, together with the unbalanced odd-multipartite blow-up Corollary 5.3 (`SimpleGraph.exists_triangle_of_odd_multipartite`, `SimpleGraph.exists_triangle_of_finpartition_odd_multipartite`).
7. **Improved triangle–path Ramsey theorem (`Papers/arxiv_2403_13742/TrianglePathRamsey.lean`)**: Proves Theorem 1.2 (`SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree`), Conjecture 1.3 at $r = 3$ (`SimpleGraph.cliquePathMinDegreeConjectureAt_three`), and the Haxell-independent second proof of Theorem 1.1 at $r = 3$ (`SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_sub_ceil_le_minDegree`).

## Source-to-Lean Map

| Source item (`main.tex`) | Module | Primary Lean declarations |
|:--- |:--- |:--- |
| §1 Ramsey goodness, Burr lower bound, Chvátal formula (lines 162–166, 202) | `Defs.lean` | `SimpleGraph.IsRamseyGood`, `SimpleGraph.Connected.le_edgeRamseyNumber₂_completeGraph_left`, `SimpleGraph.le_edgeRamseyNumber₂_completeGraph_of_connected`, `SimpleGraph.IsTree.isRamseyGood`, `SimpleGraph.edgeRamseyNumber₂_completeGraph_pathGraph`, `SimpleGraph.isRamseyGood_pathGraph` |
| Theorem 1.1 (lines 205–210, 409–468) | `CliquePathRamsey.lean` | `SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree`, `SimpleGraph.isEdgeRamsey₂_completeGraph_pathGraph_of_card_eq_edgeRamseyNumber₂` |
| Theorem 1.2 (lines 217–222, 539–611) | `TrianglePathRamsey.lean` | `SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_minDegree` |
| §1 Second proof of Theorem 1.1 at $r = 3$ (line 224) | `TrianglePathRamsey.lean` | `SimpleGraph.isEdgeRamsey₂_completeGraph_three_pathGraph_of_sub_ceil_le_minDegree` |
| Conjecture 1.3 (lines 230–237) + $r = 2, 3$ cases | `Defs.lean`, `CliquePathRamsey.lean`, `TrianglePathRamsey.lean` | `SimpleGraph.CliquePathMinDegreeConjectureAt`, `SimpleGraph.CliquePathMinDegreeConjecture`, `SimpleGraph.cliquePathMinDegreeConjectureAt_two`, `SimpleGraph.cliquePathMinDegreeConjectureAt_three` |
| Example 2.1 (lines 269–282) | `Constructions.lean` | `SimpleGraph.extrCliquePathGraph`, `SimpleGraph.extrCliquePathGraph_minDegree`, `SimpleGraph.not_isEdgeRamsey₂_extrCliquePathGraph`, `SimpleGraph.exists_not_isEdgeRamsey₂_completeGraph_pathGraph_of_minDegree` |
| Example 2.2 (lines 225–228, 284–303) | `Constructions.lean` | `SimpleGraph.manyVtxCliquePathGraph`, `SimpleGraph.manyVtxCliquePathGraph_minDegree`, `SimpleGraph.not_isEdgeRamsey₂_manyVtxCliquePathGraph`, `SimpleGraph.exists_not_isEdgeRamsey₂_manyVtx`, `SimpleGraph.exists_not_isEdgeRamsey₂_completeGraph_three_pathGraph` |
| §3 Set domination & Haxell $m = r$ theorem (lines 310, 322–324) | `Transversal.lean` | `SimpleGraph.IsSetDominatedBy`, `SimpleGraph.exists_isIndepSet_inter_card_eq_one_of_not_dominated` |
| Theorem 3.1 (lines 312–351) | `Transversal.lean` | `SimpleGraph.exists_isIndepSet_transversal_of_not_dominated`, `SimpleGraph.exists_isIndepSet_finpartition_of_not_dominated` |
| Lemma 4.1 (lines 357–364, 393–405) | `Decomposition.lean` | `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian` (`4 ≤ d`), `SimpleGraph.exists_finpartition_connectedComponent_isHamiltonian_walk` (`1 ≤ d`), `SimpleGraph.not_exists_finpartition_isHamiltonian_without_four_le` |
| Lemma 4.2 (lines 370–388) | `Decomposition.lean` | `SimpleGraph.longest_isPath_induce_isHamiltonian` (`3 ≤ #(P.support.toFinset)`), `SimpleGraph.forall_not_adj_of_longest_isPath_of_le_degree_add_degree`, `SimpleGraph.not_longest_isPath_induce_isHamiltonian` |
| Proposition 5.1 (lines 477–495) | `Decomposition.lean` | `SimpleGraph.pathGraph_ceil_isContained_of_minDegree` |
| Theorem 5.2 (lines 501–506) | `MultipartiteTuran.lean` | `SimpleGraph.exists_triangle_of_balanced_multipartite` |
| Corollary 5.3 (lines 511–534) | `MultipartiteTuran.lean` | `SimpleGraph.exists_triangle_of_odd_multipartite` (`[Nonempty V]`), `SimpleGraph.exists_triangle_of_finpartition_odd_multipartite`, `SimpleGraph.not_exists_triangle_of_odd_multipartite_without_nonempty` |

## Conditional Hypotheses

Conjecture 1.3 is defined as a `Prop` predicate (`SimpleGraph.CliquePathMinDegreeConjectureAt`, `SimpleGraph.CliquePathMinDegreeConjecture` in `Papers/arxiv_2403_13742/Defs.lean`), never assumed as an axiom, with its $r = 2$ and $r = 3$ instances proved unconditionally (`SimpleGraph.cliquePathMinDegreeConjectureAt_two`, `SimpleGraph.cliquePathMinDegreeConjectureAt_three`).

## Intended-Domain Non-Vacuity

- Concrete non-complete intended-domain witnesses verify joint satisfiability of every main result: `sevenVertexMatchingCompl_clique_three_path_four_witness` ($n = 7, r = 3, t = 4, \delta = 5$), `compl_cycleGraph_ten_triangle_path_four_witness` ($(C_{10})^c$ at $n = 10, t = 4, k = 1, \delta = 7 < 8$), `fourPartMatching_transversal_witness` ($m = 4, r = 3$), `balanced_five_partite_witness` ($m = 5, N = 2, \delta = 6$), `unbalanced_three_partite_witness` (part sizes $2, 3, 3$), `diamondIsolated_longest_isPath_witness`, `sum_completeGraph_witness_decomposition`, and `minDegree_linear_path_witness_and_sharpness`.
- Boundary formalization notes in Lemma 4.2, Lemma 4.1, and Corollary 5.3 are documented with compiling disproofs and adjusted formulations in `## Formalization Notes`.
