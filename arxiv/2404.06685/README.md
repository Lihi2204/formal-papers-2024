# Spectral Expansion Properties of Pseudorandom Bipartite Graphs (`arXiv:2404.06685v1`)

Lean 4 formalization of every theorem, corollary, and proof from Dandan Fan, Xiaofeng Gu, and Huiqiu Lin, *Spectral expansion properties of pseudorandom bipartite graphs* (`arXiv:2404.06685v1`, `main.tex`). All results—including the refutation of Lemma 3.2 and the repaired proofs of all Section 2.4 rigidity and global rigidity theorems—are formally verified with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Lemma 3.2 (`main.tex:404-406`, citing Gu 2018) does not hold as stated even for $k = 1$ on connected graphs: the $12$-vertex cyclic ring of four $K_4$ cliques (`counterexampleGraph12`) satisfies Gu's partition inequality for every $Z \subseteq V$ and every partition $\pi$ of $V \setminus Z$, yet has generic $2$-rigidity rank at most $20 < 21$ and admits no spanning $2$-rigid subgraph (`lemma_three_one_false`). In `Papers/arxiv_2404_06685/Rigidity.lean`, this lemma is replaced by the repaired Lovász--Yemini / Nash--Williams covering condition (`SimpleGraph.hasSpanningRigidPacking_of_forall_covering`) combined with `biregular_edge_proportion`, proving Theorem 2.4, Corollaries 2.5--2.6, and Theorem 2.7 in full.

### 1. Lemma 3.2 (`main.tex:402-406`) — Counterexample and Adjusted Formulation

#### Claimed statement in the source text

In Section 3.2 (`main.tex:404-406`, citing X. Gu, *Spanning rigid subgraph packing and sparse subgraph covering*, SIAM J. Discrete Math. 32(2), 2018, 1305--1313), Lemma 3.2 asserts:

> A graph $G$ contains $k$ edge-disjoint spanning rigid subgraphs if for every $Z \subset V(G)$ and every partition $\pi$ of $V(G - Z)$ with $n_0$ trivial parts and $n_0'$ nontrivial parts,
> $$e_{G-Z}(\pi) \ge k(3 - |Z|) n_0' + 2 k n_0 - 3 k - n_Z(\pi).$$

Here $e_{G-Z}(\pi)$ counts crossing edges between distinct parts of $\pi$ in $G - Z$, and $n_Z(\pi) = \sum_{i=1}^{n_0} |N_G(v_i) \cap Z|$ sums the degrees into $Z$ of the trivial (singleton) parts $\{v_1\}, \dots, \{v_{n_0}\}$. Both the proof of Theorem 2.4 (`main.tex:410-495`) and the redundant-rigidity proof in Theorem 2.7 (`main.tex:529-602`) rely on Lemma 3.2.

#### Counterexample (`k = 1`)

The stated sufficient condition does not hold even for $k = 1$ on connected graphs. Take the $12$-vertex cyclic clique ring `Papers.arxiv_2404_06685.counterexampleGraph12` on `Fin 12`, consisting of four $K_4$ cliques arranged around four hub vertices `{0, 1, 2, 3}`:
$$\{0, 1, 4, 5\}, \quad \{1, 2, 6, 7\}, \quad \{2, 3, 8, 9\}, \quad \{3, 0, 10, 11\}.$$

In `Papers/arxiv_2404_06685/RigidityErrata.lean` (verified strictly under standard Lean axioms):
- `Papers.arxiv_2404_06685.counterexampleGraph12_connected` proves `counterexampleGraph12` is connected.
- `Papers.arxiv_2404_06685.counterexampleGraph12_satisfies_gu_condition` proves that `GuRigidPackingCondition counterexampleGraph12 1` holds for every subset `Z : Finset (Fin 12)` and every partition `π` of `Finset.univ \ Z` (covering both $Z \subseteq V$ and proper $Z \subsetneq V$).
- `Papers.arxiv_2404_06685.not_counterexampleGraph12_hasSpanningRigidPacking_one` proves `¬ counterexampleGraph12.HasSpanningRigidPacking 1`: since the four $K_4$ cliques have pairwise intersections of size at most $1$ and cover all edges of the graph, the generic $2$-rigidity covering bound `SimpleGraph.rigidityRank_two_le_sum_covering` yields
  $$\mathrm{rk}_{\mathcal{R}_2}(G) \le 4 \cdot (2 \cdot 4 - 3) + 0 = 20 < 21 = 2 \cdot 12 - 3,$$
  so `counterexampleGraph12` is not generically $2$-rigid.
- `Papers.arxiv_2404_06685.lemma_three_one_false` formalizes the negation of the general implication `GuRigidPackingCondition G k → G.HasSpanningRigidPacking k`.

#### Adjusted formulation and downstream proofs

The discrepancy arises because Gu's 2018 sufficient condition omits the pairwise-intersection-$\le 1$ Lovász--Yemini covering term over nontrivial parts: for $Z = \emptyset$ and a partition into parts $V_1, \dots, V_m$ that overlap pairwise in at most one vertex (such as the four $K_4$ cliques sharing hubs `{0, 1, 2, 3}`), vertex deletions cannot simultaneously capture the extra freedom $2|S| - 3$ on each clique without overcounting shared edges.

The repaired sufficient condition is the Lovász--Yemini / Nash--Williams covering criterion (`SimpleGraph.hasSpanningRigidPacking_of_forall_covering` in `PaperLib/Combinatorics/Rigidity/PlanarRigidPacking.lean`, specialized in `Papers.arxiv_2404_06685.repaired_covering_packing_criterion`): for $|V| \ge 2$, a graph $G$ contains $k$ edge-disjoint spanning $2$-rigid subgraphs if every planar rigid covering $\mathcal{C}$ of $V$ (subsets of size at least $3$ intersecting pairwise in at most $1$ vertex) satisfies
$$k(2|V| - 3) \le |E(G) \setminus \bigcup_{S \in \mathcal{C}} E_G(S)| + k \sum_{S \in \mathcal{C}} (2|S| - 3).$$

In `Papers/arxiv_2404_06685/Rigidity.lean`, `biregular_edge_proportion` establishes the spectral edge-proportion inequality
$$e_G(S, T)(2|V| - 3) \le |E(G)|(2(|S| + |T|) - 3)$$
for all $S \subseteq X$, $T \subseteq Y$ with $|S| + |T| \ge 3$ directly from the bipartite expander mixing lemma, and feeds it into the repaired covering criterion to prove **all** downstream rigidity and global rigidity results in Section 2.4 (Theorem 2.4 via `spanning_rigid_packing_of_biregular`, Corollaries 2.5--2.6, and Theorem 2.7 via `globally_rigid_of_biregular` including redundant rigidity of $G - f$) unconditionally under standard Lean axioms.

### 2. Abstract Summaries vs. Section 2 Ceiling Bounds

- **Abstract vs. Section 2 parity-free summaries (`main.tex:51` vs. `main.tex:120, 153, 173`)**: In the abstract, the authors summarize slightly weaker parity-free forms (e.g., spectral gap $> \frac{2(k-1)}{\sqrt{(a+1)(b+1)}}$, $\ge \frac{2k}{\sqrt{(a+1)(b+1)}}$, and $\ge \frac{6k + 2\max\{a,b\}}{\sqrt{(a-1)(b-1)}}$) while explicitly stating *"We have stronger results in the paper."* Because $\lceil (m+1)/2 \rceil \ge (m+1)/2$ and $\lceil (m-1)/2 \rceil \ge (m-1)/2$, the abstract summaries follow immediately from the sharper ceiling bounds proved in Sections 2.1, 2.3, and 2.4, which are formalized verbatim.

## Source & Attribution

- **Title**: *Spectral expansion properties of pseudorandom bipartite graphs*
- **Author(s)**: Dandan Fan, Xiaofeng Gu, Huiqiu Lin
- **Copyright**: Copyright © 2024 Dandan Fan, Xiaofeng Gu, Huiqiu Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06685 (`arXiv:2404.06685v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2404_06685.lean` — root export module for `Papers.arxiv_2404_06685`.
- `Papers/arxiv_2404_06685/Defs.lean` — integer ceiling inequalities, concave quadratic minimization on `[m, x - m]`, bipartite edge-cut identities, and bipartite expander-mixing cut lower bounds (`biregular_cut_ge_eml`, `biregular_cut_ge_min`, `biregular_cut_ge_ratio`).
- `Papers/arxiv_2404_06685/BipartiteMixing.lean` — Section 1 expander mixing lemma (Theorem 1.1) for `(n, d, λ)`-graphs, bipartite expander mixing lemma (Theorem 1.2) for `(X, Y, a, b)`-graphs, density ratios, extreme eigenvalues, `IsBipartite ∧ IsBiregularOfDegrees` equivalences, and concrete `[Nontrivial]` witnesses.
- `Papers/arxiv_2404_06685/Connectivity.lean` — Section 2.1 edge connectivity (Theorem 2.1, equations (1) and (2)) and Section 2.2 vertex connectivity (Theorem 2.2, equation (3)).
- `Papers/arxiv_2404_06685/SpanningTrees.lean` — Nash--Williams--Tutte spanning-tree packing characterization (Theorem 3.1) and Section 2.3 spanning-tree packing bound (Theorem 2.3).
- `Papers/arxiv_2404_06685/RigidityErrata.lean` — formalization of Gu's partition inequality (`GuRigidPackingCondition`), connected `12`-vertex cyclic clique ring `counterexampleGraph12`, standard-Lean-axioms disproof `lemma_three_one_false` of Lemma 3.2, and repaired covering packing criterion `repaired_covering_packing_criterion`.
- `Papers/arxiv_2404_06685/Rigidity.lean` — repaired spectral edge-proportion covering inequality (`biregular_edge_proportion`), Section 2.4 spanning `2`-rigid packing bound (Theorem 2.4), edge-disjoint spanning `2`-connected subgraph packing and rigidity corollaries (Corollaries 2.5--2.6), and planar global rigidity (Theorem 2.7).

Reusable library foundations promoted to `PaperLib/`:
- `PaperLib/Combinatorics/SpectralGraph/BiregularMixing.lean` — `SimpleGraph.IsBiregularWith`, spectral radius `√(ab)`, nonnegativity of `λ₂` for bipartite graphs, and the biregular expander mixing lemma.
- `PaperLib/Combinatorics/Rigidity/PlanarRigidPacking.lean` — `SimpleGraph.IsRigidCovering`, `SimpleGraph.HasSpanningRigidPacking`, Lovász--Yemini covering rank attainment, and `SimpleGraph.hasSpanningRigidPacking_of_forall_covering`.

## Theorem Correspondence

| Source result (`main.tex` lines) | Lean declaration(s) in `Papers.arxiv_2404_06685` | Notes |
|:--- |:--- |:--- |
| Theorem 1.1 (Expander mixing lemma, 74--81) | `expander_mixing_lemma` | Uses `SimpleGraph.IsNDLambdaGraph` |
| Theorem 1.2 (Bipartite expander mixing lemma, 92--98) | `bipartite_expander_mixing_lemma`, `bipartite_expander_mixing_lemma_sq`, `bipartite_expander_mixing_lemma_ratio` | Wraps `IsBiregularWith.bipartite_expander_mixing` |
| Theorem 2.1, Eq. (1) (111--116) | `edge_connectivity_of_biregular_lt_formula`, `edge_connectivity_ge_of_biregular_lt_formula` | Both `G.IsEdgeConnected k` and `(k : ℕ∞) ≤ G.edgeConnectivity` |
| Theorem 2.1, Eq. (2) (117--122) | `edge_connectivity_of_biregular_lt_simplified`, `edge_connectivity_ge_of_biregular_lt_simplified` | Sharp ceiling form (stronger than abstract summary) |
| Theorem 2.2, Eq. (3) (131--137) | `vertex_connectivity_of_biregular`, `vertex_connectivity_ge_of_biregular` | Both `G.IsVertexConnected k` and `(k : ℕ∞) ≤ G.vertexConnectivity` |
| Theorem 3.1 (Nash--Williams--Tutte, 314--318) | `nash_williams_tutte_theorem`, `nash_williams_tutte_number` | From `SpanningTreePacking` |
| Theorem 2.3 (150--156) | `spanning_tree_packing_of_biregular`, `spanning_tree_packing_number_of_biregular` | Sharp ceiling form via Theorem 3.1 |
| Lemma 3.2 (404--406) | `GuRigidPackingCondition`, `counterexampleGraph12_satisfies_gu_condition`, `not_counterexampleGraph12_hasSpanningRigidPacking_one`, `lemma_three_one_false`, `repaired_covering_packing_criterion` | **Refuted and repaired** (see [Formalization Notes](#formalization-notes)) |
| Theorem 2.4 (170--176) | `biregular_edge_proportion`, `spanning_rigid_packing_of_biregular` | Proved via `repaired_covering_packing_criterion` |
| Corollary 2.5 (179--183) | `spanning_two_connected_packing_of_biregular`, `spanning_two_connected_packing_of_isBipartite_isBiregularOfDegrees` | Both `IsBiregularWith` and `IsBipartite ∧ IsBiregularOfDegrees` |
| Corollary 2.6 (186--190) | `isRigidGraph_of_biregular`, `isRigidGraph_of_isBipartite_isBiregularOfDegrees` | Case `k = 1` (`G.IsRigidGraph 2`) |
| Theorem 2.7 (196--202) | `vertex_connected_three_and_redundantly_rigid_of_biregular`, `globally_rigid_of_biregular` | Redundant rigidity proved without Lemma 3.2; uses `jacksonJordan_isGloballyRigid_iff` |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2404_06685
lake exe axioms --module Papers.arxiv_2404_06685
```
