# Lower bounds for the total (distance) $k$-domination number of a graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of
Randy Davila's preprint *Lower bounds for the total (distance) $k$-domination number of a graph*
(`arXiv:2406.08770`).

## Formalization Notes

The notes below record discrepancies encountered while formalizing the compiled LaTeX source of
Randy Davila, *Lower bounds for the total (distance) $k$-domination number of a graph*
(`arXiv:2406.08770`, `main.tex`, lines 188–462).

### 1. Geodesic $k$-Domination Cap on Non-Tree Diametrical Paths (Claim 2)

- **Source location**: `main.tex` (`arXiv:2406.08770`),
  Section 3, Claim 2 (lines 353–358).
- **Description of discrepancy**: In the proof of Theorem 5, Claim 2
  states that for any nontrivial connected graph $G$, diametrical shortest path
  $P : u_0 u_1 \dots u_d$, and $\gamma_k^t$-set $S$ of $G$, every vertex $q \in S$ $k$-dominates at
  most $2k$ vertices of $P$. The proof forms a $(u_i, u_j)$-walk $P''$ of length at most $2k$
  through $q$, observes that $q$ $k$-dominates at most $2k$ vertices on $P''$, and infers the same
  bound along the subpath $P'$ of $P$ between $u_i$ and $u_j$. When $G$ contains cycles and
  $q \notin V(P')$, the vertices of $P'$ need not be contained in $V(P'')$, so $q$ can
  $k$-dominate up to $2k + 1$ vertices along $P$.
- **Lean counterexample**: `Papers.arxiv_2406_08770.claim_at_most_2k_counterexample` in
  `Papers/arxiv_2406_08770/Witnesses.lean` constructs the connected diamond graph
  $G = K_4 - s(0, 2)$ on `Fin 4` with $k = 1$, diametrical shortest path $P = 0 - 1 - 2$ between
  peripheral vertices $0$ and $2$ (verified with `p.IsPath`, `p.length = G.dist 0 2 = G.diam = 2`,
  and `G.eccent 0 = G.eccent 2 = G.ediam`), and minimum total $1$-dominating set $S = \{1, 3\}$ of
  cardinality $2 = \gamma_1^t(G)$. Vertex $q = 3 \in S$ is adjacent to all three vertices
  $\{0, 1, 2\}$ of $P$, so it $1$-dominates $3 > 2k = 2$ vertices of $P$.
- **Amended formalization**:
  - `Papers.arxiv_2406_08770.claim_at_most_2k_add_one` proves the sharp bound $|Q| \le 2k + 1$ for
    any connected graph and any shortest walk $p$.
  - `Papers.arxiv_2406_08770.claim_at_most_2k_of_mem_support` proves $|Q| \le 2k$ when $q$ lies
    on $p$.
  - `Papers.arxiv_2406_08770.claim_at_most_2k_of_isTree` proves $|Q| \le 2k$ for every tree $T$.
  - `Papers.arxiv_2406_08770.thm_diam` and `thm_diam_mul` recover the full theorem
    $\gamma_k^t(G) \ge (\mathrm{diam}(G) + 1) / (2k)$ unconditionally for all nontrivial finite
    connected graphs by passing first to a $\gamma_k^t$-preserving spanning tree via
    `lem_spanning_tree`.

### 2. Proof Construction Inside $D_1$ for Spanning-Tree Reduction (Lemma 2)

- **Source location**: `main.tex` (`arXiv:2406.08770`),
  Section 2, proof of Lemma 2 (lines 259–274).
- **Description of discrepancy**: While the statement of Lemma 2 is true for
  every nontrivial connected graph and $k \ge 1$, the spanning forest $F$ constructed in its proof
  defines $D_i = \{v \in V(G) : d_G(v, S \setminus \{v\}) = i\}$ for $i \in [k]$ (with $D_0$ left
  undefined), keeps at most one edge from each $v \in D_i$ to $D_{i - 1}$, and deletes all edges
  joining vertices inside the same $D_i$. When $S$ has two adjacent vertices whose distance to
  $S \setminus \{v\}$ is $1$, both vertices lie in $D_1$, so deleting all edges inside $D_1$ removes
  the edge supporting their mutual $1$-domination and leaves an empty forest whose arbitrary spanning
  tree completion need not retain $S$ as a total $k$-dominating set.
- **Lean witness**: `Papers.arxiv_2406_08770.lem_spanning_tree_proof_counterexample` in
  `Papers/arxiv_2406_08770/Witnesses.lean` verifies this on $G = K_3$ (`⊤ : SimpleGraph (Fin 3)`),
  $k = 1$, and minimum total $1$-dominating set $S = \{0, 1\}$: every vertex satisfies
  $d_G(v, S \setminus \{v\}) = 1$ (so $D_1 = V(G)$ and $F$ is edgeless), and the spanning tree
  `SimpleGraph.starGraph 2 ≤ G` fails to have $S$ as a total $1$-dominating set.
- **Formalization proof**: `Papers.arxiv_2406_08770.lem_spanning_tree` proves the exact lemma
  statement unconditionally by building a shortest-path BFS forest rooted on $S$ for vertices outside
  $S$, lifting a spanning forest of an auxiliary isolate-free graph on $S$ that records bounded-distance
  $S$-connections across distinct tree components, verifying acyclicity of the union, and
  extending to a spanning tree $T \le G$.

## Source & Attribution

- **Title**: *Lower bounds for the total (distance) $k$-domination number of a graph*
- **Author(s)**: Randy Davila
- **Copyright**: Copyright © 2024 Randy Davila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.08770 (`arXiv:2406.08770v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable compiled proposition, lemma, theorem, claim, and corollary in
`main.tex` (lines 188–462) is formalized unconditionally under standard
Lean axioms over `Mathlib`'s canonical `SimpleGraph` and `Finset` APIs:

- All results operate directly on `SimpleGraph.IsTotalDistDominatingSet`, `SimpleGraph.totalDistDomNum`
  ($\gamma_k^t(G)$), `SimpleGraph.sortedDistDegreeSeqDesc`, and `SimpleGraph.IsTree`.
- Commented-out draft blocks in `main.tex` (paths, cycles, cycle lemma, and girth bound) are not
  part of the compiled preprint and are excluded.
- One intermediate claim in Section 3 (Claim 2) does not hold as stated when an
  off-path vertex of a $\gamma_k^t$-set lies outside a diametrical shortest path in a non-tree
  graph; see `## Formalization Notes`. We formalize the sharp repaired $2k + 1$ general bound, the
  $2k$ on-walk and tree bounds, and prove Theorem 5 unconditionally via the spanning-tree
  reduction (Lemma 2).
- Similarly, the edge-deletion construction inside the proof of Lemma 2 is
  replaced by a BFS forest rooted at a $\gamma_k^t$-set combined with a lifted forest on that set;
  see `## Formalization Notes`.

## Module Layout

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2406_08770.Basic`](Papers/arxiv_2406_08770/Basic.lean) | Sub-total distance $k$-domination number $\mathrm{sub}_k^t(G)$, prefix-sum API, spanning-subgraph monotonicity (`prop_basic`), and total-$k$-domination-preserving spanning trees (`lem_spanning_tree`) |
| [`Papers.arxiv_2406_08770.LowerBounds`](Papers/arxiv_2406_08770/LowerBounds.lean) | Sub-total domination bound (`thm_sub_domination`), order and maximum $k$-degree bound (`cor_order_and_degree`, `cor_order_and_degree_mul`), repaired geodesic caps (`claim_at_most_2k_add_one`, `claim_at_most_2k_of_mem_support`, `claim_at_most_2k_of_isTree`), diameter bound (`thm_diam`, `thm_diam_mul`), and radius bound (`thm_radius`, `thm_radius_mul`) |
| [`Papers.arxiv_2406_08770.Witnesses`](Papers/arxiv_2406_08770/Witnesses.lean) | Counterexamples (`claim_at_most_2k_counterexample` on $K_4 - e$, `lem_spanning_tree_proof_counterexample` on $K_3$), simultaneous sharpness on $P_4$, higher-cardinality sharpness on $P_5$, strict separation on $P_6$, and spanning-tree witnesses ($P_4 < K_4 - e$) |
| [`Papers.arxiv_2406_08770`](Papers/arxiv_2406_08770/) | Top-level umbrella re-exporting `Basic`, `LowerBounds`, and `Witnesses` |

## Section-to-Declaration Correspondence

| Source (`main.tex`, `arXiv:2406.08770`) | Lean declaration(s) (`Papers.arxiv_2406_08770.*`) | Notes |
|:--- |:--- |:--- |
| Section 1, Definition of $\gamma_k^t(G)$ (L229) | `SimpleGraph.IsTotalDistDominatingSet`, `SimpleGraph.totalDistDomNum` | Defined via the $k$-th distance power `G.graphPower k` |
| Section 2, Proposition 1 (L241–246) | `prop_basic` | Exact statement formalized |
| Section 2, Lemma 2 (L249–274) | `lem_spanning_tree` | Exact statement proved unconditionally; BFS + lifted-forest proof avoids $D_1$ edge deletion |
| Section 3, Definition of $\mathrm{sub}_k^t(G)$ (L298–301) | `subTotalDistDomNum` | Least prefix length reaching $\lvert V(G) \rvert$ |
| Section 3, Theorem 3 (L303–308) | `thm_sub_domination` | Exact statement formalized |
| Section 3, Corollary 4 (L327–332) | `cor_order_and_degree`, `cor_order_and_degree_mul` | Real division and $\mathbb{N}$ multiplicative forms |
| Section 3, Claim 2 (L353–355) | `claim_at_most_2k_add_one`, `claim_at_most_2k_of_mem_support`, `claim_at_most_2k_of_isTree` | Disproved as stated in `## Formalization Notes`; sharp general ($2k + 1$), on-walk ($2k$), and tree ($2k$) variants proved |
| Section 3, Theorem 5 (L344–349) | `thm_diam`, `thm_diam_mul` | Proved unconditionally via `lem_spanning_tree` and `claim_at_most_2k_of_isTree` |
| Section 3, Theorem 6 (L368–373) | `thm_radius`, `thm_radius_mul` | Exact statement formalized |
