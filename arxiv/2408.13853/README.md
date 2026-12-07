# Graph Cordiality -- Extremes and Preservers (`arXiv:2408.13853`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of LeRoy B. Beasley, *"Graph Cordiality -- Extremes and Preservers"* (`arXiv:2408.13853`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

Every item below references the compiled LaTeX source `main.tex` before `\end{document}` (`arXiv:2408.13853`, LeRoy B. Beasley, *Graph Cordiality -- Extremes and Preservers*) and is paired with a compiling counterexample and amended theorem under standard Lean axioms inside `namespace Papers.arxiv_2408_13853`.

---

### 1. Section 3.2.1 (`main.tex:180`): Missing Third 4-Edge Non-$(\mathbb{Z}_2, \times)$-Cordial Graph ($K_3 \sqcup K_2$)

- **Compiled source statement**: *"There are two graphs with four edges that are not $(Z_2,\times)$-cordial, the four cycle and a three cycle with an attached edge."*
- **Note**: Under the paper's non-isolated vertex convention (`main.tex:142`) on $\mathcal{G}_n$ for $n \ge 5$, disconnected graphs with $4$ edges are also in $\mathcal{G}_n$. The disconnected graph $K_3 \sqcup K_2$ (`k3DisjointEdge : SimpleGraph (Fin 5)`) has $4$ edges, $5$ non-isolated vertices, and fails $(\mathbb{Z}_2, \times)$-cordiality because any friendly labeling puts at most $\lceil 5/2 \rceil = 3$ ones on $\{0,1,2,3,4\}$; achieving $2$ product-$1$ edges requires putting all $3$ ones on a single triangle $K_3$, leaving $3$ product-$1$ edges instead of $2$ (while putting $2$ ones on $K_3$ or across components yields at most $1$ product-$1$ edge).
- **Lean witness and repaired formalization**:
  - Counterexample: [`not_isProdCordial_k3DisjointEdge`](Papers/arxiv_2408_13853/SmallGraphs.lean)
  - Full general classification: [`isProdCordial_of_card_edgeFinset_eq_four_iff`](Papers/arxiv_2408_13853/SmallGraphs.lean) (characterizes all 4-edge graphs via excluding `SimpleGraph.cycleGraph 4`, `SimpleGraph.pawGraph`, and `k3DisjointEdge`)
  - Connected classification matching the source text's two graphs: [`isProdCordial_of_card_edgeFinset_eq_four_of_connected`](Papers/arxiv_2408_13853/SmallGraphs.lean)

---

### 2. Section 3.2.2 (`main.tex:181`): Missing $+1$ Slack in the $(\mathbb{Z}_2, \times)$-Cordial Edge Bound

- **Compiled source statement**: *"Thus, a $(\Z_2,\times)$-cordial graph on $n$ vertices can have at most $\lceil\frac{n}{2}\rceil(\lceil\frac{n}{2}\rceil-1)$ edges since $\frac{\lceil\frac{n}{2}\rceil(\lceil\frac{n}{2}\rceil-1)}{2}<\frac{1}{2}\frac{n(n-1)}{2}-1$ if $n\geq 4$."*
- **Note**: At most $c_1 \le \binom{\lceil n/2 \rceil}{2}$ edges can receive product label `1`. Since edge-friendliness allows $|g^{-1}(0)| = |g^{-1}(1)| + 1$, a $(\mathbb{Z}_2, \times)$-cordial graph may have $c_0 = c_1 + 1$, giving $|E(G)| = 2 c_1 + 1 \le \lceil n/2 \rceil(\lceil n/2 \rceil - 1) + 1$ edges whenever $n \ge 2$. Already at $n = 4$, `prodCordialPaperBound 4 = 2`, whereas the 4-vertex path $P_4$ is product cordial (`![1, 1, 0, 0]` gives one `1`-edge and two `0`-edges) with $3$ edges.
- **Lean witness and repaired formalization**:
  - Counterexample: [`isProdCordial_pathGraph_four`](Papers/arxiv_2408_13853/ExtremalBounds.lean) and [`card_edgeFinset_pathGraph_four_gt_paperBound`](Papers/arxiv_2408_13853/ExtremalBounds.lean) (`2 < #(SimpleGraph.pathGraph 4).edgeFinset`)
  - Sharp bound and tightness: [`prodCordialMaxEdges`](Papers/arxiv_2408_13853/ExtremalBounds.lean), [`card_edgeFinset_le_of_isProdCordial`](Papers/arxiv_2408_13853/ExtremalBounds.lean), and [`exists_isProdCordial_card_edgeSet_eq`](Papers/arxiv_2408_13853/ExtremalBounds.lean)

---

### 3. Section 3.3.2 (`main.tex:270-271`, Eq. (1)): Missing $+1$ When $B(n)$ Is Even in the $(2,3)$-Orientable Edge Bound

- **Compiled source statement**: For $n \ge 6$, Eq. (1) asserts an edge upper bound of $B(n) + \lceil B(n)/2 \rceil$ (`twoThreePaperBound n`), where
  $$B(n) = \binom{n}{2} - \left(\binom{\lceil n/2 \rceil}{2} + \binom{\lfloor n/2 \rfloor}{2}\right) = \left\lfloor \frac{n}{2} \right\rfloor \left\lceil \frac{n}{2} \right\rceil.$$
- **Note**: In any friendly vertex labeling, there are at most $B(n)$ bichromatic edges. Edge-friendliness of the $(2,3)$-arc labeling permits $s \le \lfloor d/2 \rfloor + 1$ monochromatic edges, so $|E(G)| = d + s \le B(n) + \lfloor B(n)/2 \rfloor + 1$ (`twoThreeMaxEdges n`). When $B(n)$ is even (for instance whenever $n \not\equiv 2 \pmod 4$), $\lfloor B(n)/2 \rfloor + 1 = \lceil B(n)/2 \rceil + 1$, strictly exceeding Eq. (1) by $1$. At $n = 7$, $B(7) = 12$ gives `twoThreePaperBound 7 = 18`, while `twoThreeMaxEdges 7 = 19` is realized by a friendly bipartition `4 + 3` whose $12$ bichromatic edges are oriented as $6$ arcs of label `1` and $6$ arcs of label `-1` together with $7$ monochromatic `0`-arcs (`|(6) - (7)| = 1`).
- **Lean witness and repaired formalization**:
  - Counterexample: [`exists_isTwoThreeOrientable_fin7_gt_paperBound`](Papers/arxiv_2408_13853/ExtremalBounds.lean) (`twoThreePaperBound 7 < #G.edgeFinset`, i.e., `18 < 19`)
  - Sharp bound and tightness: [`twoThreeMaxEdges`](Papers/arxiv_2408_13853/ExtremalBounds.lean), [`card_edgeFinset_le_of_isTwoThreeOrientable`](Papers/arxiv_2408_13853/ExtremalBounds.lean), and [`exists_isTwoThreeOrientable_card_edgeSet_eq`](Papers/arxiv_2408_13853/ExtremalBounds.lean)

---

### 4. Section 4, Lemma 4.3 (`main.tex:298`): Missing Vertex-Count Lower Bounds for Nonsingularity

- **Compiled source statement**: Lemma 4.3 states for all $n$ that if $T : \mathcal{G}_n \to \mathcal{G}_n$ strongly preserves (a) $(\mathbb{Z}_2, +)$-cordial graphs, (b) $(\mathbb{Z}_2, \times)$-cordial graphs, or (c) $(2,3)$-orientable graphs, then $T$ is nonsingular; its proof embeds a minimal non-cordial / non-$(2,3)$-orientable graph $H$ (`2K_2`, `C_4`, or `3K_2`).
- **Note**: Those forbidden subgraphs require $n \ge 4$ for parts (a) and (b) and $n \ge 6$ for part (c). When $n = 3$ (parts (a), (b)) or $n \le 5$ (part (c)), **every** simple graph on $n$ vertices is cordial / $(2,3)$-orientable (`isAddCordial_fin3`, `isProdCordial_fin3`, `isTwoThreeOrientable_fin5`), so the zero operator `⊥ : LinearOp (Fin n)` strongly preserves the class yet maps every graph to `⊥` and is singular.
- **Lean witnesses and repaired formalization**:
  - Counterexamples: [`bot_stronglyPreserves_addCordialSet_fin3`](Papers/arxiv_2408_13853/LinearOperators.lean), [`bot_stronglyPreserves_prodCordialSet_fin3`](Papers/arxiv_2408_13853/LinearOperators.lean), [`not_isNonsingular_bot_fin3`](Papers/arxiv_2408_13853/LinearOperators.lean), [`bot_stronglyPreserves_twoThreeOrientableSet_fin5`](Papers/arxiv_2408_13853/LinearOperators.lean), [`not_isNonsingular_bot_fin5`](Papers/arxiv_2408_13853/LinearOperators.lean)
  - Repaired positive theorems: [`isNonsingular_of_stronglyPreserves_addCordialSet`](Papers/arxiv_2408_13853/LinearOperators.lean) (`n ≥ 4`), [`isNonsingular_of_stronglyPreserves_prodCordialSet`](Papers/arxiv_2408_13853/LinearOperators.lean) (`n ≥ 4`), [`isNonsingular_of_stronglyPreserves_twoThreeOrientableSet`](Papers/arxiv_2408_13853/LinearOperators.lean) (`n ≥ 6`)

---

### 5. Section 4, Lemma 4.7 (`main.tex:318`) and Theorem 4.1(a) (`main.tex:320, 322`): $n = 4$ Complementary-Edge Switch Counterexample

- **Compiled source statement**: Lemma 4.7 (citing Beasley–Pullman [BP, Lemma 2.2]) states without excluding $n = 4$ that every bijective linear operator on $\mathcal{G}_n$ preserving $|E(G)|$ and mapping $2$-stars to $2$-stars is a vertex permutation, and Theorem 4.1(a) asserts for $n \ge 4$ that strong preservers of $(\mathbb{Z}_2, +)$-cordial graphs on $\mathcal{G}_n$ are precisely vertex permutations.
- **Note**: On $V = \mathrm{Fin}\ 4$, swapping each edge $\{u, v\}$ with its complementary edge $V \setminus \{u, v\}$ yields an involutive linear operator [`octahedronSwitch`](Papers/arxiv_2408_13853/Preservers.lean) (`Octahedron` duality on $K_4$). On `Fin 4`, `octahedronSwitch` is bijective, preserves $|E(G)|$, maps $2$-stars to $2$-stars, and even strongly preserves both $(\mathbb{Z}_2, +)$-cordial graphs and $(\mathbb{Z}_2, \times)$-cordial graphs (since $K_3$ and $K_{1,3}$ are both cordial under both operations, and complementarity on `Fin 4` preserves `2K₂` and `C₄` and swaps `P₄` with itself), yet maps the triangle $K_3$ on `{0, 1, 2}` to the star $K_{1,3}$ centered at `3`, so it cannot be induced by any vertex permutation.
- **Lean witness and repaired formalization**:
  - Counterexample: [`octahedronSwitch`](Papers/arxiv_2408_13853/Preservers.lean), [`bijective_octahedronSwitch`](Papers/arxiv_2408_13853/Preservers.lean), [`card_edgeFinset_octahedronSwitch`](Papers/arxiv_2408_13853/Preservers.lean), [`isTwoStar_octahedronSwitch`](Papers/arxiv_2408_13853/Preservers.lean), [`stronglyPreserves_addCordialSet_octahedronSwitch`](Papers/arxiv_2408_13853/Preservers.lean), [`stronglyPreserves_prodCordialSet_octahedronSwitch`](Papers/arxiv_2408_13853/Preservers.lean), [`not_isVertexPermutation_octahedronSwitch`](Papers/arxiv_2408_13853/Preservers.lean), and [`exists_stronglyPreserves_addCordialSet_fin4_not_isVertexPermutation`](Papers/arxiv_2408_13853/CordialPreservers.lean)
  - Repaired positive theorems: [`isVertexPermutation_of_bijective_twoStar`](Papers/arxiv_2408_13853/Preservers.lean) (`n ≥ 5`), [`isVertexPermutation_of_bijective_twoStar_of_ne_four`](Papers/arxiv_2408_13853/Preservers.lean) (`n ≠ 4`), and [`stronglyPreserves_addCordialSet_iff_isVertexPermutation`](Papers/arxiv_2408_13853/CordialPreservers.lean) (`n ≥ 5`)

---

### 6. Section 3.3.1, Figure 1 (`main.tex:216-227`): Bottom-Right TikZ Vertex Label on $P_3 \sqcup K_2$

- **Compiled source figure**: In Figure 1 (bottom-right), the TikZ nodes for $P_3 \sqcup K_2$ are labeled `x2k-2 = 0`, `x2k-1 = 0`, `x2k = 1`, `x2k-3 = 1`, and `x2k-4 = 1`, with edges `(x2k-2, x2k-4)`, `(x2k-2, x2k)`, and `(x2k-1, x2k-3)`.
- **Note**: With `x2k-4 = 1`, all three edges connect a `0`-vertex to a `1`-vertex, leaving `s = 0` monochromatic edges and `d = 3` bichromatic edges, which cannot produce a $(2,3)$-cordial orientation (`(3 + 1)/2 = 2 > 0 + 1`). Relabeling `x2k-4` from `1` to `0` produces one monochromatic edge `(x2k-2, x2k-4)` and two bichromatic edges while remaining vertex-friendly.
- **Lean witness and repaired formalization**:
  - Counterexample for the literal TikZ labeling: [`not_friendly_printed_p3DisjointEdge_fig1`](Papers/arxiv_2408_13853/SmallGraphs.lean)
  - Repaired $(2,3)$-orientability of $P_3 \sqcup K_2$: [`isTwoThreeOrientable_p3DisjointEdge`](Papers/arxiv_2408_13853/SmallGraphs.lean)

## Source & Attribution

- **Title**: *Graph Cordiality -- Extremes and Preservers*
- **Author(s)**: LeRoy B. Beasley
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.13853 (`arXiv:2408.13853v1`); arXiv math.CO (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This development formalizes every compiled definition, remark, example, small-graph classification, extremal edge bound, linear operator lemma, and preserver theorem in `main.tex` (`arXiv:2408.13853`, lines 1–348 before `\end{document}`), including both small TikZ figures (Figures 1 and 2). All results are proved constructively or by finite reflection under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including a constructive Whitney star proof of Lemma 4.7 (`verper`, citing Beasley–Pullman [BP]) for `n ≠ 4`.

Five mathematical statement discrepancies in `arXiv:2408.13853` (together with a TikZ vertex-label typo in Figure 1) are documented with compiling Lean counterexamples and repaired positive theorems in `## Formalization Notes`:
1. Section 3.2.1: $K_3 \sqcup K_2$ is a third non-$(\mathbb{Z}_2, \times)$-cordial 4-edge graph in general (when disconnected graphs are allowed).
2. Section 3.2.2: the $(\mathbb{Z}_2, \times)$-cordial edge bound omits a $+1$ term for $n \ge 2$ (`P_4` has `3 > 2` edges).
3. Section 3.3.2, Eq. (1): the $(2,3)$-orientable edge bound omits $+1$ when $B(n)$ is even (`Fin 7` achieves `19 > 18`).
4. Section 4, Lemma 4.3: nonsingularity requires $n \ge 4$ for cordiality and $n \ge 6$ for $(2,3)$-orientability (the zero operator strongly preserves the corresponding sets at $n = 3$ and $n \le 5$).
5. Section 4, Lemma 4.7 and Theorem 4.1(a): `octahedronSwitch` on `Fin 4` is a bijective $2$-star preserver strongly preserving $(\mathbb{Z}_2, +)$-cordial and $(\mathbb{Z}_2, \times)$-cordial graphs that is not a vertex permutation, so Lemma 4.7 holds for $n \neq 4$ and Theorem 4.1(a) requires $n \ge 5$.

## Module Organization

Umbrella module: [`Papers/arxiv_2408_13853.lean`](Papers/arxiv_2408_13853/) (all declarations reside in `namespace Papers.arxiv_2408_13853`).

| Module | Paper Coverage | Main Lean Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2408_13853/Defs.lean) | Section 2 & Remark 2.1 | `IsFriendly`, `IsGraphCordial`, `IsAddCordial`, `IsProdCordial`, `isAddCordial_iff_sub`, `isAddCordial_iff_abs_sub`, `iso_isGraphCordial_iff`, `map_isGraphCordial_iff`, `isAddCordial_iff_counts`, `isProdCordial_iff_counts`, `not_isAddCordial_twoK2`, `not_isAddCordial_twoK2PlusIsolated`, `exists_allVertsFriendly_twoK2_fin5` |
| [`Orientations.lean`](Papers/arxiv_2408_13853/Orientations.lean) | Section 2 (digraphs) & Section 3.3.1 ($3K_2$ isolated-vertex remark) | `digraphSupport`, `IsDigraphCordial`, `twoThreeArcOp`, `IsTwoThreeCordial`, `IsTwoThreeOrientable`, `isTwoThreeOrientable_iff_counts`, `threeDisjointArcs6`, `not_isTwoThreeCordial_threeK2_fin6`, `exists_allVertsFriendly_threeK2_fin7` |
| [`SmallGraphs.lean`](Papers/arxiv_2408_13853/SmallGraphs.lean) | Sections 3.1.1, 3.2.1, 3.3.1 & Figures 1–2 | `isAddCordial_of_card_edgeFinset_eq_one`, `isAddCordial_iff_not_disjoint_of_card_edgeFinset_eq_two`, `isAddCordial_of_card_edgeFinset_eq_three`, `not_isAddCordial_completeGraph_fin4`, `isProdCordial_of_card_edgeFinset_le_three`, `not_isProdCordial_k3DisjointEdge`, `isProdCordial_of_card_edgeFinset_eq_four_iff`, `isProdCordial_of_card_edgeFinset_eq_four_of_connected`, `isTwoThreeOrientable_of_card_edgeFinset_le_two`, `isTwoThreeOrientable_p3DisjointEdge`, `not_friendly_printed_p3DisjointEdge_fig1`, `isTwoThreeOrientable_of_card_edgeFinset_eq_three_iff` |
| [`ExtremalBounds.lean`](Papers/arxiv_2408_13853/ExtremalBounds.lean) | Sections 3.1.2, 3.2.2, 3.3.2 & Eq. (1) | `addCordialMaxEdges`, `card_edgeFinset_le_of_isAddCordial`, `isAddCordial_completeGraph_iff`, `exists_isAddCordial_maxEdges_edge_avoiding`, `prodCordialPaperBound`, `prodCordialMaxEdges`, `card_edgeFinset_pathGraph_four_gt_paperBound`, `card_edgeFinset_le_of_isProdCordial`, `exists_isProdCordial_maxEdges_edge_avoiding`, `bipartiteMaxEdges`, `twoThreePaperBound`, `twoThreeMaxEdges`, `exists_isTwoThreeOrientable_fin7_gt_paperBound`, `card_edgeFinset_le_of_isTwoThreeOrientable`, `isTwoThreeOrientable_completeGraph_iff`, `exists_isTwoThreeOrientable_maxEdges_edge_avoiding` |
| [`LinearDefs.lean`](Papers/arxiv_2408_13853/LinearDefs.lean) | Section 4 definitions, Lemmas 4.1, 4.2, 4.6 | `LinearOp`, `Preserves`, `StronglyPreserves`, `IsNonsingular`, `IsVertexPermutation`, `IsEdgeGraph`, `IsTwoStar`, `linearOp_injective_iff_surjective`, `IsVertexPermutation.stronglyPreserves_*`, `bijective_idempotent_eq_id`, `LinearOp.isEdgeGraph_apply_of_bijective`, `LinearOp.card_edgeFinset_apply_of_bijective` |
| [`LinearOperators.lean`](Papers/arxiv_2408_13853/LinearOperators.lean) | Section 4: Example 4.1, Lemmas 4.3–4.5 | `petersenConstOp`, `petersenConstOp_preserves_threeRegularSet`, `not_petersenConstOp_stronglyPreserves_threeRegularSet`, `bot_stronglyPreserves_*_fin3/5`, `isNonsingular_of_stronglyPreserves_*`, `isEdgeGraph_apply_of_idempotent_*`, `bijective_of_idempotent_*`, `LinearOp.bijective_of_stronglyPreserves_*` |
| [`Preservers.lean`](Papers/arxiv_2408_13853/Preservers.lean) | Section 4: Lemma 4.7 (`verper`), Cases 1–3 | `octahedronSwitch`, `bijective_octahedronSwitch`, `isTwoStar_octahedronSwitch`, `stronglyPreserves_addCordialSet_octahedronSwitch`, `stronglyPreserves_prodCordialSet_octahedronSwitch`, `not_isVertexPermutation_octahedronSwitch`, `isVertexPermutation_of_bijective_twoStar`, `isVertexPermutation_of_bijective_twoStar_of_ne_four`, `isTwoStar_apply_of_bijective_*` |
| [`CordialPreservers.lean`](Papers/arxiv_2408_13853/CordialPreservers.lean) | Section 4: Theorem 4.1(a,b,c) & non-vacuity | `exists_isNonsingular_not_bijective_fin3`, `stronglyPreserves_addCordialSet_iff_isVertexPermutation`, `stronglyPreserves_prodCordialSet_iff_isVertexPermutation`, `stronglyPreserves_twoThreeOrientableSet_iff_isVertexPermutation`, `exists_stronglyPreserves_addCordialSet_fin4_not_isVertexPermutation`, `exists_nontrivial_stronglyPreserves_all_fin6` |

## Canonical Upstream Carriers Reused

- `SimpleGraph`, `SimpleGraph.completeGraph`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `SimpleGraph.edgeFinset`, `Equiv.simpleGraph` (`Mathlib.Combinatorics.SimpleGraph.*`)
- `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `SupBotHom` (`Mathlib.Order.Hom.BoundedLattice`), `ZMod` (`Mathlib.Data.ZMod.Defs`)
- `Digraph.IsOrientationOf` (`PaperLib.Combinatorics.Digraph.Basic`)
- `SimpleGraph.twoK2Graph` (`PaperLib.Combinatorics.StructuralDecomposition.Split`)
- `SimpleGraph.pawGraph` (`PaperLib.Combinatorics.SimpleGraph.CoTreeBridge`)
- `SimpleGraph.petersenGraph`, `SimpleGraph.isRegularOfDegree_petersenGraph` (`PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic`)
