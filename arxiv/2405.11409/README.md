# On Tuza's Conjecture in Dense Graphs (`arXiv:2405.11409v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: compiled TeX files of Luis Chahua and Juan Gutiérrez, *On Tuza's Conjecture in
Dense Graphs* (`arXiv:2405.11409v1`, 2024-05-18), namely `main.tex`, `intro.tex`, `split2.tex`,
`3partite.tex`, `4partite.tex`, `figura.tex`, and `remarks.tex` in the source archive
(uncompiled draft files `split.tex` and `4partitev2.tex` and commented-out `\begin{comment}` / `%`
blocks are outside the compiled document).

### 1. Proposition 6 (label `prop:prop3`, `split2.tex`, lines 9–26): Exact Size vs. Lower Bound

- **Compiled statement**: Proposition 6 (`split2.tex`, lines 9–11) states that for every complete
  split graph $G = (K, S, E(G))$, there exists a triangle packing of vertices meeting both $K$ and
  $S$ *"with size $\frac{|K|-1}{2} \cdot \min\{|S|, |K|\}$"*.
- **Note**: Whenever $|K|$ is even and $\min\{|S|, |K|\}$ is odd, the expression
  $\frac{|K|-1}{2} \cdot \min\{|S|, |K|\}$ is a half-integer and therefore cannot equal the natural
  number cardinality of any triangle packing. Both the proof of Proposition 6 (`split2.tex`, lines 16
  and 21) and its application in Corollary 9 (`split2.tex`, line 61) establish *"of size at least"*
  rather than exact equality.
- **Counterexample**: In `Papers/arxiv_2405_11409/Split.lean`,
  `Papers.arxiv_2405_11409.not_prop6_exact_k3` instantiates $G = K_3$ (`⊤ : SimpleGraph (Fin 3)`)
  with $K = \{0, 1\}$ and $S = \{2\}$ (`|K| = 2`, `|S| = 1`), where
  $\frac{|K|-1}{2} \cdot \min\{|S|, |K|\} = \frac{1}{2} \notin \mathbb{N}$.
- **Formalization**: `exists_packing_complete_split` and `exists_packing_complete_split_real`
  (`Split.lean`) state and prove the `"at least"` packing lower bound matching the paper's proof
  and Corollary 9.

### 2. Proposition 10 (label `prop:tau(G)leqfracE(G)2-frac|V(G)|-14`, `split2.tex`, lines 68–75): Omitted Connectedness Assumption

- **Compiled statement**: Proposition 10 (`split2.tex`, lines 73–75) states that *for every graph
  $G$, $\tau(G) \le \frac{|E(G)|}{2} - \frac{|V(G)| - 1}{4}$*, deduced from Bollobás–Scott's
  max-cut lower bound $\frac{|E(G)|}{2} + \frac{|V(G)| - 1}{4}$ (`split2.tex`, lines 68–71).
- **Note**: Bollobás–Scott's bound $\mathrm{maxCut}(G) \ge \frac{|E(G)|}{2} + \frac{|V(G)| - 1}{4}$
  requires $G$ to be nonempty and connected. On disconnected graphs, $|V(G)| - 1$ can exceed the
  connected-component sum $\sum_i (|V(G_i)| - 1)$ enough to violate Proposition 10.
- **Counterexample**: In `Papers/arxiv_2405_11409/MaxCutBound.lean`,
  `Papers.arxiv_2405_11409.k3DisjointUnionK3` is the $6$-vertex disconnected union of two
  triangles $K_3 \sqcup K_3$ (`|V| = 6`, `|E| = 6`), for which
  `Papers.arxiv_2405_11409.not_prop10_for_k3DisjointUnionK3` proves
  $\tau(K_3 \sqcup K_3) \ge 2 > \frac{7}{4} = \frac{6}{2} - \frac{6-1}{4}$.
- **Formalization**: `minTriangleHitting_le_half_edges_sub_of_connected` (`MaxCutBound.lean`)
  proves Proposition 10 for every finite nonempty connected graph (`G.Connected`). The application in
  Theorem 5 remains unaffected because every finite split graph with $\delta(G) \ge 1$ is connected
  (`connected_of_isSplitGraphPartition_of_minDegree_pos`).

### 3. Introduction Tripartite Summary (`intro.tex`, line 31): `< 1.8 ν(G)` When `δ(G) ≥ 0.59n`

- **Compiled statement**: The introduction bullet (`intro.tex`, line 31) asserts that for every
  tripartite graph $G$ on $n$ vertices and $m > \frac{n^2}{4}$ edges,
  $\tau(G) \le \frac{n^2}{3(4m - n^2)} \cdot \nu(G)$, *"which implies that $\tau(G) < 1.8 \nu(G)$ if
  $G$ has minimum degree at least $0.59n$"*.
- **Note**: Under $\delta(G) \ge 0.59n$, the handshaking lemma guarantees $m \ge 0.295 n^2$,
  for which Theorem 12's coefficient satisfies
  $\frac{n^2}{3(4m - n^2)} \le \frac{1}{3(1.18 - 1)} = \frac{50}{27} \approx 1.852 > 1.8$.
  Hence Theorem 12 does not imply $\frac{n^2}{3(4m - n^2)} < 1.8$ (nor even $\tau(G) < 1.8\nu(G)$ via
  Theorem 12 alone) for all tripartite graphs with $\delta(G) \ge 0.59n$.
- **Counterexample**: In `Papers/arxiv_2405_11409/Tripartite.lean`,
  `Papers.arxiv_2405_11409.completeTripartite66` constructs a $39$-regular tripartite graph on
  `Fin 22 × Fin 3` ($n = 66$ vertices, $\delta = 39 \ge 0.59 \cdot 66 = 38.94$, $m = 1287 > n^2/4 =
  1089$), and `completeTripartite66_tripartite_counterexample` verifies that Theorem 12's factor
  evaluates to $\frac{66^2}{3(4 \cdot 1287 - 66^2)} = \frac{11}{6} = 1.8\overline{3} > \frac{9}{5} = 1.8$.
- **Formalization**: As stated in the abstract (`main.tex`, line 130, for $\delta(G) > \frac{33n}{56}$)
  and Corollary 13 (`3partite.tex`, line 42, for $m > \frac{33n^2}{112}$), the proved bound is
  $\tau(G) < \frac{28}{15}\nu(G)$ ($\frac{28}{15} = 1.8\overline{6}$), which holds whenever
  $\delta(G) \ge 0.59n$ (`minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_ge_59_100`
  and `minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_gt` in `Tripartite.lean`).

### 4. Minor Proof-Text Note (`split2.tex`, lines 98–127)

- In Case 2 of Theorem 5 (`split2.tex`, lines 98, 101, 107, 127), substituting Proposition 10's
  $-\frac{1}{2}\bigl(-\frac{n-1}{2}\bigr)$ is written in the proof display as $+\frac{n-1}{2}$
  rather than $+\frac{n-1}{4}$ (which also turns $\frac{1}{n-k}\binom{n}{2}$ at line 107 into
  $\frac{1}{n-k}\binom{n}{2} \to \frac{n}{2}$ at line 127). Theorem 5 itself remains completely
  true: using the stronger uniform Proposition 7 bound $3\nu(K_n) \ge \binom{n}{2} - \frac{n+3}{2}$
  from `split2.tex:42` (`maxEdgeDisjointTriangles_top_lower_bound_of_fintype`), `Split.lean` proves
  `satisfiesTuzaBound_dense_split` directly for all $n \ge 9$ (including $n = 10, \delta = 6$ and
  $9 \le n \le 14$) as well as $n \le 8$.

## Source & Attribution

- **Title**: *On Tuza's Conjecture in Dense Graphs*
- **Author(s)**: Luis Chahua, Juan Gutiérrez
- **Copyright**: Copyright © 2024 Luis Chahua, Juan Gutiérrez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11409v1 (`arXiv:2405.11409v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, intermediate lemma, proposition, theorem, corollary,
figure packing witness ($K_{4,4,4,3}$), tightness example ($K_{2,1,1,1}$), and cited background
result in the source archive (`main.tex` through `remarks.tex`, excluding
uncompiled drafts `split.tex` and `4partitev2.tex` and commented blocks) is formalized in Lean 4 on
canonical `SimpleGraph` carriers under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero additional axioms.

Cited external results used in the paper's proofs—including Vizing's theorem (Proposition 3),
König's line-coloring theorem (Proposition 11), Feder–Subi's exact triangle-packing formula for
$K_n$ (Proposition 7), the Edwards / Bollobás–Scott max-cut bound (Proposition 10),
Nordhaus–Stewart–Bollobás (via Zykov symmetrization in `PaperLib`), the $n \le 8$ base range
for Theorem 5 (proved directly on `n ≤ 4` and `5 ≤ n ≤ 8` without external recourse), the
Ore–Ryser $f$-factor characterization (Proposition 14 via Hall's marriage theorem), and
Fournier's / Akbari et al.'s Class-1 edge-coloring criterion (Proposition 18)—are all proved from
first principles under standard Lean axioms.

Three compiled statement discrepancies identified during formalization (exact vs. lower-bound
packing size in Proposition 6, omitted connectedness in Proposition 10, and the introduction's
`< 1.8 ν(G)` implication for tripartite graphs with `δ(G) ≥ 0.59 n`) are documented with
formally verified counterexamples and amended theorems in `## Formalization Notes`.

## Module Architecture

All paper declarations live inside `namespace Papers.arxiv_2405_11409` and are re-exported by
[Papers/arxiv_2405_11409.lean](Papers/arxiv_2405_11409/):

- [`Papers/arxiv_2405_11409/Defs.lean`](Papers/arxiv_2405_11409/Defs.lean): `chromaticIndex`, line-graph and proper
  edge-coloring characterizations, Vizing's bound (`chromaticIndex_le_maxDegree_add_one`),
  $(k, \ell)$-partitions, split/bipartite/tripartite/4-partite/threshold predicates, part-sorting
  symmetries, and the equivalence `isPaperThresholdSplit_iff_isSplitGraphPartition_and_isThresholdGraph`.
- [`Papers/arxiv_2405_11409/PackingExtension.lean`](Papers/arxiv_2405_11409/PackingExtension.lean): complete-join
  matching-to-packing extension (`exists_packing_of_complete_bipartite_join`) and permutation
  averaging (`le_maxEdgeDisjointTriangles_of_perm_sum`).
- [`Papers/arxiv_2405_11409/Fournier.lean`](Papers/arxiv_2405_11409/Fournier.lean): Fournier's edge-coloring theorem
  (`colorable_lineGraph_maxDegree_of_isAcyclic_maxDegree`,
  `chromaticNumber_lineGraph_eq_maxDegree_of_isAcyclic_maxDegree`) via Vizing fans and Kempe chains.
- [`Papers/arxiv_2405_11409/MaxCutBound.lean`](Papers/arxiv_2405_11409/MaxCutBound.lean): Edwards / Bollobás–Scott max-cut
  bound (`four_mul_maxCutSize_ge_of_connected`), connected triangle-hitting upper bound
  (`minTriangleHitting_le_half_edges_sub_of_connected`), split connectedness for `δ ≥ 1`
  (`connected_of_isSplitGraphPartition_of_minDegree_pos`), and the disconnected $K_3 \sqcup K_3$
  counterexample (`not_prop10_for_k3DisjointUnionK3`).
- [`Papers/arxiv_2405_11409/CompletePacking.lean`](Papers/arxiv_2405_11409/CompletePacking.lean): exact Feder–Subi formula
  for `ν(K_n)` (`three_mul_maxEdgeDisjointTriangles_top_eq`, `maxEdgeDisjointTriangles_top_eq_real`,
  and residue-class corollaries mod 6 for all $n \ge 2$) and uniform lower bounds.
- [`Papers/arxiv_2405_11409/Tripartite.lean`](Papers/arxiv_2405_11409/Tripartite.lean): König's theorem
  (`chromaticIndex_le_maxDegree_of_isBipartite`), dense tripartite bound
  (`minTriangleHitting_le_dense_tripartite`), Corollary 13
  (`minTriangleHitting_lt_mul_of_dense_tripartite`,
  `minTriangleHitting_lt_twentyeight_fifteenths_of_dense_tripartite`), degree bounds
  (`minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_gt`,
  `minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_ge_59_100`), and the $66$-vertex
  counterexample `completeTripartite66_tripartite_counterexample`.
- [`Papers/arxiv_2405_11409/Split.lean`](Papers/arxiv_2405_11409/Split.lean): complete-split cross-triangle packing bound
  (`exists_packing_complete_split`, `exists_packing_complete_split_real`, and `K₃` exact-equality
  counterexample `not_prop6_exact_k3`), Corollaries 8–9
  (`choose_three_mul_maxEdgeDisjointTriangles_ge`,
  `max_card_mul_maxEdgeDisjointTriangles_ge_splitCrossTriangles`), and Theorem 5 for all finite
  split graphs (`satisfiesTuzaBound_dense_split`, `satisfiesTuzaBound_dense_split_of_isSplit`).
- [`Papers/arxiv_2405_11409/FourPartite.lean`](Papers/arxiv_2405_11409/FourPartite.lean): Ore–Ryser theorem
  (`exists_fFactor_iff_of_isBipartitePartition`), Claims 16, 17, and 19, Figure 1 witness
  `complete4Partite_4_4_4_3` (`figClaimCase2Packing_props`), Theorem 15
  (`complete_four_partite_tuza_three_halves`, `_real`, `_of_isCompleteKLGraph`), and tightness on
  $K_{2,1,1,1}$ (`completeFourPartiteK2111_tight`).

### Reusable Upstream Modules

In addition to `Mathlib`, the formalization imports and extends shared graph-theory foundations in
`PaperLib`:

- `PaperLib.Combinatorics.TrianglePacking.{Basic,Hitting}` (edge-disjoint triangle packings
  `maxEdgeDisjointTriangles`, minimum triangle hitting sets `minTriangleHitting`, Tuza's conjecture
  `TuzaConjecture` / `SatisfiesTuzaBound`, small-order proof for $n \le 4$, and the
  Nordhaus–Stewart–Bollobás theorem via Zykov symmetrization)
- `PaperLib.Combinatorics.EdgeColoring.{Vizing,KernelListColoring,Factorization}`
- `PaperLib.Combinatorics.StructuralDecomposition.Split`
- `PaperLib.Combinatorics.SimpleGraph.{ThresholdGraph,ThresholdDecomposition}`
- `PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance`
- `PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence`

## Source-to-Lean Correspondence

| Compiled TeX Item | Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Conjecture 1 (Tuza) | `intro.tex:7–9` | `SimpleGraph.TuzaConjecture`, `SimpleGraph.SatisfiesTuzaBound` (`Hitting.lean`) |
| $(k,\ell)$ / split / $r$-partite / threshold | `intro.tex:50–55` | `IsKLPartition`, `IsCompleteKLGraph`, `IsPaperThresholdSplit`, `chromaticIndex` (`Defs.lean`) |
| Lemma 2 | `intro.tex:62–79` | `exists_packing_of_complete_bipartite_join`, `exists_packing_of_complete_bipartite_join_mul` |
| Proposition 3 (Vizing) | `intro.tex:82–85` | `chromaticIndex_le_maxDegree_add_one` (`Defs.lean`) |
| Lemma 4 | `intro.tex:89–94` | `le_maxEdgeDisjointTriangles_of_perm_sum`, `perm_sum_le_mul_maxEdgeDisjointTriangles` |
| Theorem 5 | `split2.tex:3–5, 77–153` | `satisfiesTuzaBound_dense_split`, `satisfiesTuzaBound_dense_split_of_isSplit` (`Split.lean`) |
| Proposition 6 | `split2.tex:9–26` | `exists_packing_complete_split`, `exists_packing_complete_split_real`, `not_prop6_exact_k3` |
| Proposition 7 (Feder–Subi) | `split2.tex:28–43` | `three_mul_maxEdgeDisjointTriangles_top_eq`, `maxEdgeDisjointTriangles_top_eq_real`, `_lower_bound` |
| Corollary 8 | `split2.tex:48–53` | `choose_three_mul_maxEdgeDisjointTriangles_ge`, `div_choose_three_le_maxEdgeDisjointTriangles` |
| Corollary 9 | `split2.tex:55–64` | `max_card_mul_maxEdgeDisjointTriangles_ge_splitCrossTriangles`, `div_max_card_le_...` |
| Proposition 10 | `split2.tex:68–75` | `minTriangleHitting_le_half_edges_sub_of_connected`, `not_prop10_for_k3DisjointUnionK3` |
| Proposition 11 (König) | `3partite.tex:5–7` | `chromaticIndex_le_maxDegree_of_isBipartite`, `chromaticIndex_eq_maxDegree_of_isBipartite` |
| Theorem 12 | `3partite.tex:11–39` | `minTriangleHitting_le_dense_tripartite`, `minTriangleHitting_le_dense_tripartite_of_isKLGraph` |
| Corollary 13 | `3partite.tex:41–43` | `minTriangleHitting_lt_mul_of_dense_tripartite`, `minTriangleHitting_lt_twentyeight_fifteenths_of_dense_tripartite` |
| Abstract & `δ ≥ 0.59n` bounds | `main.tex:130`, `intro.tex:31` | `minTriangleHitting_lt_twentyeight_fifteenths_of_minDegree_gt`, `_ge_59_100`, `completeTripartite66_tripartite_counterexample` |
| Proposition 14 (Ore–Ryser) | `4partite.tex:12–23` | `exists_fFactor_iff_of_isBipartitePartition` (`FourPartite.lean`) |
| Theorem 15 & tightness | `4partite.tex:28–262` | `complete_four_partite_tuza_three_halves`, `_real`, `_of_isCompleteKLGraph`, `completeFourPartiteK2111_tight` |
| Claim 16 | `4partite.tex:114–122` | `mul_card_le_add_one_mul_maxEdgeDisjointTriangles`, `div_add_one_mul_le_maxEdgeDisjointTriangles` |
| Claim 17 | `4partite.tex:124–147` | `card_mul_add_halving_le_maxEdgeDisjointTriangles`, `card_mul_add_sq_sub_one_div_four_le_...` |
| Figure 1 (`K_{4,4,4,3}`) | `figura.tex:1–108` | `complete4Partite_4_4_4_3`, `figClaimCase2PackingP`, `figClaimCase2PackingP'`, `figClaimCase2Packing_props` |
| Proposition 18 (Fournier) | `4partite.tex:226–229` | `colorable_lineGraph_maxDegree_of_isAcyclic_maxDegree` (`Fournier.lean`) |
| Claim 19 | `4partite.tex:231–244` | `mul_card_le_add_mul_maxEdgeDisjointTriangles_of_ne`, `div_add_mul_le_maxEdgeDisjointTriangles_of_ne` |

## Verification

```bash
lake build PaperLib.Combinatorics.TrianglePacking.Hitting
lake exe runLinter --no-build PaperLib.Combinatorics.TrianglePacking.Hitting
lake exe module-system Papers.arxiv_2405_11409 PaperLib.Combinatorics.TrianglePacking.Hitting
lake exe axioms --module Papers.arxiv_2405_11409
```
