# Travel Groupoids on Complete Multipartite Graphs (`arXiv:2412.05510v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Diogo Kendy Matsumoto, *"Travel groupoids on complete multipartite graphs"* (`arXiv:2412.05510v1`), covering all definitions, preliminary theorems, algebraic characterizations, counterexamples, and exact multinomial enumerations across Sections 1–5 without custom axioms or open-conjecture hypotheses.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Diogo Kendy Matsumoto, *"Travel groupoids on complete multipartite graphs"*, `arXiv:2412.05510v1` (`main.tex`).

### 1. Section 3, Lemma 3.3 (equivalent conditions under `(t1)` and `(tcm)`, lines 421–445) and Theorem 3.5 (lines 469–480)

#### Source statements (`arXiv:2412.05510v1`)

- **Lemma 3.3 (lines 421–429)**: Let $(V, *)$ be a groupoid satisfying `(t1)` ($(u * v) * u = u$) and `(tcm)` (for all pairwise distinct $u, v, w \in V$, if $v * w = w$, then $v * u = u$ or $w * u = u$). Then the following statements are equivalent:
  1. $(V, *)$ satisfies `(t2)` (if $(u * v) * v = u$, then $u = v$);
  2. $(V, *)$ satisfies $u * u = u$ for all $u \in V$;
  3. $(V, *)$ satisfies $u *^2 v = v$ for all $u, v \in V$.
- **Theorem 3.5 (unlabelled, lines 469–476)**: Let $(V, *)$ be a groupoid. Then $(V, *)$ is a travel groupoid on a complete multipartite graph if and only if $(V, *)$ is an idempotent groupoid ($u * u = u$ for all $u \in V$) satisfying `(t1)` and `(tcm)`.

#### Mathematical discussion

In the proof of `(2) ⇒ (3)` in Lemma 3.3 (`main.tex`, lines 436–440), for $u \ne v$ with $u * v \ne v$, `(t1)` gives $(u * v) * u = u$, and condition `(tcm)` is invoked on the triple $(v, u * v, u)$ to conclude $(u * v) * v = v$ or $u * v = v$. Because `(tcm)` applies only to **pairwise distinct** vertices (`main.tex`, line 401), this step requires $u * v \ne u$ in addition to $u \ne v$ and $u * v \ne v$. In a travel groupoid, $u \ne v \implies u * v \ne u$ follows from Proposition 2.1(3) using `(t2)`; however, under `(t1)`, `(tcm)`, and bare idempotence $u * u = u$ alone, distinct elements can satisfy $u * v = u$.

For a concrete 3-element groupoid satisfying all standing assumptions of the paper (finite nonempty $V = \{0, 1, 2\}$) in which `(tcm)` holds non-vacuously and the associated graph $G_V$ is the complete bipartite graph $K_{1,2}$, define $*$ on $\{0, 1, 2\}$ by:

| $*$ | $0$ | $1$ | $2$ |
|:--- |:---: |:---: |:---: |
| $0$ | $0$ | $1$ | $0$ |
| $1$ | $0$ | $1$ | $2$ |
| $2$ | $2$ | $1$ | $2$ |

Then:
- **Idempotence**: $0 * 0 = 0$, $1 * 1 = 1$, $2 * 2 = 2$.
- **Condition `(t1)`**: $(0 * 1) * 0 = 1 * 0 = 0$, $(1 * 0) * 1 = 0 * 1 = 1$, $(1 * 2) * 1 = 2 * 1 = 1$, $(2 * 1) * 2 = 1 * 2 = 2$, $(0 * 2) * 0 = 0 * 0 = 0$, and $(2 * 0) * 2 = 2 * 2 = 2$.
- **Condition `(tcm)` (with non-vacuous premise)**: Among pairwise distinct triples, $v * w = w$ holds for $(v, w) \in \{(0, 1), (1, 0), (1, 2), (2, 1)\}$; for $(v, w) = (0, 1)$ or $(1, 0)$ with $u = 2$ we have $1 * 2 = 2$, and for $(v, w) = (1, 2)$ or $(2, 1)$ with $u = 0$ we have $1 * 0 = 0$.
- **Failure of `(3)` and `(1)`**: $(0 * 2) * 2 = 0 * 2 = 0 \ne 2$, so $0 *^2 2 \ne 2$ and `(t2)` fails at $(u, v) = (0, 2)$. Consequently $(V, *)$ is not a travel groupoid, although it is an idempotent groupoid satisfying `(t1)` and `(tcm)`.

(More simply, any left-zero operation $u * v := u$ on a finite set with $|V| \ge 2$ also satisfies $u * u = u$, `(t1)`, and vacuous `(tcm)` while failing `(t2)` and $u *^2 v = v$.)

#### Verified counterexamples and amended statements in Lean

In [`CompleteMultipartite.lean`](Papers/arxiv_2412_05510/CompleteMultipartite.lean):
- **Counterexamples**: `FinThreeTcmMagma` (`FinThreeTcmMagma.instIdempotentOp`, `FinThreeTcmMagma.mul_mul_self`, `FinThreeTcmMagma.isTcm`, `FinThreeTcmMagma.exists_tcm_premise`, `FinThreeTcmMagma.isCompleteMultipartite_travelGraph`, `FinThreeTcmMagma.not_forall_travelIter_two`, `FinThreeTcmMagma.not_t2`, `FinThreeTcmMagma.not_isTravelGroupoid`) and `exists_mul_fin2_idempotent_t1_tcm_not_isTravelGroupoid`.
- **Sharp repaired equivalences**: Replacing bare idempotence $u * u = u$ by the fixed-point rigidity condition $\forall u, v \in V,\; u * v = u \iff u = v$ (Proposition 2.1(3)) supplies $u \ne v \implies u * v \ne u$ and makes the paper's proof go through unchanged:
  - `tfae_travel_of_tcm` (amended Lemma 3.3: under `(t1)` and `(tcm)`, `(t2)` $\iff$ $(\forall u, v,\; u * v = u \iff u = v)$ $\iff$ $(\forall u, v,\; u *^2 v = v)$).
  - `isTravelGroupoid_and_isCompleteMultipartite_travelGraph_iff` (amended Theorem 3.5: $(V, *)$ is a travel groupoid on a complete multipartite graph $\iff$ `(t1)`, `(tcm)`, and $\forall u, v,\; u * v = u \iff u = v$).
- **Downstream impact**: None. Corollary 3.6 (non-confusing property and two-step stabilization), Theorem 3.7 (semi-smoothness), Theorem 3.8 (smoothness when all part sizes are at most `2`), and all results in Sections 4–5 assume that $(V, *)$ is already a travel groupoid, so `(t2)` and $u * v = u \iff u = v$ hold from the outset and all downstream statements hold unconditionally as written.

### 2. Additional Formalization Notes (Sections 3–4)

- **Diameter phrasing (Section 3, line 487)**: The source phrasing `"has diameter less than 2"` means $\mathrm{diam}(G_V) \le 2$, as confirmed by the subsequent remark (lines 502–525) where a connected graph of diameter `2` (the paw graph) tests the converse.
- **Empty vs. nonempty subgroupoids and cliques (Section 4, Corollary 4.2, lines 624–631)**: Definition 1.1 defines a groupoid on a nonempty carrier, whereas standard graph-theoretic and Mathlib conventions (`SimpleGraph.IsClique`, `Subsemigroup`) admit `∅` (`⊥`) as a trivial clique and `*`-closed subset. Both `SimpleGraph.assocSubsemigroupEquivClique` (all associative `Subsemigroup`s $\simeq$ all cliques) and `SimpleGraph.nonemptyAssocSubsemigroupEquivClique` (nonempty associative `Subsemigroup`s $\simeq$ nonempty cliques) are provided in [`SpecialClasses.lean`](Papers/arxiv_2412_05510/SpecialClasses.lean).
- **Exclusive disjunction in `(tcb)` (Section 4, Theorem 4.5, line 719)**: *"either $v * u = u$ or $w * u = u$"* denotes exclusive disjunction (`Xor`), as confirmed by lines 730–732 and 741–745 (inclusive disjunction is `(tcm)` from Section 3).

## Source & Attribution

- **Title**: *Travel groupoids on complete multipartite graphs*
- **Author**: Diogo Kendy Matsumoto
- **Copyright**: Copyright © 2024 Diogo Kendy Matsumoto (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: [https://arxiv.org/abs/2412.05510v1](https://arxiv.org/abs/2412.05510v1) (`arXiv:2412.05510v1`, submitted 2024-12-06; published in *Bulletin of the Iranian Mathematical Society* **51** (2025))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties or conditions of any kind (see Section 5 of `CC BY 4.0` at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2412_05510.lean`, `Papers/arxiv_2412_05510/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating and mechanically verifying its mathematical definitions, theorem statements, and proofs in Lean 4 (together with the statement repair documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Mathematical Scope & Verification Status

- **Verification**: `0` errors, `0` warnings, `0` `sorry`s; every declaration depends only on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms and zero open-conjecture assumptions.
- **Reused general foundations**: Built on `Mathlib` (`SimpleGraph`, `IsCompleteMultipartite`, `completeBipartiteGraph`, `starGraph`, `Subsemigroup`, `Nat.multinomial`, `Finset.piAntidiag`) and `PaperLib` (`PaperLib.Combinatorics.TravelGroupoid`, `PaperLib.Combinatorics.MatrixTree.ConeGraph`, `PaperLib.Combinatorics.SpectralGraph.SpectralTuran`, `PaperLib.Combinatorics.VertexSpan.Metric`, `PaperLib.Combinatorics.WeightedSpectrum.Graphs`, `PaperLib.Combinatorics.SimpleGraph.CoTreeBridge`).
- **Complete section coverage**:
  1. **Sections 1–2 (`PaperLib.Combinatorics.TravelGroupoid`)**: All preliminary definitions and cited results from Nebeský (2006), Cho–Park–Sano (2014), and Matsumoto–Mizusawa (2016, 2019) are proved from first principles under standard Lean axioms, including the Cho–Park–Sano bijection with $\prod_{v \in V} S_G(v)$, the Matsumoto–Mizusawa bijection with $\mathfrak{S}_G$, existence of simple non-confusing and smooth travel groupoids on every finite connected graph, Nebeský's existence criterion on disconnected finite graphs, existence of simple smooth travel groupoids on complete bipartite graphs, and smoothness of the proper travel groupoid on geodetic graphs of diameter `2`.
  2. **Section 3 ([`CompleteMultipartite.lean`](Papers/arxiv_2412_05510/CompleteMultipartite.lean))**: Edge characterization of complete multipartite graphs, algebraic characterization via condition `(tcm)`, verified 3-element counterexample and sharp repaired formulation for the idempotent characterization (see `## Formalization Notes`), two-step stabilization $u *^2 v = v$, non-confusing property, diameter-`2` bound and paw-graph non-converse, universal semi-smoothness, smoothness when all parts have size `≤ 2`, and the explicit non-smooth travel groupoid on $K_{2,3}$.
  3. **Section 4 ([`SpecialClasses.lean`](Papers/arxiv_2412_05510/SpecialClasses.lean))**: Characterizations of travel groupoids on complete graphs (right-zero operation and associativity), bijections between associative subgroupoids and cliques, $l$-element associative subgroupoids on $l$-part complete multipartite graphs, maximal associative subgroupoid single-vertex exchange characterization of complete multipartite graphs, exclusive-or condition `(tcb)` for complete bipartite graphs (`|V| > 1`), and left-unit characterization for star graphs (`|V| > 1`).
  4. **Section 5 ([`Enumeration.lean`](Papers/arxiv_2412_05510/Enumeration.lean))**: Exact multinomial-sum formula for $|S_G(x)|$ on $G = K_{n_1,\dots,n_l}$, exact product-power multinomial count of all travel groupoids on $K_{n_1,\dots,n_l}$, exact double-product multinomial count of all simple travel groupoids on $K_{n_1,\dots,n_l}$, closed-form power reductions, and concrete evaluations on $K_{2,2}$, $K_{2,3}$, $K_{1,2,2}$, $\overline{K_2}$, and $K_3$.

## Section-to-Module Mapping

| Compiled Source (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Defs. 1.1–1.2 (groupoid and travel groupoid definitions, lines 102–117) | `PaperLib.Combinatorics.TravelGroupoid.Basic` | `IsTravelGroupoid`, `SimpleGraph.travelGraph`, `SimpleGraph.TravelGroupoidOn` |
| Sec. 2.1, Props. 2.1–2.3 (basic identities, adjacency of `u * v`, and iterated walks, lines 158–195) | `PaperLib.Combinatorics.TravelGroupoid.Basic` | `IsTravelGroupoid.mul_self`, `IsTravelGroupoid.mul_eq_right_iff`, `IsTravelGroupoid.mul_eq_left_iff`, `IsTravelGroupoid.mul_mul_right_self`, `SimpleGraph.travelGraph_adj_mul`, `travelIter`, `SimpleGraph.travelIterWalk`, `SimpleGraph.isPath_copy_travelIterWalk` |
| Sec. 2.1, Thm. 2.4 & unnumbered Rem. (existence criterion and edgeless-graph remark, lines 197–206) | `PaperLib.Combinatorics.TravelGroupoid.Existence` | `SimpleGraph.nonempty_travelGroupoidOn_iff`, `SimpleGraph.nonempty_travelGroupoidOn_bot_iff`, `SimpleGraph.nonempty_travelGroupoidOn_bot_iff_card_eq_one` |
| Sec. 2.2, Def. 2.5 & Prop. 2.6 (confusing pairs, non-confusing travel groupoids, and path characterization, lines 211–229) | `PaperLib.Combinatorics.TravelGroupoid.Basic` | `IsConfusingPair`, `IsNonConfusingTravelGroupoid`, `SimpleGraph.isNonConfusingTravelGroupoid_iff_forall_exists_isPath` |
| Sec. 2.2, Def. 2.7, Thm. 2.8 & Cor. 2.9 (`v`-spanning trees and Cho–Park–Sano bijection/count, lines 233–285) | `PaperLib.Combinatorics.TravelGroupoid.SpanningTree` | `SimpleGraph.IncidentSpanningTree`, `SimpleGraph.nonConfusingTravelGroupoidOnEquiv`, `SimpleGraph.card_nonConfusingTravelGroupoidOn` |
| Sec. 2.3, Def. 2.10, Thms. 2.11–2.12 (simple travel groupoids, existence, and Matsumoto–Mizusawa bijection, lines 290–309) | `PaperLib.Combinatorics.TravelGroupoid.{Basic,Existence,SpanningTree}` | `IsSimpleTravelGroupoid`, `SimpleGraph.Connected.nonempty_simpleNonConfusingTravelGroupoidOn`, `SimpleGraph.SimpleIncidentTreeSystem`, `SimpleGraph.simpleNonConfusingTravelGroupoidOnEquiv` |
| Sec. 2.4, Def. 2.13, Prop. 2.14, Thm. 2.15, Prop. 2.16 & Thm. 2.17 (smooth/semi-smooth groupoids, existence, and geodetic diameter-`2` theorem, lines 314–343) | `PaperLib.Combinatorics.TravelGroupoid.{Basic,Existence}` | `IsSmoothTravelGroupoid`, `IsSemiSmoothTravelGroupoid`, `IsSemiSmoothTravelGroupoid.toIsNonConfusingTravelGroupoid`, `SimpleGraph.Connected.nonempty_smoothTravelGroupoidOn`, `SimpleGraph.IsCompleteBipartite.exists_isSimple_and_isSmooth`, `SimpleGraph.IsGeodetic`, `SimpleGraph.IsGeodetic.isSmooth_properTravelGroupoidOn_of_diam_eq_two` |
| Sec. 3, Lem. 3.1, unnumbered Rem. & Thm. 3.2 (edge condition, existence remark, and `(tcm)` characterization, lines 351–411) | `Papers/arxiv_2412_05510/CompleteMultipartite.lean` | `SimpleGraph.isCompleteMultipartite_iff_forall_adj_or_adj`, `SimpleGraph.IsCompleteMultipartite.nonempty_travelGroupoidOn_iff_not_bot_and_one_lt_card`, `IsTcm`, `SimpleGraph.isCompleteMultipartite_travelGraph_iff_isTcm` |
| Sec. 3, Lem. 3.3, Def. 3.4 & Thm. 3.5 (equivalent conditions under `(t1)`/`(tcm)`, idempotence, and repaired equivalence, lines 421–480) | `Papers/arxiv_2412_05510/CompleteMultipartite.lean` | `FinThreeTcmMagma`, `tfae_travel_of_tcm`, `isTravelGroupoid_and_isCompleteMultipartite_travelGraph_iff` |
| Sec. 3, Cor. 3.6, unnumbered Rem., Thms. 3.7–3.8 & Ex. 1 (two-step stabilization, paw-graph remark, semi-smoothness, smoothness for parts `≤ 2`, and $K_{2,3}$ example, lines 487–584) | `Papers/arxiv_2412_05510/CompleteMultipartite.lean` | `SimpleGraph.diam_travelGraph_le_two_of_forall_travelIter_two`, `IsTravelGroupoid.travelIter_two_of_isCompleteMultipartite`, `IsTravelGroupoid.isNonConfusing_of_isCompleteMultipartite`, `SimpleGraph.pawTravelGroupoid`, `IsTravelGroupoid.isSemiSmooth_of_isCompleteMultipartite`, `SimpleGraph.TravelGroupoidOn.isSmooth_completeMultipartiteGraphFin_of_le_two`, `SimpleGraph.k23NonSmoothTravelGroupoid` |
| Sec. 4, Thm. 4.1, Cors. 4.2–4.3 & Thm. 4.4 (complete graphs/associativity, subgroupoid–clique bijection, `l`-element subgroupoid, and maximal subgroupoid exchange, lines 591–706) | `Papers/arxiv_2412_05510/SpecialClasses.lean` | `tfae_travelGraph_eq_top`, `Subsemigroup.instIsTravelGroupoid`, `SimpleGraph.assocSubsemigroupEquivClique`, `SimpleGraph.TravelGroupoidOn.exists_assoc_subsemigroup_card_completeMultipartiteGraphFin`, `SimpleGraph.isCompleteMultipartite_travelGraph_iff_maximal_assoc_exchange` |
| Sec. 4, Thm. 4.5, Def. 4.6 & Thm. 4.7 (`(tcb)` complete bipartite characterization, left units, and star graphs, lines 713–770) | `Papers/arxiv_2412_05510/SpecialClasses.lean` | `IsTcb`, `SimpleGraph.isCompleteBipartite_travelGraph_iff_isTcb`, `IsLeftUnit`, `SimpleGraph.isStar_travelGraph_iff_isTcb_and_exists_isLeftUnit` |
| Sec. 5, Lem. 5.1, Thm. 5.2 & Thm. 5.3 (`v`-spanning tree count and multinomial enumerations of all and simple travel groupoids, lines 773–899) | `Papers/arxiv_2412_05510/Enumeration.lean` | `SimpleGraph.card_incidentSpanningTree_completeMultipartiteGraphFin`, `SimpleGraph.card_travelGroupoidOn_completeMultipartiteGraphFin`, `SimpleGraph.card_simpleTravelGroupoidOn_completeMultipartiteGraphFin` |
