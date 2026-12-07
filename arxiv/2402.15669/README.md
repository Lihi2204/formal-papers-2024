# Formalization of *Solution to an open problem on Laplacian ratio* (`arXiv:2402.15669v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tingzeng Wu, Xiangshuai Dong, Hong-Jian Lai, and Xiaolin Zeng,
*Solution to an open problem on Laplacian ratio* (`arXiv:2402.15669v1`), resolving Brualdi and
Goldwasser's 1984 open problem on the minimum Laplacian ratio $\pi(T) = \operatorname{per} L(T) /
\prod_{v \in V(T)} d_T(v)$ among finite trees $T$ on $n$ vertices with diameter at least $k \ge 2$.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source
`Solution_to_an_open_problem_on_Laplacian_ratio.tex` in `arXiv:2402.15669v1`. Neither issue
affects the truth of Lemma 2.8 (iii), Lemma 2.9, Lemma 2.11, or Theorem 1.1, which are proved in
full in this formalization.

### 1. Lemma 2.8 (iii), Case 2 (`line 362`)

- **Source location**: Section 2, proof of Lemma 2.8 (iii), Case 2 (`line 362` of
  `arXiv:2402.15669v1`).
- **Note**: In Case 2, $T_r$ has order $r$, $\{v, w_1, \dots, w_{i-1}\}$ has $i$ vertices
  ($i \ge 1$), the remaining subtree $T_{r-i}$ rooted at $w_i$ has order $r - i$, and $G_1'$ is
  obtained from $H' = G[V(H) \cup \{v, w_1, \dots, w_{i-1}\}]$ by attaching $r - i$ pendant
  vertices to $w_{i-1}$. At `line 362`, the text states that if $\operatorname{diam}(T_{r-i}) = 2$,
  then $G_1 \cong G_1'$ and $\pi(G_1) = \pi(G_1')$. However, when $\operatorname{diam}(T_{r-i}) = 2$,
  $T_{r-i} \cong S_{r-i}$ has order $r - i \ge 3$ (center $w_i$ together with $r - i - 1 \ge 2$
  pendant leaves), so $G_1$ attaches $S_{r-i}$ to $w_{i-1}$ at its center $w_i$ whereas $G_1'$
  attaches $r - i$ pendant leaves directly to $w_{i-1}$. Both graphs have order $|V(H')| + r - i$,
  but $G_1 \not\cong G_1'$ and $\pi(G_1) > \pi(G_1')$ holds strictly rather than with
  equality (Lemma 2.8 (ii)).
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_lemma2_8_case2_counterexample` takes
  $H' = P_2$ ($i = 1$, $w_0 = 0$), $r - i = 3$, and $T_{r-i} = S_3$ (order $3$, diameter $2$,
  centered at $w_1$), giving $G_1 \simeq_g B(5, 3)$ ($5$ vertices, diameter $3$, $\pi(G_1) = 8/3$)
  and $G_1' \simeq_g S_5$ ($5$ vertices, diameter $2$, $\pi(G_1') = 2$), so
  `IsEmpty (G₁ ≃g G₁')` and `laplacianRatio G₁' < laplacianRatio G₁`.
- **Amended formalization (`TreeGrafting.lean`)**: `laplacianRatio_graftTree_ge_attachLeaves` and
  `laplacianRatio_graftTree_gt_attachLeaves` replace the entire subtree $T_r$ of order $r$ by $r$
  pendant leaves attached to $u$, preserving vertex count and proving $\pi(G_1) \ge \pi(G_2)$
  (and $\pi(G_1) > \pi(G_2)$ whenever $2 \le r$ and either $d_H(u) \ge 1$ or $T_r$ is not a star
  centered at $v$).

### 2. Lemma 2.9, Equations `(10)` and `(13)` (`lines 611, 622–623`)

- **Source location**: Section 2, proof of Lemma 2.9, equations `(10)` (`line 611`) and `(13)`
  (`lines 622–623`) of `arXiv:2402.15669v1`.
- **Note**: After noting at `line 581` that $v$ has degree $t + 2$ in $T'$, equation `(10)`
  (`line 611`) writes $(s + s + 2)$ instead of $(t + t + 2) = 2t + 2$ in the formula for
  $\operatorname{per} L_u(T')$, and combines `(10)`–`(12)` into equation `(13)` (`line 623`):
  $$\operatorname{per} L_u(T') \ge \frac{5(s+t)}{4} \operatorname{per} L_u(T'').$$
  With the correct coefficient $(t + t + 2) = 2t + 2$ in `(10)`, one has
  $\operatorname{per} L_u(T') = \operatorname{per} L_u(T'') + 2t \operatorname{per} L_{u,v}(T'') \ge \frac{t + 2}{2} \operatorname{per} L_u(T'')$
  (not $\frac{5(s+t)}{4} \operatorname{per} L_u(T'')$).
- **Counterexample (`ErrataCounterexamples.lean`)**: `erratum_lemma2_9_eq13_counterexample` takes
  $T'' = P_4$ on `Fin 4` with $u = 1$, $v = 2$, and $s = t = 1$, where
  $\operatorname{per} L_u(T'') = 3$, $\operatorname{per} L_{u,v}(T'') = 1$, and
  $\operatorname{per} L_u(T') = 5 < \frac{15}{2} = \frac{5(1 + 1)}{4} \operatorname{per} L_u(T'')$.
- **Amended formalization (`LeafMerging.lean`)**: `laplacianRatio_attachLeaves_two_gt_min` uses the
  exact expansion
  $\operatorname{per} L_u(T') = \operatorname{per} L_u(T'') + 2t \operatorname{per} L_{u,v}(T'')$
  and proves the strict inequality $\pi(T) > \min\{\pi(T_1), \pi(T_2)\}$ directly for all
  $s \ge t \ge 1$.

### 3. Lemma 2.11, Definition of $Q_k$

- **Source location**: Section 2, Lemma 2.11 of `arXiv:2402.15669v1`.
- **Note**: The statement of Lemma 2.11 defines $Q_k$ as the matrix obtained from $L(P_{n+1})$ by
  eliminating row $1$ and column $1$; the intended matrix is $L(P_{k+1})$ (a $(k+1) \times (k+1)$
  Laplacian, so that $Q_k$ has order $k$), and the broom graph formula additionally requires the
  implicit domain bound $k \le n$.
- **Formalization (`TreeMatchings.lean`)**: `permanent_qMatrix_real` and
  `permanent_lapMatrix_broomGraph` formalize $Q_k$ from $L(P_{k+1})$ and include the explicit
  `k ≤ n` hypothesis.

## Source & Attribution

- **Title**: *Solution to an open problem on Laplacian ratio*
- **Author(s)**: Tingzeng Wu, Xiangshuai Dong, Hong-Jian Lai, Xiaolin Zeng (creator listed in
  arXiv license metadata: T. Wu)
- **Copyright**: Copyright © 2024 T. Wu and coauthors (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.15669 (`arXiv:2402.15669v1`); arXiv `math.CO` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, intermediate lemmas (Lemmas 2.1–2.11,
  including Brualdi–Goldwasser background results), and the main theorem (Theorem 1.1, both the
  lower bound and the isomorphism characterization of equality by the broom graph $B(n, k)$),
  together with compiling Lean 4 counterexamples and amended statements for two intermediate
  proof claims recorded in `## Formalization Notes`.

## Module Map (`namespace Papers.arxiv_2402_15669`)

| Source Reference (`arXiv:2402.15669v1`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (`lines 72–112`) | [`Definitions.lean`](Papers/arxiv_2402_15669/Definitions.lean) | `lapMinorPerm`, `degreeProd`, `laplacianRatio`, `broomGraph`, `thm1LowerBound`, `Iso.laplacianRatio_eq` |
| Lemmas 2.1, 2.2, 2.4 (`lines 121–200`) | [`PermanentExpansions.lean`](Papers/arxiv_2402_15669/PermanentExpansions.lean) | `permanent_eq_sum_row`, `permanent_eq_sum_col`, `permanent_lapMatrix_eq_degree_mul_add_sum`, `lapMinorPerm_eq_degree_mul_add_sum` |
| Positivity of tree Laplacian minors | [`TreePositivity.lean`](Papers/arxiv_2402_15669/TreePositivity.lean) | `IsTree.lapMinorPerm_pos_of_nonempty`, `IsTree.permanent_lapMatrix_pos` |
| Lemmas 2.3, 2.5, matching weights (`lines 162–274`) | [`DeletionAndMatchings.lean`](Papers/arxiv_2402_15669/DeletionAndMatchings.lean) | `permanent_lapMatrix_eq_of_isLeaf`, `permanent_lapMatrix_eq_deleteEdges`, `IsAcyclic.lapMinorPerm_eq_sum_matchings` |
| Lemmas 2.6, 2.11 & exact tree ratios (`lines 275–280, 670–675`) | [`TreeMatchings.lean`](Papers/arxiv_2402_15669/TreeMatchings.lean) | `IsTree.laplacianRatio_eq_sum_laplacianRatioK`, `laplacianRatio_pathGraph`, `laplacianRatio_starGraph`, `laplacianRatio_broomGraph` |
| Lemma 2.8 (i) (`lines 310–335`) | [`GraphTransformations.lean`](Papers/arxiv_2402_15669/GraphTransformations.lean) | `laplacianRatio_graftTree_ge_attachLeaves_of_psi_ge_theta`, `laplacianRatio_graftTree_gt_attachLeaves_of_psi_gt_theta` |
| Lemma 2.8 (ii) & Lemma 2.9 (`lines 338–341, 512–658`) | [`LeafMerging.lean`](Papers/arxiv_2402_15669/LeafMerging.lean) | `laplacianRatio_graftTree_star_ge_attachLeaves`, `laplacianRatio_attachLeaves_two_gt_min` |
| Lemma 2.8 (iii) (`lines 344–510`) | [`TreeGrafting.lean`](Papers/arxiv_2402_15669/TreeGrafting.lean) | `laplacianRatio_graftTree_ge_attachLeaves`, `laplacianRatio_graftTree_gt_attachLeaves` |
| Lemmas 2.7 & 2.10 (`lines 281–283, 663–667`) | [`BroomPermanent.lean`](Papers/arxiv_2402_15669/BroomPermanent.lean) | `permanent_lapMatrix_broomGraph_le_of_diam_ge`, `permanent_lapMatrix_eq_broomGraph_iff`, `laplacianRatio_pathGraph_le_of_diam_eq`, `laplacianRatio_eq_pathGraph_iff` |
| Caterpillar reduction & broom monotonicity (`lines 338–341, 512–685`) | [`CaterpillarReduction.lean`](Papers/arxiv_2402_15669/CaterpillarReduction.lean) | `laplacianRatio_broomGraph_le_of_le`, `caterpillarLeaves`, `caterpillarLeaves_singleLeaf_le`, `broomGraph_le_caterpillarLeaves_singleLeaf` |
| Section 3 & Theorem 1.1 (`lines 107–112, 677–685`) | [`MainTheorem.lean`](Papers/arxiv_2402_15669/MainTheorem.lean) | `laplacianRatio_ge_broomGraph_of_diam_eq`, `laplacianRatio_ge_thm1LowerBound`, `laplacianRatio_eq_thm1LowerBound_iff` |
| Counterexamples to Lemma 2.8 (iii) Case 2 & Lemma 2.9 eq. `(13)` | [`ErrataCounterexamples.lean`](Papers/arxiv_2402_15669/ErrataCounterexamples.lean) | `erratum_lemma2_8_case2_counterexample`, `erratum_lemma2_9_eq13_counterexample` |
| Root barrel | [`../arxiv_2402_15669.lean`](Papers/arxiv_2402_15669/) | Re-exports all modules above |
