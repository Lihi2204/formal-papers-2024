# Separating Hypergraph Turán Densities (`arXiv:2410.08921`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Separating hypergraph Turán densities* by Hong Liu, Bjarne Schülke,
Shuaichao Wang, Haotian Yang, and Yixiao Zhang (`arXiv:2410.08921`; *Bulletin of the London
Mathematical Society*, DOI: `10.1112/blms.70195`).

## Source & Attribution

- **Title**: *Separating hypergraph Turán densities*
- **Author(s)**: Hong Liu, Bjarne Schülke, Shuaichao Wang, Haotian Yang, Yixiao Zhang
- **Copyright**: Copyright © 2024 Hong Liu, Bjarne Schülke, Shuaichao Wang, Haotian Yang, Yixiao
  Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.08921 (`arXiv:2410.08921v2`); DOI:
  https://doi.org/10.1112/blms.70195; *Bulletin of the London Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  documentation are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, constructions, propositions, lemmas, theorems, and corollaries of the paper are
formalized in `namespace Papers.arxiv_2410_08921` on canonical `TauCeti.UniformHypergraph` and
`PaperLib` Turán-density / iterated-blow-up carriers:

| TeX Item | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
|  | `gap_complete_and_completeMinusEdge`, `singleTuranDensity_complete_lt_succ`, `singleTuranDensity_completeMinusEdge_lt_succ` | $\pi(K_\ell^{(k)}) < \pi(K_{\ell+1}^{(k)})$ and $\pi(K_\ell^{(k)-}) < \pi(K_{\ell+1}^{(k)-})$ for $\ell > k \ge 3$ |
|  | `not_forall_singleTuranNumber_completeMinusEdge_eq`, `singleTuranNumber_complete_four_lt_completeMinusEdge_five` | Negative answer to Erdős's Turán-number equality question at $\ell = 4$, $n \ge 5$ |
|  | `singleTuranDensity_complete_succ_lt_completeMinusEdge_add_two`, `singleTuranDensity_complete_three_four_lt_completeMinusEdge_three_five` | $\pi(K_{k+1}^{(k)}) < \pi(K_{k+2}^{(k)-})$ for every integer $k \ge 3$ |
|  | `singleTuranDensity_lt_of_separation`, `singleTuranDensity_lt_of_separation_of_two_le` | General Turán density separation criterion $\pi(F') < \pi(F)$ |
|  | `lower_bound_singleTuranDensity_completeMinusEdge_three_five`, `decimal_enclosure_k53_lower_bound`, `k53DensityPoly_le_max_of_constraint`, `k53DensityPoly_eq_max_iff_of_constraint` | $\pi(K_5^{(3)-}) \ge \frac{31097 + 277 \sqrt{277}}{59248} = 0.602673\ldots$ and constrained simplex maximization |
|  | `singleTuranDensity_daisyHypergraph_lt_add_two`, `prod_add_div_succ_eq_two` | $\pi(H_t^{(k)}) < \pi(H_{t+2}^{(k)})$ for daisies with $1 \le t \le k - 1$ and $k \ge 2$ |
|  | `singleTuranNumber_complete_four_add_div_five_le`, `three_le_card_missing_of_not_embeds_complete_four` | $\mathrm{ex}(n, K_5^{(3)-}) \ge \mathrm{ex}(n, K_4^{(3)}) + \lfloor n / 5 \rfloor$ for all $n \in \mathbb{N}$ |
|  | `regularity_partition`, `exists_crossing_partition_of_two_le` | Random crossing-edge partition bound for $F$-free $k$-graphs |
|  | `franklFurediS6`, `cliqueFree_vertexLink_franklFurediS6`, `two_sevenths_le_singleTuranDensity_completeMinusEdge_three_four` | Frankl–Füredi $S_6$ and iterated blow-up $S_6^*$ with $\pi(K_4^{(3)-}) \ge 2 / 7$ |
|  | `debiasioJiang`, `not_embeds_complete_four_debiasioJiang`, `three_mul_card_edges_debiasioJiang`, `tendsto_card_edges_debiasioJiang_div_cube` | DeBiasio–Jiang bipartite $K_4^{(3)}$-free $3$-graph with $(\frac{2}{3} - o(1)) n^3$ edges |
| Section 3 (`H(r, p, q)`) & `K_4^{(3)}` bound | `extremalK53Minus`, `not_embeds_completeMinusEdge_five_extremalK53Minus`, `singleTuranDensity_complete_three_four_le_three_fifths` | Six-part $K_5^{(3)-}$-free construction and $5$-vertex sum-of-squares bound $\pi(K_4^{(3)}) \le 3 / 5$ |
| Section 4 (`main.tex:841`) | `singleTuranDensity_complete_lt_completeMinusEdge_succ_of_le` | $\pi(K_\ell^{(k)}) < \pi(K_{\ell+1}^{(k)-})$ for all $3 \le k < \ell \le 2k - 3$ |

To keep the $k = 3$ separation in  self-contained without external
axioms, `FlagCertificateK4.lean` and `UpperBoundK4.lean` establish an explicit $5$-vertex
sum-of-squares upper bound $\pi(K_4^{(3)}) \le 3 / 5 = 0.6 < (31097 + 277 \sqrt{277}) / 59248$ in
place of citing Chung and Lu's external bound $(3 + \sqrt{17}) / 12$. The two interrogative open
questions posed in Section 4 ( for general $\ell > \max(k + 1, 2k - 3)$ and
 for adjacent daisies $3 \le t \le k$) are open research problems
and are not assumed anywhere in this formalization.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2410_08921/Defs.lean` | `completeMinusEdge`, `inducedSubgraph`, `deleteVertices`, `daisyHypergraph` (uniqueness up to isomorphism & exact `k + 1`-vertex Turán number), `franklFurediS6`, `blowupVert` |
| `Papers/arxiv_2410_08921/QuickProposition.lean` | `5`-matching bound , refutation of , crossing-edge partition , and exact-division counterexample / negation |
| `Papers/arxiv_2410_08921/SeparationCriterion.lean` | Balanced integer-product bound, sub-sampling lemma, clique density bound,  (`singleTuranDensity_lt_of_separation`), and Condition (2) edgeless counterexamples / negation |
| `Papers/arxiv_2410_08921/FlagCertificateK4.lean` | `5`-vertex sum-of-squares flag-algebraic mask kernel for $K_4^{(3)}$-free $3$-graphs |
| `Papers/arxiv_2410_08921/UpperBoundK4.lean` | Finite-`n` edge-density inequality and asymptotic bound $\pi(K_4^{(3)}) \le 3 / 5 < (31097 + 277 \sqrt{277}) / 59248$ |
| `Papers/arxiv_2410_08921/LowerBoundK53.lean` | DeBiasio–Jiang construction , six-part construction `extremalK53Minus`, and $K_5^{(3)-}$-freeness |
| `Papers/arxiv_2410_08921/ExtremalK53Density.lean` | Exact and asymptotic edge counts, $\pi(K_4^{(3)-}) \ge 2 / 7$, simplex maximization, and  (`lower_bound_singleTuranDensity_completeMinusEdge_three_five`) |
| `Papers/arxiv_2410_08921/DensitySeparations.lean` | , , , Section 4 separation for $k < \ell \le 2k - 3$, and condition-independence / non-vacuity witnesses |
| `Papers/arxiv_2410_08921.lean` | Top-level umbrella re-exporting all modules |

## Formalization Notes

### 1. Omitted floor brackets in the crossing-edge partition lemma (, `main.tex:639–646`)

- **Compiled source statement** (`main.tex`, lines 639–646):
  Given $\varepsilon > 0$, an integer $k \ge 3$, and a $k$-graph $F$, there exist $T_0, N_0 \in
  \mathbb{N}$ such that for every $F$-free $k$-graph $H$ on $n \ge N_0$ vertices, there exist an
  integer $t_0 \le T_0$ and $k$ pairwise disjoint sets $U_1, \dots, U_k \subseteq V(H)$ satisfying
  $|U_i| = \frac{n}{t_0}$ for every $i \in [k]$ and
  $|E_c| \le (\pi(F) + \varepsilon)\left(\frac{n}{t_0}\right)^k$.
- **Statement discrepancy under literal real division**:
  Because $T_0$ and $N_0$ are chosen prior to quantifying over all $n \ge N_0$, literal real
  equality $|U_i| = \frac{n}{t_0}$ cannot hold for all $n \ge N_0$. Specifically, for any fixed
  $T_0, N_0 \in \mathbb{N}$ and $k \ge 3$, choosing a prime $n > \max(N_0, T_0 + 1)$ and the
  $K_{k+1}^{(k)}$-free empty $k$-graph on $n$ vertices leaves no positive integer $t_0 \le T_0$
  dividing $n$ except $t_0 = 1$, for which $k$ pairwise disjoint subsets of size $n$ in an
  $n$-element vertex set would require $k n \le n$, contradicting $k \ge 3$ and $n \ge 2$.
  (In Section 3, `main.tex:788`, the authors explicitly note the standard extremal-combinatorics
  convention of suppressing integer rounding.)
- **Verified counterexamples and negation in Lean**:
  `Papers.arxiv_2410_08921.counterexample_regularity_partition`,
  `Papers.arxiv_2410_08921.not_regularity_partition_as_stated`, and
  `Papers.arxiv_2410_08921.not_exists_exact_div_partition_for_all_large_n` in
  `Papers/arxiv_2410_08921/QuickProposition.lean`.
- **Repaired statement in Lean**:
  `Papers.arxiv_2410_08921.regularity_partition` (and its $k \ge 2$ generalization
  `exists_crossing_partition_of_two_le`) in `Papers/arxiv_2410_08921/QuickProposition.lean` states
  the part sizes using integer floor division `#(U i) = n / t₀` ($\lfloor n / t_0 \rfloor$) with
  explicit guards `1 ≤ t₀ ≤ T₀` and `1 ≤ n / t₀`, proving both the sharper floor bound
  `(#(crossingEdges H U) : ℝ) ≤ (singleTuranDensity F + ε) * ((n / t₀ : ℕ) : ℝ) ^ k` and the real
  quotient bound `(#(crossingEdges H U) : ℝ) ≤ (singleTuranDensity F + ε) * ((n : ℝ) / (t₀ : ℝ)) ^ k`.
  All downstream proofs in Section 2 hold without change.

### 2. Edgeless subhypergraph `F'` under Condition (2) of the general separation criterion (, `main.tex:573–581`)

- **Compiled source statement** (`main.tex`, lines 573–581):
  Let $m > k \ge 3$, let $F$ be a $k$-graph on $m$ vertices, and let $F' \subseteq F$. Suppose that
  either (1) $\mathrm{ex}(m, F') + \prod_{i=0}^{k-1} \lfloor (m + i) / k \rfloor < e(F)$, or (2) for
  every $k$-partition $V(F) = V_1 \sqcup \dots \sqcup V_k$ such that every edge of $F$ intersects
  $V_1$, there is some $2 \le j \le k$ such that $F' \subseteq F - V_j$. Then $\pi(F') < \pi(F)$.
- **Statement discrepancy when $E(F') = \emptyset$ under Condition (2)**:
  For an edgeless $k$-graph $F'$ ($e(F') = 0$, e.g., $F'$ on $3$ vertices or $1$ vertex with
  $E(F') = \emptyset$) and any $1$-edge $k$-graph $F$ on $m = k + 1$ vertices, we have
  $F' \subseteq F$, and in any $k$-partition $V(F) = V_1 \sqcup \dots \sqcup V_k$ whose part $V_1$
  intersects the edge of $F$, some part $V_j$ ($2 \le j \le k$) has $|V_j| \le 1$, so
  $|V(F) \setminus V_j| \ge k$ and $F' \subseteq F - V_j$ vacuously holds. However, no $k$-graph on
  $n \ge v(F')$ vertices is $F'$-free (the proof at `main.tex:678` chooses an $F'$-free $k$-graph
  $H$ on $n$ vertices, implicitly assuming $E(F') \neq \emptyset$), while every $1$-edge $k$-graph
  embeds into every nonempty-edged $k$-graph on $n \ge m$ vertices, giving $\pi(F') = \pi(F) = 0$.
  (In contrast, Condition (1) rules out $e(F) = 1$ since
  $\prod_{i=0}^{k-1} \lfloor (m+i)/k \rfloor \ge 1$ for $m > k$, and remains valid even when
  $E(F') = \emptyset$.)
- **Verified counterexamples and negation in Lean**:
  `Papers.arxiv_2410_08921.counterexample_singleTuranDensity_lt_of_separation` (with
  `F = daisyHypergraph 3 1` on `Fin 4` and `F' = empty 3 (Fin 3)`),
  `Papers.arxiv_2410_08921.not_singleTuranDensity_lt_of_separation_as_stated`, and
  `Papers.arxiv_2410_08921.not_separation_criterion_cond2_of_empty_edges` in
  `Papers/arxiv_2410_08921/SeparationCriterion.lean`.
- **Repaired statement in Lean**:
  `Papers.arxiv_2410_08921.singleTuranDensity_lt_of_separation` (and
  `singleTuranDensity_lt_of_separation_of_two_le`) in
  `Papers/arxiv_2410_08921/SeparationCriterion.lean` preserves Condition (1) unconditionally for all
  `F'` (including `F'.edges = ∅`) and places `F'.edges.Nonempty` strictly inside Condition (2).
