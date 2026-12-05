# Formalization of `arXiv:2401.05696`: *General Position Polynomials*

Lean 4 (`v4.36.0`) formalization of the paper *General position polynomials* (`arXiv:2401.05696`) by Vesna Iršič, Sandi Klavžar, Gregor Rus, and James Tuite. All declarations live strictly inside `namespace Papers.arxiv_2401_05696`, use canonical upstream graph and sequence carriers, and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Several statements in the source manuscript (`main.tex`) are false as literally formulated—most notably the necessity direction of Proposition 3.2 (`prop:product`) and the `a = 2, r = 8` case of Proposition 4.3 (`prop:T*-unimodal-partial`), alongside algebraic/boundary inaccuracies in Eq. (3)/Theorem 3.5, the broom non-unimodality ceiling threshold, the `T*(r, a)` polynomial display and Table 2, and the `k ≥ 2` co-polynomial spider-tree construction. In every case, this formalization proves explicit counterexamples on genuine graph carriers under all standing hypotheses, supplies non-vacuity witnesses, and establishes sharp repaired theorems; no downstream section results needed to be omitted. See [Refuted Key Results & Repairs](#refuted-key-results--repairs) and [Formalization Notes](#formalization-notes) for details.

## Source & Attribution

- **Title**: *General position polynomials*
- **Author(s)**: Vesna Iršič, Sandi Klavžar, Gregor Rus, James Tuite
- **Copyright**: Copyright © 2024 Vesna Iršič, Sandi Klavžar, Gregor Rus, James Tuite (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05696 (`arXiv:2401.05696`); arXiv math.CO (2024-01-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results & Repairs

All refuted claims below are disproved directly inside `namespace Papers.arxiv_2401_05696` under standard Lean axioms, paired with sharp repaired theorems (full derivations and comparisons in [Formalization Notes](#formalization-notes)):

1. **Proposition 3.2 (`prop:product`, necessity direction — `main.tex`, lines 284–293)**: The sufficiency half is proved in `Papers.arxiv_2401_05696.generalPositionPoly_eq_mul_of_no_cross_adj_or_top` (with non-vacuity witness `Papers.arxiv_2401_05696.prop_product_nonvacuity`). The converse is false for both disconnected graphs (`Papers.arxiv_2401_05696.not_prop_product_necessity_disconnected`, `K_2 ⊔ K_1`) and graphs where `G`, `G[V₁]`, and `G[V₂]` are all connected (`Papers.arxiv_2401_05696.not_prop_product_necessity_connected`, 7-vertex counterexample with `V₁ ≃ P_6` and `V₂ ≃ K_1`).
2. **Proposition 4.3 (`prop:T*-unimodal-partial`, `main.tex`, lines 502–531) and `T*(r, a)` formula / Table 2 (`main.tex`, lines 493–500)**:
   - Proposition 4.3 is disproved at `(r, a) = (8, 2)` by `Papers.arxiv_2401_05696.not_isUnimodal_tStarGraph_8_2` (`120 > 112 < 140`). The sharp repaired statements are `Papers.arxiv_2401_05696.isUnimodal_tStarGraph_one` (`a = 1`) and `Papers.arxiv_2401_05696.isUnimodal_tStarGraph_two_iff` (`a = 2`, unimodal iff `r ≠ 8`), with non-vacuity `Papers.arxiv_2401_05696.prop_tStar_unimodal_nonvacuity` (`(7, 2)`).
   - The literal polynomial display `Papers.arxiv_2401_05696.paperTStarPoly` is disproved at `(3, 2)`, `(3, 3)`, and `(8, 2)` (including Table 2) by `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_3_2_ne_paper`, `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_3_3_ne_paper`, and `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_8_2_ne_paper`, and `T*(r, 1)` is edgeless (`≠ K_r` for `r ≥ 2`, `Papers.arxiv_2401_05696.tStarGraph_one_ne_top`). Exact polynomials across all `(r, a)` are proved in `generalPositionPoly_tStarGraph_{one,r_one,two_two,two,r_two,ge_three}`.
3. **Eq. (3) (`eq:grids-number-of`) and Theorem 3.5 (`thm:grids-large`, `main.tex`, lines 318–365)**: The quartic linear factor `r(s - 3) - s + 7` is disproved at `(4, 3)` and `(4, 4)` by `Papers.arxiv_2401_05696.grid_paper_leading_coeff_four_three_ne`, `Papers.arxiv_2401_05696.grid_paper_leading_coeff_four_four_ne`, `Papers.arxiv_2401_05696.not_thm_grids_large_four_three`, and `Papers.arxiv_2401_05696.not_thm_grids_large_four_four`. The repaired formula replacing it with `(r - 1)(s - 1)` is proved in `Papers.arxiv_2401_05696.generalPositionPoly_pathGraph_boxProd_ge_three`.
4. **Non-unimodal broom ceiling threshold (`main.tex`, lines 419–422)**: The bound `s ≥ ⌈f(r)⌉` fails at `(s, r) = (40, 8)` (`Papers.arxiv_2401_05696.broomGraph_40_8_threshold_counterexample`: `f(8) = 40`, `b_2 = b_3 = 1176`, and `ψ(B_{40,8})` is unimodal). The strict bound `s > broomRealThreshold r` is proved in `Papers.arxiv_2401_05696.broomGraph_nonUnimodal_of_strict_threshold` and `Papers.arxiv_2401_05696.broomGraph_nonUnimodal_infinite`.
5. **Co-polynomial spider trees (`fig:two-trees`, `main.tex`, lines 203–266)**: Identifying leaves of `P_{13k}, P_{5k}, P_{4k}` vs `P_{10k}, P_{9k}, P_{3k}` fails for `k ≥ 2` (`Papers.arxiv_2401_05696.literalSpiderTreeOne_two_disproof`: `42` vertices `≠ 40` and `1575 ≠ 1615`). The repaired family with arm lengths `(12k, 4k, 3k)` and `(9k, 8k, 2k)` on `19k + 1` vertices is proved for all `k ≥ 1` in `Papers.arxiv_2401_05696.spiderTreeOne_spiderTreeTwo_coPolynomial`.
6. **Proposition 3.3 (`main.tex`, lines 295–304)**: Empty-factor counterexample `K_0 ∨ P_4` is proved in `Papers.arxiv_2401_05696.generalPositionPoly_completeJoin_empty_left_ne`; the nonempty-factor theorem is `Papers.arxiv_2401_05696.generalPositionPoly_completeJoin`.

## Module Map

The umbrella module `Papers/arxiv_2401_05696.lean` re-exports all 12 formalization modules:

| Module | Source Coverage (`main.tex`) | Key Declarations (`Papers.arxiv_2401_05696.*`) |
| --- | --- | --- |
| [`Basic.lean`](Papers/arxiv_2401_05696/Basic.lean) | Sec. 1 & 2, Eq. (1) (ll. 92–115) | `IsGeneralPositionSet`, `generalPositionNum`, `generalPositionPoly`, `natDegree_generalPositionPoly`, `generalPositionPoly_eq_one_add_linear_add_quad_add`, `IsUnimodal`, `isUnimodal_iff_isUnimodalFin` |
| [`ConnectedDegreeTwo.lean`](Papers/arxiv_2401_05696/ConnectedDegreeTwo.lean) | Sec. 2 (line 111) | `connected_generalPositionNum_eq_two_iff`, `connected_natDegree_generalPositionPoly_eq_two_iff` |
| [`Examples.lean`](Papers/arxiv_2401_05696/Examples.lean) | Prop. 2.1 (ll. 117–142) | `generalPositionPoly_top_eq`, `_completeGraph`, `_pathGraph`, `_cycleGraph_odd`, `_cycleGraph_even`, `_completeBipartiteGraph` |
| [`InclusionAndTrees.lean`](Papers/arxiv_2401_05696/InclusionAndTrees.lean) | Prop. 2.2, `P_4/C_4`, spider trees (ll. 144–154, 203–266) | `IsMaximalGeneralPositionSet`, `generalPositionPoly_eq_inclusionExclusion`, `pathGraph_four_cycleGraph_four_coPolynomial`, `generalPositionPoly_spiderGraph_three`, `spiderTreeOne_spiderTreeTwo_coPolynomial`, `literalSpiderTreeOne_two_disproof`, `extra_coPolynomial_spiderTrees` |
| [`Petersen.lean`](Papers/arxiv_2401_05696/Petersen.lean) | Sec. 2, Table 1, `ψ(P)` (ll. 156–201) | `petersenGraphIsoKneser`, `petersenMaxSet`, `isMaximalGeneralPositionSet_petersenGraph_iff`, `petersenGraph_intersection_table`, `generalPositionPoly_petersenGraph`, `generalPositionNum_petersenGraph` |
| [`Operations.lean`](Papers/arxiv_2401_05696/Operations.lean) | Prop. 3.1 & Prop. 3.2 (ll. 274–293) | `generalPositionPoly_sum`, `generalPositionPoly_disjointUnion`, `generalPositionPoly_eq_mul_of_no_cross_adj_or_top`, `not_prop_product_necessity_disconnected`, `not_prop_product_necessity_connected`, `prop_product_nonvacuity` |
| [`Join.lean`](Papers/arxiv_2401_05696/Join.lean) | Prop. 3.3 (ll. 295–304) | `cliquePoly`, `IsIndepUnionCliques`, `indepUnionCliquePoly`, `isGeneralPositionSet_completeJoin_iff`, `generalPositionPoly_completeJoin`, `generalPositionPoly_completeJoin_empty_left_ne` |
| [`Grids.lean`](Papers/arxiv_2401_05696/Grids.lean) | Eq. (2)–(3), Cor. 3.4, Thm. 3.5 (ll. 306–366) | `dist_pathGraph_boxProd`, `generalPositionNum_pathGraph_boxProd_{two_two,two_ge_three,ge_three}`, `generalPositionPoly_pathGraph_boxProd_{two_two,two_ge_three}`, `not_thm_grids_large_{four_three,four_four}`, `generalPositionPoly_pathGraph_boxProd_ge_three` |
| [`Brooms.lean`](Papers/arxiv_2401_05696/Brooms.lean) | `K_{8,4}`, `K_{9,7}`, brooms `B_{s,r}` (ll. 376–422) | `not_isUnimodal_k8_4`, `not_isUnimodal_k9_7`, `broomGraph`, `generalPositionPoly_broomGraph`, `smallest_nonUnimodal_broomGraph`, `broomGraph_40_8_threshold_counterexample`, `broomGraph_nonUnimodal_of_strict_threshold`, `broomGraph_nonUnimodal_infinite` |
| [`Combs.lean`](Papers/arxiv_2401_05696/Combs.lean) | Thm. 4.1 (`thm:combs`, ll. 424–450) | `isGeneralPositionSet_comb_iff_of_three_le`, `generalPositionPoly_comb`, `generalPositionPoly_comb_{one,two,three,four,five}`, `comb_coeff_diff_identity`, `isUnimodal_comb` |
| [`Kneser.lean`](Papers/arxiv_2401_05696/Kneser.lean) | Thm. 4.2 (`thm:kneser`, ll. 452–491) | `isGeneralPositionSet_kneserGraph_two_iff`, `generalPositionPoly_kneserGraph_two`, `generalPositionNum_kneserGraph_two`, `isUnimodal_kneserGraph_two` |
| [`TStarAndProblems.lean`](Papers/arxiv_2401_05696/TStarAndProblems.lean) | `T*(r, a)`, Table 2, Prop. 4.3, Sec. 5 (ll. 493–552) | `tStarGraph`, `paperTStarPoly`, `generalPositionPoly_tStarGraph_{3_2,3_3,8_2}_ne_paper`, `generalPositionPoly_tStarGraph_{one,two,ge_three}`, `not_isUnimodal_tStarGraph_8_2`, `isUnimodal_tStarGraph_{one,two_iff}`, `CoronaUnimodalProblem`, `isUnimodal_tStarGraph_three_of_{le_ten,ge_18}`, `not_isUnimodal_tStarGraph_three_of_mem_11_17` |

## Verification Scope

- Every definition, lemma, proposition, theorem, and example in `main.tex` is formalized with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Upstream canonical carriers used include `PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal`, `PaperLib.Order.Monotone.UnimodalSequence`, `PaperLib.Combinatorics.VertexSpan.Metric` (`SimpleGraph.coronaK1`, path/cycle/bipartite distances), `PaperLib.Combinatorics.SimpleGraph.Kneser` (`kneserGraph`, `petersenGraph`, `completeJoin`), `PaperLib.Combinatorics.ErdosHajnal.Closures` (`spiderGraph`), and `TauCeti.Combinatorics.SimpleGraph.{PathGraph,CycleGraph}`.
- In Section 5 (`sec:conclude`), Problem 5.1 (whether unimodality of `ψ(G)` implies unimodality of `ψ(G ∘ K_1)`) is formalized as the open problem predicate `Papers.arxiv_2401_05696.CoronaUnimodalProblem`, and Problem 5.2 (`T*(r, 3)`) is completely resolved across all `r : ℕ`: unimodal for `r ≤ 10` and `r ≥ 18` (strengthening the paper's `r ≥ 19` note), and non-unimodal for `11 ≤ r ≤ 17`.

## Formalization Notes

This file documents mathematical discrepancies identified during the formalization of `main.tex` (`arXiv:2401.05696`, 2024-01-11). Every discrepancy is accompanied by a verified counterexample and a verified repair in `Papers/arxiv_2401_05696/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Section 2 (`sec:basics`, `fig:two-trees`, lines 203–266): Spider Trees `T_1^(k)` and `T_2^(k)` for `k ≥ 2`

- **Compiled claim**: To construct an infinite family of non-isomorphic co-polynomial trees on `20k` vertices (`k ≥ 1`), the text defines `T_1^(k)` by identifying one leaf from each of `P_{13k}`, `P_{5k}`, `P_{4k}`, and `T_2^(k)` by identifying one leaf from each of `P_{10k}`, `P_{9k}`, `P_{3k}`, stating `|V(T_1^(k))| = |V(T_2^(k))| = 20k` and `ψ(T_1^(k)) = ψ(T_2^(k)) = 1 + 20kx + \binom{20k}{2} x^2 + 144k^3 x^3`.
- **Discrepancy**: Identifying one leaf from each of three paths `P_{a+1}`, `P_{b+1}`, `P_{c+1}` produces a 3-arm spider graph with arm lengths `(a, b, c)` and `a + b + c + 1` vertices. Literally using `P_{13k}, P_{5k}, P_{4k}` and `P_{10k}, P_{9k}, P_{3k}` gives arm lengths `(13k - 1, 5k - 1, 4k - 1)` and `(10k - 1, 9k - 1, 3k - 1)`, which yields `22k - 2` vertices (`= 20k` only when `k = 1`). For `k ≥ 2`, the two trees even have unequal cubic coefficients; at `k = 2`, both have `42` vertices (`≠ 40`), while `ψ(T_1^(2))` has cubic coefficient `1575` and `ψ(T_2^(2))` has cubic coefficient `1615` (neither equal to `144 · 2^3 = 1152`).
- **Lean disproof & agreement at `k = 1`**:
  - `Papers.arxiv_2401_05696.literalSpiderTreeOne_two_disproof` in [`InclusionAndTrees.lean`](Papers/arxiv_2401_05696/InclusionAndTrees.lean)
  - `Papers.arxiv_2401_05696.literalSpiderTree_one_eq` (`k = 1` agreement)
- **Repair**: Taking 3-arm spiders with arm lengths `(12k, 4k, 3k)` and `(9k, 8k, 2k)` (equivalently identifying leaves of `P_{12k+1}, P_{4k+1}, P_{3k+1}` and `P_{9k+1}, P_{8k+1}, P_{2k+1}`) produces non-isomorphic trees `spiderTreeOne k` and `spiderTreeTwo k` on `19k + 1` vertices (`= 20k` iff `k = 1`) sharing the exact general position polynomial `1 + (19k + 1)x + \binom{19k+1}{2} x^2 + 144k^3 x^3` for all `k ≥ 1` (`Papers.arxiv_2401_05696.spiderTreeOne_spiderTreeTwo_coPolynomial`, `spiderTree_card_eq_twenty_mul_iff`).

---

### 2. Section 3 (`sec:operations`, Proposition 3.2 `prop:product`, lines 284–293): Necessity Direction

- **Compiled claim**: Proposition 3.2 states that for a partition `(V₁, V₂)` of `V(G)`, `ψ(G) = ψ(G[V₁]) · ψ(G[V₂])` holds *if and only if* either `G = K_n` or there are no edges between `V₁` and `V₂`.
- **Discrepancy**: While the sufficiency direction holds (`Papers.arxiv_2401_05696.generalPositionPoly_eq_mul_of_no_cross_adj_or_top`), the necessity ("only if") direction is false—even when `G`, `G[V₁]`, and `G[V₂]` are all required to be connected.
  - Disconnected 3-vertex counterexample: `G = K_2 ⊔ K_1` with `V₁` consisting of the isolated vertex and one endpoint of `K_2`, and `V₂` the remaining endpoint.
  - Connected 7-vertex counterexample: a 7-vertex connected graph `G` with `V₂ = {0}` (`≃ K_1`) and `V₁ = {1,2,3,4,5,6}` (`G[V₁] ≃ P_6`) where `G` has `15` general position triples (matching `P_6`), so `ψ(G) = (1 + x)(1 + 6x + 15x^2) = 1 + 7x + 21x^2 + 15x^3 = ψ(G[V₁]) · ψ(G[V₂])`, despite cross-edges between `V₁` and `V₂` and `G ≠ K_7`.
- **Lean disproofs & non-vacuity**:
  - `Papers.arxiv_2401_05696.not_prop_product_necessity_disconnected` in [`Operations.lean`](Papers/arxiv_2401_05696/Operations.lean)
  - `Papers.arxiv_2401_05696.not_prop_product_necessity_connected` in [`Operations.lean`](Papers/arxiv_2401_05696/Operations.lean)
  - `Papers.arxiv_2401_05696.prop_product_nonvacuity` (`K_2 ⊔ K_2`) in [`Operations.lean`](Papers/arxiv_2401_05696/Operations.lean)

---

### 3. Section 3 (`sec:operations`, Proposition 3.3, lines 295–304): Nonemptiness in Complete Joins

- **Compiled claim**: For a graph join `G₁ ∨ G₂`, Proposition 3.3 states `ψ(G₁ ∨ G₂) = (C(G₁) - 1)(C(G₂) - 1) + C_i(G₁) + C_i(G₂) - 1` without explicitly stating that `V(G₁)` and `V(G₂)` are nonempty.
- **Discrepancy**: If one factor is empty, e.g. `K_0 ∨ P_4 ≃ P_4`, then `ψ(K_0 ∨ P_4) = 1 + 4x + 6x^2` has cubic coefficient `0`, whereas `(C(K_0) - 1)(C(P_4) - 1) + C_i(K_0) + C_i(P_4) - 1 = C_i(P_4)` has positive cubic coefficient (for example, `{0, 1, 3}` induces `K_2 ⊔ K_1`).
- **Lean disproof & repair**:
  - `Papers.arxiv_2401_05696.generalPositionPoly_completeJoin_empty_left_ne` in [`Join.lean`](Papers/arxiv_2401_05696/Join.lean)
  - `Papers.arxiv_2401_05696.generalPositionPoly_completeJoin` (requiring `[Nonempty V₁] [Nonempty V₂]`) in [`Join.lean`](Papers/arxiv_2401_05696/Join.lean)

---

### 4. Section 3 (`sec:operations`, Eq. (3) `eq:grids-number-of` & Theorem 3.5 `thm:grids-large`, lines 318–365): Quartic Factor in `P_r □ P_s`

- **Compiled claim**: Eq. (3) and Theorem 3.5 write the number of 4-element general position sets in `P_r □ P_s` (`r, s ≥ 3`) as `rs(r - 1)(r - 2)(s - 1)(s - 2)(r(s - 3) - s + 7) / 144`.
- **Discrepancy**: The exact count is `(2 \binom{r}{4} + \binom{r}{3})(2 \binom{s}{4} + \binom{s}{3})`. Since `12(2 \binom{n}{4} + \binom{n}{3}) = n(n - 1)^2(n - 2)`, their product multiplied by `144` is `rs(r - 1)(r - 2)(s - 1)(s - 2)(r - 1)(s - 1)`. The final factor `r(s - 3) - s + 7` differs from the true `(r - 1)(s - 1)`: at `(r, s) = (4, 3)`, the paper formula gives `4` instead of `6`; at `(r, s) = (4, 4)`, it gives `28` instead of `36`.
- **Lean disproofs & repair**:
  - `Papers.arxiv_2401_05696.grid_paper_leading_coeff_four_three_ne`, `grid_paper_leading_coeff_four_four_ne`, `not_thm_grids_large_four_three`, `not_thm_grids_large_four_four` in [`Grids.lean`](Papers/arxiv_2401_05696/Grids.lean)
  - `Papers.arxiv_2401_05696.generalPositionPoly_pathGraph_boxProd_coeff_four`, `mul_144_repaired_coeff_four_nat`, `generalPositionPoly_pathGraph_boxProd_ge_three` in [`Grids.lean`](Papers/arxiv_2401_05696/Grids.lean)

---

### 5. Section 4 (`sec:unimodality`, lines 419–422): Non-Unimodality Threshold for Brooms `B_{s,r}`

- **Compiled claim**: For `r ≥ 6` and `s ≥ ⌈ (1/2)(r^2 - 3r - 1) + \sqrt{3r^4 - 14r^3 - 3r^2 + 14r + 3} / (2\sqrt{3}) ⌉`, the paper claims `b_1 < b_2 > b_3 < b_4` and that `ψ(B_{s,r})` is not unimodal.
- **Discrepancy**: At `r = 8`, the real threshold `f(8)` evaluates to the integer `40` exactly, so `s = 40` satisfies `s ≥ ⌈f(8)⌉`. However, in `B_{40,8}`, `b_2 = \binom{49}{2} = 1176` and `b_3 = 40 \binom{8}{2} + \binom{8}{3} = 1176`, so `b_2 > b_3` fails, and the full coefficient sequence (`b_4 = 2310`, `b_5 = 2856`, `b_6 = 2268`, ...) is unimodal with mode `5`.
- **Lean disproof & repair**:
  - `Papers.arxiv_2401_05696.broomGraph_40_8_threshold_counterexample` in [`Brooms.lean`](Papers/arxiv_2401_05696/Brooms.lean)
  - `Papers.arxiv_2401_05696.broomGraph_nonUnimodal_of_strict_threshold` (requiring strict `broomRealThreshold r < (s : ℝ)`) and `broomGraph_nonUnimodal_infinite` in [`Brooms.lean`](Papers/arxiv_2401_05696/Brooms.lean)

---

### 6. Section 4 (`sec:unimodality`, proof of Theorem 4.2 `thm:kneser`, lines 460–467): Prose Formulas for `K(n, 2)`

- **Compiled claim & status**: Theorem 4.2 (`ψ(K(n, 2))` is unimodal) holds as stated for all `n ≥ 2` (`Papers.arxiv_2401_05696.isUnimodal_kneserGraph_two` in [`Kneser.lean`](Papers/arxiv_2401_05696/Kneser.lean)), as does the final polynomial display in line 467 (`Papers.arxiv_2401_05696.generalPositionPoly_kneserGraph_two`). Three typographical prose discrepancies occur in lines 460–466:
  1. Lines 460–462 write `gp(K(n, 2)) = 6` for `n ≤ 6`, omitting `n = 2` (`gp(K(2, 2)) = 1`) and `n = 3` (`gp(K(3, 2)) = 3`). The true value is `1` (`n = 2`), `3` (`n = 3`), `6` (`4 ≤ n ≤ 6`), and `n - 1` (`n ≥ 7`) (`Papers.arxiv_2401_05696.generalPositionNum_kneserGraph_two`).
  2. Line 464 writes `\binom{6}{2}\binom{n}{4} = 12\binom{n}{4}` in prose; the correct value `15\binom{n}{4}` appears in line 467.
  3. Line 466 writes the upper sum index as `n - 1`, whereas `gp(K(n, 2)) = 6 > n - 1` across `4 ≤ n ≤ 6` (degree `6`) and `gp(K(3, 2)) = 3 > n - 1 = 2` (degree `3`), with the `x^3, x^4, x^5, x^6` terms appearing explicitly in line 467.

---

### 7. Section 4 & Section 5 (`sec:unimodality`, `sec:conclude`, lines 493–550): `T*(r, a)`, Table 2, Proposition 4.3, and `T*(r, 3)`

1. **`T*(r, 1)` remark (line 495)**: The text states `T*(r, 1) = K_r`. In fact `T*(r, 1)` has no edges (`tStarGraph_one_eq_bot`, `tStarGraph_one_ne_top` for `r ≥ 2`), though its general position polynomial is still `(1 + x)^r` (`generalPositionPoly_tStarGraph_one`).
2. **`a = 2, r ≥ 3` distance error, Table 2, and Proposition 4.3 (`prop:T*-unimodal-partial`, lines 496–531)**: The formula `paperTStarPoly` (`lines 496–500`) and Table 2 assume vertices in a general position set from different parts can mix at size `3` or `4` (claiming `2a(a-1)\binom{r}{2} x^3` and `\binom{a}{2}\binom{r}{2} x^4`). When `a = 2, r ≥ 3`, matching-label vertices `(0, l)` and `(1, l)` have distance `3` (`dist_tStarGraph_two_same_snd`), so every general position set of size `≥ 3` lies in a single part, giving `ψ(T*(r, 2)) = 1 + 2rx + \binom{2r}{2}x^2 + \sum_{k=3}^r 2\binom{r}{k} x^k` (`generalPositionPoly_tStarGraph_two`).
   - Literal formula & Table 2 disproofs: `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_3_2_ne_paper` (`coeff 3`: `2 ≠ 14`, `coeff 4`: `0 ≠ 3`) and `generalPositionPoly_tStarGraph_8_2_ne_paper` (`coeff 3`: `112 ≠ 224`, `coeff 4`: `140 ≠ 168`) in [`TStarAndProblems.lean`](Papers/arxiv_2401_05696/TStarAndProblems.lean).
   - **Proposition 4.3 disproof**: Proposition 4.3 claims `ψ(T*(r, a))` is unimodal whenever `a ∈ {1, 2}`. For `(r, a) = (8, 2)`, the coefficients are `[1, 16, 120, 112, 140, 112, 56, 16, 2]`, violating unimodality (`120 > 112 < 140`). Formalized in `Papers.arxiv_2401_05696.not_isUnimodal_tStarGraph_8_2`, with sharp repair `isUnimodal_tStarGraph_two_iff` (`↔ r ≠ 8`) and non-vacuity `prop_tStar_unimodal_nonvacuity` (`(7, 2)`).
3. **`r^i \binom{a}{i}` overcount for `r, a ≥ 3` (lines 499–500)**: Counting sets with all distinct parts and all distinct labels gives `i! \binom{a}{i} \binom{r}{i}`, whereas allowing repeated labels within that choice overcounts by `r^i \binom{a}{i}` (even counting single-label sets separately as `r \binom{a}{i}`). Thus the true `k ≥ 3` sum coefficient is `a\binom{r}{k} + r\binom{a}{k} + k!\binom{a}{k}\binom{r}{k}` (`generalPositionPoly_tStarGraph_ge_three`), refuted at `(3, 3)` by `Papers.arxiv_2401_05696.generalPositionPoly_tStarGraph_3_3_ne_paper` (`48 ≠ 66`).
4. **`T*(r, 3)` asymptotic unimodality threshold (Section 5, line 550)**: The paper remarks only that `T*(r, 3)` is unimodal for `r ≥ 19`, "but also for some smaller values of `r`". The complete classification is established in [`TStarAndProblems.lean`](Papers/arxiv_2401_05696/TStarAndProblems.lean): `T*(r, 3)` is unimodal for `r ≤ 10` (`Papers.arxiv_2401_05696.isUnimodal_tStarGraph_three_of_le_ten`), non-unimodal for `11 ≤ r ≤ 17` (`not_isUnimodal_tStarGraph_three_of_mem_11_17`), and unimodal for `r ≥ 18` (`isUnimodal_tStarGraph_three_of_ge_18`, settling `r = 18`, whose polynomial starts `1 + 54x + 1431x^2 + 9198x^3 + 9639x^4 + 25704x^5 + ...`).
