# Optimal Preprocessing for Answering On-Line Product Queries

Lean 4 formalization of Noga Alon and Baruch Schieber,
*"Optimal Preprocessing for Answering On-Line Product Queries"* (`arXiv:2406.06321`).

All declarations live in `namespace Papers.arxiv_2406_06321`, are re-exported by
`Papers.arxiv_2406_06321` (`Papers/arxiv_2406_06321.lean`), and are proved unconditionally under
standard Lean axioms with zero `sorry`s.

## Source & Attribution

- **Title**: *Optimal Preprocessing for Answering On-Line Product Queries*
- **Author(s)**: Noga Alon, Baruch Schieber
- **Copyright**: Copyright © 2024 Noga Alon, Baruch Schieber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06321 (`arXiv:2406.06321`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph.IsTree`, `SimpleGraph.pathGraph`, `FreeSemigroup`, `WithOne`,
  `MulOpposite`, `Nat.clog`, `Nat.log`, `Finset`, `Fintype`, `ℝ`.
- **`PaperLib.Combinatorics.SimpleGraph.RootedTree`**: rooted-tree paths, ancestors, children,
  `treeParent`, `vertexLength`, and sectors.
- **`CslibFrontier.Foundations.Data.Nat.LogStar`**: `Nat.twoTower`, `Nat.logStar`,
  `Nat.logStar_le_iff` (matched identically by `lambda_four_eq_logStar`).
- **`CslibFrontier.Foundations.Data.Nat.InverseAckermann`**: `Nat.ackermann`,
  `Nat.inverseAckermann` (related to `alpha` by `inverseAckermann_le_alpha_add_two`).

## Module Structure

| Module | Contents |
|---|---|
| `Hierarchy.lean` | Hierarchies `A(i, j)`, `B(i, j)`, inverses `λ(k, x)`, `α(x)`, exact values for `k = 0..4`, parity-repaired iterated-`λ` characterizations, growth lemmas |
| `Model.lean` | `rangeProd`, `treeProd`, straight-line semigroup programs `PrepProgram`, `MonoidPrepProgram.elimWithOne`, `LinearQueryScheme`, `TreeQueryScheme`, `AncTreeQueryScheme`, `UnionSemigroup`, `k`-coverings `P_k(n)` |
| `LinearLower.lean` | `P_1(n) = n(n+1)/2`, `P_2(n)` and `P_k(n)` recurrences, uniform lower bound `n * λ(k, n) ≤ 37 * P_k(n)`, commutative idempotent lower bound, `Ω(α(n))` step lower bound under `O(n α(n))` and `O(n)` preprocessing |
| `LinearBlocks.lean` | Multi-program & prefix/suffix builders, 1-step `O(n²)`, 2-step `O(n log n)` (midpoint and power-of-two variants), balanced binary tree `O(n)`-size / `O(log n)`-step scheme |
| `LinearUpper.lean` | General `k`-step `O(k n λ(k, n))` and optimal linear-size (`≤ 21 n`) / `O(α(n))`-step (`≤ 4 α(n) + 4`) Linear Product schemes |
| `TreeBasics.lean` | `PrepProgram.rev`, LCA path splitting, reduction of general Tree Product to ancestor queries, parent-rank tree builder, binary trees, parent-closed subtrees |
| `TreeDecomp.lean` | Stage 1 tree binarization (`≤ 2n - 1` vertices), Stage 2 balanced cuts (sharp `[⌊n/3⌋, ⌊(2n+1)/3⌋]` bound and `n = 4` witness), Stages 2–4 cluster decomposition and quotient-tree `B_bar` telescoping |
| `TreeHLD.lean` | Arbitrary-pair subtree products, Heavy-Light Decomposition (`≤ ⌊log₂ |V|⌋` light edges), tree centroid decomposition |
| `TreeBoundary.lean` | 2-boundary-vertex tree decomposition via greedy subtree peeling and LCA closure on arbitrary trees |
| `TreeSchemes.lean` | Single-source forward/backward tree programs, 1-step `O(n²)`, 2-step `O(n log n)` centroid, 3-step `O(n log log n)` 2-boundary, and preliminary `O(n)`-size / `O(log n)`-step HLD Tree Product schemes |
| `TreeQueries.lean` | Stage 3–5 cluster combinator, general `k`-step ancestor & `2k`-step general `O(k n λ(k, n))` Tree Product schemes, optimal `O(n)`-size / `O(α(n))`-step Tree Product scheme, `pathGraph` Tree Product lower bounds, group-inverse remark, `(ℝ, min)` RMQ / tree-path minimum instantiations, and joint non-vacuity witnesses |

## Paper-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2406_06321`.

| Source Location (`main.tex`) | Claim / Definition | Lean Declaration(s) |
|---|---|---|
| §1 (lines 250–275) | Linear & Tree Product queries; semigroup-oblivious straight-line preprocessing model | `rangeProd`, `treeProd`, `PrepProgram`, `LinearQueryScheme`, `TreeQueryScheme`, `AncTreeQueryScheme` (`Model.lean`) |
| §1 (lines 383–406, 707–710) | `(ℝ, min)` Range Minimum Queries & Tree Path Minimum Queries | `MinReal`, `instSemigroupMinReal`, `linearQueryScheme_minReal`, `treeQueryScheme_minReal` (`TreeQueries.lean`) |
| §2.1 (lines 454–457) | 1-step Linear Product upper bound (`O(n²)`) | `linearSchemeOne`, `linearSchemeOne_size` (`LinearBlocks.lean`) |
| §2.1 (lines 459–495) | 2-step Linear Product upper bound (`O(n log n)`), midpoint and power-of-two variants | `linearSchemeTwo`, `linearSchemeTwo_size_le`, `linearSchemeTwoPow2`, `linearSchemeTwoPow2_size_le`, `straddles_two_pow_iff_log_xor` (`LinearBlocks.lean`) |
| §2.1 (lines 499–538) | Hierarchies `A(i, j)`, `B(i, j)`, `λ(k, x)`, `α(x)`, explicit values `k = 0..4`, iterated-`λ` identities | `ackA`, `ackB`, `lambda`, `alpha`, `lambda_zero`, `lambda_one_le_iff`, `lambda_two`, `lambda_three`, `lambda_four_eq_logStar`, `lambda_even_le_iff_iterate`, `lambda_odd_le_iff_iterate`, `inverseAckermann_le_alpha_add_two` (`Hierarchy.lean`) |
| §2.1 (lines 539–598) | General `k`-step Linear Product upper bound (`O(k n λ(k, n))`, `k ≥ 2`) | `linearSchemeK`, `linearSchemeK_size_le` (`LinearUpper.lean`) |
| §2.1 (lines 606–617) | Preliminary linear-size `O(log n)`-step balanced binary tree scheme | `linearSchemeBalancedTree`, `linearSchemeBalancedTree_size_le` (`LinearBlocks.lean`) |
| §2.1 (lines 618–653) | Optimal linear-size (`≤ 21 n`) / `O(α(n))`-step Linear Product scheme | `linearSchemeLinearAlpha`, `linearSchemeLinearAlpha_size_le` (`LinearUpper.lean`) |
| §2.2 (lines 664–669) | Remark: groups allow linear prefix preprocessing and `O(1)` queries via inverses | `group_linear_prefix_query` (`TreeQueries.lean`) |
| §2.2 (lines 671–710) | `k`-covering sets, `P_k(n)`, reduction from Linear Product & commutative idempotent semigroups | `IsKCovering`, `minKCovering`, `UnionSemigroup`, `minKCovering_le_linearQueryScheme_size` (`Model.lean`); `minKCovering_one` (`LinearLower.lean`) |
| §2.2 (lines 715–752) | `k = 2` recurrence and `Ω(n log n)` lower bound for `P_2(n)` | `minKCovering_two_rec`, `four_mul_minKCovering_two_ge` (`LinearLower.lean`) |
| §2.2 (lines 753–807) | General `k > 2` recurrence and uniform `Ω(n λ(k, n))` lower bound | `minKCovering_rec`, `thirtySeven_mul_minKCovering_ge`, `linearQueryScheme_size_ge`, `unionSemigroup_scheme_size_ge` (`LinearLower.lean`) |
| §2.1–2.2 (lines 289–290, 649–653) | `Ω(α(n))` query-step lower bound under `O(n α(n))` and `O(n)` preprocessing | `linearQueryScheme_steps_ge_alpha`, `linearQueryScheme_linear_steps_ge_alpha` (`LinearLower.lean`) |
| §3 (lines 824–858) | LCA reduction of general Tree Product (`2k` steps) to ancestor Tree Product (`k` steps) | `lca`, `treeProd_lca_split`, `treeScheme_of_ancScheme`, `treeScheme_of_ancScheme_size` (`TreeBasics.lean`) |
| §3.1 (lines 872–886) | Stage 1 tree binarization (`≤ 2n - 1` vertices) and `WithOne` elimination | `binTree`, `isTree_binTree`, `card_binVert_le`, `isBinary_binTree`, `binTree_anc_and_prod`, `ancScheme_of_binScheme` (`TreeDecomp.lean`); `MonoidPrepProgram.elimWithOne` (`Model.lean`) |
| §3.1 (lines 887–900) | Stage 2 binary-tree balanced cuts and cluster decomposition | `exists_binary_balanced_subtree`, `exists_binary_third_cut`, `TreeClusterDecomp`, `buildClusterDecomp` (`TreeDecomp.lean`) |
| §3.1 (lines 901–974) | Stages 3–4 quotient tree `B_bar`, telescoping, `k`-step ancestor & `2k`-step general `O(k n λ(k, n))` Tree Product schemes | `TreeClusterDecomp.treeProd_contracted_eq`, `TreeClusterDecomp.treeProd_inter_cluster` (`TreeDecomp.lean`); `clusterDecompCombine`, `ancTreeSchemeK`, `ancTreeSchemeK_size_le`, `treeSchemeTwoK`, `treeSchemeTwoK_size_le` (`TreeQueries.lean`) |
| §3.1 (lines 975–980) | 2-step `O(n log n)` and 3-step `O(n log log n)` general Tree Product schemes | `exists_tree_centroid`, `treeProd_centroid_split` (`TreeHLD.lean`); `TreeBoundaryDecomp`, `buildBoundaryDecomp`, `TreeBoundaryDecomp.treeProd_query_split` (`TreeBoundary.lean`); `treeSchemeTwo`, `treeSchemeTwo_size_le`, `treeSchemeThree`, `treeSchemeThree_size_le` (`TreeSchemes.lean`) |
| §3.1 (lines 991–1048) | Preliminary linear-size `O(log n)`-step Tree Product scheme via Heavy-Light Decomposition | `IsHeavyChild`, `heavyHead`, `hldDecomp` (`TreeHLD.lean`); `ancTreeSchemeHLD`, `ancTreeSchemeHLD_size_le`, `treeSchemeHLD`, `treeSchemeHLD_size_le` (`TreeSchemes.lean`) |
| §3.1 (lines 1050–1076) | Optimal linear-size `O(α(n))`-step Tree Product scheme | `ancTreeSchemeLinearAlpha`, `ancTreeSchemeLinearAlpha_size_le`, `treeSchemeLinearAlpha`, `treeSchemeLinearAlpha_size_le` (`TreeQueries.lean`) |
| §1 (lines 296–303) | Tree Product lower bounds via path graphs (`Ω(n λ(k, n))` size; `Ω(α(n))` steps under linear preprocessing) | `isTree_pathGraph`, `linearScheme_of_pathTreeScheme`, `treeQueryScheme_path_size_ge`, `treeQueryScheme_path_linear_steps_ge_alpha` (`TreeQueries.lean`) |
| Joint non-vacuity | Non-degenerate joint witnesses on `n = 8` and a 5-vertex non-binary tree | `linear_product_nonvacuity_witness`, `tree_product_nonvacuity_witness` (`TreeQueries.lean`) |

*Scope note*: The paper's introduction briefly summarizes parallel CREW/CRCW PRAM bounds
(`main.tex`, lines 304–341, explicitly stating *"Since the parallelization is mostly of technical
nature it is not described in the paper"*) and Section 4 poses dynamic-query open problems
(`main.tex`, lines 1078–1107). Every sequential model definition, recurrence, upper bound, lower
bound, remark, and application presented in Sections 1–3 is formalized unconditionally above.

## Formalization Notes

During formalization of `arXiv:2406.06321`, two minor boundary-condition inaccuracies in the source
statement text were identified, verified with formal counterexamples, and replaced with their sharp
integer forms (which support all downstream theorems identically):

1. **Iterated-`λ` stopping threshold for odd levels (`main.tex`, line 523, `arXiv:2406.06321`)**:
   The text states $\lambda(i, x) = \min\{j \mid \lambda^{(j)}(i - 2, x) \le 1\}$ uniformly for all
   $i \ge 2$. While this holds for every even $i = 2m + 2$ (where $A(m + 1, 0) = 1$), for odd
   $i = 2m + 1 \ge 3$ the base value is $B(m, 0) = 2$, so iterating down to $\le 1$ can overshoot by
   $1$ (or fail to match the definition via $B$). Formal counterexamples are proved in
   `Papers.arxiv_2406_06321.lambda_odd_iter_le_one_counterexample` ($i = 3, x = 2$:
   $\lambda^{(j)}(1, 2) = 2 > 1$ for every $j \in \mathbb{N}$, so $\{j \mid \lambda^{(j)}(1, 2) \le 1\}$
   is empty whereas $\lambda(3, 2) = 0$) and
   `Papers.arxiv_2406_06321.lambda_five_iter_le_one_counterexample` ($i = 5, x = 5$:
   $\lambda(5, 5) = 1$ whereas the least $j$ with $\lambda^{(j)}(3, 5) \le 1$ is $2 \ne 1$). The sharp parity-dependent
   characterizations are proved in `Papers.arxiv_2406_06321.lambda_even_le_iff_iterate`
   (threshold $\le 1$) and `Papers.arxiv_2406_06321.lambda_odd_le_iff_iterate` (threshold $\le 2$).

2. **Unrounded `[n/3, 2n/3]` binary-tree single-edge cut (`main.tex`, lines 891–892, `arXiv:2406.06321`)**:
   Stage 2 states that for $k = 2$, a rooted binary tree $B$ on $n$ vertices can be partitioned into
   two connected components of sizes between $n/3$ and $2n/3$ by removing one edge. At $n = 4$, the
   4-vertex rooted binary tree `parentGraph binaryTreeFourPar` (root `0` with single child `1`, and
   `1` with children `2` and `3`, proved a binary tree in `isTree_binaryTreeFour` and
   `isBinary_binaryTreeFour`) has non-root subtree sizes $\{3, 1, 1\}$, none of which lies in
   $[4/3, 8/3]$. This counterexample is formalized in
   `Papers.arxiv_2406_06321.binaryTree_four_no_strict_third_cut`, and the sharp integer bound
   $\lfloor n/3 \rfloor \le c \le \lfloor (2n+1)/3 \rfloor$ (valid for all $n \ge 2$) is proved in
   `Papers.arxiv_2406_06321.exists_binary_third_cut`.
