# Leaky Forcing and Resilience of Cartesian Products of $K_n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Leaky forcing and resilience of
Cartesian products of $K_n$** by Rebekah Herrman and Grace Wisdom (`arXiv:2411.03178v1`, `math.CO`),
strictly inside `namespace Papers.arxiv_2411_03178` and using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Leaky forcing and resilience of Cartesian products of $K_n$*
- **Author(s)**: Rebekah Herrman, Grace Wisdom
- **Copyright**: Copyright © 2024 Rebekah Herrman, Grace Wisdom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.03178 (`arXiv:2411.03178v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, theorem, conjecture/problem, TikZ diagram witness, and refutation in
  `LeakyForcing.tex` (`arXiv:2411.03178v1`) is formalized under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including full Lean 4 proofs
  of the cited product zero-forcing lower bounds from Benson et al. (2018) and Huang–Chang–Yeh
  (2010) on canonical shared carriers.
- Open questions and conjectures from the paper (`CompleteTensorPathNotTwoResilientConjecture`,
  `DirectProductCompleteOneResilientQuestion`, `HypercubeSubdegreeLeakyConjecture`,
  `HypercubeSubdegreeLeakyRevisedQuestion`) are formalized explicitly as `Prop` definitions, with
  unconditional resolutions proved wherever settled.
- Discrepancies in the compiled preprint text (`arXiv:2411.03178v1`) are documented with
  formalized counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [ColumnExtensions.lean](Papers/arxiv_2411_03178/ColumnExtensions.lean): Full-column induced-subgraph isomorphisms
  (`inducePathPrefixIso`, `induceCycleDropLastIso`, `induceCycleInteriorIso`) and column-padding
  $\ell$-leaky forcing upper bounds for $K_n \times P_k$ and $K_n \times C_t$.
- [PathProducts.lean](Papers/arxiv_2411_03178/PathProducts.lean): Alternating $1$-leaky forcing sets
  (`pathCompleteEvenSet`), $4$-phase bidirectional forcing chains, exact $0$- and $1$-leaky
  forcing numbers and $1$-resilience of $K_n \times P_t$ (`3 ≤ n`), the sharp repaired locus
  including `(n, t) = (2, 1)` (`complete_tensor_path_one_resilient_repaired`), and $n = 2$
  counterexamples (`not_isLeakyResilient_one_complete_two_tensor_path`,
  `not_forall_two_le_odd_isLeakyResilient_one_complete_tensor_path`).
- [PathFiguresAndConjecture.lean](Papers/arxiv_2411_03178/PathFiguresAndConjecture.lean): TikZ diagram witnesses
  (`figOneBlueSet`, `figTwoBlueSet`, `figFourBlueSet`), odd-$n$ construction counterexamples at
  $n = 3$ (`subcaseOneTwoK3P6Set`, `subcaseOneTwoK3P4Set`), non-$2$-resilience conjecture
  (`CompleteTensorPathNotTwoResilientConjecture`) and unconditional infinite families for $n = 2, 3$,
  and complete leak analysis of the $K_4 \times P_6$ diagram (`figThreeRedLeaks`,
  `figOneStallLeaks`).
- [CycleProducts.lean](Papers/arxiv_2411_03178/CycleProducts.lean): Exact $0$- and $1$-leaky forcing numbers and
  $1$-resilience of $K_n \times C_t$ (`2 ≤ n`, `3 ≤ t`), boundary sharpness at `n = 1`, and partial
  resolution of $2$-resilience of $K_n \times C_t$ (negative at $K_2 \times C_t$ and
  $K_3 \times C_3$; positive for $K_n \times C_4$ with `3 ≤ n` and $K_4 \times C_3$).
- [CompleteProducts.lean](Papers/arxiv_2411_03178/CompleteProducts.lean): Exact $1$-resilience of $K_n \times K_n$
  (`3 ≤ n`, $Z_{(1)} = n^2 - 4$), the $K_3 \times K_3$ diagram (`figFiveBlueSet`), sharpness at
  $K_2 \times K_2$, strict supermultiplicativity of $Z_{(\ell)}(K_n \times K_n)$, the $(K_2, H)$
  bipartite equality for `1 ≤ ℓ` and failure at `ℓ = 0`, and connected witnesses resolving the
  submultiplicativity problem (`SimpleGraph.pawGraph`).
- [ProductResilienceQuestions.lean](Papers/arxiv_2411_03178/ProductResilienceQuestions.lean): Disproof of universal
  $1$-resilience for $K_3 \mathbin{\square} P_3$ and $K_3 \times \mathrm{paw}$
  (`not_directProductCompleteOneResilientQuestion`,
  `exists_connected_complete_three_tensor_not_isLeakyResilient_one`).
- [HypercubesAndNestedFamilies.lean](Papers/arxiv_2411_03178/HypercubesAndNestedFamilies.lean): Exact Dillman–Kenter
  hypercube evaluations $Z_{(2)}(Q_3) = 6$ and $Z_{(3)}(Q_4) = 10$ refuting the literal
  $2^{d - 2} + 2$ formula (`not_hypercubeSubdegreeLeakyConjecture`), explicit $6$-vertex $3$-leaky
  fort refuting the $Q_5$ $18$-vertex candidate set
  (`not_isLeakyForcingSet_three_figSixHypercubeFiveSet`,
  `not_isLeakyForcingSet_four_figSixHypercubeFiveSet`), and an infinite nested family of minimum
  leaky forcing sets (`exists_infinite_family_strict_nested_minimum_leakyForcingSets`).
- [QuestionsAndHypercubes.lean](Papers/arxiv_2411_03178/QuestionsAndHypercubes.lean): Compatibility umbrella re-exporting
  `ProductResilienceQuestions` and `HypercubesAndNestedFamilies`.
- Shared reusable library prerequisites live in
  [Resilience.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/LeakyForcing/Resilience.lean) and
  [DirectProduct.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/LeakyForcing/DirectProduct.lean).

## Formalization Notes

This document records compiled mathematical statements and proofs in Rebekah Herrman and Grace
Wisdom, *Leaky forcing and resilience of Cartesian products of $K_n$* (`arXiv:2411.03178v1`,
`LeakyForcing.tex`) that fail under the paper's standing
assumptions, together with the formalized counterexamples and sharp repairs in
`Papers/arxiv_2411_03178/`.

1. **Odd-$t$ locus of Theorem 2.1 (`LeakyForcing.tex`, lines 162–169)**:
   - *Compiled claim*: The odd-$t$ branch asserts that $K_n \times P_t$ is $1$-resilient with
     $Z_{(1)}(K_n \times P_t) = Z_{(0)}(K_n \times P_t) = (n - 2)t + 2$ for all $n \ge 2$ and odd
     $t$.
   - *Counterexample*: When $n = 2$ and $t \ge 2$ (and in particular odd $t \ge 3$),
     $K_2 \times P_t \cong P_t \sqcup P_t$ is a disjoint union of two nontrivial paths, so
     $Z_{(0)}(K_2 \times P_t) = 2$ whereas $Z_{(1)}(K_2 \times P_t) = 4$ (verified in
     `not_isLeakyResilient_one_complete_two_tensor_path`,
     `counterexample_complete_two_tensor_path_three`, and
     `not_forall_two_le_odd_isLeakyResilient_one_complete_tensor_path` in `PathProducts.lean`).
   - *Sharp repair*: Proved in `complete_tensor_path_one_resilient_repaired` (`PathProducts.lean`):
     for $n \ge 3$ and every $t \ge 1$ (or $(n, t) = (2, 1)$), $K_n \times P_t$ is $1$-resilient
     with $Z_{(1)} = (n - 2)t$ (even $t$) and $Z_{(1)} = (n - 2)t + 2$ (odd $t$).

2. **Subcase 1.1 and Subcase 1.2 column constructions (`LeakyForcing.tex`, lines 187, 336–348)**:
   - *Compiled claim*: For even $t$ and $n \ge 3$, Subcase 1.1 (even $n$, line 187) and Subcase 1.2
     (odd $n$, line 338) define initial sets intended to have $(n - 2)$ vertices per column.
     First, the literal union indices lack lower/upper bounds (in Subcase 1.1 overlapping at
     $t = 2$ and allowing $k = 0$ or columns past $t$; in Subcase 1.2 missing $1 < i < t$ bounds
     so $i = 2k + 1$, $i = 4k$, and $i = 4k + 2$ overlap columns $1$, $t$, and $2$). Second, even
     under the intended disjoint column assignment for odd $n \ge 3$ ($n - 2$ vertices in column
     $3$, namely rows $\{2, \dots, n - 1\}$ in $1$-based indexing), at $n = 3$ column $3$ omits
     row $1 = n - 2$ (`(1, 3)` in $1$-based `(row, col)`), contradicting Proof Subcase 1.2.1
     (line 344, which invokes `(n - 2, 3)` to force `(n - 1, 4)`, alongside the typo `"forces
     (t, 2)"`).
   - *Counterexample*: The disjoint Subcase 1.2 set `subcaseOneTwoK3P6Set` of cardinality $6$ on
     $K_3 \times P_6$ fails even zero forcing, stalling at $8$ colored vertices
     (`not_isZeroForcingSet_subcaseOneTwoK3P6Set`); on $K_3 \times P_4$, `subcaseOneTwoK3P4Set`
     (cardinality $4$) is a zero forcing set yet fails $1$-leaky forcing at leak `(0, 3)`
     (`isZeroForcingSet_subcaseOneTwoK3P4Set`, `not_isLeakyForcingSet_one_subcaseOneTwoK3P4Set`, in
     `PathFiguresAndConjecture.lean`).
   - *Sharp repair*: The uniform alternating set `pathCompleteEvenSet n t` in `PathProducts.lean`
     is a $1$-leaky forcing set of size $(n - 2)t$ for all $n \ge 3$ (both even and odd $n$) and
     even $t \ge 2$.

3. **Figure 3 $K_4 \times P_6$ leak diagram (`LeakyForcing.tex`, lines 540–682)**:
   - *Compiled claim*: Figure 3 shades the two red leaky vertices `(1, 0)` and `(2, 5)`
     (`figThreeRedLeaks` in $0$-based `(y, x)` coordinates) inside the $12$-vertex set
     `figOneBlueSet`, and the text (line 540) states that only two vertices (written `(2, 1)` and
     `(5, 4)` in $1$-based `(col, row)` rather than `(row, col)`) are infected in round $1$ and
     that *"No more vertices can be infected after this."*
   - *Counterexample / Clarification*: With `figThreeRedLeaks = {(1, 0), (2, 5)}`, round $1$
     indeed forces only `{(3, 1), (0, 4)}` (`(3, 1)` in column $1$ and `(0, 4)` in column $4$,
     leaving columns $0, 2, 3, 5$ as well as `(0, 1)` and `(3, 4)` unforced in round $1$;
     `leakyForcingStep_figThreeRedLeaks_figOneBlueSet`). However, subsequent rounds from `(3, 1)`
     and `(0, 4)` continue across the product and eventually color all $24$ vertices
     (`leakyForcingClosure_figThreeRedLeaks_figOneBlueSet`). By contrast, placing the two leaks
     at `figOneStallLeaks = {(0, 0), (3, 5)}` stalls `figOneBlueSet` immediately
     (`not_isLeakyForcingSet_two_figOneBlueSet`, in `PathFiguresAndConjecture.lean`).

4. **Theorem 2.5 proof typo and $(K_2, H)$ bipartite submultiplicativity remark (`LeakyForcing.tex`, lines 1008 and 1069)**:
   - *Compiled text*:
     1. In the proof of $Z_{(1)}(K_n \times K_n) = n^2 - 4$ for $n = 3$ (line 1008), the second
        occurrence of `"if only $(2,1)$ is infected in the first application of the color change rule,
        then $(3,3)$ has the leak"` repeats `$(2, 1)$` where `$(2, 3)$` was intended, as confirmed
        by the immediately following sentence `"$(1,1)$ can then infect $(2,3)$"`.
     2. Following Question 2.6 (line 1069), the discussion states that when $G = K_2$ and $H$ is
        bipartite, $G \times H \cong H \sqcup H$ *"clearly satisfies the inequality"*
        $Z_{(\ell)}(G \times H) \le Z_{(\ell)}(G) Z_{(\ell)}(H)$.
   - *Counterexample and sharp range*: While the inequality holds with equality for every
     $\ell \ge 1$ (`leakyForcingNumber_top_fin_two_tensorProd_eq_mul_of_isBipartite`, because
     $Z_{(\ell)}(K_2) = 2$ and $Z_{(\ell)}(H \sqcup H) = 2 Z_{(\ell)}(H)$), at $\ell = 0$ one has
     $Z_{(0)}(K_2) = 1$ while $Z_{(0)}(K_2 \times H) = 2 Z_{(0)}(H) > Z_{(0)}(H)$ for every finite
     nonempty bipartite graph $H$ (`mul_zeroForcingNumber_lt_top_fin_two_tensorProd_of_isBipartite`,
     explicitly instantiated at $H = P_2$ in
     `not_leakyForcingNumber_top_fin_two_tensorProd_path_two_le_mul_zero`, in `CompleteProducts.lean`).

5. **Hypercube subdegree leaky forcing formula (`LeakyForcing.tex`, lines 1087–1090)**:
   - *Compiled claim*: The text writes that Dillman–Kenter's values $Z_{(2)}(Q_3) = 6$ and
     $Z_{(3)}(Q_4) = 10$ *"are equal to $2^{d-2}+2$"* and asks whether $Z_{(d - 1)}(Q_d) = 2^{d - 2} + 2$
     for all $d \ge 3$ (`HypercubeSubdegreeLeakyConjecture`).
   - *Counterexample and repair*: At $d = 3$ and $d = 4$, $2^{d - 2} + 2$ evaluates to $4$ and $6$
     respectively, whereas $2^{d - 1} + 2$ equals $6$ and $10$. Formal verification gives
     $Z_{(2)}(Q_3) = 6$ (`leakyForcingNumber_two_hypercubeGraph_three`, disproving the literal
     $2^{d - 2} + 2$ question in `not_hypercubeSubdegreeLeakyConjecture`) and
     $Z_{(3)}(Q_4) = 10$ (`leakyForcingNumber_three_hypercubeGraph_four` in
     `QuestionsAndHypercubes.lean`), matching the revised formula
     `HypercubeSubdegreeLeakyRevisedQuestion` ($Z_{(d - 1)}(Q_d) = 2^{d - 1} + 2$).

6. **Figure 6 $18$-vertex candidate set on $Q_5$ (`LeakyForcing.tex`, lines 1092, 1097–1270)**:
   - *Compiled claim*: The authors note explicitly that the $18$-vertex blue subset of $Q_5$ in
     Figure 6 (`figSixHypercubeFiveSet`) *"appears to be $4$-leaky forcing, however a formal proof
     or exhaustive computer search is still needed to verify this"*. Additionally, in the literal
     TikZ figure source (lines 1157–1207), the vertical positions of `(W, X)` and `(AE, AF)` are
     inverted relative to `(G, H)` and `(O, P)` (`W = (3, -2)` and `AE = (8, -2)` are drawn at
     the geometric top-right-back corners `11101` and `11111` in `(y, x, z, b₃, b₄)` order), so
     the four vertical edges `G--W`, `H--X`, `O--AE`, `P--AF` (lines 1196–1197, 1206–1207) cross
     relative to the $Q_5$ hypercube geometry (`G--X`, `H--W`, `O--AF`, `P--AE`) and turn the
     literal TikZ edge list into a non-$Q_5$ $5$-regular graph containing $5$-cycles.
   - *Refutation*: `figSixHypercubeFiveSet` faithfully matches the $18$ geometric $Q_5$ blue
     vertices (`SimpleGraph.hypercubeGraph 5`, with `W = (3, -2) ↦ 11101` and
     `AE = (8, -2) ↦ 11111`) in Figure 6, and is neither $3$-leaky forcing nor $4$-leaky forcing:
     the explicit $6$-vertex set `figSixFortSixFinset` has leaky fort boundary
     `{00000, 10010, 11000}` of size $3$ and is disjoint from `figSixHypercubeFiveSet`, proving
     `not_isLeakyForcingSet_three_figSixHypercubeFiveSet` and
     `not_isLeakyForcingSet_four_figSixHypercubeFiveSet` in `HypercubesAndNestedFamilies.lean`.
     (The alphabetical/inter-cube-edge $Q_5$ mapping placing `W` and `AE` at `01101` and `01111`
     likewise fails $3$- and $4$-leaky forcing on $Q_5$, and even on the literal TikZ edge graph
     with those four swapped vertical edges, the $18$ blue vertices remain non-$3$-leaky forcing
     via the $8$-vertex fort `{K, P, Q, U, X, Y, AC, AF}` with boundary `{A, C, E}`.)
