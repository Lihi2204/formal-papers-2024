# BiSC: An algorithm for discovering generalized permutation patterns (`arXiv:2411.17778v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Henning Ulfarsson, *"BiSC: An algorithm for discovering generalized permutation patterns"* (`arXiv:2411.17778v1`, submitted `2024-11-26`, source file `bisc_subm.tex`, corresponding to `arXiv:2411.17778v1`), together with Lean 4 counterexamples and amended theorems proved under standard Lean axioms inside `namespace Papers.arxiv_2411_17778`.

### 1. Missing `n ≥ m` hypothesis in Theorem `\label{thm:classical}`

- **Source location**: `bisc_subm.tex`, Section 2.1, Theorem `\label{thm:classical}`, lines 487–489 (proof on lines 490–492).
- **Note**: The first sentence (`\bisc(A_{\leq n}, m)` outputs only classical patterns) holds for all $n, m$. However, the second sentence asserts that if $A = \Av(P)$ is defined by classical patterns of length at most $k$, then
  $$A = \Av(\bisc(A_{\leq n}, m)) \quad \text{for any } n, m \geq k.$$
  When $m > n \geq k$, any permutation $w \in A$ with $n < |w| \leq m$ cannot occur in any permutation of $A_{\leq n}$. Hence $\mine(A_{\leq n}, m)$ returns $\sh_w = \emptyset$, and $\gen$ outputs the unshaded classical pattern $(w, \emptyset) \in \bisc(A_{\leq n}, m)$, so $w \notin \Av(\bisc(A_{\leq n}, m))$ even though $w \in A$. (The proof in line 491 appeals to `\label{lemma:steincl}`, which constrains only patterns $q$ with $\sh_q \neq \emptyset$.)
- **Verified counterexamples** ([`BiSC.lean`](Papers/arxiv_2411_17778/BiSC.lean)):
  - `biscOnSet_classical_perm21_counterexample`: for $P = \{21\}$ ($k = 2$) with $n = 2 \geq k$ and $m = 3 \geq k$, the permutation `123` belongs to `Av(21)`, yet `classicalMesh 123 ∈ biscOnSet (Av(21)) 2 3`, so `Av(21) ≠ Av(BiSC(Av(21)_{≤ 2}, 3))`.
  - `biscOnSet_classical_perm231_counterexample`: for $P = \{231\}$ ($k = 3$) with $n = 3 \geq k$ and $m = 4 \geq k$, `1234 ∈ Av(231)` while `classicalMesh 1234 ∈ biscOnSet (Av(231)) 3 4`, so `Av(231) ≠ Av(BiSC(Av(231)_{≤ 3}, 4))`.
- **Verified repairs** ([`BiSC.lean`](Papers/arxiv_2411_17778/BiSC.lean)):
  - `isClassicalMesh_of_mem_biscOnSet_of_classical`: proves the first sentence unconditionally for all $n, m$.
  - `eq_avoidsLe_biscOnSet_of_classical`: proves the bounded equality $A_{\leq n} = \Av(\bisc(A_{\leq n}, m))_{\leq n}$ for all $n$ and all $m \geq k$.
  - `eq_avoidsSet_biscOnSet_of_classical`: proves the global equality $A = \Av(\bisc(A_{\leq n}, m))$ under the sharp assumption $n \geq m \geq k$.
- **Minor proof-text note**: In the proof of Theorem `\label{thm:biscMainThm}` (`bisc_subm.tex`, line 468), `\bisc(A_{\leq n}, m)` is written where `\bisc(A_{\leq N}, m)` is intended.

### 2. Length threshold `n ≥ m + 2` for alternating-subgroup shading output

- **Source location**: `bisc_subm.tex`, Section 2.2, lines 533–534.
- **Note**: The prose states that for the union $A$ of all alternating subgroups, running $\bisc(A_{\leq n}, m)$ for any $n \geq m$ always outputs fully shaded mesh patterns. While `Conjecture \ref{conj:alternating}` (`isMeshBasis_alternatingFinPerms_iff`) itself holds unconditionally, $\bisc(A_{\leq n}, m)$ need not output only fully shaded patterns when $m \leq n < m + 2$, because witnessing every single-box complement $(p, \{0,\dots,|p|\}^2 \setminus \{b\})$ of an odd permutation $p$ of length $m$ inside an even permutation can require length $m + 2$.
- **Verified counterexamples** ([`Subgroups.lean`](Papers/arxiv_2411_17778/Subgroups.lean)):
  - `biscOnSet_alternating_two_two_counterexample`: at $(n, m) = (2, 2)$, `biscOnSet alternatingFinPerms 2 2 = {classicalMesh perm21}`, whose sole output pattern has empty shading.
  - `biscOnSet_alternating_three_two_counterexample`: at $(n, m) = (3, 2)$, `biscOnSet alternatingFinPerms 3 2 = {mkMesh perm21 [(0, 1), (1, 0), (1, 2), (2, 1)]}`, whose sole output pattern has shading size $4 < 9$.
- **Verified repairs** ([`Subgroups.lean`](Papers/arxiv_2411_17778/Subgroups.lean)):
  - `biscOnSet_alternatingFinPerms_eq_filter_fullMesh` and `isFullyShadedMesh_of_mem_biscOnSet_alternatingFinPerms`: prove that for all $n \geq m + 2$, $\bisc(A_{\leq n}, m)$ equals the set of all fully shaded mesh patterns `(p, univ)` over odd permutations $p$ of length at most $m$.

## Source & Attribution

- **Title**: *BiSC: An algorithm for discovering generalized permutation patterns*
- **Author(s)**: Henning Ulfarsson
- **Copyright**: Copyright © 2024 Henning Ulfarsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17778 (`arXiv:2411.17778v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, worked examples, figures, algorithms, lemmas, theorems, and conjectures in Henning Ulfarsson's preprint (`arXiv:2411.17778v1`, submitted `2024-11-26`, compiled source `bisc_subm.tex`, corresponding to `arXiv:2411.17778v1`), in Lean 4 inside `namespace Papers.arxiv_2411_17778`.

All theorems and computable checks are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Two statements in the source manuscript require strengthened length inequalities (`n ≥ m ≥ k` in `\label{thm:classical}`, and `n ≥ m + 2` for alternating-subgroup shading completeness in Section 2.2); exact Lean counterexamples under the original bounds and proofs of the amended statements are documented in `## Formalization Notes`. All four numbered conjectures in Section 2.2, all six known theorems in Table 1, the binary-tree Wilf-equivalence construction, and the regular-expression bijection and OEIS `A034943` enumeration for `1`-quicksortable permutations are proved unconditionally for all permutation lengths.

## Module Map

Root import: `Papers/arxiv_2411_17778.lean` (module `Papers.arxiv_2411_17778`).

| Module | Contents & Key Declarations |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2411_17778/Defs.lean) | Arbitrary-length permutations (`FinPerm`), flattening (`flattenTuple`), classical/mesh/marked-mesh pattern containment (`ContainsClassical`, `ContainsMesh`, `ContainsMarkedMesh`), avoidance sets (`avoidsSet`, `avoidsLe`), minimal mesh bases (`IsMeshBasis`), permutation classes (`IsPermutationClass`), and consequence preorder (`IsMeshConsequence`). |
| [`MeshExamples.lean`](Papers/arxiv_2411_17778/MeshExamples.lean) | Worked Section 1–2 examples (`perm47318265_contains_231_avoids_4321`, `isMeshBasis_av231_4312`, `westMesh3241_example`), Figures 1–2 (`figMineEx_maxShading`, `figForbEx_consequence`), `\eqref{eq:av12}` examples, and sharp length-`8` discovery threshold (`len_ge_eight_of_mem_av12_of_contains_target`, `not_contains_av12Target_of_len_le_seven`). |
| [`BiSC.lean`](Papers/arxiv_2411_17778/BiSC.lean) | Stage 1 (`mineShadings`, `mine`) and Stage 2 (`minForbiddenShadings`, `genForb`), full algorithm (`bisc`, `biscOnSet`), fast `Bool`/`List` engine (`biscPredList`), `\label{lem:R'}` (`exists_mineShading_superset`), `\label{lemma:steincl}` (`notMem_and_mineShadings_eq_singleton_univ_of_classical`), `\label{thm:biscMainThm}` (`subset_avoidsLe_biscOnSet`, `eq_avoidsLe_biscOnSet_of_finite_basis`), and `\label{thm:classical}` (`isClassicalMesh_of_mem_biscOnSet_of_classical`, `eq_avoidsLe_biscOnSet_of_classical`, `eq_avoidsSet_biscOnSet_of_classical`, plus counterexamples at `m > n ≥ k`). |
| [`KnownTheorems.lean`](Papers/arxiv_2411_17778/KnownTheorems.lean) | All six rows of Table 1: smooth (`smoothPatternBasis`, `biscOnSet_smooth_four_four`), forest-like (`IsForestLikePerm`, `isForestLikePerm_iff_avoidsMesh`, `biscOnSet_forestLike_five_four`), Baxter (`isBaxterPerm_iff_avoidsMesh`, `biscOnSet_baxter_five_four`), stack-sortable (`isStackSortable_one_iff_avoidsMesh`, `biscOnSet_stackSortable_three`), West-`2`-stack-sortable (`isStackSortable_two_iff_avoidsMesh`, `biscOnSet_west_five_four`), and simsun (`IsSimsunPerm`, `isSimsunPerm_iff_avoidsMesh`, `biscOnSet_simsun_five_three`). |
| [`Subgroups.lean`](Papers/arxiv_2411_17778/Subgroups.lean) | Dihedral subgroups `dihedralPermSubgroup` (`≃* DihedralGroup n`), basis proof (`\label{conj:dihedral}`: `dihedralFinPerms_eq_avoidsSet`, `isMeshBasis_dihedralForbidden16`, `biscOnSet_dihedralFinPerms_four_four`); alternating subgroups `alternatingFinPerms`, uniqueness of `alternatingFullMeshBasis` (`\label{conj:alternating}`: `isMeshBasis_alternatingFinPerms_iff`, `not_isPermutationClass_alternatingFinPerms`), `BiSC` characterization (`biscOnSet_alternatingFinPerms_eq_filter_fullMesh` for `m + 2 ≤ n`), and `(2, 2)`, `(3, 2)` counterexamples. |
| [`BinaryTreeBijection.lean`](Papers/arxiv_2411_17778/BinaryTreeBijection.lean) | Canonical bijection `avoids231EquivBinaryTree` between `231`-avoiding permutations and `BinaryTree Unit`, subtree embeddings, and Catalan count `card_permsOfLen_avoidsClassical_perm231`. |
| [`BinaryTreeWilf.lean`](Papers/arxiv_2411_17778/BinaryTreeWilf.lean) | Noncontiguous tree minors (`TreeContainsMinor`, `TreeAvoidsMinor`), generating-function proof of Catalan-many Wilf classes (`catalan_tree_wilf_classes`), and Figure 3 (`\label{fig:bintree}`: `treeContainsMinor_combTree6_iff`, `treeContainsMinor_figBinTree_iff`, `card_avoids_231_654321_eq_card_avoids_231_figBinTreeMesh`). |
| [`TableauxHook.lean`](Papers/arxiv_2411_17778/TableauxHook.lean) | RSK diagram (`rskDiagram` via `TauCeti.rsk`), shape avoidance (`AvoidsDiagramShape`), Atkinson's hook-shaped RSK characterization (`isHookShapedRSK_iff_avoids_hookMeshBasis`, `isMeshBasis_hookMeshBasis`), and `BiSC` verification (`biscOnSet_hookShapedRSK_five_four`). |
| [`Tableaux.lean`](Papers/arxiv_2411_17778/Tableaux.lean) | `(3, 2)`-avoiding marked mesh patterns (`tableaux32MMP1`–`4`), nine-pattern expansion (`containsMarkedMesh_tableaux32MMP1_iff`), `25`-pattern `BiSC` verification (`card_biscOnSet_youngShape32_six_five`), and unconditional proof of `\label{conj:tableaux32}` (`avoidsDiagramShape_youngShape32_iff_avoidsMarkedMesh`). |
| [`Quicksort.lean`](Papers/arxiv_2411_17778/Quicksort.lean) | Claesson's single-pass quicksort (`quickPass`, `IsOneQuicksortable`), Hannah's three-pattern basis (`quicksortBasis`, `isOneQuicksortable_iff_avoidsMesh`, `isMeshBasis_quicksortBasis`), and `BiSC` rediscovery (`biscOnSet_oneQuicksortable_five_four`). |
| [`QuicksortRegex.lean`](Papers/arxiv_2411_17778/QuicksortRegex.lean) | Explicit bijection `oneQuicksortableEquivRegex` into `(a + (ab^*)(cc^*))^*` (`quicksortRegex`) and exact OEIS `A034943` enumeration (`oeisA034943`, `card_oneQuicksortable_eq_oeisA034943`). |
| [`RestrictedStack.lean`](Papers/arxiv_2411_17778/RestrictedStack.lean) | `1324`-restricted stack pass (`restrictedStackPass1324`, `IsRestrictedStackSortable1324`), LIFO/descent invariants, unconditional proof of `\label{conj:stack}` (`isRestrictedStackSortable1324_iff_avoidsMesh`), `isMeshBasis_restrictedStackBasis`, and `BiSC` verification at `(6, 5)` (`restrictedStackBasis_subset_biscOnSet_six_five`, `restrictedStackSortableLe_eq_avoidsLe_biscOnSet`). |

## Shared Carriers Reused

- **Permutation patterns & sorting**: `PaperLib.Combinatorics.PermutationPattern.{Defs,SmallPatterns,StackSort,Baxter}` (`PatternPerm`, `List.stackSort`, `Equiv.Perm.IsStackSortable`, `Equiv.Perm.IsBaxterPerm`).
- **Young tableaux & RSK**: `TauCeti.Combinatorics.Young.{RSK,LongestSubsequence}` (`TauCeti.rsk`, `TauCeti.robinsonSchensted`, `TauCeti.rowBump`).
- **Mathlib**: `BinaryTree`, `catalan`, `SimpleGraph.Acyclic`, `alternatingGroup`, `DihedralGroup`, `RegularExpression`.
