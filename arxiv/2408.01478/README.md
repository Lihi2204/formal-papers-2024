# Formalization of `arXiv:2408.01478v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A very short proof of Sidorenko's inequality for counts of homomorphism
between graphs* by Lukas Lüchtrath and Christian Mönch. All declarations reside in
`namespace Papers.arxiv_2408_01478` and are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A very short proof of Sidorenko's inequality for counts of homomorphism between graphs*
- **Author(s)**: Lukas Lüchtrath, Christian Mönch
- **Copyright**: Copyright © 2025 Lukas Lüchtrath, Christian Mönch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01478 (`arXiv:2408.01478v2`, compiled source
  `sidosimplev2.tex`); DOI:
  https://doi.org/10.1017/S000497272500019X; Cambridge University Press Mathematics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope

Every formalizable mathematical definition, lemma, theorem, corollary, and proof in the compiled
source `sidosimplev2.tex` (`arXiv:2408.01478v2`) is formalized on
canonical `Mathlib` `SimpleGraph` and `Matrix` types together with reusable tree, caterpillar, and
leaf-gluing infrastructure from `PaperLib`:

- **Homomorphism counts and preorder (`sidosimplev2.tex:122,131`)**: `HomLe` (`≼`),
  universe-independence of the finite target graph, preorder properties, edge-deletion monotonicity,
  and closed-form counts for stars (`natCard_hom_starGraph`), double stars
  (`natCard_hom_doubleStar`), and path graphs (`natCard_hom_pathGraph`).
- **Theorem 1 (`thm:sidoalt`, `sidosimplev2.tex:123-128,146-181`)**: both the Hölder-based proof
  (`holder_leaf_step`, `leaf_push_bound`, `regroup_hom_le_max`) and the alternative weighted
  AM-GM proof (`amgm_leaf_step`, `leaf_push_bound_of_amgm`, `regroup_hom_le_max_of_amgm`),
  leaf-count maximum monotonicity (`maxHomOfLeaves_le_succ`, `eq:Cor28`), tree inequality
  (`sidorenko_tree`, `eq:targetineq`), and connected-graph inequality (`sidorenko_connected`,
  `sidorenko_homLe`).
- **Hoffman's matrix inequality (`sidosimplev2.tex:132-135`)**: deduced from Theorem 1 via
  symmetric bipartite blowups (`symmBlowupGraph`), rational scaling (`hoffman_rat`), and real
  approximation (`hoffman_matrix_ineq`, `hoffman_matrix_ineq_pos`).
- **Corollary 2 and total order on `\mathcal{T}(k, k - 1)` (`cor:thm1.2`,
  `sidosimplev2.tex:183-204`)**: convexity and symmetry of `doubleStarMoment` (`\phi`), total
  order (`treesWithLeaves_pred_total`) and extrema (`treesWithLeaves_pred_min_odd`,
  `treesWithLeaves_pred_min_even`, `treesWithLeaves_pred_max`) on `(k - 1)`-leaf trees, and
  `corollary_two` / `corollary_two_eq_two` (with `corollary_two_nonvacuous`).

As documented in [Formalization Notes](#formalization-notes), the statement of Corollary 2 in `sidosimplev2.tex:183-188`
omits the hypothesis that `T` is not isomorphic to `S_k` when `k ≥ 3` (where `T_{k-1,1}` is
obtained by attaching a single leaf to a leaf of `S_{k-1}`, requiring `k ≥ 2`). `corollary_two`
explicitly includes the non-star hypothesis for `k ≥ 3`, `corollary_two_eq_two` covers `k = 2`
unconditionally, and `counterexample_cor2_k3` and `counterexample_cor2_general` verify that
`S_k ≼ T_{k-1,1}` fails on `H = S_2` for every `k ≥ 3`.

Literature references to earlier proofs (`Sidorenko 1994`, `Csikvári–Lin 2014`,
`Levin–Peres 2017`) and downstream applications (`[PSW16]`, `[Kurau22]`) are historical context
in the paper's introduction and are not independent claims of the source.

## Module Map

| Module | Key Declarations | Source Correspondence (`sidosimplev2.tex`) |
| :--- | :--- | :--- |
| `Papers/arxiv-2408.01478.lean` | Public re-export of all modules | Entire paper |
| `Papers/arxiv-2408.01478/HomCount.lean` | `HomLe`, `natCard_hom_starGraph`, `natCard_hom_doubleStar`, `natCard_hom_pathGraph`, `baseTree`, `regroupLeaves`, `natCard_hom_eq_sum_baseTree`, `natCard_hom_regroupLeaves_eq_sum_baseTree`, `exists_skeleton_two_leaves` | Lines 122, 131, 147, 155–180 (`eq:shortcut`, `eq:forkoff`) |
| `Papers/arxiv-2408.01478/Sidorenko.lean` | `holder_leaf_step`, `amgm_leaf_step`, `leaf_push_bound`, `leaf_push_bound_of_amgm`, `treesWithLeaves`, `maxHomOfLeaves_le_succ`, `sidorenko_tree`, `sidorenko_connected`, `sidorenko_homLe`, `exists_doubleStar_hom_le`, `hoffman_matrix_ineq`, `hoffman_matrix_ineq_pos` | Lines 123–128 (`thm:sidoalt`), 132–135 (Hoffman), 147–179 (`eq:targetineq`, `eq:Cor28`, `eq:finaleq`), 205–212 (AM-GM proof) |
| `Papers/arxiv-2408.01478/DoubleStarOrder.lean` | `doubleStarMoment`, `doubleStarMoment_one_sub`, `convexOn_doubleStarMoment`, `monotoneOn_doubleStarMoment`, `doubleStar_homLe_iff_max_le`, `treesWithLeaves_pred_total`, `treesWithLeaves_pred_min_odd`, `treesWithLeaves_pred_min_even`, `treesWithLeaves_pred_max`, `starGraph_adjoinLeaf_iso_doubleStar`, `corollary_two`, `corollary_two_eq_two`, `corollary_two_nonvacuous`, `counterexample_cor2_k3`, `counterexample_cor2_general` | Lines 183–204 (`cor:thm1.2` and proof) |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2408_01478'
```

## Formalization Notes

This file records mathematical statement discrepancies identified while formalizing
`sidosimplev2.tex` (`arXiv:2408.01478v2`, *A very short proof of
Sidorenko's inequality for counts of homomorphism between graphs*, Lukas Lüchtrath and Christian
Mönch).

### 1. Non-Star Hypothesis and Size Bound in Corollary 2 (`cor:thm1.2`)

- **Compiled location**: `sidosimplev2.tex:183-188` (`Corollary 2`,
  `cor:thm1.2`).
- **Source statement**: *"Let $T$ denote any $k$-edge tree, $S_k$ the star graph with $k$ edges
  and $T_{k-1,1}$ any tree obtained by attaching a single leaf to a leaf of $S_{k-1}$. Then
  $T \preceq T_{k-1,1} \preceq S_k$."*
- **Discrepancy**:
  1. For $k \ge 3$, the statement omits the hypothesis that $T$ is not isomorphic to the $k$-edge
     star graph $S_k$. Because $T_{k-1,1} \cong$ `doubleStar (k - 2) 1` lies in
     $\mathcal{T}(k, k - 1)$ and has $k - 1 < k$ leaves, the inequality $T \preceq T_{k-1,1}$
     fails whenever $T \cong S_k$.
  2. Implicitly, $S_{k-1}$ possesses a leaf only when $k \ge 2$ (for $k = 1$, $S_0$ has a single
     vertex and no leaves; for $k = 2$, $S_1$ has two leaves and attaching a leaf to either
     produces $T_{1,1} \cong S_2$, so $T \preceq T_{1,1} \preceq S_2$ holds for every $2$-edge
     tree).
- **Verified counterexample (`DoubleStarOrder.lean`)**:
  Taking $T = S_k$ (`starGraph (0 : Fin (k + 1))`), $T_{k-1,1} =$ `(starGraph r₀).adjoinLeaf u`
  (for a leaf $u$ of $S_{k-1}$), and target graph $H = S_2$ (`starGraph (0 : Fin 3)`), we have
  $$
  \sharp\mathrm{hom}(S_k, S_2) = 2^k + 2, \qquad
  \sharp\mathrm{hom}(T_{k-1,1}, S_2) = 2^{k-1} + 4.
  $$
  For every $k \ge 3$, $2^k + 2 > 2^{k-1} + 4$ (in particular, $10 > 8$ at $k = 3$), witnessing
  $\neg (S_k \preceq T_{k-1,1})$ under all standing assumptions of the paper:
  - `Papers.arxiv_2408_01478.counterexample_cor2_k3` (explicit $k = 3$ witness with
    homomorphism counts $10$ and $8$)
  - `Papers.arxiv_2408_01478.counterexample_cor2_general` (all $k \ge 3$).
- **Repaired formalization (`DoubleStarOrder.lean`)**:
  - `Papers.arxiv_2408_01478.corollary_two`: proves $T \preceq T_{k-1,1} \preceq S_k$ for all
    $k \ge 3$ and every $k$-edge tree $T$ satisfying
    `¬ Nonempty (T ≃g starGraph (0 : Fin (k + 1)))`.
  - `Papers.arxiv_2408_01478.corollary_two_eq_two`: proves the boundary case $k = 2$ for every
    $2$-edge tree $T$.
