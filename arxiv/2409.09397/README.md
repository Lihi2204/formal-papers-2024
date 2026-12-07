# Trees and Near-Linear Stable Sets (`arXiv:2409.09397`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tung Nguyen, Alex Scott, and Paul Seymour, *Trees and near-linear stable sets* (`arXiv:2409.09397`; *Combinatorica*, 2025, DOI [`10.1007/s00493-025-00177-9`](https://doi.org/10.1007/s00493-025-00177-9)).

## Source & Attribution

- **Title**: *Trees and near-linear stable sets*
- **Author(s)**: Tung Nguyen, Alex Scott, Paul Seymour
- **Copyright**: Copyright © 2025 Tung Nguyen, Alex Scott, Paul Seymour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09397 (`arXiv:2409.09397v2`); DOI: https://doi.org/10.1007/s00493-025-00177-9; Combinatorica (Rank #40)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Conjecture Hypotheses

- **Open conjectures as explicit `Prop` hypotheses**:
  - The Gyárfás–Sumner conjecture is modeled as `SimpleGraph.GyarfasSumnerConjecture` (`PaperLib.Combinatorics.HereditaryGraph.ChiBounded`), together with its forest/clique-bound equivalences in `PaperLib.Combinatorics.HereditaryGraph.GyarfasSumner`.
  - The multicolour Gyárfás–Sumner conjecture is modeled as `SimpleGraph.GyarfasSumnerMulticolourConjectureAt` and `SimpleGraph.GyarfasSumnerMulticolourConjecture` (`PaperLib.Combinatorics.HereditaryGraph.GyarfasSumner`).
  - For `\label{ChudSey}` (`paper.tex:879-892`), bullet `(1) → (2)` holds unconditionally for all `t ≥ 1` (`chudSey_forward`). For `t ≤ 2` (`t = 1` unconditionally and `t = 2` due to Chudnovsky–Seymour 2014), `chudSey_of_gyarfasSumner_le_two` establishes the full equivalence assuming `SimpleGraph.GyarfasSumnerConjecture`. For arbitrary `t ≥ 1`, `chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt` proves that the `t`-colour equivalence `ChudSeyAt t` is logically equivalent to `SimpleGraph.GyarfasSumnerMulticolourConjectureAt (t - 1)`, and `chudSey_forall_iff_gyarfasSumnerMulticolourConjecture` proves `(∀ t ≥ 1, ChudSeyAt t) ↔ SimpleGraph.GyarfasSumnerMulticolourConjecture` (see [Formalization Notes](#formalization-notes)).
- **Cardinality / totalization guards & source repairs**:
  - `exists_indepNum_ge_rpow_of_isTree_of_radius_le` takes `2 ≤ Fintype.card V` (matching `d = |G| ≥ 2` in `paper.tex:146, 150`) so `Real.logb 2 |V| > 0` without degenerating under Mathlib's totalizations `Real.logb 2 0 = 0` and `Real.logb 2 1 = 0`.
  - `exists_const_mul_rpow_le_indepNum_of_isAcyclic` and `exists_colorable_and_chromaticNumber_le_of_isAcyclic` include `[Nonempty V]` to avoid `0 ^ 0 = 1` when `ε = 1` and `|V| = 0`, while `exists_indepNum_ge_rpow_of_isAcyclic` states the asymptotic bound without `[Nonempty V]`.
  - `exists_induce_sparse_of_isInducedSubgraphFree` adds `0 < d`, accompanied by the standard-Lean-axioms `d = 0` counterexample `exists_counterexample_lem_key_d_zero` and non-vacuity witness `exists_nonvacuity_lem_key` (see [Formalization Notes](#formalization-notes)).

## Module Structure

All paper-specific declarations live in `namespace Papers.arxiv_2409_09397`, exported by [`Papers/arxiv_2409_09397.lean`](Papers/arxiv_2409_09397/):

- [`GraphLemmas.lean`](Papers/arxiv_2409_09397/GraphLemmas.lean) — Ramsey bound, clique-number sparsification, min-cut local degree halving, Turán quadratic/average/max-degree bounds, and recursive stable-set deletion colorability.
- [`DfsEnumeration.lean`](Papers/arxiv_2409_09397/DfsEnumeration.lean) — Depth-first search enumerations of finite trees and active-path bounds (Section 2).
- [`KeySparsification.lean`](Papers/arxiv_2409_09397/KeySparsification.lean) — Pairwise $y$-sparsity (`IsSparseTo`) and the key sparsification lemmas.
- [`ForestStableSets.lean`](Papers/arxiv_2409_09397/ForestStableSets.lean) — Bounded-degree tree bound (`\label{sparsemainthm}` / `\label{sparsemainthmagain}`), quantitative tree bound, near-linear stable sets and subpolynomial chromatic number for forests, and sharpness for non-acyclic forbidden induced subgraphs.
- [`BroomDegeneracy.lean`](Papers/arxiv_2409_09397/BroomDegeneracy.lean) — Brooms, multibrooms, nonnegative vertex weightings, maximum weighted degree, weighted stable sets via `SimpleGraph.IsSubgraphDegenerate`, and relative degeneracy.
- [`BroomExpansion.lean`](Papers/arxiv_2409_09397/BroomExpansion.lean) — The broom expansion lemma.
- [`MultibroomColoring.lean`](Papers/arxiv_2409_09397/MultibroomColoring.lean) — Weighted linear stable sets (`\label{lpmulti}` / `\label{lpmultiagain}`), unweighted linear stable sets, LP-duality equivalence (`fracmultibrooms_iff_lpmulti`), and bounded fractional chromatic number for multibroom-free graphs.
- [`MulticolourSparsification.lean`](Papers/arxiv_2409_09397/MulticolourSparsification.lean) — Multicolour DFS sparse-pair extraction and vector-degree sparsification.
- [`MulticolourStableSets.lean`](Papers/arxiv_2409_09397/MulticolourStableSets.lean) — Multicolour near-linear stable sets and exact tightness characterization (`multicolour_near_linear_iff_forall_color_exists_forest`).
- [`MulticolourComplete.lean`](Papers/arxiv_2409_09397/MulticolourComplete.lean) — Complete-graph near-linear monochromatic cliques, the multicolour Chudnovsky–Seymour clique-cover theorem, and its exact equivalence with `SimpleGraph.GyarfasSumnerMulticolourConjecture`.

Supporting reusable theory promoted to `PaperLib`:

- [`MultiColoring.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/FractionalColoring/MultiColoring.lean) — `(a, b)`-fractional colorings bridged with `SimpleGraph.MultiColorable` and `SimpleGraph.multiChromaticNumber`, characterization of `SimpleGraph.fractionalChromaticNumber`, and weighted independent-set duality.
- [`ErdosGirthPower.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GirthRamseyTheory/ErdosGirthPower.lean) — Erdős's quantitative high-girth power-law independence theorem and non-acyclic induced-subgraph sharpness bounds.
- [`GyarfasSumner.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HereditaryGraph/GyarfasSumner.lean) — Forest-to-tree induced embeddings, forest reformulations of `GyarfasSumnerConjecture`, monochromatic induced freeness, and `GyarfasSumnerMulticolourConjecture`.
- [`MulticolourSplit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HereditaryGraph/MulticolourSplit.lean) — Bicoloured induced freeness, monochromatic clique covers, multicolour clique/bipartite Ramsey bounds, and the Chudnovsky–Scott–Seymour multicolour $p$-split theorem.

## Correspondence with Source Paper

All line numbers refer to `paper.tex`:

| Paper Location | Label / Claim | Lean Declaration(s) |
| --- | --- | --- |
| Sec. 1 (L109–111) | `\label{GSconj}` (Gyárfás–Sumner conjecture) | `SimpleGraph.GyarfasSumnerConjecture`, `SimpleGraph.gyarfasSumnerConjecture_iff_isAcyclic` |
| Sec. 1 (L119–123) | `\label{mainthm1}` (forest $\alpha(G) \ge |G|^{1-o(1)}$ and $\chi(G) \le O(|G|^{o(1)})$) | `exists_indepNum_ge_rpow_of_isAcyclic`, `exists_const_mul_rpow_le_indepNum_of_isAcyclic`, `exists_colorable_and_chromaticNumber_le_of_isAcyclic` |
| Sec. 1 (L125–132) | Sharpness for non-acyclic graphs | `exists_sharpness_counterexample_of_not_isAcyclic`, `not_nearLinear_indepNum_of_not_isAcyclic`, `not_chromaticNumber_bounded_of_not_isAcyclic` |
| Sec. 1 (L138–142) | `\label{mainthm2}` (quantitative tree bound) | `exists_indepNum_ge_rpow_of_isTree_of_radius_le`, `exists_indepNum_ge_rpow_of_isTree_of_exists_eccent_le` |
| Sec. 1–2 (L147–154, L503–545) | `\label{sparsemainthm}` / `\label{sparsemainthmagain}` (bounded-degree tree bound) | `exists_sparse_indepNum_ge_of_isTree_of_radius_le`, `exists_sparse_indepNum_ge_of_isTree_of_exists_eccent_le` |
| Sec. 1 & 3 (L159–162, L603–609) | Brooms, multibrooms, weightings | `broomGraph`, `HasRootedBroom`, `multibroomGraph`, `IsMultibroom`, `maxWeightedDegree` |
| Sec. 1 (L178–186) | `\label{fracmultibrooms}` (bounded $\chi^*(G)$ for multibrooms) | `exists_fractionalChromaticNumber_le_of_isMultibroom`, `exists_multiColorable_of_isMultibroom`, `exists_hasABFractionalColoring_of_isMultibroom` |
| Sec. 1 (L189–191) | `\label{linmultibrooms}` (linear $\alpha(G) \ge c|G|$ for multibrooms) | `exists_pos_mul_card_le_indepNum_of_isMultibroom` |
| Sec. 2 (L216–221) | `\label{Ramsey}` (Ramsey geometric bound) | `card_le_sum_cliqueNum_pow_of_indepSetFree`, `card_lt_cliqueNum_pow_of_indepSetFree`, `exists_isNIndepSet_of_cliqueNum_le_of_pow_le` |
| Sec. 2 (L223–237) | DFS enumeration & active path | `IsDfsEnumeration`, `exists_isDfsEnumeration`, `activePathVert`, `IsDfsEnumeration.parent_idx_lt_of_eccent_le`, `exists_eccent_le_of_radius_le` |
| Sec. 2 (L255–261) | `\label{lem:sparse}` (clique-number sparsification) | `exists_induce_card_ge_and_degree_lt_real`, `exists_induce_card_ge_and_degree_lt` |
| Sec. 2 (L265–278) | `\label{lem:local}` (min-cut degree halving) | `exists_induce_card_div_and_degree_lt`, `exists_induce_card_div_and_degree_le` |
| Sec. 2 (L288–424) | `\label{lem:key1}` (sparse pair via DFS embedding) | `IsSparseTo`, `exists_sparse_pair_of_isInducedSubgraphFree` |
| Sec. 2 (L429–498) | `\label{lem:key}` (global sparsification) | `exists_induce_sparse_of_isInducedSubgraphFree`, `exists_counterexample_lem_key_d_zero`, `exists_nonvacuity_lem_key` |
| Sec. 3 (L610–623, L768–843) | LP duality & `\label{lpmulti}` / `\label{lpmultiagain}` | `fracmultibrooms_iff_lpmulti`, `exists_weighted_indepSet_of_isMultibroom` |
| Sec. 3 (L625–633) | Degeneracy & relative degeneracy | `SimpleGraph.IsSubgraphDegenerate`, `IsRelDegenerate`, `exists_weighted_indepSet_of_isSubgraphDegenerate`, `isRelDegenerate_isSubgraphDegenerate_induce` |
| Sec. 3 (L640–763) | `\label{lem:broomexp}` (broom expansion) | `exists_rootedBroom_or_relDegenerate` |
| Sec. 4 (L850–856) | `\label{GSmulticolour}` (multicolour Gyárfás–Sumner conjecture) | `SimpleGraph.GyarfasSumnerMulticolourConjecture`, `chudSey_forall_iff_gyarfasSumnerMulticolourConjecture` |
| Sec. 4 (L863–875) | `\label{multicolour}` & tightness | `multicolour_sparse_indepNum_ge`, `multicolour_indepNum_ge_rpow`, `multicolour_indepNum_ge_one_sub_eps`, `multicolour_near_linear_iff_forall_color_exists_forest` |
| Sec. 4 (L879–890) | `\label{ChudSey}` (multicolour clique cover equivalence) | `chudSey_forward`, `chudSey_of_gyarfasSumner_le_two`, `chudSey_of_gyarfasSumnerMulticolourAt`, `chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt` |
| Sec. 4 (L894–904) | `\label{multimulti}` (near-linear monochromatic cliques) | `multimulti_iff`, `nearLinearMonochromaticCliqueProp_forward`, `nearLinearMonochromaticCliqueProp_backward` |

## Formalization Notes

1. **Missing `d > 0` hypothesis in `\label{lem:key}`** (`paper.tex:429–436`, `arXiv:2409.09397`):
   - **Discrepancy**: Unlike `\label{lem:local}` (`d > 0`) and `\label{lem:key1}` (`d ≥ 6 t / y_{q-1}`), the compiled statement of `\label{lem:key}` bounds the maximum degree of `G` by `d` without assuming `d > 0`, while requiring the extracted induced subgraph `G[S]` to have maximum degree strictly less than `y_p d`. At `d = 0` on the `1`-vertex edgeless graph `G = ⊥ : SimpleGraph (Fin 1)` (with `k = r = t = 2`, `T = pathGraph 2`, `y = ![1 / 2, 1 / 12]`), all literal hypotheses hold, yet any `S` satisfying `|S| ≥ (20 q r t k^t)⁻¹ y_{p-1} |V|` is nonempty and has maximum degree `0 ≮ y_p · 0 = 0`.
   - **Counterexample & repair**: `Papers.arxiv_2409_09397.exists_counterexample_lem_key_d_zero` (`KeySparsification.lean`) refutes the literal unguarded `d = 0` statement under standard Lean axioms. `Papers.arxiv_2409_09397.exists_induce_sparse_of_isInducedSubgraphFree` (`KeySparsification.lean`) adds the sharp repair `(hd : 0 < d)` (jointly inhabited in `exists_nonvacuity_lem_key`), and every downstream invocation in `ForestStableSets.lean` and `MulticolourStableSets.lean` satisfies `0 < d`.

2. **`(t - 1)`-colour Gyárfás–Sumner assumption and bullet-direction note in `\label{ChudSey}`** (`paper.tex:879–892`, `arXiv:2409.09397`):
   - **Discrepancy**: Compiled `\label{ChudSey}` (`paper.tex:881`) states that `\label{GSconj}` (the `1`-colour Gyárfás–Sumner conjecture) suffices for the equivalence for every integer `t ≥ 1`. This holds for `t ≤ 2` (`t = 1` unconditionally; `t = 2` by Chudnovsky–Seymour 2014). For general `t ≥ 1` (in particular `t ≥ 3`), the proof via the multicolour `p`-split theorem (`PaperLib.Combinatorics.HereditaryGraph.MulticolourSplit`) needs bounded chromatic number on `(t - 1)`-edge-coloured complement subgraphs `(c.labelGraph r)ᶜ[P r]` and therefore relies on the `(t - 1)`-colour Gyárfás–Sumner conjecture `SimpleGraph.GyarfasSumnerMulticolourConjectureAt (t - 1)`. In addition, `paper.tex:891–892` swaps the bullet order in prose ("deriving the second bullet from the first assumes the Gyárfás–Sumner conjecture"), whereas bullet `(1) → (2)` holds unconditionally and `(2) → (1)` is the conditional implication.
   - **Formalized resolution**: `Papers.arxiv_2409_09397.chudSey_forward` proves `(1) → (2)` unconditionally for all `t ≥ 1`; `Papers.arxiv_2409_09397.chudSey_of_gyarfasSumner_le_two` proves the equivalence for `t ≤ 2` from `SimpleGraph.GyarfasSumnerConjecture`; `Papers.arxiv_2409_09397.chudSey_of_gyarfasSumnerMulticolourAt` proves the equivalence for all `t ≥ 1` from `SimpleGraph.GyarfasSumnerMulticolourConjectureAt (t - 1)`; and `Papers.arxiv_2409_09397.chudSeyAt_iff_gyarfasSumnerMulticolourConjectureAt` and `Papers.arxiv_2409_09397.chudSey_forall_iff_gyarfasSumnerMulticolourConjecture` prove unconditionally under standard Lean axioms that `ChudSeyAt t` is equivalent to `SimpleGraph.GyarfasSumnerMulticolourConjectureAt (t - 1)` for every `t ≥ 1`.
