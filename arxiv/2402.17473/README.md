# A New Class of Bi-Transversal Matroids (`arXiv:2402.17473`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mahdi Ebrahimi, *A new class of bi-transversal matroids* (`arXiv:2402.17473`, `a-new-class.tex`), built on canonical multigraph (`Graph`, `Graph.Orientation`, `Graph.degree`) and matroid (`Matroid`, `Matroid.transversalMatroid`, `Matroid.IsMatroidRankOn`, `Matroid.IsIso`) representations.

All formalized definitions, theorems, lemmas, and worked examples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *A new class of bi-transversal matroids*
- **Author(s)**: Mahdi Ebrahimi
- **Copyright**: Copyright © 2024 Mahdi Ebrahimi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17473 (`arXiv:2402.17473v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers/arxiv_2402_17473.lean`](Papers/arxiv_2402_17473/): Public umbrella module re-exporting all submodules below.
- [`Defs.lean`](Papers/arxiv_2402_17473/Defs.lean): Transversal and bi-transversal matroids (`IsTransversalMatroid`, `IsBiTransversalMatroid`), ground set `S_G` (`groundSet`), `α`-vectors (`alphaVec`), perfect subsets `S_G(W)` (`perfectSet`, `IsPerfectSubset`), graph labelings and heights (`IsLabeling`, `labelingHeight`, `maxLabelingHeight`), `TM(G)` and `TM(G, W)` (`TM`, `TMDelete`), graphical transversal matroids (`IsGraphicalTransversal`), and orientation outdegree equivalence classes `D^+(G)` (`OutdegreeClass`, `outdegreeTuples`).
- [`IdenticallySelfDual.lean`](Papers/arxiv_2402_17473/IdenticallySelfDual.lean): Theorem 1.1(a) — equivalence of `TM(G).rk` and `maxLabelingHeight G`, submodular rank construction `ofSubmodularRank`, rank `|E(G)|`, and identical self-duality `(TM G)✶ = TM G`.
- [`ContractionAndBiTransversal.lean`](Papers/arxiv_2402_17473/ContractionAndBiTransversal.lean): Lemma 2.1 (`TM G ／ perfectSet G W = M[restrictedEdgeFamily G W]`), Theorem 1.1(b) (`IsBiTransversalMatroid (TM G ＼ X)` for perfect subsets `X`), and bi-transversality of all graphical transversal matroids (`IsGraphicalTransversal.isBiTransversalMatroid`).
- [`BaseCounting.lean`](Papers/arxiv_2402_17473/BaseCounting.lean): Theorem 1.3 — duality preservation of base counts, characterization of bases of `(TMDelete G W)✶` via orientations (`O`-bases), and the exact binomial-sum base-counting formula over `D^+(G[V \ W])` (`TMDelete_ncard_bases_eq` and `TMDelete_ncard_bases_eq_outdegreeClass`).
- [`Examples.lean`](Papers/arxiv_2402_17473/Examples.lean): Figure 1 labelings and `α(X)` example (`labling.pdf`), intended-domain non-vacuity check on a multigraph with loops and parallel edges, Table 1 (`38` outdegree sequences of `K₄`, multiplicities summing to `64`, binomial products `ā` and `ã`), and Example 2.2 (`918` bases for `TM(K₄)` and `36000` bases for `TM(K₆, {v₅, v₆})`).

## Source-to-Lean Correspondence

| Paper item (`a-new-class.tex`) | Lean declaration(s) in `Papers.arxiv_2402_17473` | Module |
|:--- |:--- |:--- |
| §1 Transversal / bi-transversal matroids (L49) | `IsTransversalMatroid`, `IsBiTransversalMatroid` | `Defs.lean` |
| §1 Ground set `S_G`, `α(X)`, perfect subsets `S_G(W)` (L73–80) | `groundSet`, `alphaVec`, `perfectSet`, `IsPerfectSubset` | `Defs.lean` |
| §1 Labelings `φ_α`, height `Hei`, `r_G(X)` (L55–62, L81–82) | `IsLabeling`, `labelingHeight`, `maxLabelingHeight` | `Defs.lean` |
| Figure 1 (§1, L62–80, `labling.pdf`) | `fig1Graph1`, `fig1Phi1`, `fig1Phi1_height`, `fig1X_alphaVec`, `fig1Graph2`, `fig1Phi2`, `fig1Phi2_height` | `Examples.lean` |
| Theorem 1.1(a) (§1–§2, L81–83, L109–135) | `TM_rk_eq_maxLabelingHeight`, `ofSubmodularRank_maxLabelingHeight_eq_TM`, `TM_isTransversalMatroid`, `TM_rank`, `TM_dual_eq_self` | `IdenticallySelfDual.lean` |
| Remark 1.2 (`TM(G)`, `TM(G, W)`, L87–89) | `TM`, `TMDelete` | `Defs.lean` |
| §1 Graphical transversal matroids (L91) | `IsGraphicalTransversal`, `TMDelete_isGraphicalTransversal`, `IsGraphicalTransversal.isBiTransversalMatroid` | `Defs.lean`, `ContractionAndBiTransversal.lean` |
| Lemma 2.1 (§2, L145–161) | `TM_rk_perfectSet`, `TM_contract_perfectSet_rank`, `TM_contract_perfectSet` | `ContractionAndBiTransversal.lean` |
| Theorem 1.1(b) (§1–§2, L84, L136–162) | `TMDelete_isBiTransversal`, `TMDelete_isBiTransversal'` | `ContractionAndBiTransversal.lean` |
| §1 Orientation classes `D^+(G)` (L93–94) | `orientationOutdeg`, `outdegreeRel`, `OutdegreeClass`, `outdegreeTuples` | `Defs.lean` |
| Theorem 1.3 (§1–§2, L96–100, L164–179) | `isBase_TMDelete_dual_iff_exists_orientation`, `TMDelete_ncard_bases_eq_outdegreeClass`, `TMDelete_ncard_bases_eq`, `TMDelete_ncard_bases_eq_induce`, `TM_ncard_bases_eq` | `BaseCounting.lean` |
| Table 1 & Example 2.2 (§2, L185–217) | `table1Rows`, `K4Graph_outdegreeTuples_card`, `table1Rows_sum_card`, `TM_K4Graph_ncard_bases`, `K6Delete_iso_K4`, `TMDelete_K6Graph_ncard_bases` | `Examples.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2402_17473'
lake exe axioms --module 'Papers.arxiv_2402_17473'
```

## Formalization Notes

None.
