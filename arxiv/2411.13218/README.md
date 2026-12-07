# On Minimal and Minimum Cylindrical Algebraic Decompositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of:

> **Lucas Michel, Pierre Mathonet, and Naïm Zénaïdi**,
> *On Minimal and Minimum Cylindrical Algebraic Decompositions*,
> `arXiv:2411.13218`, ISSAC 2024 (DOI `10.1145/3666000.3669704`).

All compiled definitions, remarks, propositions, corollaries, theorems, Algorithm 1 (`Minimal`),
and explicit geometric examples (`S`, `𝕋`, `𝕋_n`, `𝒰`, `ℬ`) from
`main.tex` are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2411_13218`.

## Upstream Libraries Reused

- **`Mathlib`**: real analysis, connectedness, topology (`frontier`, `closure`, `IsClosed`,
  `Bornology.IsBounded`), `MvPolynomial`, finite sets, and `PartialOrder`.
- **`TauCeti`**: `TauCeti.IsSemialgebraic`, `TauCeti.IsCAD`,
  `TauCeti.exists_isCAD_signInvariant`, `TauCeti.isCAD_restrictCells`, and polynomial
  semialgebraicity lemmas (`TauCeti.Geometry.RealAlgebraic.*`).
- **`Cslib`**: `Relation.Confluent`, `Relation.LocallyConfluent`, `Relation.Normal`,
  `Relation.Terminating`, `Relation.Join`, and Newman's lemma
  `Relation.LocallyConfluent.terminating_toConfluent` (`Cslib.Foundations.Relation.*`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2411_13218.lean` | Root module re-exporting all 13 submodules |
| `Papers/arxiv_2411_13218/Defs.lean` | Snoc-coordinate CADs (`IsCAD`, `CAD`), `AdaptedCAD`, coarsening `PartialOrder`, `IsMinimalCAD`, `IsMinimumCAD`, Collins's theorem (`exists_common_adaptedCAD`) |
| `Papers/arxiv_2411_13218/Minimal.lean` | Existence of minimal CADs, uniqueness iff minimum, topological boundary characterization of minimal stacks, equality of stacks on overlapping cells |
| `Papers/arxiv_2411_13218/Minimum.lean` | Existence and uniqueness of minimum adapted CADs in dimensions `1` and `2`, 1D boundary characterization |
| `Papers/arxiv_2411_13218/Tree.lean` | `CADTree`, `AdaptedCAD.tree`, `psiMap`, `IsTreeRedRule`, `CADTree.reduce`, `CADRedRule`, `CADRed`, termination (`cadRed_terminating`) |
| `Papers/arxiv_2411_13218/Restrict.lean` | Cell-restriction (`CAD.restrict`, `liftRestrict`) and section-insertion (`insertFun`) lifting lemmas |
| `Papers/arxiv_2411_13218/Reduction.lean` | Order-reduction equivalence (`reflTransGen_cadRed_iff_le`), Algorithm 1 (`minimalAlgo`), Newman's lemma application, minimum iff confluence |
| `Papers/arxiv_2411_13218/ExplicitHelpers.lean` | Semialgebraicity, discontinuity, and tree-shape helpers for explicit examples |
| `Papers/arxiv_2411_13218/Trousers.lean` | Trousers `𝕋 ⊆ ℝ³` and higher-dimensional cylinders `𝕋_n ⊆ ℝⁿ` (`n ≥ 3`), two distinct minimal CADs, non-existence of minimum CAD, non-confluence |
| `Papers/arxiv_2411_13218/CutBase.lean` | Shared 1D cut CADs (`cutM11CAD`, `cutM101CAD`), leaf-count identities, and small CAD tree lemmas |
| `Papers/arxiv_2411_13218/DiskExample.lean` | Closed unit disk `S ⊆ ℝ²`, minimum CAD `𝒞` (`diskCAD`), refined CAD `𝒞'` (`diskCAD'`), reduction `Φ₄ : 𝒞' → 𝒞`, 1D minimum CAD witness |
| `Papers/arxiv_2411_13218/DiskHasse.lean` | Refined unit-disk CAD `𝒞''` (`diskCAD''`), classification of `Red(Tree(𝒞''))`, and Hasse-diagram reduction `Φ₄₆ : 𝒞'' → Φ₄₆(𝒞'')` |
| `Papers/arxiv_2411_13218/ClosedUnbounded.lean` | Closed unbounded counterexample `𝒰 ⊆ ℝ³` (and `n ≥ 3` cylinder extensions) with two distinct minimal CADs and no minimum CAD |
| `Papers/arxiv_2411_13218/ClosedBounded.lean` | Closed bounded counterexample `ℬ ⊆ ℝ³` (and `n ≥ 3` cylinder extensions) with two distinct minimal CADs and no minimum CAD |

## Paper-to-Lean Correspondence

All declarations below live in namespace `Papers.arxiv_2411_13218`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 2.1 (`\ref{def:cad}`, `main.tex:262`) | `IsCAD`, `CAD`, `CAD.project`, `CAD.stackCount`, `CAD.stackFun`, `CAD.stackCell` | `Defs.lean` |
| Definition 2.2 (`main.tex:292`) | `CAD.IsAdapted`, `AdaptedCAD` | `Defs.lean` |
| Remark 2.3 (`\ref{rem:Collins}`, `main.tex:296`) | `exists_common_adaptedCAD`, `exists_adaptedCAD`, `exists_common_refinement` | `Defs.lean` |
| Definition 2.4 (`\ref{def:order}`, `main.tex:301`) | `CAD.Refines`, `PartialOrder (CAD n)`, `PartialOrder (AdaptedCAD S)` | `Defs.lean` |
| Definition 2.5 (`main.tex:306`) | `IsMinimalCAD`, `IsMinimumCAD` | `Defs.lean` |
| Proposition 3.1 (`\ref{prop:existMin}`, `main.tex:318`) | `exists_minimalCAD_le` | `Minimal.lean` |
| Proposition 3.3 (`\ref{prop:uniqueMin}`, `main.tex:331`) | `existsUnique_minimalCAD_iff_exists_minimumCAD` | `Minimal.lean` |
| Proposition 3.4 (`\ref{rem:top-caract}`, `main.tex:341`) | `frontier_fiber_subset_stackFun_range`, `frontier_fiber_eq_stackFun_range_of_minimal` | `Minimal.lean` |
| Corollary 3.5 (`\ref{prop:outil}`, `main.tex:358`) | `stackCount_eq_of_minimal_inter_nonempty`, `stackFun_eq_of_minimal_inter_nonempty` | `Minimal.lean` |
| Theorem 4.1 (`\ref{thrm:existenceMinimum}`, `main.tex:367`) | `exists_minimumCAD_dim1`, `exists_minimumCAD_dim2`, `exists_minimumCAD_of_one_or_two` | `Minimum.lean` |
| Remark 4.2 (`main.tex:409`) | `frontier_eq_sections_of_minimumCAD_dim1`, `exists_minimumCAD_unitInterval1D` | `Minimum.lean`, `DiskExample.lean` |
| Definition 4.3 (`main.tex:416`, `𝕋`) | `trousers`, `isSemialgebraic_trousers` | `Trousers.lean` |
| Proposition 4.4 (`\ref{ex:trousers1}`, `main.tex:434`) | `trousersCAD₁`, `trousersCAD₂`, `isMinimalCAD_trousersCAD₁`, `isMinimalCAD_trousersCAD₂`, `trousersCAD₁_ne_trousersCAD₂`, `not_exists_minimumCAD_trousers` | `Trousers.lean` |
| Corollary 4.6 (`main.tex:476`, `𝕋_n`) | `trousersN`, `isSemialgebraic_trousersN`, `isMinimalCAD_trivialCylinder`, `not_exists_minimumCAD_preimage_projFirst`, `not_exists_minimumCAD_trousersN` | `Trousers.lean` |
| Example 4.8 (`main.tex:495`, closed unbounded `𝒰`) | `closedTrousers`, `isSemialgebraic_closedTrousers`, `isClosed_closedTrousers`, `not_isBounded_closedTrousers`, `closedTrousersCAD₁`, `closedTrousersCAD₂`, `isMinimalCAD_closedTrousersCAD₁`, `isMinimalCAD_closedTrousersCAD₂`, `not_exists_minimumCAD_closedTrousers`, `not_exists_minimumCAD_closedTrousersN` | `ClosedUnbounded.lean` |
| Example 4.8 (`main.tex:495`, closed bounded `ℬ`) | `boxHorn`, `isSemialgebraic_boxHorn`, `isClosed_boxHorn`, `isBounded_boxHorn`, `boxHornCAD₁`, `boxHornCAD₂`, `isMinimalCAD_boxHornCAD₁`, `isMinimalCAD_boxHornCAD₂`, `boxHornCAD₁_ne_boxHornCAD₂`, `not_exists_minimumCAD_boxHorn`, `not_exists_minimumCAD_boxHornN` | `ClosedBounded.lean` |
| Definition 5.1 (`\ref{def:CADTREE}`, `main.tex:523`) | `CADTree`, `CADTree.subtree?`, `CADTree.memNodes`, `CADTree.leaves` | `Tree.lean` |
| Definition 5.3 (`\ref{def:treeCAD}`, `main.tex:539`) | `AdaptedCAD.tree`, `CAD.cellAt`, `AdaptedCAD.mem_tree_leaves_iff` | `Tree.lean` |
| Example 5.4 (`\ref{ex:diskMotiv}`, `main.tex:543`) | `unitDisk`, `isSemialgebraic_unitDisk`, `diskCAD`, `diskCAD'`, `isMinimumCAD_diskCAD` | `DiskExample.lean` |
| Definition 5.5 (`\ref{def:auxpsi}`, `main.tex:572`) | `prefixMap`, `psiMap`, `psiMap_eq_piecewise` | `Tree.lean` |
| Definition 5.6 (`\ref{def:CADtreeRed}`, `main.tex:584`) | `IsTreeRedRule`, `CADTree.reduce`, `CADTree.memNodes_reduce_iff` | `Tree.lean` |
| Definition 5.7 (`\ref{def:CADRed}`, `main.tex:594`) | `mergedCellsOfRule`, `CADRedRule`, `CADRed`, `cadRed_terminating` | `Tree.lean` |
| Example 5.8 (`main.tex:603`) | `isTreeRedRule_diskCAD'_iff`, `cadRedRule_diskCAD'_diskCAD` | `DiskExample.lean` |
| Theorem 5.9 (`\ref{prop:lien-red-ordre}`, `main.tex:610`) | `reflTransGen_cadRed_iff_le` | `Reduction.lean` |
| Example 5.10 (`\ref{ex:hasseDisk}`, `main.tex:634`) | `diskCAD''`, `diskCAD''_red`, `isTreeRedRule_diskCAD''_iff`, `cadRedRule_diskCAD''_46` | `DiskHasse.lean` |
| Algorithm 1 (`\ref{algo:Min}`, `main.tex:647`) | `minimalAlgo`, `minimalAlgo_reflTransGen`, `minimalAlgo_le`, `minimalAlgo_isMinimal`, `minimalAlgo_eq_self_of_isMinimal` | `Reduction.lean` |
| Example 5.11 (`\ref{ex:trousers2}`, `main.tex:665`) | `isTreeRedRule_trousersCAD₁_iff`, `not_exists_cadRedRule_trousersCAD₁`, `minimalAlgo_trousersCAD₁`, `isTreeRedRule_trousersCAD₂_iff`, `not_exists_cadRedRule_trousersCAD₂`, `minimalAlgo_trousersCAD₂` | `Trousers.lean` |
| Definition 5.13 (`main.tex:705`) | `Relation.Confluent`, `Relation.LocallyConfluent` (from `Cslib`) | `Reduction.lean` |
| Lemma 5.14 (`main.tex:711`) | `confluent_cadRed_iff_locallyConfluent` | `Reduction.lean` |
| Theorem 5.15 (`main.tex:717`) | `exists_minimumCAD_iff_confluent`, `not_confluent_cadRed_trousers`, `exists_nonconfluent_peak_trousers` | `Reduction.lean`, `Trousers.lean` |

## Source & Attribution

- **Title**: *On Minimal and Minimum Cylindrical Algebraic Decompositions*
- **Author(s)**: Lucas Michel, Pierre Mathonet, Naïm Zénaïdi
- **Copyright**: Copyright (c) 2024 the author(s)
- **Source**: https://arxiv.org/abs/2411.13218 (`arXiv:2411.13218v1`); DOI: https://doi.org/10.1145/3666000.3669704
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
