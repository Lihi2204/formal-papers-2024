# Continuous Edge Chromatic Numbers of Abelian Group Actions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Continuous Edge Chromatic Numbers of Abelian Group Actions* by
Su Gao, Ruijun Wang, and Tianhao Wang (`arXiv:2406.02825v1`, 2024-06-04), compiled from
`main.tex`.

## Source & Attribution

- **Title**: *Continuous Edge Chromatic Numbers of Abelian Group Actions*
- **Author(s)**: Su Gao, Ruijun Wang, Tianhao Wang
- **Copyright**: Copyright © 2024 Su Gao, Ruijun Wang, Tianhao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.02825 (`arXiv:2406.02825v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, propositions, theorems, and corollaries in
`main.tex` (lines 1–824, stopping at `\end{document}`) are
formalized in `namespace Papers.arxiv_2406_02825` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Modules

- [`Papers/arxiv_2406_02825.lean`](Papers/arxiv_2406_02825/): root export module re-exporting all five
  paper modules.
- [`LowerBound.lean`](Papers/arxiv_2406_02825/LowerBound.lean): SFT torus-factor specialization, matching SFT, absence of
  continuous perfect matchings, ordinary chromatic index $\chi'(F(S, 2^{\mathbb{Z}^n})) = |S|$,
  and strict lower bound $\chi'(G) < |S| + 1 \le \chi'_c(G)$.
- [`RectColoringDefs.lean`](Papers/arxiv_2406_02825/RectColoringDefs.lean): $(2n+1)$-color palette, rectangle boundary/core
  edge predicates, boundary/core/$t$-shifted core conditions, and translation/coordinate-swap
  invariance.
- [`RectColoring.lean`](Papers/arxiv_2406_02825/RectColoring.lean): finite rectangle edge-coloring constructions
  (`lem:bc1`, `lem:bc2`, `middle`, `lem:shiftedcore`) plus non-vacuity and sharpness witnesses.
- [`StdEdgeColoring.lean`](Papers/arxiv_2406_02825/StdEdgeColoring.lean): clopen marker points/regions for $\mathbb{Z}^n$
  and linearly independent subgroups (`MarkerPoint`, `MarkerRegion`, `GenMarkerPoint`,
  `GenMarkerRegion`), continuous $(2n+1)$- and $(2m+1)$-edge-colorings (`standard`, `nonstandard`),
  and $\chi'_c(F(2^{\mathbb{Z}^n})) = 2n + 1$ (`cor:main`).
- [`MainTheorem.lean`](Papers/arxiv_2406_02825/MainTheorem.lean): partition into linearly independent symmetric layers,
  reverse induction with shifted cores, main theorem (`thm:1.1`) showing
  $\chi'_c(F(S, 2^{\mathbb{Z}^n})) = \chi'(F(S, 2^{\mathbb{Z}^n})) + 1 = |S| + 1$, and a
  non-standard generating-set witness on $\mathbb{Z}^2$.

Supporting paper-independent carriers and background theorems live in `PaperLib`:
- `PaperLib.SetTheory.Descriptive.TorusFactor`
- `PaperLib.SetTheory.Descriptive.ContinuousColoring`
- `PaperLib.SetTheory.Descriptive.SubgroupMarker`
- `PaperLib.SetTheory.Descriptive.SubgroupMarkerRegions`

## Source-to-Lean Correspondence

| Source Label (`main.tex`) | Lean Declaration (`Papers.arxiv_2406_02825.*`) | Module |
| :--- | :--- | :--- |
| `\label{thm:weakneg}` (L272) | `sft_torus_factor` | `LowerBound.lean` |
| `\label{thm:ncpm}` (L281) | `matchingForbiddenPattern`, `matchingSFT`, `not_exists_isContinuousPerfectMatching_schreierGraph` | `LowerBound.lean` |
| `\label{cor:lb}` (L302) | `chromaticNumber_lineGraph_schreierGraph_eq_card`, `card_add_one_le_contEdgeChromaticNumber_schreierGraph`, `chromaticNumber_lineGraph_lt_contEdgeChromaticNumber_of_closure_eq_top` | `LowerBound.lean` |
| Section 4.1 defs (L315, L521, L595) | `RectColor`, `SatisfiesBoundaryCondition`, `rectCore`, `rectShiftedCore`, `SatisfiesCoreCondition`, `SatisfiesShiftedCoreCondition` | `RectColoringDefs.lean` |
| `\label{lem:bc1}` (L465) | `exists_rect_coloring_boundary` | `RectColoring.lean` |
| `\label{lem:bc2}` (L512) | `exists_rect_coloring_boundary_of_odd` | `RectColoring.lean` |
| `\label{middle}` (L532) | `exists_rect_coloring_core` | `RectColoring.lean` |
| `\label{lem:shiftedcore}` (L607) | `exists_rect_coloring_shifted_core` | `RectColoring.lean` |
| `\label{MarkerPoint}` (L634) | `exists_clopen_markerPoint_std` | `StdEdgeColoring.lean` |
| `\label{MarkerRegion}` (L643) | `exists_clopen_markerRegion_std` | `StdEdgeColoring.lean` |
| `\label{standard}` (L651) | `exists_continuous_rect_coloring_std` | `StdEdgeColoring.lean` |
| `\label{cor:main}` (L664) | `contEdgeChromaticNumber_stdSchreierGraph` | `StdEdgeColoring.lean` |
| `\label{GenMarkerPoint}` (L718) | `exists_clopen_markerPoint_linIndep` | `StdEdgeColoring.lean` |
| `\label{GenMarkerRegion}` (L726) | `exists_clopen_markerRegion_linIndep` | `StdEdgeColoring.lean` |
| `\label{nonstandard}` (L732) | `exists_continuous_rect_coloring_linIndep` | `StdEdgeColoring.lean` |
| Main Theorem / `\label{thm:1.1}` (L99, L742) | `exists_continuousProperEdgeColoring_schreierGraph`, `contEdgeChromaticNumber_schreierGraph_eq_card_add_one` | `MainTheorem.lean` |

## Formalization Notes

See [Formalization Notes](#formalization-notes) (`None.`).
