# On variants of the Furstenberg set problem (`arXiv:2409.03678v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jonathan M. Fraser, *"On variants of the Furstenberg set problem"*, `arXiv:2409.03678v2` (*Proceedings of the American Mathematical Society*, 2026-01-14; DOI: `10.1090/proc/17521`).

## Source & Attribution

- **Title**: *On variants of the Furstenberg set problem*
- **Author(s)**: Jonathan M. Fraser
- **Copyright**: Copyright © 2026 Jonathan M. Fraser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.03678 (`arXiv:2409.03678v2`); DOI: https://doi.org/10.1090/proc/17521; Proceedings of the American Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

All formal definitions, intermediate lemmas, propositions, and main theorems of `main.tex` (Sections 1–5) are formalized without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or unproved conjecture assumptions.

- **Box-dimension variant (Sections 2–3)**: Sharp lower bounds $\max\{s, t + 1 - d\}$ for both $\overline{\dim}_{\mathrm{B}}$ and $\underline{\dim}_{\mathrm{B}}$ (`Theorem \label{mainbound}`) and matching bounded sharpness examples with Hausdorff-dimension-$s$ intersections (`Theorem \label{mainsharp}`).
- **Packing-dimension variant (Sections 4–5)**: Upper box-dimension two-point lemma (`Lemma \label{mainboundpacking2lma}`), full packing-dimension lower bound $\max\{s, t / 2\}$ (`Theorem \label{mainboundpacking2}`), and compact iterative Option (A) / Option (B) Cantor-tree sharpness construction with open-intersection packing bounds (`Theorem \label{mainsharppacking}`).
- **Foundational carriers**: Built directly over the affine Grassmannian `EuclideanGeometry.AffineGrassmannian d 1`, coordinate graph charts, Tricot–Sullivan packing dimension `Metric.packingDim`, box-counting dimensions `Metric.upperBoxDim` / `Metric.lowerBoxDim`, and symmetric Cantor realizations in `Mathlib`, `TauCeti`, and `PaperLib`.

## Main Theorems

| Source result | Lean declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`\label{mainbound}`, upper box) | `Papers.arxiv_2409_03678.upperBoxDim_ge_max_of_line_cover` | `BoxBounds.lean` |
| Theorem 1.1 (`\label{mainbound}`, lower box) | `Papers.arxiv_2409_03678.lowerBoxDim_ge_max_of_line_cover` | `BoxBounds.lean` |
| Theorem 1.2 | `Papers.arxiv_2409_03678.exists_bounded_set_boxDim_eq_max` | `BoxSharpness.lean` |
| Lemma 4.1 | `Papers.arxiv_2409_03678.upperBoxDim_ge_half_of_packingDim_lines_ge_two_pts` | `PackingBounds.lean` |
| Theorem 1.3 | `Papers.arxiv_2409_03678.packingDim_ge_max_of_line_cover` | `PackingBounds.lean` |
| Theorem 1.4 | `Papers.arxiv_2409_03678.exists_compact_set_packingDim_eq_max` | `PackingSharpness.lean` |

## Module Map

- `Papers/arxiv_2409_03678.lean`: Top-level umbrella export.
- `Papers/arxiv_2409_03678/Defs.lean`: Affine scaling/translation images, isometric line parameterizations, projection-separation bounds, and Grassmannian net-extraction helpers.
- `Papers/arxiv_2409_03678/BoxBounds.lean`: Proof of Theorem 1.1 (`upperBoxDim_ge_max_of_line_cover` and `lowerBoxDim_ge_max_of_line_cover`).
- `Papers/arxiv_2409_03678/BoxSharpness.lean`: Proof of Theorem 1.2 (`exists_bounded_set_boxDim_eq_max`).
- `Papers/arxiv_2409_03678/PackingBounds.lean`: Proofs of Lemma 4.1 and Theorem 1.3 (`upperBoxDim_ge_half_of_packingDim_lines_ge_two_pts` and `packingDim_ge_max_of_line_cover`).
- `Papers/arxiv_2409_03678/PackingGrid.lean`: Covering estimates, separated Euclidean grid discretizations, collapsed rational-combination bounds, and canonical line directions.
- `Papers/arxiv_2409_03678/PackingOptionA.lean`: Single-step Option (A) line multiplication, orthogonal hyperplane marks, and rational-alignment collapse bounds.
- `Papers/arxiv_2409_03678/PackingOptionB.lean`: Single-step Option (B) rational-grid mark branching along each line and covering estimates.
- `Papers/arxiv_2409_03678/PackingStage.lean`: Inductive alternating Option (A) / Option (B) tower (`stageScale`, `stageLines`, `stageMarks`, `limitLines`, `limitSet`) and nesting invariants.
- `Papers/arxiv_2409_03678/PackingBranch.lean`: Unique ancestor branches `stageBranch` and coherent compact line intersections `branchPointSet`.
- `Papers/arxiv_2409_03678/PackingCover.lean`: Intermediate-scale covering bounds yielding `upperBoxDim_limitLines_le` and `upperBoxDim_limitSet_le`.
- `Papers/arxiv_2409_03678/PackingLowerDim.lean`: Open-intersection Baire-category lower bounds `packingDim_limitLines_ge` and `packingDim_branchPointSet_ge`.
- `Papers/arxiv_2409_03678/PackingSharpness.lean`: Proof of Theorem 1.4 (`exists_compact_set_packingDim_eq_max`), combining all boundary and positive-parameter regimes.

## Formalization Notes

None.
