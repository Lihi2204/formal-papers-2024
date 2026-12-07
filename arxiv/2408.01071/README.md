# Generalisation of an IMO Geometry Problem (`arXiv:2408.01071`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dina Kamber Hamzić, László Németh, and Zenan Šabanac,
*Generalisation of an IMO Geometry Problem*, *Math. Gaz.* **109** (2025), 273–280
(`arXiv:2408.01071`; DOI `10.1017/mag.2025.10076`).

## Source & Attribution

- **Title**: *Generalisation of an IMO Geometry Problem*
- **Author(s)**: Dina Kamber Hamzić, László Németh, Zenan Å abanac
- **Copyright**: Copyright © 2024 Dina Kamber Hamzić, László Németh, Zenan Å abanac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.01071 (`arXiv:2408.01071v1`); DOI: https://doi.org/10.1017/mag.2025.10076; Math. Gaz. 109 (2025) 273-280
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical statement, analytic derivation, degenerate special case, and
coordinate-free specialization in the compiled paper
(`IMO_geometry_problem_generalization.tex`) is
formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Supporting general Euclidean radical-axis
and symmetric-frame results reside in
[`PaperLib/Geometry/Euclidean/RadicalAxis.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Euclidean/RadicalAxis.lean).

## Module Structure

| Paper Section / Topic | Module | Key Declarations |
|:--- |:--- |:--- |
| Symmetric circle frame, ordering, tangent-half parametrization, and $3 \times 3$ determinant equations | [`Parametrization.lean`](Papers/arxiv_2408_01071/Parametrization.lean) | `leftCircle`, `rightCircle`, `ptA`–`ptD`, `order_ABCD_iff`, `order_ACBD_iff`, `paramCircleLeft`, `paramCircleRight`, `collinearMatrix`, `targetX`, `targetY` |
| Coordinate theorem, radical-axis fixed-line condition, and Section 2 special cases | [`CoordinateTheorem.lean`](Papers/arxiv_2408_01071/CoordinateTheorem.lean) | `verticalLine`, `radicalAxis_symm_eq_verticalLine`, `coord_generalisation_unique_inter`, `coord_generalisation_targetY_injOn`, `coord_special_xAxis_parallel_tangents`, `tendsto_abs_targetY_nhdsNE_zero_atTop`, `coord_special_ptB_constant`, `coord_special_ptC_constant`, `coord_extTangent_parallel` |
| Affine frame reduction and coordinate-free generalisation + special cases | [`Generalisation.lean`](Papers/arxiv_2408_01071/Generalisation.lean) | `symmetric_frame_reduction`, `imo1995_generalisation`, `imo1995_generalisation_on_center_line`, `imo1995_generalisation_at_inner_endpoint_B`, `imo1995_generalisation_at_inner_endpoint_C`, `imo1995_external_tangency_parallel` |
| Original 36th IMO (1995) problem specialization and concrete planar witnesses | [`OriginalProblem.lean`](Papers/arxiv_2408_01071/OriginalProblem.lean) | `imo1995_exists_intersections`, `imo1995_concurrence`, `witness_generalisation_intersecting`, `witness_generalisation_disjoint`, `witness_external_tangency`, `witness_imo1995_original` |
| Public umbrella export | [`Papers/arxiv_2408_01071.lean`](Papers/arxiv_2408_01071/) | Re-exports all four modules above |

## Mathematical Highlights

- **Coordinate-free geometry**: `imo1995_generalisation`,
  `imo1995_exists_intersections`, and `imo1995_concurrence` are proved for an
  arbitrary 2-dimensional real Euclidean affine plane `(V, P)` over
  `EuclideanGeometry.Sphere` and `AffineSubspace ℝ P`, reduced to the canonical
  `(±a, 0)` symmetric frame via an affine isometry equivalence (`symmetric_frame_reduction`).
- **Sharp correspondence with radical axes**: for non-radical lines `p` with
  `B, C ∉ p`, distinct points `P₁ ≠ P₂` on `p \ ℓ` map to distinct intersections
  `Q₁ ≠ Q₂` spanning a strictly parallel line `p' ∥ p` with `p' ≠ p`; coincidence
  `p' = p` holds if and only if `p` equals the radical axis `k₁.radicalAxis k₂`.
- **Full degenerate boundary analysis**: covers `P ∈ p ∩ ℓ` (`q = 0`, parallel
  disjoint tangents and `|q'| → ∞` as `q → 0`), `B ∈ p` and `C ∈ p` (constant
  point loci `A` and `D` with tangent target lines), and external tangency
  `B = C` (`r₁ + r₂ = 2a`, collinearity of `P, C, B, M, N`, Thales right angles,
  and `AM ∥ DN`).
- **Explicit non-vacuity witnesses**: `witness_generalisation_intersecting`,
  `witness_generalisation_disjoint`, `witness_external_tangency`, and
  `witness_imo1995_original` verify joint satisfiability on concrete configurations
  in `EuclideanSpace ℝ (Fin 2)`.
