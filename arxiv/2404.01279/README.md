# Formalization of *Lower bounds and integrality gaps in simplicial decomposition* (`arXiv:2404.01279v1`)

## Source & Attribution

- **Title**: *Lower bounds and integrality gaps in simplicial decomposition*
- **Author(s)**: Matthew Ellison
- **Copyright**: Copyright © 2024 Matthew Ellison (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01279 (`arXiv:2404.01279v1`); arXiv math.AT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

- **Root module**: `Papers.arxiv_2404_01279` (`Papers/arxiv_2404_01279.lean`)
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

All mathematical definitions, duality lemmas, additivity theorems and corollaries, worked examples,
and integrality-gap constructions in `arXiv:2404.01279v1` are formalized inside
`namespace Papers.arxiv_2404_01279` on canonical `AbstractSimplicialComplex` / `RealizationCell`,
`TauCeti.OrderedSimplicialChain`, and `LinearProgramming` carriers, under standard Lean axioms. For
Section 9 (`sec_ig_2d`), the 17-vertex 2-sphere triangulation from Figure `fig:n17_gap_polys` is
constructed explicitly as `sphere17LeftComplex` (with the 24-tetrahedron cone bound
`sphere17Left_volZ_le_24`), linear growth of $V_\mathbb{Z} - V_\mathbb{Q}$ under iterated disjoint
union and connected sum and the refutation of $\lceil V_\mathbb{Q} \rceil = V_\mathbb{Z}$ for two
copies of a gap-$1/2$ triangulation are formalized in `integralityGap_iteratedDisjointUnion`,
`integralityGap_connectedSum`, and `two_copies_gap_half_refutes_ceiling`, and existence and
optimality of the recursive greedy ceiling step (`main.tex`, lines 455–467) are proved
conditionally on $\lceil V_\mathbb{Q}(\cdot) \rceil = V_\mathbb{Z}(\cdot)$
(`exists_isGreedyCeilingStep`, `greedy_ceiling_step_optimal`, `greedy_ceiling_decomp_optimal`),
while the external `plantri` + SciPy/HiGHS enumeration sweep over all max-degree-6 sphere
triangulations on $4 \le n \le 20$ vertices (`main.tex`, lines 426–454) is computer-search output
not re-run inside Lean.

## Section-to-Module Mapping

| Paper Section | Source Reference (`arXiv:2404.01279v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Section 1 (Definitions & Cone Existence) | `main.tex` lines 42–58, 227–237 | `Papers/arxiv_2404_01279/Defs.lean` | `AdmissibleComplex`, `OrientedSimplex`, `simplexBoundary`, `volZ`, `volQ`, `volR`, `coneChain`, `AdmissibleComplex.exists_isDecomp_Z_all` |
| Sections 3 & 5 (LP/IP & Flux Lemmas 1–3) | `main.tex` lines 86–95, 179–238 | `Papers/arxiv_2404_01279/LinearProgrammingDuality.lean` | `card_orientedSimplex`, `lpMatrix`, `lpRhs`, `lpCost`, `AdmissibleComplex.exists_isOptimalQDecomp`, `AdmissibleComplex.volQ_le_volZ`, `AdmissibleComplex.volR_eq_volQ`, `IsValidFlux`, `IsOptimalFlux`, `IsOptimalFluxCentered`, `flux_lb_lemma`, `exists_optimal_flux`, `exists_optimal_flux_centered` |
| Section 6 (Theorem 1: $V_\mathbb{Q}$ Disjoint Union) | `main.tex` lines 240–260 | `Papers/arxiv_2404_01279/RationalAdditivity.lean` | `AdmissibleComplex.disjointUnion`, `gluedFlux`, `volQ_disjointUnion` |
| Section 6 (Theorem 2: $V_\mathbb{Q}$ Connected Sum) | `main.tex` lines 261–297 | `Papers/arxiv_2404_01279/RationalConnectedSum.lean` | `ConnectedSumVertex`, `exists_connectedSum_equiv`, `AdmissibleComplex.connectedSum`, `volQ_connectedSum` |
| Section 7 (Theorem 3, Corollaries 1–2: $V_\mathbb{Z}$ Disjoint Union) | `main.tex` lines 299–349 | `Papers/arxiv_2404_01279/IntegralAdditivity.lean` | `mapVertexChain`, `volZ_disjointUnion`, `exists_optimal_disjointUnion_split`, `optimal_disjointUnion_simplex_dichotomy` |
| Section 7 (Theorem 4, Corollaries 3–4: $V_\mathbb{Z}$ Connected Sum) | `main.tex` lines 351–404 | `Papers/arxiv_2404_01279/IntegralConnectedSum.lean` | `volZ_connectedSum`, `connectedSum_retractedChain_isDecomp`, `exists_optimal_connectedSum_split`, `optimal_connectedSum_simplex_dichotomy`, `cycle3_connectedSum_volZ_eq_two` |
| Sections 2 & 4 (Worked Examples & Tableaux) | `main.tex` lines 59–85, 96–178 | `Papers/arxiv_2404_01279/Examples.lean` | `hexagonComplex`, `hexagon_volQ_eq_four`, `hexagon_volZ_eq_four`, `bipyramidComplex`, `bipyramid_primal_lp_optimal`, `bipyramid_dual_lp_optimal`, `bipyramid_volQ_eq_two`, `bipyramid_volZ_eq_two` |
| Sections 8 & 9 (1D & 2D Integrality Gaps) | `main.tex` lines 406–469 | `Papers/arxiv_2404_01279/IntegralityGaps.lean` | `gap1DComplex`, `gap1D_volQ_eq_six`, `gap1D_volZ_eq_seven`, `gap1D_integrality_gap`, `sphere17LeftComplex`, `sphere17Left_volZ_le_24`, `integralityGap_iteratedDisjointUnion`, `integralityGap_connectedSum`, `two_copies_gap_half_refutes_ceiling`, `exists_isGreedyCeilingStep`, `greedy_ceiling_step_optimal`, `greedy_ceiling_decomp_optimal` |

## Errata

See `## Formalization Notes` (`None.`).
