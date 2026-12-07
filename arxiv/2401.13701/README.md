# Using GXWeb for Theorem Proving and Mathematical Modelling (`arXiv:2401.13701v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical constructions, symbolic formulas, and geometric theorems in Philip Todd and Danny Aley, *Using GXWeb for Theorem Proving and Mathematical Modelling* (`arXiv:2401.13701v1`; EPTCS 398, 2024, pp. 38–42; DOI: `10.4204/EPTCS.398.7`).

## Formalization Notes

1. **Incenter vs. centroid terminology for point `J` (`paperfinal.tex:46,55,68`, Figure 1 `\label{fig1}`)**:
   - **Note**: In `paperfinal.tex:46,55,68`, the text refers to point `J` as the "incenter" while explicitly constructing `J` as "the intersection between two medians" (`paperfinal.tex:68`; medians `AI` and `BH` in `fig1.png`). The intersection of two medians of a triangle is the **centroid**, not the incenter. Every symbolic formula in Figure 1 (`distance(J, DG) = 0`, `distance(J, G) / distance(D, G) = 2 / 3`, and the expression for `distance(J, G)`) holds for the centroid `J`, whereas the true incenter does not lie on the Euler line `DG` for scalene triangles.
   - **Formalization & counterexample**: In `Papers/arxiv_2401_13701/EulerLine.lean`, `centroid` defines `J` faithfully according to the geometric construction (intersection of medians `AI` and `BH`, verified in `centroid_eq_of_mem_two_medians`), and `true_incenter_not_on_eulerLine_345` gives a concrete counterexample on the `(3, 4, 5)` right triangle `triangle345` showing that `triangle345.incenter ∉ eulerLine triangle345` and `{D, triangle345.incenter, G}` is not collinear. In addition, `dist_centroid_orthocenter_div_dist_circumcenter_orthocenter` explicitly records the non-degeneracy hypothesis `D ≠ G` (non-equilateral triangles) required for `distance(J, G) / distance(D, G) = 2 / 3` to be defined.

## Source & Attribution

- **Title**: *Using GXWeb for Theorem Proving and Mathematical Modelling*
- **Author(s)**: Philip Todd, Danny Aley
- **Copyright**: Copyright © 2024 Philip Todd, Danny Aley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13701 (`arXiv:2401.13701v1`); DOI: https://doi.org/10.4204/EPTCS.398.7; EPTCS 398, 2024, pp. 38-42
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**:
  - **Euler Line** (Section 3.1, Figure 1 `\label{fig1}`): Characterization of the orthocenter `G` as the intersection of two altitudes and the centroid `J` as the intersection of two medians, collinearity via zero distance from `J` to `line[ℝ, D, G]`, constant Euler-line distance ratio `dist J G / dist D G = 2 / 3` for non-equilateral triangles (`D ≠ G`), exact symbolic expressions for `dist D G` and `dist J G` in terms of side lengths `(a, b, c)`, and a concrete `(3, 4, 5)` right-triangle witness (`Papers.arxiv_2401_13701.EulerLine.true_incenter_not_on_eulerLine_345`) resolving the prose "incenter" vs. centroid naming discrepancy noted in `## Formalization Notes`.
  - **Tritangent Circles and Pythagorean Triples** (Section 3.2, Figure `excircles` `\label{excircles}`): Heron's area formula, exact symbolic radical formulas for the inradius `r` and three exradii `r_a, r_b, r_c`, the product identity `r · r_a · r_b · r_c = area(A, B, C)^2 = (a + b + c)(a + b - c)(a - b + c)(-a + b + c) / 16`, integrality of all four tritangent radii whenever `(a, b, c)` forms a positive integer Pythagorean triple, and verification of the `(3, 4, 5)` numeric panel `(r, r_a, r_b, r_c, area) = (1, 6, 3, 2, 6)`.
  - **Box Solar Cooker** (Section 3.3, Figure 2 `\label{fig2}`): Planar reflection model with base `BA` and lid `BC` of equal length `L > 0` opened at angle `θ` under solar elevation `φ`, law of reflection at `C`, exact symbolic angle formulas `∠ DCB = θ - φ` and `∠ BDC = π - 2θ + φ` (in radians and degrees), equivalence of hitting the outer base edge `D = A` and equating base angles `∠ DCB = ∠ BDC` with optimal lid angle `θ = (π + 2φ) / 3`, and characterization of interior capture (`0 < x_D < L`) vs. spillage (`x_D > L`).
  - **Coffee Cup Caustic** (Section 3.4, Figure 3 `\label{fig3}`): Catacaustic `K₀` of a circle of radius `r > 0` centered at `A = (0, 0)` from an interior point light source `C = (0, -a)` as the unique envelope (`L(t; x, y) = 0` and `∂_t L(t; x, y) = 0`) of reflected rays, parametric equations of `K₀`, tangency of the velocity vector `F'(t)` to the reflected ray, implicit cardioid equation when `a = r`, axial cusps `E` (`t = -π / 2`) and `D` (`t = π / 2`) with vanishing velocity `F'(±π / 2) = 0`, and the right-angle equivalence `∠ EFD = π / 2 ↔ sin t = -a / r`.
- **Non-theorem prose outside scope**: Sections 1, 2, and 4 discuss user-interface architecture and pedagogical workflows in GXWeb and GeoGebra Discovery rather than mathematical theorems.

## Module Structure

| Module | Paper Section | Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2401_13701.lean` | All | Root export module re-exporting all four example modules |
| `Papers/arxiv_2401_13701/EulerLine.lean` | Section 3.1 | Circumcenter `D`, centroid `J`, orthocenter `G`, `distance(J, DG) = 0`, `|JG| / |DG| = 2 / 3`, symbolic formulas in `(a, b, c)`, and `(3, 4, 5)` incenter counterexample |
| `Papers/arxiv_2401_13701/TritangentCircles.lean` | Section 3.2 | Heron area, symbolic inradius and exradii, four-radii product `area^2`, and integer radii for Pythagorean triples |
| `Papers/arxiv_2401_13701/BoxSolarCooker.lean` | Section 3.3 | Law of reflection on the open lid, symbolic angles `θ - φ` and `π - 2θ + φ`, optimal angle `θ = (π + 2φ) / 3`, and capture/spillage regimes |
| `Papers/arxiv_2401_13701/CoffeeCupCaustic.lean` | Section 3.4 | Reflected-ray envelope `K₀`, parametric equations, cardioid implicit equation (`a = r`), cusps `E` and `D`, and right-angle condition `∠ EFD = π / 2` |
