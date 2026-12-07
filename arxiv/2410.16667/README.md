# Formalization of `arXiv:2410.16667v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: *Harmonic curves and the beauty of Projective Geometry*
- **Authors**: José Luis Abreu, Javier Bracho
- **Source**: [arXiv:2410.16667v1](https://arxiv.org/abs/2410.16667) (`HarmonicCurves.tex`)
- **Lean Umbrella**: `Papers/arxiv-2410.16667.lean` (`Papers.arxiv_2410_16667`)

## Formalization Notes

None.

## Source-to-Lean Correspondence

| Compiled TeX Item | Location (`HarmonicCurves.tex`) | Lean Declaration (`Papers.arxiv_2410_16667.*`) | Module |
| :--- | :--- | :--- | :--- |
| Quadrangle, quadrilateral, diagonal triangle | Sec. 2 (ll. 81–89) | `Quadrangle`, `Quadrilateral`, `DiagonalTriangle` | `Harmonic.lean` |
| Harmonic set & harmonic pencil | Sec. 2 (ll. 106–111) | `IsHarmonicSet`, `IsHarmonicPencil` | `Harmonic.lean`, `HarmonicPencils.lean` |
| Harmonic Theorem | Sec. 2 (l. 116) | `harmonicTheorem`, `harmonicFourth` | `HarmonicTheorem.lean` |
| Symmetry of harmonic pairs | Sec. 2 (l. 136) | `isHarmonicSet_swap_pairs` | `HarmonicTheorem.lean` |
| Projection invariance of harmonic sets & pencils | Sec. 2 (l. 138) | `project_harmonicSet`, `cut_harmonicPencil`, `perspPoint_isHarmonicPencil_iff` | `HarmonicPencils.lean`, `HarmonicCurveDuality.lean` |
| Harmonic reflections (1D, 2D, 3D) | Sec. 2 (ll. 140–150) | `lineHarmonicReflection`, `planeHarmonicReflection`, `spaceHarmonicReflection` | `Reflection.lean`, `SpaceReflections.lean` |
| Lemma `Lemma_KT` (Klein's Triangle) | Sec. 2 (ll. 151–153) | `kleinsTriangleLemma`, `kleinsTriangleSubgroup_card` | `KleinsTriangle.lean` |
| Harmonic groups $\mathcal{Har}(1), \mathcal{Har}(2), \mathcal{Har}(3)$ | Sec. 2 (l. 169) | `HarmonicGroup1`, `HarmonicGroup2`, `HarmonicGroup3`, `harmonicGroup1_mulEquiv` | `SpaceReflections.lean`, `Hyperbolic.lean` |
| Harmonic curve & tangent bundle | Sec. 3 (ll. 173, 189) | `harmonicCurve`, `harmonicBundle`, `tangentBundle`, `Quadrilateral.contactQuadrangle` | `HarmonicCurve.lean`, `RuledSurfaceBundles.lean` |
| HC-construction | Sec. 3 (Eq. (1), ll. 191–195) | `hcPoint`, `hcPointEquiv` | `HarmonicCurve.lean` |
| Lemma `Lemma_Dualidad` (Duality Lemma) | Sec. 3 (ll. 197–199) | `dualityLemma`, `dualityEquiv` | `HarmonicCurveDuality.lean` |
| A-construction | Sec. 3 (Eq. (2), ll. 212–216) | `aConstruction`, `aConstruction_eq_harmonicCurve` | `HarmonicCurveDuality.lean` |
| Projection invariance of harmonic curves | Sec. 3 (l. 218) | `perspPoint_image_harmonicCurve`, `perspLine_mem_harmonicBundle_iff` | `HarmonicCurveDuality.lean` |
| Euclidean circle & conic sections as harmonic curves | Sec. 3 (l. 218) | `unitCircleSet_eq_harmonicCurve`, `affinePlaneEmbed_mem_harmonicCurve_iff`, `perspImage_unitCircle_is_harmonicCurve` | `CircleModels.lean`, `Hyperbolic.lean` |
| Theorem `teo:Polaridad2D` (Polarity) | Sec. 4 (ll. 224–230) | `harmonicCurvePolarityIso`, `polarLine2D`, `polarPoint2D`, `harmonicCurve_polarity` | `Polarity2D.lean` |
| Lemma `vS_gives_HC` | Sec. 4 (ll. 240–242) | `vS_gives_HC`, `vS_gives_HC_of_three` | `Polarity2D.lean` |
| Generating quadrangles | Sec. 4 (l. 250) | `isGeneratingQuadrangle_iff`, `exists_generatingQuadrangle_of_three` | `Polarity2D.lean` |
| Hyperbolic lines, reflections, $\mathcal{Hyp}(2)$, perpendicular diagonals | Sec. 4 (ll. 254–256) | `IsHyperbolicLine`, `hyperbolicReflection`, `HyperbolicGroup`, `isGeneratingQuadrangle_iff_perpendicular` | `Hyperbolic.lean` |
| Theorem `thm:HypHar` ($\mathcal{Hyp}(2) \cong \mathcal{Har}(1)$) | Sec. 4 (ll. 260–284) | `tangentialMap`, `tangentialMap_conj_hyperbolicReflection`, `hyperbolicGroup_mulEquiv_harmonicGroup1` | `Hyperbolic.lean` |
| Doubly-ruled surfaces & Equipal Axiom | Sec. 5 (ll. 291–326) | `GeneratingPair`, `TransversalRuling`, `EquipalAxiom`, `RuledSurface`, `isTangentPlane` | `RuledSurface.lean` |
| Theorem `teo:Polaridad3D` (Polarity of ruled surfaces) | Sec. 5 (ll. 327–329, 392) | `ruledSurfacePolarityIso`, `polarPlane3D`, `polarPoint3D`, `polarLine3D`, `ruledSurface_polarity` | `Polarity3D.lean` |
| Dandelin lift & section polarity | Sec. 5 (ll. 399–433) | `ruledSurfaceSectionPolarityIso`, `ruledSurface_section_is_harmonicCurve`, `exists_ruledSurface_section_eq_harmonicCurve` | `Polarity2D.lean` |
| Theorem `teo:CH-SR` | Sec. 5 (ll. 437–439) | `ruling₁Proj`, `ruling₂Proj`, `harmonicCurves_and_ruledSurfaceSections` | `RuledSurfaceBundles.lean` |
| Theorem `Papus_Equipal` | Sec. 5 (ll. 443–445) | `PappusAxiom`, `equipal_iff_pappus` | `PappusEquipal.lean` |
| Pascal's Hexagon Theorem on a harmonic curve | Sec. 5 (ll. 450–454, 480) | `pascals_theorem_harmonicCurve` | `RuledSurfaceBundles.lean` |
| Axioms 1–6 & coordinate models | Sec. 6 (ll. 499–520) | `ProjectiveSpace`, `ProjectiveSpace3D`, `NonFano`, `ProjPoint`, `ProjLine`, `joint_axioms_projPoint_rat`, `joint_axioms_projPoint_real` | `Space.lean`, `Plane.lean`, `HarmonicTheorem.lean`, `Models.lean`, `CircleModels.lean` |
| Ground division-ring commutativity & quaternion model | Sec. 6 (ll. 516–518) | `pappusAxiom_projSpace_iff_comm`, `equipalAxiom_projSpace_iff_comm`, `instNonFanoProjPointQuaternion`, `not_pappusAxiom_quaternion`, `not_equipalAxiom_quaternion` | `CoordinatePappus.lean`, `FieldAndQuaternionModels.lean`, `Hyperbolic.lean` |

## Module Structure

1. `Space.lean` — Axioms 1–4 (`ProjectiveSpace`), line incidence, Veblen–Young (`pasch`), flats, and `planeCarrier`.
2. `Plane.lean` — `Plane`, `ProjectiveSpace3D`, plane/line intersections, and induced `Configuration.ProjectivePlane`.
3. `Harmonic.lean` — `Quadrangle`, `Quadrilateral`, `DiagonalTriangle`, and `IsHarmonicSet` with symmetry.
4. `HarmonicTheorem.lean` — `harmonicTheorem`, `harmonicFourth`, `NonFano` (Axiom 5), and diagonal-triangle non-collinearity.
5. `HarmonicPencils.lean` — `IsHarmonicPencil`, `harmonicFourthLine`, and projection/section invariance of harmonic sets and pencils.
6. `Reflection.lean` — 1D (`lineHarmonicReflection`) and 2D (`planeHarmonicReflection`) harmonic reflections and dual harmonic pencils.
7. `KleinsTriangle.lean` — Lemma `Lemma_KT` (`kleinsTriangleLemma`) and Klein four-group structure.
8. `SpaceReflections.lean` — 3D harmonic reflection `spaceHarmonicReflection`, planar restriction, and $\mathcal{Har}(1), \mathcal{Har}(2), \mathcal{Har}(3)$.
9. `HarmonicCurve.lean` — `harmonicCurve`, `harmonicBundle`, `tangentBundle`, vertex tangents, and HC-construction `hcPointEquiv`.
10. `HarmonicCurveDuality.lean` — Lemma `Lemma_Dualidad` (`dualityLemma`), A-construction `aConstruction_eq_harmonicCurve`, and perspective invariance.
11. `RuledSurface.lean` — `GeneratingPair`, `TransversalRuling`, `EquipalAxiom` (Axiom 6), `RuledSurface`, tangent planes, and the 3-point rule criterion.
12. `PappusEquipal.lean` — `PappusAxiom` and Theorem `Papus_Equipal` (`equipal_iff_pappus`).
13. `Polarity3D.lean` — `DandelinConfig`, `polarPlane3D`, `polarPoint3D`, `polarLine3D`, and Theorem `teo:Polaridad3D` (`ruledSurface_polarity`).
14. `Polarity2D.lean` — Lemma `vS_gives_HC`, section polarity, Dandelin lift, Theorem `teo:Polaridad2D` (`harmonicCurve_polarity`), uniqueness, and generating quadrangles.
15. `RuledSurfaceBundles.lean` — `Quadrilateral.contactQuadrangle`, ruling projections, Theorem `teo:CH-SR` (`harmonicCurves_and_ruledSurfaceSections`), and `pascals_theorem_harmonicCurve`.
16. `Models.lean` — Coordinate projective 3-space `(ProjPoint D, ProjLine D)` over division rings and Axioms 1–4.
17. `CoordinatePappus.lean` — Coordinate Pappus point computations in `ProjPoint D` and collinearity equivalence with `a * b = b * a`.
18. `FieldAndQuaternionModels.lean` — Pappus' Theorem over commutative fields and quaternion non-collinearity (`not_pappus_quaternion`).
19. `CircleModels.lean` — `NonFano` and joint axioms over fields of characteristic $\ne 2$, and the inscribed-square harmonic pencil characterization of the Euclidean unit circle.
20. `Hyperbolic.lean` — Hyperbolic lines/reflections, $\mathcal{Hyp}(2) \le \mathcal{Har}(2)$, tangential map, Theorem `thm:HypHar`, unit-circle & conic projections, division-ring commutativity equivalences, and the quaternion counterexample to Pappus and Equipal.

## Source & Attribution

- **Title**: *Harmonic curves and the beauty of Projective Geometry*
- **Author(s)**: José Luis Abreu, Javier Bracho
- **Copyright**: Copyright © 2024 José Luis Abreu, Javier Bracho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.16667 (`arXiv:2410.16667v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
