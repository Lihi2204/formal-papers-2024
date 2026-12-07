# Intersection Properties of Finite Disk Collections (`arXiv:2401.05661`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Intersection properties of finite disk collections* by Jesús F. Espinoza and Cynthia G. Esquer-Pérez (`arXiv:2401.05661`).

All definitions, theorems, examples, algorithm specifications, counterexamples, and repairs are formalized inside `namespace Papers.arxiv_2401_05661` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Intersection properties of finite disk collections*
- **Author(s)**: Jesús F. Espinoza, Cynthia G. Esquer-Pérez
- **Copyright**: Copyright © 2024 Jesús F. Espinoza, Cynthia G. Esquer-Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.05661 (`arXiv:2401.05661v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2401_05661.lean`](Papers/arxiv_2401_05661/): root export module.
- [`Papers/arxiv_2401_05661/Defs.lean`](Papers/arxiv_2401_05661/Defs.lean): `DiskSystem`, `InGeneralPosition`, `IsISphere` (Definition 1), `IsNorthPole`/`IsSouthPole`/`IsPole` (Definition 3), `IsVietorisRipsSystem`/`IsCechSystem` (Definition 7), `ripsScale`/`cechScale`, and `IsAABB`/`DiskSystem.aabb` (Definition 12).
- [`Papers/arxiv_2401_05661/SphereSystems.lean`](Papers/arxiv_2401_05661/SphereSystems.lean): Section 2 and Subsection 2.1 — sphere-intersection trichotomy (Lemma 2), extreme-value pole characterization (Lemma 4), two-sphere center/radius formulas (Lemma 5), and two-sphere pole formulas with counterexamples and sharp repair (Lemma 6).
- [`Papers/arxiv_2401_05661/MultiSpherePoles.lean`](Papers/arxiv_2401_05661/MultiSpherePoles.lean): Subsection 2.2 — Gram-matrix invertibility, multi-sphere center and radius squared, and explicit `e_q`-pole formulas for `m` spheres in general position.
- [`Papers/arxiv_2401_05661/RipsCech.lean`](Papers/arxiv_2401_05661/RipsCech.lean): Section 3 — Vietoris-Rips and Čech scale properties, unique intersection point at the Čech scale (Remark 8), Helly reduction, generalized Vietoris-Rips lemma (Lemma 9), scale bounds (Corollary 10, with counterexample and repair for the final clause), `Cech.system` (Algorithm 1, Theorem 11), and `Cech.scale` bisection (Algorithm 2).
- [`Papers/arxiv_2401_05661/AABB.lean`](Papers/arxiv_2401_05661/AABB.lean): Section 4 — boundary-projection formula for `AABB(M)` (Definition 12), two-disk AABB formulas (Equation 6), Helly's theorem for minimal AABBs (Theorem 15), inverted-interval characterization (Lemma 16), and `AABB.minimal` (Algorithm 3).
- [`Papers/arxiv_2401_05661/Examples.lean`](Papers/arxiv_2401_05661/Examples.lean): Examples 13 and 14, counterexample to the unnumbered 3-disk lower-bound formula, and intended-domain joint non-vacuity witnesses.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2401_05661.*`) |
| :--- | :--- |
| Section 2 (`main.tex:98-106`): `d`-disk system & sphere system | `DiskSystem`, `DiskSystem.disk`, `DiskSystem.sphere`, `DiskSystem.sphere_eq_metricSphere` |
| Definition 1 (`main.tex:109-111`): `i`-sphere | `IsISphere` |
| Lemma 2 (`main.tex:115-122`): general-position sphere intersection | `DiskSystem.sphereIntersection_trichotomy` |
| Definition 3 (`main.tex:127-131`): `e_q`-north and `e_q`-south poles | `IsNorthPole`, `IsSouthPole`, `IsPole`, `isNorthPole_iff_sdiff`, `isSouthPole_iff_sdiff` |
| Lemma 4 (`Lemma:extreme values`, `main.tex:135-151`) | `DiskSystem.extreme_min_isSouthPole`, `DiskSystem.extreme_max_isNorthPole` |
| Lemma 5 (`two-disk border poles`, `main.tex:163-202`) | `twoSphereCenter`, `twoSphereRadius`, `twoSphere_inter_eq`, `twoSphere_center_and_radius_eq` |
| Lemma 6 (`Lemma:poles of two spheres`, `main.tex:205-271`) | `twoSpherePoleOffset`, `twoSphere_poles_eq`, `twoSphere_poles_of_parallel`, `twoSphere_poles_paper_formula_counterexample`, `twoSphere_poles_parallel_normal_degenerate` |
| Subsection 2.2 (`main.tex:277-426`): multi-sphere center, radius & poles | `DiskSystem.gramMatrix`, `DiskSystem.isUnit_det_gramMatrix`, `DiskSystem.multiSphereCenter`, `DiskSystem.multiSphereRadiusSq`, `DiskSystem.multiSphere_inter_eq`, `DiskSystem.multiSpherePoleOffset`, `DiskSystem.multiSphere_poles_eq` |
| Definition 7 & scales (`main.tex:436-453`) | `DiskSystem.IsVietorisRipsSystem`, `DiskSystem.IsCechSystem`, `DiskSystem.ripsScale`, `DiskSystem.cechScale`, `DiskSystem.ripsScale_eq_sup_lt`, `DiskSystem.isVietorisRips_iff_ripsScale_le_one`, `DiskSystem.isCech_iff_cechScale_le_one`, `DiskSystem.ripsScale_eq_cechScale_of_le_two` |
| Remark 8 (`Remark:unique-point`, `main.tex:457-460`) | `DiskSystem.cechScale_intersection_unique` |
| Helly reduction (`main.tex:87, 485`) | `DiskSystem.isCech_iff_subsystems_card_le`, `DiskSystem.isCech_iff_subsystems_card_eq` |
| Lemma 9 (`Lemma:VR-generalized`, `main.tex:464-467`) | `DiskSystem.generalized_vietoris_rips` |
| Corollary 10 (`Corollary:Cech-system`, `main.tex:471-474`) | `DiskSystem.cechScale_bounds`, `DiskSystem.isScaledCech_sqrt_mul_ripsScale`, `DiskSystem.isCech_of_sqrt_mul_ripsScale_le_one`, `corollary_cech_system_last_sentence_counterexample` |
| Algorithm 1 & Theorem 11 (`main.tex:489-522`) | `DiskSystem.cechSystemAlgo`, `DiskSystem.isCech_iff_cechSystemAlgo` |
| Algorithm 2 (`Section:cech.scale`, `main.tex:531-554`) | `DiskSystem.cechScaleBisect`, `DiskSystem.cechScaleBisect_eq_of_isScaledCech`, `DiskSystem.cechScaleBisect_spec` |
| Definition 12 (`main.tex:603-613`): minimal AABB | `IsAABB`, `boxOfBounds`, `DiskSystem.aabb`, `DiskSystem.aabb_eq_prod_frontier_inf_sup` |
| Equation (6) (`two_disks_intersection`, `main.tex:624-637`) | `twoDisk_inf_coord_eq`, `twoDisk_sup_coord_eq` |
| Example 13 (`main.tex:655-674`) | `example13System`, `example13_intersection_eq`, `example13_aabb_ne_inter_pair_aabb` |
| Example 14 (`main.tex:678-700`) | `example14System`, `example14_empty_inter_nonempty_pair_aabb` |
| Theorem 15 (`Helly`, `main.tex:717-747`) | `DiskSystem.aabb_helly_eq` |
| Lemma 16 (`main.tex:749-760`) | `DiskSystem.aabb_omitDisk_inverted` |
| Unnumbered 3-disk AABB formula (`main.tex:763-774`) | `threeDisk_aabb_formula_counterexample` |
| Singleton AABB & Čech scale (`main.tex:790`) | `DiskSystem.aabb_eq_singleton_iff_intersection_eq_singleton`, `DiskSystem.aabb_cechScale_singleton` |
| Algorithm 3 (`AABB.minimal`, `main.tex:830-863`) | `DiskSystem.aabbMinimalAlgo`, `DiskSystem.aabbMinimalAlgo_eq_aabb` |

## Formalization Notes

During formalization of `arXiv:2401.05661` (`main.tex`), we identified and resolved the following statement discrepancies and clarified conventions; each discrepancy is accompanied by a compiling counterexample and sharp repair proved under standard Lean axioms:

1. **Sign and non-parallelism hypothesis in Lemma 6 (`Lemma:poles of two spheres`, `main.tex:205-216`)**:
   - In the coordinate formula for `x_i` (`i ≠ q`, `main.tex:211`), taking the square root of `x_i²` yields `+|π_i(c₂ - c₁) π_q(c₂ - c₁)|` in the printed text, whereas orthogonality to the radical hyperplane normal `c₂ - c₁` requires the signed numerator `-(c₂ i - c₁ i) (c₂ q - c₁ q)` (matching the general multi-sphere Gram formula in Subsection 2.2, `main.tex:424`). The theorem `twoSphere_poles_paper_formula_counterexample` verifies that for `c₁ = (-1/2, -1/2)`, `c₂ = (1/2, 1/2)`, `r₁ = r₂ = √(3/2)` in `ℝ²`, the printed formula produces a point outside `∂D₁ ∩ ∂D₂`.
   - In addition, when `c₂ - c₁` is parallel to `e_q`, the denominator `√(‖c₂ - c₁‖² - π_q(c₂ - c₁)²)` vanishes (`twoSphere_poles_parallel_normal_degenerate`), and every point of `∂D₁ ∩ ∂D₂` is simultaneously an `e_q`-north pole and an `e_q`-south pole (`twoSphere_poles_of_parallel`). Under the sharp non-parallelism hypothesis `(c₂ q - c₁ q)² < ‖c₂ - c₁‖²`, `twoSphere_poles_eq` proves uniqueness and exactness of the corrected formula `twoSpherePoleOffset`.

2. **Final clause of Corollary 10 (`Corollary:Cech-system`, `main.tex:473`)**:
   - The first two assertions of Corollary 10 (`ν_M ≤ μ_M ≤ √(2d / (d + 1)) ν_M` and `M_{√(2d / (d + 1)) ν_M}` is a Čech system) hold unconditionally (`DiskSystem.cechScale_bounds`, `DiskSystem.isScaledCech_sqrt_mul_ripsScale`).
   - The literal final sentence (`main.tex:473`, "if `√(2d / (d + 1)) ν_M ≤ 1` then `M_{ν_M}` is a Čech system") does not hold as printed: `corollary_cech_system_last_sentence_counterexample` constructs three unit disks in `ℝ²` at the vertices of an equilateral triangle of side length `1/5`, for which `ν_M = 1/10` satisfies `√(4/3) ν_M ≤ 1` yet `M_{ν_M}` has empty intersection. The intended conclusion is that `M` itself (equivalently `M_1`) is a Čech system, proved in `DiskSystem.isCech_of_sqrt_mul_ripsScale_le_one`.

3. **Unnumbered three-disk AABB lower-bound formula (`main.tex:763-774`)**:
   - The three-case formula taking `max_{j < k} {inf π_i(∂D_j ∩ ∂D_k)}` in its second branch and `inf π_i(⋂_{j=1}^3 ∂D_j)` in its fallback branch does not agree with `inf π_i(∂D)` in general: `threeDisk_aabb_formula_counterexample` gives three disks `D₁((0, 1); √2)`, `D₂((0, -1); √2)`, `D₃((-2, 0); 5/2)` in `ℝ²` whose intersection has `inf π₁(∂D) = -1`, yet no single-disk south pole lies in `D`, every point of the nonempty intersection `∂D₁ ∩ ∂D₃` has `x₁ ≥ -9/10 > -1`, and `∂D₁ ∩ ∂D₂ ∩ ∂D₃ = ∅`. The correct pole-minimization procedure for arbitrary `m` disks is formalized in Algorithm 3 (`DiskSystem.aabbMinimalAlgo_eq_aabb`).

4. **Generalizations and pseudocode index bounds**:
   - **Theorem 15 (`DiskSystem.aabb_helly_eq`) and Lemma 16 (`DiskSystem.aabb_omitDisk_inverted`)** are proved without requiring `M` to be a Vietoris-Rips system, strictly generalizing `main.tex:717-760` (the Vietoris-Rips hypothesis is not needed in the hyperplane-Helly argument).
   - **Algorithms 1 and 3 (`main.tex:504, 844`)** print `s ∈ ⋂_{j=1}^d D_j` in pseudocode where the accompanying proof (`main.tex:519`) and description (`main.tex:862`) refer to `⋂_{j=1}^m D_j`; `DiskSystem.cechSystemAlgo` and `DiskSystem.aabbMinimalAlgo` test membership in the full `m`-disk intersection `M.intersection`.
   - **Examples 13 and 14 (`main.tex:655-700`)**: the exact geometric claims (`AABB(M) ≠ ⋂_{i<j} B_{i,j}` and `⋂_{i=1}^4 D_i = ∅` while `⋂_{i<j} B_{i,j} ≠ ∅`) are verified cleanly in `example13_aabb_ne_inter_pair_aabb` and `example14_empty_inter_nonempty_pair_aabb` (the approximate coordinate tables printed in `main.tex:669-672, 691-697` contain rounded values and minor display discrepancies such as `y ∈ [-√2, √2]` instead of `[1 - √2, √2 - 1]` for `B_{1,2}`).
