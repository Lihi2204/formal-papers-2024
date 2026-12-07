# Constant Sectional Curvature Surfaces with a Semi-Symmetric Non-Metric Connection (`arXiv:2405.12831v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Constant sectional curvature surfaces with a
semi-symmetric non-metric connection** by Muhittin Evren Aydin, Rafael López, and Adela Mihai
(`arXiv:2405.12831v1`, DOI `10.1016/j.jmaa.2024.128795`).

## Source & Attribution

- **Title**: *Constant sectional curvature surfaces with a semi-symmetric non-metric connection*
- **Author(s)**: Muhittin Evren Aydin, Rafael López, Adela Mihai
- **Copyright**: Copyright © 2025 Muhittin Evren Aydin, Rafael López, Adela Mihai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12831 (`arXiv:2405.12831`, formalized from `arXiv:2405.12831v1`); DOI: https://doi.org/10.1016/j.jmaa.2024.128795; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, lemma, proposition, remark, example, theorem, and
  corollary of `arXiv:2405.12831v1` (`Manuscript-Aydin,Lopez,Mihai.tex`)
  is formalized inside `namespace Papers.arxiv_2405_12831` and exported by `Papers/arxiv_2405_12831.lean`.
- All proofs use **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with
  zero `sorry`s, zero custom axioms, and zero external axiomatized theorems.
- Six source discrepancies identified during formalization (omitted `0 < K < 1 / 2` `sinh`-branch,
  parenthesization, radicand sign, `arccot` reversal and Cartesian grim-reaper sign in Corollaries
  3.3–3.4; unstated `C = ±∂_z` specialization in Theorem 4.3; and the dropped `x'` factor in Eq.
  `(13)` / Theorem 4.5's proof) are verified with compiling genuine-carrier counterexamples and sharp
  repairs in [Formalization Notes](#formalization-notes). In particular, Theorem 4.5 itself is proved unconditionally
  via the convergent Briot–Bouquet power series solving the exact Eq. `(12)`.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `PaperLib.Geometry.Riemannian.SemiSymmetricNonmetric` | Reusable paper-independent theory of Agashe–Chafle semi-symmetric non-metric connections, torsion/metric-compatibility criteria, Mihai–Mihai symmetrized `symmSectionalCurvature` / `symmPlaneSectionalCurvature` (full `GL₂(ℝ)` two-plane invariance), and the codimension-one Gauss curvature equation on isometric immersions. |
| [`Papers.arxiv_2405_12831`](Papers/arxiv_2405_12831/) | Root umbrella re-exporting all 11 paper modules. |
| [`AmbientCurvature.lean`](Papers/arxiv_2405_12831/AmbientCurvature.lean) | Canonical snm-connections on `EuclideanSpace ℝ (Fin 3)`, Prop. 2.1 (`0 ≤ K̃ ≤ 1 / 2` and `⊥` / `∥` characterizations), and Remark 2.2 (`snmScalarCurvature3 = 1`). |
| [`ImmersedSurface.lean`](Papers/arxiv_2405_12831/ImmersedSurface.lean) | Abstract smooth isometric immersions of $2$-manifolds in `ℝ³`, `immersedMeanCurvature`, principal bases, and Prop. 2.3 (`K = K̃ + G - ⟨P, N⟩ H`). |
| [`InducedSurface.lean`](Papers/arxiv_2405_12831/InducedSurface.lean) | Induced Riemannian $2$-manifold `InducedSurface` (`TauCeti.WithMetric`) and `inducedSurfaceImmersion` for regular parametric surfaces `σ : ℝ² → ℝ³`, intrinsic `surfaceCanonicalSnmSecCurvature`, coordinate bridges to `gaussCurvature`/`meanCurvature`, translation invariance (Remark 2.4), and `K = K̃ ↔ G = ⟨P, N⟩ H`. |
| [`GraphExamples.lean`](Papers/arxiv_2405_12831/GraphExamples.lean) | Orthogonal covariance (`quarterTurnX` rigid-motion non-invariance, Remark 2.4), Cor. 2.5(1) affine planes, and Example 2.6 (`separableGraph`, `exampleLogCosGraph`, `logCosProductGraph`, Fig. 1). |
| [`CylindricalCurvature.lean`](Papers/arxiv_2405_12831/CylindricalCurvature.lean) | General cylindrical surfaces (`cylindricalSurface`), Frenet curvature, Cor. 2.5(2) & Cor. 3.2 (`K = K̃ = 1 / 2` for parallel rulings), Thm. 3.1, and `xzCylindricalSurface` Riccati ODE `z'' = z'² - 2 K`. |
| [`CylindricalClassification.lean`](Papers/arxiv_2405_12831/CylindricalClassification.lean) | Explicit forward cylindrical profiles for Cor. 3.3 (`cylPosCosh*`, `cylPosSinh*`, `cylZero*`, `cylNeg*`) and counterexamples (`cylPosSinh_one_eighth_counterexample`, `cylZeroPaperMinusX`, `cylNegPaperX`). |
| [`CylindricalExplicitClassification.lean`](Papers/arxiv_2405_12831/CylindricalExplicitClassification.lean) | Full local 4-branch classification `xzCylindrical_constant_curvature_classification` (Cor. 3.3). |
| [`CylindricalSpecialCases.lean`](Papers/arxiv_2405_12831/CylindricalSpecialCases.lean) | Cor. 3.4 explicit classifications for `K = 1 / 2` (`grimReaper*`) and `K = -1 / 2` (`cylNegHalfSmoothX`), `arccot` discrepancy counterexample (`cylNegHalfPaperX`), and grim-reaper sign counterexample (`grimReaperNegLogCosZ`). |
| [`RotationalCurvature.lean`](Papers/arxiv_2405_12831/RotationalCurvature.lean) | General-axis (`axisRotationalSurface`) and `z`-axis (`zRotationalSurface`) rotational surfaces, Thm. 4.1 (`plane` or `C = ±axis`), Eq. `(12)`, and Prop. 4.2. |
| [`RotationalClassification.lean`](Papers/arxiv_2405_12831/RotationalClassification.lean) | Thm. 4.3 straight-line / zero-curvature classifications (under `C = ±∂_z` and general unit `C`) with `∂_x` counterexample (`zRotational_line_counterexample_unitX`), and Thm. 4.4 (`not_constant_curvature_zRotational_const_nonzero_profileCurvature`). |
| [`OrthogonalRotationalSeries.lean`](Papers/arxiv_2405_12831/OrthogonalRotationalSeries.lean) | Thm. 4.5 (`ortProfile`, `ortAxisSurface` via convergent Briot–Bouquet power series with `K = 1 / 2` across the `z`-axis) and Note 6 counterexample (`errAxisSurface` solving the printed first-integral and quadratic ODEs in Theorem 4.5's proof with `K > 1 / 2` off-axis). |

## Source Correspondence

| Source Reference (`arXiv:2405.12831v1`) | Formalized Lean Declarations |
| :--- | :--- |
| Sec. 1, Def. 1.1–1.2, Eqs. `(1)`–`(3)` | `CovariantDerivative.semiSymmetricNonMetricConnection`, `symmSectionalCurvature`, `symmPlaneSectionalCurvature`, `canonicalSnmConnection`, `IsCanonicalSnmConnection` |
| Sec. 2, Prop. 2.1, Remark 2.2 | `symmPlaneSectionalCurvature_canonicalSnmConnection_mem_Icc`, `..._eq_zero_iff`, `..._eq_half_iff`, `IsCanonicalSnmConnection.snmScalarCurvature3_eq_one` |
| Sec. 2, Prop. 2.3, Eqs. `(6)`–`(7)` | `inner_curvatureTensor_semiSymmetricNonMetricConnection_codim_one`, `symmPlaneSectionalCurvature_snm_surface_eq`, `surfaceCanonicalSnmSecCurvature_eq` |
| Sec. 2, Remark 2.4 | `surfaceCanonicalSnmSecCurvature_add_const`, `surfaceCanonicalSnmSecCurvature_comp_isometry`, `ambient_and_surfaceCanonicalSnmSecCurvature_not_rigid_motion_invariant` |
| Sec. 2, Cor. 2.5(1) | `surfaceCanonicalSnmSecCurvature_affinePlaneSurface`, `..._nonneg`, `..._eq_zero_iff`, `..._eq_half_iff` |
| Sec. 2, Cor. 2.5(2) | `surfaceSnmSecCurvature_cylindricalSurface_eq_ambient_of_mem_span`, `surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_ambient_of_parallel` |
| Sec. 2, Example 2.6, Eq. `(8)`, Fig. 1 | `surfaceCanonicalSnmSecCurvature_separableGraph_eq_ambient_iff`, `existsUnique_separation_constant_of_separableGraph_pde`, `surfaceCanonicalSnmSecCurvature_exampleLogCosGraph_eq_ambient`, `surfaceCanonicalSnmSecCurvature_logCosProductGraph_eq_ambient` |
| Sec. 3, Eq. `(9)`, Thm. 3.1 | `cylindricalSurface`, `surfaceCanonicalSnmSecCurvature_cylindricalSurface`, `surfaceCanonicalSnmSecCurvature_xzCylindricalSurface_eq_const_iff` |
| Sec. 3, Cor. 3.2 | `surfaceCanonicalSnmSecCurvature_cylindricalSurface_eq_half_of_parallel` |
| Sec. 3, Cor. 3.3, Fig. 2 | `surfaceCanonicalSnmSecCurvature_cylPosCosh`, `..._cylPosSinh`, `..._cylZero`, `..._cylNeg`, `xzCylindrical_constant_curvature_classification` (plus counterexamples in [Formalization Notes](#formalization-notes)) |
| Sec. 3, Cor. 3.4 | `xzCylindrical_classification_of_half`, `grimReaperZ_eq_log_cos_grimReaperX`, `xzCylindrical_classification_of_neg_half` (plus counterexamples in [Formalization Notes](#formalization-notes)) |
| Sec. 4, Thm. 4.1 | `constant_curvature_zRotationalSurface_plane_or_parallel`, `constant_curvature_axisRotationalSurface_plane_or_parallel` |
| Sec. 4, Eq. `(12)` & Prop. 4.2 | `surfaceCanonicalSnmSecCurvature_zRotationalSurface_euclid3UnitZ`, `zRotationalSurface_constCurvature_factors_not_identically_zero` |
| Sec. 4, Thm. 4.3 | `zRotational_straightLine_classification_unitZ`, `zRotational_straightLine_classification`, `zRotational_zero_profileCurvature_classification`, `zRotational_line_counterexample_unitX` |
| Sec. 4, Thm. 4.4 | `not_constant_curvature_zRotational_circle`, `not_constant_curvature_zRotational_const_nonzero_profileCurvature` |
| Sec. 4, Eq. `(13)` & Thm. 4.5 | `ortProfile_briotBouquet_ode`, `surfaceCanonicalSnmSecCurvature_ortAxisSurface_euclid3UnitZ`, `exists_rotationalSurface_constCurvature_half_orthogonal_axis`, `half_lt_surfaceCanonicalSnmSecCurvature_errAxisSurface` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2405_12831
lake exe axioms --module Papers.arxiv_2405_12831
```

## Formalization Notes

All compiled references below refer to `arXiv:2405.12831v1`
(`Manuscript-Aydin,Lopez,Mihai.tex`) of Muhittin Evren Aydin,
Rafael López, and Adela Mihai, *Constant sectional curvature surfaces with a semi-symmetric
non-metric connection* (DOI `10.1016/j.jmaa.2024.128795`, CC BY 4.0). Each item below documents a
place where the printed formula or statement in `arXiv:2405.12831v1` requires correction or
refinement under the paper's standing assumptions, together with a compiling Lean 4 counterexample on
genuine geometric carriers and the proved sharp statement under standard Lean axioms.

---

### 1. Corollary 3.3(1): Omitted `sinh`-branch for `0 < K < 1 / 2`

- **Compiled location**: Sec. 3, Corollary 3.3(1).
- **Printed statement**: For `K > 0`, Corollary 3.3(1) lists only the hyperbolic-cosine profile
  `z(s) = -log(cosh(√(2K) s))` (up to translations and parameter shifts/reflections).
- **Mathematical discrepancy**: Solving the Riccati ODE `z'' = z'² - 2 K` with `z'² < 1` admits a
  second solution family `z(s) = -log(sinh(√(2K) s))` (where `|z'(s)| = √(2K) coth(√(2K) s) >
  √(2K)`, whereas the `cosh`-branch satisfies `|z'(s)| < √(2K)`). For `K ≥ 1 / 2`, unit speed
  `x'² + z'² = 1` forces `|z'| ≤ 1 ≤ √(2K)` and rules out the `sinh`-branch; for `0 < K < 1 / 2`,
  however, the open domain `{s > 0 : 2 K coth²(√(2K) s) < 1}` (`cylPosSinhDomain K`) is nonempty
  and generates smooth, unit-speed, non-planar cylindrical surfaces of constant curvature `K` that
  are disjoint up to translations/shifts from the `cosh`-branch.
- **Lean counterexample**: `cylPosSinh_one_eighth_counterexample`
  (`Papers/arxiv_2405_12831/CylindricalClassification.lean`) proves at `K = 1 / 8` that on
  `cylPosSinhDomain (1 / 8)` (containing `s = 4`), `(cylPosSinhX 4 (1 / 8), cylPosSinhZ (1 / 8))`
  is smooth, unit-speed, and non-planar with constant canonical snm sectional curvature `1 / 8`,
  satisfies `√(2 · (1 / 8)) < |z'(s)|` everywhere on its domain, and agrees with no shift
  `z₀ + cylPosCoshZ (1 / 8) (s - c)`.
- **Formalized repair**: `xzCylindrical_constant_curvature_classification`
  (`Papers/arxiv_2405_12831/CylindricalExplicitClassification.lean`) includes both the `cosh`-branch
  (`K > 0`) and the `sinh`-branch (`0 < K < 1 / 2`), matching the unique `K = 1 / 2` classification
  in Corollary 3.4(1) (`xzCylindrical_classification_of_half`).

---

### 2. Corollary 3.3(2): Missing parentheses in the `K = 0` minus-branch

- **Compiled location**: Sec. 3, Corollary 3.3(2).
- **Printed statement**: `γ(s) = (± tan⁻¹(√(s² - 1)) - √(s² - 1), -log(s))`.
- **Mathematical discrepancy**: Integrating `x'(s) = ± √(1 - 1 / s²) = ± √(s² - 1) / s` yields
  `x(s) = ± (tan⁻¹(√(s² - 1)) - √(s² - 1))` (with parentheses around the difference; note that
  Figure 2 middle, `fig22.png`, actually plots the parenthesized formula). Without parentheses,
  `-tan⁻¹(√(s² - 1)) - √(s² - 1)` is neither unit-speed nor constant-curvature `0`.
- **Lean counterexample**: `speed_sq_cylZeroPaperMinus_two` and
  `surfaceCanonicalSnmSecCurvature_cylZeroPaperMinus_two`
  (`Papers/arxiv_2405_12831/CylindricalClassification.lean`) prove that
  `(cylZeroPaperMinusX, cylZeroZ)` on `(1, ∞)` is regular and non-planar, yet at `(2, 0)` has
  speed squared `7 / 3 ≠ 1` and canonical snm sectional curvature `2 / 49 ≠ 0`.
- **Formalized repair**: `cylZeroX`, `surfaceCanonicalSnmSecCurvature_cylZero`, and
  `xzCylindrical_constant_curvature_classification` place the `±` sign outside
  `arctan(√(s² - 1)) - √(s² - 1)`.

---

### 3. Corollary 3.3(3): Sign error in the `K < 0` radicand

- **Compiled location**: Sec. 3, Corollary 3.3(3).
- **Printed statement**:
  `γ(s) = (∫ˢ √(1 - 2 K tan²(√(-2K) t)) dt, -log(cos(√(-2K) s)))` for `K < 0`.
- **Mathematical discrepancy**: Because `z'(s) = √(-2K) tan(√(-2K) s)`, one has
  `z'(s)² = -2 K tan²(√(-2K) s)`, so `x'(s)² = 1 - z'(s)² = 1 + 2 K tan²(√(-2K) s)` (not
  `1 - 2 K tan²(√(-2K) s)`). For `K < 0`, the printed radicand exceeds `1` and fails both unit speed
  and constant curvature `K`.
- **Lean counterexample**: `speed_sq_cylNegPaper_pi_div_six` and
  `surfaceCanonicalSnmSecCurvature_cylNegPaper_pi_div_six`
  (`Papers/arxiv_2405_12831/CylindricalClassification.lean`) show that at `K = -1 / 2` and
  `(π / 6, 0) ∈ (-π / 4, π / 4) × ℝ`, `(cylNegPaperX, cylNegZ (-1 / 2))` is regular and non-planar
  with speed squared `5 / 3 ≠ 1` and canonical snm sectional curvature `-7 / 50 ≠ -1 / 2`.
- **Formalized repair**: `cylNegX`, `surfaceCanonicalSnmSecCurvature_cylNeg`, and
  `xzCylindrical_constant_curvature_classification` use `√(1 + 2 K tan²(√(-2K) t))`.

---

### 4. Corollary 3.4(2) and grim-reaper remark: `arccot` branch reversal and Cartesian sign

- **Compiled location**: Sec. 3, Corollary 3.4(2) and the grim-reaper remark following it.
- **Printed statements**:
  1. Corollary 3.4(2) gives for `K = -1 / 2`:
     `γ(s) = (√2 sin⁻¹(√2 sin s) - cot⁻¹(√(cot² s - 1)), -log cos s)`.
  2. The remark following Corollary 3.4 states that the usual Cartesian parametrization of the grim reaper (`K = 1 / 2`) is
     `y(x) = -log(cos x)`.
- **Mathematical discrepancies**:
  1. The correct unit-speed antiderivative of `√(1 - tan² s)` across the full interval
     `(-π / 4, π / 4)` is `√2 arcsin(√2 sin s) - arcsin(tan s)`. On `(0, π / 4)` where `cot s > 0`,
     `arccot(√(cot² s - 1)) = arcsin(tan s)` (`cylNegHalfPaperX_eq_smooth_on_pos`), so the printed formula
     holds up to translation on `(0, π / 4)`. On `(-π / 4, 0)` where `tan s < 0`, however,
     `arccot(√(cot² s - 1)) = arcsin(-tan s)` reverses the derivative sign of the second term,
     breaking unit speed and `K = -1 / 2`.
  2. Substituting `x = arctan(sinh s)` into `z(s) = -log(cosh s)` gives `cos x = (cosh s)⁻¹` and
     hence `z = +log(cos x)`; the reflected curve `y(x) = -log(cos x) = +log(cosh s)` has
     curvature `K = -1 / 2` rather than `1 / 2`.
- **Lean counterexamples**:
  - `speed_sq_cylNegHalfPaper_neg_pi_div_six` and `surfaceCanonicalSnmSecCurvature_cylNegHalfPaper_neg`
    (`Papers/arxiv_2405_12831/CylindricalSpecialCases.lean`) prove that on `(-π / 4, 0)`,
    `(cylNegHalfPaperX, cylNegHalfZ)` is regular and non-planar, yet at `(-π / 6, 0)` has speed
    squared `17 ≠ 1` and canonical snm sectional curvature `-1 / 578 ≠ -1 / 2`.
  - `surfaceCanonicalSnmSecCurvature_grimReaperNegLogCos_zero` proves that the unit-speed curve
    `(grimReaperX, fun s ↦ -Real.log (Real.cos (grimReaperX s)))` has canonical snm sectional
    curvature `-1 / 2 ≠ 1 / 2` at `(0, 0)`.
- **Formalized repairs**: `cylNegHalfSmoothX`, `surfaceCanonicalSnmSecCurvature_cylNegHalfSmooth`,
  and `xzCylindrical_classification_of_neg_half` across `(-π / 4, π / 4)`; and
  `grimReaperZ_eq_log_cos_grimReaperX` (`grimReaperZ s = Real.log (Real.cos (grimReaperX s))`).

---

### 5. Theorem 4.3: Unstated `C = ±∂_z` specialization (and cylinder radius typo)

- **Compiled location**: Sec. 4, Theorem 4.3.
- **Printed statement**: Theorem 4.3 assumes only *"Let `∇̃` be a canonical snm-connection and `M`
  be a rotational surface about the `z`-axis"*, concluding *"either `M` is a circular cylinder and
  `K = 1 / 2`, or `M` is a horizontal plane and `K = 0`."* Additionally, Case 1 in the proof
  states that `γ(s) = (c₁, ± s + c₂)` generates a circular cylinder of radius `√c₁`.
- **Mathematical discrepancies**:
  1. By Theorem 4.1, a horizontal plane `z = c₂` is rotational about the `z`-axis
     and has constant curvature `K = (1 - ⟨C, ∂_z⟩²) / 2 ∈ [0, 1 / 2]` for *every* unit constant
     vector `C`, not only `C = ±∂_z`. Thus `K = 0` for a horizontal plane requires the standing
     reduction `C = ±∂_z` made immediately after Theorem 4.1; for example, with `C = ∂_x` a horizontal plane has
     `K = 1 / 2 ≠ 0`.
  2. When `cos θ = 0`, the `z`-rotational surface generated by `(c₁, 0, c₂ ± s)` satisfies
     `x² + y² = c₁²`, so the cylinder radius is `c₁` (not `√c₁`).
- **Lean counterexample**: `zRotational_line_counterexample_unitX`
  (`Papers/arxiv_2405_12831/RotationalClassification.lean`) constructs the `z`-rotational surface
  generated by `(s, 0)` (`s > 0`) under `canonicalSnmConnection euclid3UnitX`, showing that it
  has straight-line profile (`profileCurvature = 0`), is a horizontal plane (not a cylinder), and
  has constant canonical snm sectional curvature `1 / 2 ≠ 0`.
- **Formalized repairs**: `zRotational_straightLine_classification_unitZ` and
  `zRotational_zero_profileCurvature_classification_unitZ` formalize the sharp statement under
  `C = ±euclid3UnitZ`; `zRotational_straightLine_classification` and
  `zRotational_zero_profileCurvature_classification` classify straight-line rotational surfaces for
  arbitrary unit `C`; and `zRotationalSurface_lineProfile_cylinder_locus` verifies `x² + y² = c₁²`.

---

### 6. Eq. `(13)` and Theorem 4.5 proof: Dropped `x'` factor in the `K = 1 / 2` ODE

- **Compiled location**: Sec. 4, Eq. `(13)` and Theorem 4.5 proof.
- **Printed statement**: Eq. `(13)` writes `κ = x'(x + z') / (2 z' - x x')`, leading in the
  proof of Theorem 4.5 to `(2 z' - x) z'' / (1 + z'²)^(3/2) = (x √(1 + z'²) + z') /
  √(1 + z'²)`, its first integral `(2 z' - x) z' / √(1 + z'²) = 2 (√(1 + z'²) - 1) + x² / 2`,
  and the quadratic equation `(4 x² - (x² - 4)²) z'² + 16 x z' + 16 - (x² - 4)² = 0`.
- **Mathematical discrepancy**: Substituting `K = 1 / 2` and `(x')² + (z')² = 1` into Eq.
  `(12)` actually yields `(2 z' - x x') κ = x - x (z')² + x' z' = x'(x x' + z')`, so an
  `x'` factor inside `x x' + z'` (and inside `2 z' - x x'`) is missing in Eq. `(13)` and
  the graph ODEs in the proof of Theorem 4.5. **Theorem 4.5 itself remains true**: the exact Eq. `(12)` graph ODE
  `(2 u' - x) u'' = (x + u')(1 + u'²)` is solved near `x = 0` by a convergent Briot–Bouquet series.
  By contrast, the smooth rotational surface generated by the explicit solution of the printed first-integral and quadratic ODEs
  has canonical snm sectional curvature strictly greater than `1 / 2` at every off-axis point.
- **Lean counterexample**: `errHeight` / `errAxisSurface` on `errDisk` (`B(0, 1) ⊂ ℝ²`) in
  `Papers/arxiv_2405_12831/OrthogonalRotationalSeries.lean` proves that `errHeight` is smooth,
  even (`errHeight 0 = 0`, `deriv errHeight 0 = 0`), meets the `z`-axis orthogonally, and solves
  both the paper's printed first-integral equation (`errHeight_solves_paper_first_int`) and
  quadratic ODE (`errHeight_solves_paper_quad`) everywhere on `(-1, 1)`, yet satisfies
  `surfaceCanonicalSnmSecCurvature_errAxisSurface_eq`
  (`K = 1 / 2 + (√(1 + z'²) - 1) / (2 (1 + z'²)) > 1 / 2`) for all off-axis points
  (`half_lt_surfaceCanonicalSnmSecCurvature_errAxisSurface`), instantiated concretely at `(1 / 2, 0)`
  in `surfaceCanonicalSnmSecCurvature_errAxisSurface_half_zero_ne`.
- **Formalized proof of Theorem 4.5**: `ortProfile`, `ortProfile_briotBouquet_ode`,
  `ortAxisSurface`, `surfaceCanonicalSnmSecCurvature_ortAxisSurface_euclid3UnitZ`, and
  `exists_rotationalSurface_constCurvature_half_orthogonal_axis` prove Theorem 4.5 unconditionally
  under standard Lean axioms from the exact Eq. `(12)` Briot–Bouquet power series.
