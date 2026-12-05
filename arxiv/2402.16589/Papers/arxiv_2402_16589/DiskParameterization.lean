module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Apel, Philipp Zilk, "Isogeometric
   analysis of the Laplace eigenvalue problem on circular sectors: Regularity properties, graded
   meshes & variational crimes", arXiv:2402.16589, https://arxiv.org/abs/2402.16589, DOI:
   https://doi.org/10.1016/j.camwa.2024.09.018. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.16589/README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSpline

/-!
# Single-Patch NURBS Parameterization of the Slit Unit Disk

Formalization of the single-patch polar-like NURBS parameterization `F` of the unit disk with a
crack on the positive horizontal semi-axis, its coarse knot vectors, weights, control points,
explicit Appendix A closed-form B-spline formulas, partition of unity, weight-function bounds,
and the Table 2 control-point erratum counterexample from Thomas Apel and Philipp Zilk,
*Isogeometric analysis of the Laplace eigenvalue problem on circular sectors: Regularity
properties, graded meshes & variational crimes* (`arXiv:2402.16589`).

## Main declarations

* Coarse knot vectors, weights, control points, and NURBS map: `coarseKnot1`, `coarseKnot2`,
  `monotone_coarseKnot1`, `monotone_coarseKnot2`, `diskWeights`, `diskWeights_fst_zero`,
  `diskWeights_pos`, `diskControlPoints`, `diskControlPoints_fst_zero`,
  `diskControlPoints_fst_one`, `table2LiteralControlPoints`, `table2Literal_norm_sq_at_eighth`,
  `table2Literal_norm_ne_one`, `radialBSpline`, `angularBSpline`, `diskBSplineBasis`,
  `diskWeightFn`, `unitWeightFn`, `diskNURBSBasis`, `diskParam`.
* Appendix A closed-form B-splines, partition of unity, and weight bounds:
  `radialBSpline_zero_eq`, `radialBSpline_one_eq`, `radialBSpline_nonneg`,
  `sum_radialBSpline_eq_one`, `quarter_of_mem_Icc`, `angularBSpline_eq_quarter`,
  `angularBSpline_eq_zero_of_notMem`, `angularBSpline_zero_eq` through `angularBSpline_eight_eq`,
  `angularBSpline_breakpoints`, `angularBSpline_nonneg`, `sum_angularBSpline_eq_one`,
  `diskBSplineBasis_nonneg`, `sum_diskBSplineBasis_eq_one`, `diskWeightFn_eq_unitWeightFn`,
  `unitWeightFn_eq_explicit`, `unitWeightFn_quarter`, `unitWeightFn_bounds`, `unitWeightFn_pos`,
  `diskWeightFn_bounds`, `sum_diskNURBSBasis_eq_one`.

## Source correspondence

`2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`):
* Sections 3.1–3.2 (`\label{subsec: univariate splines}`,
  `\label{sec: Definition multivariate splines}`, `\label{subsec: B-spline and NURBS surfaces}`):
  B-spline and NURBS framework via `PaperLib.NumericalAnalysis.Approximation.BSpline`.
* Section 4.1 (`\label{subsection: Parameterization}`, Table 2
  `\label{tab: Control points and weights for unit disk with crack}`):
  `coarseKnot1`, `coarseKnot2`, `diskWeights`, `diskControlPoints`, `radialBSpline`,
  `angularBSpline`, `diskBSplineBasis`, `diskWeightFn`, `diskNURBSBasis`, `diskParam`.
* Appendix A (`\label{sec: appendix explicit representation}`): `radialBSpline_zero_eq`,
  `radialBSpline_one_eq`, `angularBSpline_zero_eq` through `angularBSpline_eight_eq`,
  `diskWeightFn_eq_unitWeightFn`, `unitWeightFn_eq_explicit`, `unitWeightFn_bounds`.

## Formalization notes

In `2024_ApelZilk_CAMWA_preprint.tex` (`arXiv:2402.16589`),
Table 2 (`\label{tab: Control points and weights for unit disk with crack}`, lines 939–960) and
Figure 2b (`\label{fig: control points}`, lines 915–923, showing `(2.56066, 2.56066)` etc. around
`(1.5, 1.5)`, i.e. `(± 1 / √2, ± 1 / √2)` up to scale) list diagonal outer control points
`(± 1 / √2, ± 1 / √2)` with weights `1 / √2` at indices `i₂ ∈ {2, 4, 6, 8}` (1-based). Under
the rational NURBS formula, those values produce homogeneous weights `w · c = (± 1 / 2, ± 1 / 2)`
and do not map onto the unit circle (`table2Literal_norm_ne_one` verifies radial norm squared
`12 - 8 * √2 < 1` at `(1, 1 / 8)`). The standard 9-point NURBS circle parameterization actually
used in Appendix A (lines 1994–1995) and Appendix B (lines 2027–2039) places those diagonal control
points at the circumscribed square vertices `(± 1, ± 1)` (`diskControlPoints`).
-/

public section

namespace Papers.arxiv_2402_16589

/-! ### 1. Coarse Knot Vectors, Weights, Control Points, and NURBS Parameterization -/

/-- Coarse linear open knot vector `Ξ₁⁰ = {0, 0, 1, 1}` extended monotonically for `j ≥ 2`. -/
def coarseKnot1 (j : ℕ) : ℝ := if j ≤ 1 then 0 else 1
theorem coarseKnot1_def : coarseKnot1 = fun j ↦ if j ≤ 1 then 0 else 1 := by rfl
@[simp, grind =] theorem coarseKnot1_apply (j : ℕ) :
    coarseKnot1 j = if j ≤ 1 then 0 else 1 := by rfl

/-- Monotonicity of the coarse radial knot sequence `coarseKnot1`. -/
theorem monotone_coarseKnot1 : Monotone coarseKnot1 := by
  intro i j hij; simp only [coarseKnot1_apply]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

/-- Coarse quadratic open knot vector `Ξ₂⁰ = {0, 0, 0, 1/4, 1/4, 1/2, 1/2, 3/4, 3/4, 1, 1, 1}`
for indices `0..11`, extended by `1` for `j ≥ 12`. -/
noncomputable def coarseKnot2 (j : ℕ) : ℝ :=
  if j ≤ 2 then 0 else if j ≤ 4 then 1 / 4 else if j ≤ 6 then 1 / 2
  else if j ≤ 8 then 3 / 4 else 1
theorem coarseKnot2_def : coarseKnot2 = fun j ↦
    if j ≤ 2 then 0 else if j ≤ 4 then 1 / 4 else if j ≤ 6 then 1 / 2
    else if j ≤ 8 then 3 / 4 else 1 := by rfl
@[simp, grind =] theorem coarseKnot2_apply (j : ℕ) : coarseKnot2 j =
    if j ≤ 2 then 0 else if j ≤ 4 then 1 / 4 else if j ≤ 6 then 1 / 2
    else if j ≤ 8 then 3 / 4 else 1 := by rfl

/-- Monotonicity of the coarse angular knot sequence `coarseKnot2`. -/
theorem monotone_coarseKnot2 : Monotone coarseKnot2 := by
  intro i j hij; simp only [coarseKnot2_apply]
  split_ifs <;> (try omega) <;> norm_num

/-- Coarse NURBS weights `w_{(i₁, i₂)}`, equal to `1` for even `i₂` and `1 / √2`
for odd `i₂`, independent of `i₁ : Fin 2`. -/
noncomputable def diskWeights (i : Fin 2 × Fin 9) : ℝ :=
  if i.2.1 % 2 = 0 then 1 else 1 / Real.sqrt 2
theorem diskWeights_def :
    diskWeights = fun i : Fin 2 × Fin 9 ↦ if i.2.1 % 2 = 0 then 1 else 1 / Real.sqrt 2 := by rfl
@[simp, grind =] theorem diskWeights_apply (i : Fin 2 × Fin 9) :
    diskWeights i = if i.2.1 % 2 = 0 then 1 else 1 / Real.sqrt 2 := by rfl

/-- Independence of `diskWeights` from the radial index `i₁`. -/
theorem diskWeights_fst_zero (i₂ : Fin 9) : diskWeights (0, i₂) = diskWeights (1, i₂) := by rfl

/-- Strict positivity of every NURBS weight in `diskWeights`. -/
theorem diskWeights_pos (i : Fin 2 × Fin 9) : 0 < diskWeights i := by
  rw [diskWeights_apply]; split_ifs <;> positivity

/-- Coarse NURBS control points `c_{(i₁, i₂)}` in `EuclideanSpace ℝ (Fin 2)`: `0` on the singular
inner layer `i₁ = 0` and the circumscribed-square vertices on the outer layer `i₁ = 1`. -/
def diskControlPoints (i : Fin 2 × Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  if i.1 = 0 then 0
  else ![!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[-1, 1], !₂[-1, 0],
    !₂[-1, -1], !₂[0, -1], !₂[1, -1], !₂[1, 0]] i.2
theorem diskControlPoints_def : diskControlPoints = fun i : Fin 2 × Fin 9 ↦
    if i.1 = 0 then 0
    else ![!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[-1, 1], !₂[-1, 0],
      !₂[-1, -1], !₂[0, -1], !₂[1, -1], !₂[1, 0]] i.2 := by rfl

/-- Every inner-layer control point `diskControlPoints (0, i₂)` vanishes at the origin. -/
@[simp, grind =]
theorem diskControlPoints_fst_zero (i₂ : Fin 9) : diskControlPoints (0, i₂) = 0 := by rfl

/-- Outer-layer control points `diskControlPoints (1, i₂)` at `i₂ : Fin 9`. -/
theorem diskControlPoints_fst_one (i₂ : Fin 9) : diskControlPoints (1, i₂) =
    ![!₂[1, 0], !₂[1, 1], !₂[0, 1], !₂[-1, 1], !₂[-1, 0],
      !₂[-1, -1], !₂[0, -1], !₂[1, -1], !₂[1, 0]] i₂ := by
  simp [diskControlPoints_def]

/-- Outer-inscribed control points putting `(± 1 / √2, ± 1 / √2)` at odd `i₂` for `i₁ = 1`. -/
noncomputable def table2LiteralControlPoints (i : Fin 2 × Fin 9) : EuclideanSpace ℝ (Fin 2) :=
  if i.1 = 0 then 0
  else ![!₂[1, 0], !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2], !₂[0, 1],
    !₂[-1 / Real.sqrt 2, 1 / Real.sqrt 2], !₂[-1, 0],
    !₂[-1 / Real.sqrt 2, -1 / Real.sqrt 2], !₂[0, -1],
    !₂[1 / Real.sqrt 2, -1 / Real.sqrt 2], !₂[1, 0]] i.2
theorem table2LiteralControlPoints_def :
    table2LiteralControlPoints = fun i : Fin 2 × Fin 9 ↦
      if i.1 = 0 then 0
      else ![!₂[1, 0], !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2], !₂[0, 1],
        !₂[-1 / Real.sqrt 2, 1 / Real.sqrt 2], !₂[-1, 0],
        !₂[-1 / Real.sqrt 2, -1 / Real.sqrt 2], !₂[0, -1],
        !₂[1 / Real.sqrt 2, -1 / Real.sqrt 2], !₂[1, 0]] i.2 := by rfl

/-- Inner-layer inscribed control points `table2LiteralControlPoints (0, i₂)` vanish at the
origin. -/
@[simp, grind =] theorem table2LiteralControlPoints_fst_zero (i₂ : Fin 9) :
    table2LiteralControlPoints (0, i₂) = 0 := by rfl

/-- Outer-layer inscribed control points `table2LiteralControlPoints (1, i₂)` at `i₂ : Fin 9`. -/
theorem table2LiteralControlPoints_fst_one (i₂ : Fin 9) : table2LiteralControlPoints (1, i₂) =
    ![!₂[1, 0], !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2], !₂[0, 1],
      !₂[-1 / Real.sqrt 2, 1 / Real.sqrt 2], !₂[-1, 0],
      !₂[-1 / Real.sqrt 2, -1 / Real.sqrt 2], !₂[0, -1],
      !₂[1 / Real.sqrt 2, -1 / Real.sqrt 2], !₂[1, 0]] i₂ := by
  simp [table2LiteralControlPoints_def]

/-- Univariate linear radial B-spline basis function `\hat B_{i₁, 1}(ζ₁)` on `coarseKnot1`. -/
noncomputable def radialBSpline (i₁ : Fin 2) (ζ₁ : ℝ) : ℝ :=
  BSpline.clampedBasis coarseKnot1 1 1 i₁.1 ζ₁
theorem radialBSpline_def (i₁ : Fin 2) :
    radialBSpline i₁ = fun ζ₁ ↦ BSpline.clampedBasis coarseKnot1 1 1 i₁.1 ζ₁ := by rfl
@[simp, grind =] theorem radialBSpline_apply (i₁ : Fin 2) (ζ₁ : ℝ) :
    radialBSpline i₁ ζ₁ = BSpline.clampedBasis coarseKnot1 1 1 i₁.1 ζ₁ := by rfl

/-- Univariate quadratic angular B-spline basis function `\hat B_{i₂, 2}(ζ₂)` on `coarseKnot2`. -/
noncomputable def angularBSpline (i₂ : Fin 9) (ζ₂ : ℝ) : ℝ :=
  BSpline.clampedBasis coarseKnot2 2 8 i₂.1 ζ₂
theorem angularBSpline_def (i₂ : Fin 9) :
    angularBSpline i₂ = fun ζ₂ ↦ BSpline.clampedBasis coarseKnot2 2 8 i₂.1 ζ₂ := by rfl
@[simp, grind =] theorem angularBSpline_apply (i₂ : Fin 9) (ζ₂ : ℝ) :
    angularBSpline i₂ ζ₂ = BSpline.clampedBasis coarseKnot2 2 8 i₂.1 ζ₂ := by rfl

/-- Tensor-product bivariate B-spline basis `\hat B_{(i₁, i₂), (1, 2)}` on `[0, 1]²`. -/
noncomputable def diskBSplineBasis : Fin 2 × Fin 9 → ℝ × ℝ → ℝ :=
  BSpline.tensorBasis radialBSpline angularBSpline
theorem diskBSplineBasis_def :
    diskBSplineBasis = BSpline.tensorBasis radialBSpline angularBSpline := by rfl
@[simp, grind =] theorem diskBSplineBasis_apply (i : Fin 2 × Fin 9) (ζ : ℝ × ℝ) :
    diskBSplineBasis i ζ = radialBSpline i.1 ζ.1 * angularBSpline i.2 ζ.2 := by rfl

/-- Bivariate NURBS weight function `W(ζ)` over `diskWeights` and `diskBSplineBasis`. -/
noncomputable def diskWeightFn (ζ : ℝ × ℝ) : ℝ :=
  NURBS.weightSum diskWeights (fun i ↦ diskBSplineBasis i ζ)
theorem diskWeightFn_def :
    diskWeightFn = fun ζ ↦ NURBS.weightSum diskWeights (fun i ↦ diskBSplineBasis i ζ) := by rfl
@[simp, grind =] theorem diskWeightFn_apply (ζ : ℝ × ℝ) :
    diskWeightFn ζ = NURBS.weightSum diskWeights (fun i ↦ diskBSplineBasis i ζ) := by rfl

/-- Univariate angular NURBS weight function `w(ζ₂)` depending solely on `ζ₂`. -/
noncomputable def unitWeightFn (ζ₂ : ℝ) : ℝ :=
  NURBS.weightSum (fun i₂ ↦ diskWeights (1, i₂)) (fun i₂ ↦ angularBSpline i₂ ζ₂)
theorem unitWeightFn_def : unitWeightFn = fun ζ₂ ↦
    NURBS.weightSum (fun i₂ ↦ diskWeights (1, i₂)) (fun i₂ ↦ angularBSpline i₂ ζ₂) := by rfl
@[simp, grind =] theorem unitWeightFn_apply (ζ₂ : ℝ) : unitWeightFn ζ₂ =
    NURBS.weightSum (fun i₂ ↦ diskWeights (1, i₂)) (fun i₂ ↦ angularBSpline i₂ ζ₂) := by rfl

/-- Bivariate rational NURBS basis function `\hat N_{i, (1, 2)}(ζ)`. -/
noncomputable def diskNURBSBasis (i : Fin 2 × Fin 9) (ζ : ℝ × ℝ) : ℝ :=
  NURBS.basis diskWeights (fun j ↦ diskBSplineBasis j ζ) i
theorem diskNURBSBasis_def (i : Fin 2 × Fin 9) :
    diskNURBSBasis i = fun ζ ↦ NURBS.basis diskWeights (fun j ↦ diskBSplineBasis j ζ) i := by rfl
@[simp, grind =] theorem diskNURBSBasis_apply (i : Fin 2 × Fin 9) (ζ : ℝ × ℝ) :
    diskNURBSBasis i ζ = NURBS.basis diskWeights (fun j ↦ diskBSplineBasis j ζ) i := by rfl

/-- Single-patch NURBS geometry parameterization `F : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)` of the
slit unit disk. -/
noncomputable def diskParam (ζ : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  NURBS.point diskWeights (fun i ↦ diskBSplineBasis i ζ) diskControlPoints
theorem diskParam_def : diskParam = fun ζ ↦
    NURBS.point diskWeights (fun i ↦ diskBSplineBasis i ζ) diskControlPoints := by rfl
@[simp, grind =] theorem diskParam_apply (ζ : ℝ × ℝ) :
    diskParam ζ = NURBS.point diskWeights (fun i ↦ diskBSplineBasis i ζ) diskControlPoints := by rfl

/-! ### 2. Appendix A Explicit Formulas, Partition of Unity, and Weight Bounds -/

private theorem coarseKnot1_evals :
    coarseKnot1 0 = 0 ∧ coarseKnot1 1 = 0 ∧ coarseKnot1 2 = 1 ∧ coarseKnot1 3 = 1 ∧
      coarseKnot1 4 = 1 := by simp [coarseKnot1_apply]

/-- Explicit linear formula `radialBSpline 0 ζ₁ = 1 - ζ₁` on `[0, 1]`. -/
theorem radialBSpline_zero_eq {ζ₁ : ℝ} (hζ₁ : ζ₁ ∈ Set.Icc (0 : ℝ) 1) :
    radialBSpline 0 ζ₁ = 1 - ζ₁ := by
  rcases eq_or_lt_of_le hζ₁.2 with rfl | hlt
  · rw [radialBSpline_apply, show (1 : ℝ) = coarseKnot1 2 by simp,
      BSpline.clampedBasis_right (by norm_num [coarseKnot1_apply] : coarseKnot1 1 < coarseKnot1 2)]
    norm_num
  · rw [radialBSpline_apply, BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ (by simpa using hlt)]
    have h00 : BSpline.basis coarseKnot1 0 0 ζ₁ = 0 :=
      BSpline.basis_eq_zero_of_eq monotone_coarseKnot1 (by simp) ζ₁
    have h01 : BSpline.basis coarseKnot1 0 1 ζ₁ = 1 := by
      rw [BSpline.basis_zero_apply, coarseKnot1_evals.2.1, coarseKnot1_evals.2.2.1]
      simp [hζ₁.1, hlt]
    simp only [BSpline.basis_succ_apply, Fin.val_zero]
    rw [h00, h01]
    simp

/-- Explicit linear formula `radialBSpline 1 ζ₁ = ζ₁` on `[0, 1]`. -/
theorem radialBSpline_one_eq {ζ₁ : ℝ} (hζ₁ : ζ₁ ∈ Set.Icc (0 : ℝ) 1) :
    radialBSpline 1 ζ₁ = ζ₁ := by
  rcases eq_or_lt_of_le hζ₁.2 with rfl | hlt
  · rw [radialBSpline_apply, show (1 : ℝ) = coarseKnot1 2 by simp,
      BSpline.clampedBasis_right (by norm_num [coarseKnot1_apply] : coarseKnot1 1 < coarseKnot1 2)]
    norm_num
  · rw [radialBSpline_apply, BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ (by simpa using hlt)]
    have h01 : BSpline.basis coarseKnot1 0 1 ζ₁ = 1 := by
      rw [BSpline.basis_zero_apply, coarseKnot1_evals.2.1, coarseKnot1_evals.2.2.1]
      simp [hζ₁.1, hlt]
    have h02 : BSpline.basis coarseKnot1 0 2 ζ₁ = 0 :=
      BSpline.basis_eq_zero_of_eq monotone_coarseKnot1
        (by rw [coarseKnot1_evals.2.2.1, coarseKnot1_evals.2.2.2.1]) ζ₁
    simp only [BSpline.basis_succ_apply, Fin.val_one]
    rw [h01, h02]
    simp

/-- Global nonnegativity of `radialBSpline` on `ℝ`. -/
theorem radialBSpline_nonneg (i₁ : Fin 2) (ζ₁ : ℝ) : 0 ≤ radialBSpline i₁ ζ₁ :=
  BSpline.clampedBasis_nonneg monotone_coarseKnot1 1 1 i₁.1 ζ₁

/-- Partition of unity `∑ i₁, radialBSpline i₁ ζ₁ = 1` on `[0, 1]`. -/
theorem sum_radialBSpline_eq_one {ζ₁ : ℝ} (hζ₁ : ζ₁ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i₁ : Fin 2, radialBSpline i₁ ζ₁ = 1 := by
  simp_rw [radialBSpline_apply]
  exact BSpline.sum_clampedBasis_fin_eq_one monotone_coarseKnot1 (le_refl 1)
    (by simp [coarseKnot1_apply])
    (by simpa [coarseKnot1_evals.2.1, coarseKnot1_evals.2.2.1] using hζ₁)

/-- Partition of `[0, 1]` into the four closed quarter subintervals `[q / 4, (q + 1) / 4]`
(`q : Fin 4`). -/
theorem quarter_of_mem_Icc {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : Fin 4, ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) := by
  rcases le_or_gt ζ₂ (1 / 4) with h1 | h1
  · exact ⟨0, by norm_num; exact hζ₂.1, by norm_num; exact h1⟩
  · rcases le_or_gt ζ₂ (1 / 2) with h2 | h2
    · exact ⟨1, by norm_num; exact h1.le, by norm_num; exact h2⟩
    · rcases le_or_gt ζ₂ (3 / 4) with h3 | h3
      · exact ⟨2, by norm_num; exact h2.le, by norm_num; exact h3⟩
      · exact ⟨3, by norm_num; exact h3.le, by norm_num; exact hζ₂.2⟩

private lemma basis0_coarseKnot2_quarter (q : Fin 4) {ζ₂ : ℝ}
    (hζ₂ : ζ₂ ∈ Set.Ico ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) (j : ℕ) :
    BSpline.basis coarseKnot2 0 j ζ₂ = if j = 2 * q.1 + 2 then 1 else 0 := by
  have hlo : coarseKnot2 (2 * q.1 + 2) ≤ ζ₂ := by
    fin_cases q <;> norm_num [coarseKnot2_apply] <;> linarith [hζ₂.1]
  have hhi : ζ₂ < coarseKnot2 (2 * q.1 + 3) := by
    fin_cases q <;> norm_num [coarseKnot2_apply] <;> linarith [hζ₂.2]
  split_ifs with hj
  · subst hj; rw [BSpline.basis_zero_apply]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hlo, hhi⟩ h
  · rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact BSpline.basis_eq_zero_of_le monotone_coarseKnot2
        ((monotone_coarseKnot2 (by omega : j + 1 ≤ 2 * q.1 + 2)).trans hlo)
    · exact BSpline.basis_eq_zero_of_lt monotone_coarseKnot2
        (hhi.trans_le (monotone_coarseKnot2 (by omega : 2 * q.1 + 3 ≤ j)))

private lemma basis1_coarseKnot2_quarter (q : Fin 4) {ζ₂ : ℝ}
    (hζ₂ : ζ₂ ∈ Set.Ico ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) (j : ℕ) :
    BSpline.basis coarseKnot2 1 j ζ₂ =
      if j = 2 * q.1 + 1 then 1 - (4 * ζ₂ - (q : ℝ))
      else if j = 2 * q.1 + 2 then 4 * ζ₂ - (q : ℝ) else 0 := by
  rw [BSpline.basis_succ_apply, basis0_coarseKnot2_quarter q hζ₂ j,
    basis0_coarseKnot2_quarter q hζ₂ (j + 1)]
  by_cases hj1 : j = 2 * q.1 + 1
  · subst hj1; fin_cases q <;> norm_num [coarseKnot2_apply] <;> ring
  · by_cases hj2 : j = 2 * q.1 + 2
    · subst hj2; fin_cases q <;> norm_num [coarseKnot2_apply] <;> ring
    · simp [hj1, hj2]

private lemma basis2_coarseKnot2_quarter (q : Fin 4) {ζ₂ : ℝ}
    (hζ₂ : ζ₂ ∈ Set.Ico ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) (j : ℕ) :
    BSpline.basis coarseKnot2 2 j ζ₂ =
      if j = 2 * q.1 then (1 - (4 * ζ₂ - (q : ℝ))) ^ 2
      else if j = 2 * q.1 + 1 then 2 * (4 * ζ₂ - (q : ℝ)) * (1 - (4 * ζ₂ - (q : ℝ)))
      else if j = 2 * q.1 + 2 then (4 * ζ₂ - (q : ℝ)) ^ 2 else 0 := by
  rw [BSpline.basis_succ_apply, basis1_coarseKnot2_quarter q hζ₂ j,
    basis1_coarseKnot2_quarter q hζ₂ (j + 1)]
  by_cases hj0 : j = 2 * q.1
  · subst hj0; fin_cases q <;> norm_num [coarseKnot2_apply] <;> ring
  · by_cases hj1 : j = 2 * q.1 + 1
    · subst hj1; fin_cases q <;> norm_num [coarseKnot2_apply] <;> ring
    · by_cases hj2 : j = 2 * q.1 + 2
      · subst hj2; fin_cases q <;> norm_num [coarseKnot2_apply] <;> ring
      · simp [hj0, hj1, hj2]

/-- Unified Bernstein-basis representation of `angularBSpline i₂ ζ₂` on each closed quarter
`[q / 4, (q + 1) / 4]` (`q : Fin 4`) in terms of the local coordinate `t = 4 * ζ₂ - q`. -/
theorem angularBSpline_eq_quarter (q : Fin 4) (i₂ : Fin 9) {ζ₂ : ℝ}
    (hζ₂ : ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) :
    angularBSpline i₂ ζ₂ =
      if i₂.1 = 2 * q.1 then (1 - (4 * ζ₂ - (q : ℝ))) ^ 2
      else if i₂.1 = 2 * q.1 + 1 then 2 * (4 * ζ₂ - (q : ℝ)) * (1 - (4 * ζ₂ - (q : ℝ)))
      else if i₂.1 = 2 * q.1 + 2 then (4 * ζ₂ - (q : ℝ)) ^ 2 else 0 := by
  rcases eq_or_lt_of_le hζ₂.2 with rfl | hlt
  · have hq3 : q = 3 ∨ q.1 + 1 < 4 := by fin_cases q <;> omega
    rcases hq3 with rfl | hltq
    · rw [angularBSpline_apply, show (((3 : Fin 4) : ℝ) + 1) / 4 = coarseKnot2 9 by
        norm_num [coarseKnot2_apply], BSpline.clampedBasis_right (by simp [coarseKnot2_apply])]
      rcases i₂ with ⟨k, hk⟩; interval_cases k <;> norm_num
    · let q' : Fin 4 := ⟨q.1 + 1, hltq⟩
      have hmem : (((q : ℝ) + 1) / 4) ∈ Set.Ico ((q' : ℝ) / 4) (((q' : ℝ) + 1) / 4) := by
        refine ⟨le_of_eq (by simp [q']), by simp [q']; linarith⟩
      have hlt1 : (((q : ℝ) + 1) / 4) < coarseKnot2 9 := by
        rw [show coarseKnot2 9 = 1 by simp [coarseKnot2_apply]]
        have : (q.1 : ℝ) + 1 ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp hltq
        linarith
      rw [angularBSpline_apply, BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ hlt1,
        basis2_coarseKnot2_quarter q' hmem i₂.1]
      have harg1 : 4 * (((q : ℝ) + 1) / 4) - (q : ℝ) = 1 := by ring
      have harg2 : 4 * (((q : ℝ) + 1) / 4) - (q' : ℝ) = 0 := by simp [q']; ring
      have hq' : 2 * q'.1 = 2 * q.1 + 2 := by simp [q']; omega
      rw [harg1, harg2, hq']
      split_ifs <;> (try omega) <;> norm_num
  · have hlt1 : ζ₂ < coarseKnot2 9 := by
      rw [show coarseKnot2 9 = 1 by simp [coarseKnot2_apply]]
      have : (q.1 : ℝ) + 1 ≤ 4 := by exact_mod_cast q.2
      linarith
    rw [angularBSpline_apply, BSpline.clampedBasis_eq_basis_of_lt _ _ _ _ hlt1]
    exact basis2_coarseKnot2_quarter q ⟨hζ₂.1, hlt⟩ i₂.1

/-- Vanishing of `angularBSpline i₂ ζ₂` outside `[0, 1]`. -/
theorem angularBSpline_eq_zero_of_notMem (i₂ : Fin 9) {ζ₂ : ℝ} (hζ₂ : ζ₂ ∉ Set.Icc (0 : ℝ) 1) :
    angularBSpline i₂ ζ₂ = 0 := by
  have hk0 : coarseKnot2 0 = 0 := by simp [coarseKnot2_apply]
  have hk9 : coarseKnot2 9 = 1 := by simp [coarseKnot2_apply]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hζ₂
  rcases hζ₂ with hlt | hgt
  · rw [angularBSpline_apply, BSpline.clampedBasis_eq_basis_of_lt _ _ _ _
      (hlt.trans_le (by norm_num [hk9]))]
    exact BSpline.basis_eq_zero_of_lt monotone_coarseKnot2
      (hlt.trans_le (by rw [← hk0]; exact monotone_coarseKnot2 (Nat.zero_le _)))
  · rw [angularBSpline_apply, BSpline.clampedBasis_eq_basis_of_ne _ _ _ _ (hk9 ▸ hgt).ne']
    have hi2 := i₂.isLt
    exact BSpline.basis_eq_zero_of_le monotone_coarseKnot2
      ((monotone_coarseKnot2 (by omega : i₂.1 + 2 + 1 ≤ 11)).trans
        (by rw [show coarseKnot2 11 = 1 by simp [coarseKnot2_apply]]; exact hgt.le))

private lemma angularBSpline_vanish_other (i₂ : Fin 9) {ζ₂ : ℝ} (h01 : ζ₂ ∈ Set.Icc (0 : ℝ) 1)
    (hvan : ∀ q' : Fin 4, ζ₂ ∈ Set.Icc ((q' : ℝ) / 4) (((q' : ℝ) + 1) / 4) →
      i₂.1 ≠ 2 * q'.1 ∧ i₂.1 ≠ 2 * q'.1 + 1 ∧ i₂.1 ≠ 2 * q'.1 + 2) :
    angularBSpline i₂ ζ₂ = 0 := by
  obtain ⟨q', hq'z⟩ := quarter_of_mem_Icc h01
  obtain ⟨ha, hb, hc⟩ := hvan q' hq'z
  rw [angularBSpline_eq_quarter q' i₂ hq'z]
  simp [ha, hb, hc]

private lemma angularBSpline_piecewise_one (i₂ : Fin 9) (q : Fin 4) (hq : i₂.1 = 2 * q.1)
    (h0 : ∀ q' : Fin 4, q' ≠ q → i₂.1 ≠ 2 * q'.1 ∧ i₂.1 ≠ 2 * q'.1 + 1 ∧ i₂.1 ≠ 2 * q'.1 + 2)
    (ζ₂ : ℝ) : angularBSpline i₂ ζ₂ =
      if ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) then (1 - (4 * ζ₂ - (q : ℝ))) ^ 2
      else 0 := by
  split_ifs with hz
  · rw [angularBSpline_eq_quarter q i₂ hz]; simp [hq]
  · by_cases h01 : ζ₂ ∈ Set.Icc (0 : ℝ) 1
    · exact angularBSpline_vanish_other i₂ h01 fun q' hq' ↦ h0 q' (fun heq ↦ hz (heq ▸ hq'))
    · exact angularBSpline_eq_zero_of_notMem i₂ h01

private lemma angularBSpline_piecewise_two (i₂ : Fin 9) (q : Fin 4) (hq : i₂.1 = 2 * q.1 + 1)
    (h0 : ∀ q' : Fin 4, q' ≠ q → i₂.1 ≠ 2 * q'.1 ∧ i₂.1 ≠ 2 * q'.1 + 1 ∧ i₂.1 ≠ 2 * q'.1 + 2)
    (ζ₂ : ℝ) : angularBSpline i₂ ζ₂ =
      if ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) then
        2 * (4 * ζ₂ - (q : ℝ)) * (1 - (4 * ζ₂ - (q : ℝ))) else 0 := by
  split_ifs with hz
  · rw [angularBSpline_eq_quarter q i₂ hz, ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (by omega)]
  · by_cases h01 : ζ₂ ∈ Set.Icc (0 : ℝ) 1
    · exact angularBSpline_vanish_other i₂ h01 fun q' hq' ↦ h0 q' (fun heq ↦ hz (heq ▸ hq'))
    · exact angularBSpline_eq_zero_of_notMem i₂ h01

private lemma angularBSpline_piecewise_bridge (i₂ : Fin 9) (q : Fin 4) (hq1 : i₂.1 = 2 * q.1 + 2)
    (hq2 : q.1 + 1 < 4) (ζ₂ : ℝ) :
    angularBSpline i₂ ζ₂ =
      if ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4) then (4 * ζ₂ - (q : ℝ)) ^ 2
      else if ζ₂ ∈ Set.Icc (((q.1 + 1 : ℕ) : ℝ) / 4) ((((q.1 + 1 : ℕ) : ℝ) + 1) / 4) then
        (1 - (4 * ζ₂ - ((q.1 + 1 : ℕ) : ℝ))) ^ 2 else 0 := by
  let q2 : Fin 4 := ⟨q.1 + 1, hq2⟩
  split_ifs with hz1 hz2
  · rw [angularBSpline_eq_quarter q i₂ hz1]
    simp [hq1]
  · rw [angularBSpline_eq_quarter q2 i₂ hz2]; simp [q2, show i₂.1 = 2 * (q.1 + 1) by omega]
  · by_cases h01 : ζ₂ ∈ Set.Icc (0 : ℝ) 1
    · refine angularBSpline_vanish_other i₂ h01 fun q' hq' ↦ ?_
      have hne1 : q'.1 ≠ q.1 := fun heq ↦ hz1 (by convert hq' using 2 <;> simp [heq])
      have hne2 : q'.1 ≠ q.1 + 1 := fun heq ↦ hz2 (by convert hq' using 2 <;> simp [heq])
      omega
    · exact angularBSpline_eq_zero_of_notMem i₂ h01

/-- Explicit closed form for `angularBSpline 0` (`\hat B_{1,2}`). -/
theorem angularBSpline_zero_eq (ζ₂ : ℝ) :
    angularBSpline 0 ζ₂ = if ζ₂ ∈ Set.Icc (0 : ℝ) (1 / 4) then (1 - 4 * ζ₂) ^ 2 else 0 := by
  simpa using angularBSpline_piecewise_one 0 0 rfl (fun q' hq' ↦ by fin_cases q' <;> omega) ζ₂

/-- Explicit closed form for `angularBSpline 1` (`\hat B_{2,2}`). -/
theorem angularBSpline_one_eq (ζ₂ : ℝ) : angularBSpline 1 ζ₂ =
    if ζ₂ ∈ Set.Icc (0 : ℝ) (1 / 4) then 8 * ζ₂ * (1 - 4 * ζ₂) else 0 := by
  have h := angularBSpline_piecewise_two 1 0 rfl (fun q' hq' ↦ by fin_cases q' <;> omega) ζ₂
  norm_num at h; simpa [show 2 * (4 * ζ₂) * (1 - 4 * ζ₂) = 8 * ζ₂ * (1 - 4 * ζ₂) by ring] using h

/-- Explicit closed form for `angularBSpline 2` (`\hat B_{3,2}`). -/
theorem angularBSpline_two_eq (ζ₂ : ℝ) : angularBSpline 2 ζ₂ =
    if ζ₂ ∈ Set.Icc (0 : ℝ) (1 / 4) then (4 * ζ₂) ^ 2
    else if ζ₂ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) then (2 - 4 * ζ₂) ^ 2 else 0 := by
  have h := angularBSpline_piecewise_bridge 2 0 rfl (by omega) ζ₂
  norm_num at h; simpa [show (1 - (4 * ζ₂ - 1)) ^ 2 = (2 - 4 * ζ₂) ^ 2 by ring] using h

/-- Explicit closed form for `angularBSpline 3` (`\hat B_{4,2}`). -/
theorem angularBSpline_three_eq (ζ₂ : ℝ) : angularBSpline 3 ζ₂ =
    if ζ₂ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) then 2 * (4 * ζ₂ - 1) * (2 - 4 * ζ₂) else 0 := by
  have h := angularBSpline_piecewise_two 3 1 rfl (fun q' hq' ↦ by fin_cases q' <;> omega) ζ₂
  norm_num at h; simpa [show 1 - (4 * ζ₂ - 1) = 2 - 4 * ζ₂ by ring] using h

/-- Explicit closed form for `angularBSpline 4` (`\hat B_{5,2}`). -/
theorem angularBSpline_four_eq (ζ₂ : ℝ) : angularBSpline 4 ζ₂ =
    if ζ₂ ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) then (4 * ζ₂ - 1) ^ 2
    else if ζ₂ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) then (3 - 4 * ζ₂) ^ 2 else 0 := by
  have h := angularBSpline_piecewise_bridge 4 1 rfl (by omega) ζ₂
  norm_num at h; simpa [show (1 - (4 * ζ₂ - 2)) ^ 2 = (3 - 4 * ζ₂) ^ 2 by ring] using h

/-- Explicit closed form for `angularBSpline 5` (`\hat B_{6,2}`). -/
theorem angularBSpline_five_eq (ζ₂ : ℝ) : angularBSpline 5 ζ₂ =
    if ζ₂ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) then 2 * (4 * ζ₂ - 2) * (3 - 4 * ζ₂) else 0 := by
  have h := angularBSpline_piecewise_two 5 2 rfl (fun q' hq' ↦ by fin_cases q' <;> omega) ζ₂
  norm_num at h; simpa [show 1 - (4 * ζ₂ - 2) = 3 - 4 * ζ₂ by ring] using h

/-- Explicit closed form for `angularBSpline 6` (`\hat B_{7,2}`). -/
theorem angularBSpline_six_eq (ζ₂ : ℝ) : angularBSpline 6 ζ₂ =
    if ζ₂ ∈ Set.Icc (1 / 2 : ℝ) (3 / 4) then (4 * ζ₂ - 2) ^ 2
    else if ζ₂ ∈ Set.Icc (3 / 4 : ℝ) 1 then (4 - 4 * ζ₂) ^ 2 else 0 := by
  have h := angularBSpline_piecewise_bridge 6 2 rfl (by omega) ζ₂
  norm_num at h; simpa [show (1 - (4 * ζ₂ - 3)) ^ 2 = (4 - 4 * ζ₂) ^ 2 by ring] using h

/-- Explicit closed form for `angularBSpline 7` (`\hat B_{8,2}`). -/
theorem angularBSpline_seven_eq (ζ₂ : ℝ) : angularBSpline 7 ζ₂ =
    if ζ₂ ∈ Set.Icc (3 / 4 : ℝ) 1 then 8 * (4 * ζ₂ - 3) * (1 - ζ₂) else 0 := by
  have h := angularBSpline_piecewise_two 7 3 rfl (fun q' hq' ↦ by fin_cases q' <;> omega) ζ₂
  norm_num at h
  simpa [show 2 * (4 * ζ₂ - 3) * (1 - (4 * ζ₂ - 3)) = 8 * (4 * ζ₂ - 3) * (1 - ζ₂) by ring] using h

/-- Explicit closed form for `angularBSpline 8` (`\hat B_{9,2}`). -/
theorem angularBSpline_eight_eq (ζ₂ : ℝ) :
    angularBSpline 8 ζ₂ = if ζ₂ ∈ Set.Icc (3 / 4 : ℝ) 1 then (4 * ζ₂ - 3) ^ 2 else 0 := by
  split_ifs with hz
  · rw [angularBSpline_eq_quarter 3 8 (by norm_num; exact hz)]; simp
  · by_cases h01 : ζ₂ ∈ Set.Icc (0 : ℝ) 1
    · exact angularBSpline_vanish_other 8 h01 fun q' hq' ↦ by
        fin_cases q' <;> dsimp
        · omega
        · omega
        · omega
        · exfalso; apply hz; norm_num at hq'; exact hq'
    · exact angularBSpline_eq_zero_of_notMem 8 h01

/-- Exact values of all nine `angularBSpline` basis functions at the breakpoints
`0, 1/4, 1/2, 3/4, 1`, verifying continuity across subinterval interfaces. -/
theorem angularBSpline_breakpoints (i₂ : Fin 9) :
    angularBSpline i₂ 0 = (if i₂ = 0 then 1 else 0) ∧
    angularBSpline i₂ (1 / 4) = (if i₂ = 2 then 1 else 0) ∧
    angularBSpline i₂ (1 / 2) = (if i₂ = 4 then 1 else 0) ∧
    angularBSpline i₂ (3 / 4) = (if i₂ = 6 then 1 else 0) ∧
    angularBSpline i₂ 1 = (if i₂ = 8 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [angularBSpline_eq_quarter 0 i₂ (by norm_num)]; fin_cases i₂ <;> norm_num
  · rw [angularBSpline_eq_quarter 0 i₂ (by norm_num)]; fin_cases i₂ <;> norm_num
  · rw [angularBSpline_eq_quarter 1 i₂ (by norm_num)]; fin_cases i₂ <;> norm_num
  · rw [angularBSpline_eq_quarter 2 i₂ (by norm_num)]; fin_cases i₂ <;> norm_num
  · rw [angularBSpline_eq_quarter 3 i₂ (by norm_num)]; fin_cases i₂ <;> norm_num

/-- Global nonnegativity of `angularBSpline` on `ℝ`. -/
theorem angularBSpline_nonneg (i₂ : Fin 9) (ζ₂ : ℝ) : 0 ≤ angularBSpline i₂ ζ₂ :=
  BSpline.clampedBasis_nonneg monotone_coarseKnot2 2 8 i₂.1 ζ₂

/-- Partition of unity `∑ i₂, angularBSpline i₂ ζ₂ = 1` on `[0, 1]`. -/
theorem sum_angularBSpline_eq_one {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i₂ : Fin 9, angularBSpline i₂ ζ₂ = 1 := by
  simp_rw [angularBSpline_apply]
  exact BSpline.sum_clampedBasis_fin_eq_one monotone_coarseKnot2 (by decide)
    (by simp [coarseKnot2_apply]) (by simpa [coarseKnot2_apply] using hζ₂)

/-- Global nonnegativity of `diskBSplineBasis` on `ℝ × ℝ`. -/
theorem diskBSplineBasis_nonneg (i : Fin 2 × Fin 9) (ζ : ℝ × ℝ) : 0 ≤ diskBSplineBasis i ζ := by
  rw [diskBSplineBasis_apply]
  exact mul_nonneg (radialBSpline_nonneg i.1 ζ.1) (angularBSpline_nonneg i.2 ζ.2)

/-- Partition of unity `∑ i, diskBSplineBasis i ζ = 1` on `[0, 1]²`. -/
theorem sum_diskBSplineBasis_eq_one {ζ : ℝ × ℝ}
    (hζ₁ : ζ.1 ∈ Set.Icc (0 : ℝ) 1) (hζ₂ : ζ.2 ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin 2 × Fin 9, diskBSplineBasis i ζ = 1 := by
  rw [diskBSplineBasis_def]
  exact BSpline.sum_tensorBasis_eq_one (sum_radialBSpline_eq_one hζ₁)
    (sum_angularBSpline_eq_one hζ₂)

/-- Weight-function simplification: `diskWeightFn (ζ₁, ζ₂) = unitWeightFn ζ₂`
for all `ζ₁ ∈ [0, 1]` and `ζ₂ : ℝ`. -/
theorem diskWeightFn_eq_unitWeightFn {ζ₁ : ℝ} (hζ₁ : ζ₁ ∈ Set.Icc (0 : ℝ) 1) (ζ₂ : ℝ) :
    diskWeightFn (ζ₁, ζ₂) = unitWeightFn ζ₂ := by
  rw [diskWeightFn_apply, NURBS.weightSum_def, Fintype.sum_prod_type]
  calc
    ∑ i₁ : Fin 2, ∑ i₂ : Fin 9, diskWeights (i₁, i₂) * diskBSplineBasis (i₁, i₂) (ζ₁, ζ₂)
        = ∑ i₁ : Fin 2, radialBSpline i₁ ζ₁ *
            ∑ i₂ : Fin 9, diskWeights (1, i₂) * angularBSpline i₂ ζ₂ := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          rw [diskBSplineBasis_apply]
          have hw : diskWeights (i₁, i₂) = diskWeights (1, i₂) := by
            fin_cases i₁ <;> [exact diskWeights_fst_zero i₂; rfl]
          rw [hw]; ring
    _ = (∑ i₁ : Fin 2, radialBSpline i₁ ζ₁) * unitWeightFn ζ₂ := by
          rw [← Finset.sum_mul, unitWeightFn_apply, NURBS.weightSum_def]
    _ = unitWeightFn ζ₂ := by rw [sum_radialBSpline_eq_one hζ₁, one_mul]

/-- Explicit expanded formula for `unitWeightFn`. -/
theorem unitWeightFn_eq_explicit (ζ₂ : ℝ) : unitWeightFn ζ₂ =
    (angularBSpline 0 ζ₂ + angularBSpline 2 ζ₂ + angularBSpline 4 ζ₂ +
      angularBSpline 6 ζ₂ + angularBSpline 8 ζ₂) +
    (angularBSpline 1 ζ₂ + angularBSpline 3 ζ₂ + angularBSpline 5 ζ₂ +
      angularBSpline 7 ζ₂) * (1 / Real.sqrt 2) := by
  rw [unitWeightFn_apply, NURBS.weightSum_def, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_eight, Fin.isValue, Fin.val_zero, Fin.val_succ, diskWeights_apply]
  norm_num; ring

/-- Explicit quadratic expression `1 - (2 - √2) t (1 - t)` for `unitWeightFn` on each quarter
`[q / 4, (q + 1) / 4]`, where `t = 4 ζ₂ - q`. -/
theorem unitWeightFn_quarter {q : Fin 4} {ζ₂ : ℝ}
    (hζ₂ : ζ₂ ∈ Set.Icc ((q : ℝ) / 4) (((q : ℝ) + 1) / 4)) :
    unitWeightFn ζ₂ = 1 - (2 - Real.sqrt 2) * (4 * ζ₂ - (q : ℝ)) * (1 - (4 * ζ₂ - (q : ℝ))) := by
  rw [unitWeightFn_eq_explicit]
  simp_rw [angularBSpline_eq_quarter q _ hζ₂]
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  fin_cases q <;> simp <;> field_simp [hs] <;> ring_nf <;> simp [hsq] <;> ring

/-- Sharp bounds `(2 + √2) / 4 ≤ unitWeightFn ζ₂ ≤ 1` for all `ζ₂ ∈ [0, 1]`. -/
theorem unitWeightFn_bounds {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1) :
    (2 + Real.sqrt 2) / 4 ≤ unitWeightFn ζ₂ ∧ unitWeightFn ζ₂ ≤ 1 := by
  obtain ⟨q, hq⟩ := quarter_of_mem_Icc hζ₂
  rw [unitWeightFn_quarter hq]
  set t : ℝ := 4 * ζ₂ - (q : ℝ)
  have ht0 : 0 ≤ t := by linarith [hq.1]
  have ht1 : t ≤ 1 := by linarith [hq.2]
  have h2m : 0 ≤ 2 - Real.sqrt 2 := sub_nonneg.mpr (by rw [Real.sqrt_le_iff]; norm_num)
  have hprod_nonneg : 0 ≤ t * (1 - t) := mul_nonneg ht0 (sub_nonneg.mpr ht1)
  have hprod_le : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
  constructor <;> nlinarith

/-- Strict positivity of `unitWeightFn ζ₂` for all `ζ₂ ∈ [0, 1]`. -/
theorem unitWeightFn_pos {ζ₂ : ℝ} (hζ₂ : ζ₂ ∈ Set.Icc (0 : ℝ) 1) : 0 < unitWeightFn ζ₂ := by
  have hlo := (unitWeightFn_bounds hζ₂).1
  have hs : 0 < Real.sqrt 2 := by positivity
  linarith

/-- Sharp bounds `(2 + √2) / 4 ≤ diskWeightFn ζ ≤ 1` on `[0, 1]²`. -/
theorem diskWeightFn_bounds {ζ : ℝ × ℝ} (hζ : ζ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    (2 + Real.sqrt 2) / 4 ≤ diskWeightFn ζ ∧ diskWeightFn ζ ≤ 1 := by
  rw [show ζ = (ζ.1, ζ.2) from rfl, diskWeightFn_eq_unitWeightFn hζ.1 ζ.2]
  exact unitWeightFn_bounds hζ.2

/-- Partition of unity `∑ i, diskNURBSBasis i ζ = 1` on `[0, 1]²`. -/
theorem sum_diskNURBSBasis_eq_one {ζ : ℝ × ℝ}
    (hζ : ζ ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    ∑ i : Fin 2 × Fin 9, diskNURBSBasis i ζ = 1 := by
  simp_rw [diskNURBSBasis_apply]
  exact NURBS.sum_basis_eq_one diskWeights_pos (fun i ↦ diskBSplineBasis_nonneg i ζ)
    (sum_diskBSplineBasis_eq_one hζ.1 hζ.2)

/-- Counterexample showing that diagonal outer control points `(± 1 / √2, ± 1 / √2)` with weights
`1 / √2` produce a point of squared norm `12 - 8 √2 < 1` at `(1, 1 / 8)`. -/
theorem table2Literal_norm_sq_at_eighth :
    ‖NURBS.point diskWeights (fun i ↦ diskBSplineBasis i (1, 1 / 8))
      table2LiteralControlPoints‖ ^ 2 = 12 - 8 * Real.sqrt 2 := by
  have hW : NURBS.weightSum diskWeights (fun i ↦ diskBSplineBasis i (1, 1 / 8)) =
      (2 + Real.sqrt 2) / 4 := by
    rw [← diskWeightFn_apply, diskWeightFn_eq_unitWeightFn (by norm_num),
      unitWeightFn_quarter (q := 0) (by norm_num)]
    norm_num; ring
  have hr0 : radialBSpline 0 1 = 0 := by rw [radialBSpline_zero_eq (by norm_num)]; norm_num
  have hr1 : radialBSpline 1 1 = 1 := radialBSpline_one_eq (by norm_num)
  have ha : ∀ i₂ : Fin 9, angularBSpline i₂ (1 / 8) =
      ![1 / 4, 1 / 2, 1 / 4, 0, 0, 0, 0, 0, 0] i₂ := fun i₂ ↦ by
    rw [angularBSpline_eq_quarter 0 i₂ (by norm_num)]; fin_cases i₂ <;> norm_num
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  have h2p : 2 + Real.sqrt 2 ≠ 0 := by positivity
  have hpt :
      NURBS.point diskWeights (fun i ↦ diskBSplineBasis i (1, 1 / 8)) table2LiteralControlPoints =
        !₂[2 - Real.sqrt 2, 2 - Real.sqrt 2] := by
    ext k; fin_cases k <;>
    · simp only [NURBS.point_euclidean_apply, NURBS.basis_apply, hW]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, diskBSplineBasis_apply,
        hr0, hr1, zero_mul, one_mul, mul_zero]
      simp only [Fin.sum_univ_succ, Fin.isValue, ha, table2LiteralControlPoints_fst_one,
        diskWeights_apply, Matrix.cons_val_zero, Matrix.cons_val_succ]
      norm_num; field_simp [hne, h2p]; ring_nf
      simp [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq]; norm_num
  rw [hpt, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  nlinarith [hsq]

/-- The outer-inscribed control points `table2LiteralControlPoints` do not map onto the unit circle
at `(1, 1 / 8)`. -/
theorem table2Literal_norm_ne_one :
    ‖NURBS.point diskWeights (fun i ↦ diskBSplineBasis i (1, 1 / 8))
      table2LiteralControlPoints‖ ≠ 1 := by
  intro hnorm
  have hsq : ‖NURBS.point diskWeights (fun i ↦ diskBSplineBasis i (1, 1 / 8))
      table2LiteralControlPoints‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  rw [table2Literal_norm_sq_at_eighth] at hsq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end Papers.arxiv_2402_16589

end
