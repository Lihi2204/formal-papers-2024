module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyi Zheng, Xiaofeng Cai, Jing-Mei Qiu,
   Jianxian Qiu, "Non-splitting Eulerian-Lagrangian WENO schemes for two-dimensional nonlinear
   convection-diffusion equations", arXiv:2406.01479, https://arxiv.org/abs/2406.01479. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.WENO
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Third-Order Two-Dimensional WENO-ZQ Finite-Volume Reconstruction

Formalization of the third-order two-dimensional compact WENO-ZQ finite-volume spatial
reconstruction on uniform rectangular Eulerian meshes (`arXiv:2406.01479v1`, Appendix A).

Given cell center `(xi, yj)` and positive mesh spacings `(dx, dy)`, the reconstruction maps nine
cell averages `ubar : Fin 9 → ℝ` over the $3 \times 3$ neighborhood stencil around
`I_{i,j} = [xi - dx/2, xi + dx/2] × [yj - dy/2, yj + dy/2]` to a quadratic reconstruction
polynomial `wenoZQReconPoly` by blending a constrained least-squares central quadratic polynomial
`q_0` (`wenoZQOptPoly`) with eight two-dimensional linear directional polynomials `{q_k}_{k=1}^8`
(`wenoZQDirPoly`) via Zhu–Qiu WENO-Z nonlinear weights with exponent `5/4`.

See `Papers.arxiv_2406_01479.WenoZQAccuracy` for the full $C^3$ Taylor approximation, derivative
estimates, weight asymptotics, and Remark A.1 third-order accuracy theorems.

## Main declarations

- Stencil geometry & cell averages: `Papers.arxiv_2406_01479.eulerianCellCenterRect`,
  `Papers.arxiv_2406_01479.rectCellAvg`, `Papers.arxiv_2406_01479.wenoZQStencilOffset`,
  `Papers.arxiv_2406_01479.wenoZQStencilCell`, `Papers.arxiv_2406_01479.wenoZQStencilAvg`,
  `Papers.arxiv_2406_01479.partialDeriv2D`.
- Scaled orthogonal $P^2$ basis: `Papers.arxiv_2406_01479.wenoZQBasis`,
  `Papers.arxiv_2406_01479.wenoZQPolyEval`, `Papers.arxiv_2406_01479.wenoZQBasisNormSq`,
  `Papers.arxiv_2406_01479.integral_wenoZQBasis_mul_of_ne`,
  `Papers.arxiv_2406_01479.integral_wenoZQBasis_sq`,
  `Papers.arxiv_2406_01479.linearIndependent_wenoZQBasis`,
  `Papers.arxiv_2406_01479.rectCellAvg_wenoZQPolyEval_shift`.
- Constrained least-squares quadratic polynomial (Step 1):
  `Papers.arxiv_2406_01479.wenoZQCrossSet`, `Papers.arxiv_2406_01479.wenoZQCornerError`,
  `Papers.arxiv_2406_01479.wenoZQOptCoeffs`, `Papers.arxiv_2406_01479.wenoZQOptPoly`,
  `Papers.arxiv_2406_01479.wenoZQOptCoeffs_mem_crossSet`,
  `Papers.arxiv_2406_01479.wenoZQCornerError_optCoeffs_lt_of_ne`,
  `Papers.arxiv_2406_01479.existsUnique_wenoZQOptCoeffs`,
  `Papers.arxiv_2406_01479.wenoZQOptPoly_reproduces_quadratic`.
- Eight linear directional polynomials (Step 2):
  `Papers.arxiv_2406_01479.wenoZQDirCells`, `Papers.arxiv_2406_01479.wenoZQDirCoeffs`,
  `Papers.arxiv_2406_01479.wenoZQDirPoly`, `Papers.arxiv_2406_01479.IsWenoZQLinearCoeffs`,
  `Papers.arxiv_2406_01479.existsUnique_wenoZQDirCoeffs`,
  `Papers.arxiv_2406_01479.wenoZQDirPoly_reproduces_affine`.
- Linear weights & CWENO central polynomial (Step 3):
  `Papers.arxiv_2406_01479.wenoZQDefaultGamma`, `Papers.arxiv_2406_01479.wenoZQCentralCoeffs`,
  `Papers.arxiv_2406_01479.wenoZQCentralPoly`,
  `Papers.arxiv_2406_01479.wenoZQOptPoly_eq_cweno_combination`.
- Jiang–Shu smoothness indicators (Step 4):
  `Papers.arxiv_2406_01479.wenoZQSmoothnessIntegral`, `Papers.arxiv_2406_01479.wenoZQPolyBeta`,
  `Papers.arxiv_2406_01479.wenoZQBeta0`, `Papers.arxiv_2406_01479.wenoZQBetaDir`,
  `Papers.arxiv_2406_01479.wenoZQBeta`,
  `Papers.arxiv_2406_01479.wenoZQSmoothnessIntegral_polyEval_two`,
  `Papers.arxiv_2406_01479.wenoZQSmoothnessIntegral_optPoly`,
  `Papers.arxiv_2406_01479.wenoZQSmoothnessIntegral_dirPoly`.
- Nonlinear weights & reconstruction (Steps 5–6):
  `Papers.arxiv_2406_01479.wenoZQTau`, `Papers.arxiv_2406_01479.wenoZQWeight`,
  `Papers.arxiv_2406_01479.wenoZQReconCoeffs`, `Papers.arxiv_2406_01479.wenoZQReconPoly`,
  `Papers.arxiv_2406_01479.rectCellAvg_wenoZQReconPoly_center`,
  `Papers.arxiv_2406_01479.wenoZQReconPoly_reproduces_affine`,
  `Papers.arxiv_2406_01479.wenoZQReconPoly_sub_exact`.

## Source correspondence

- `\label{sec:WENO_ZQ_Eulerian}` & `\label{fig:stencil}`: `eulerianCellCenterRect`, `rectCellAvg`,
  `wenoZQStencilOffset`, `wenoZQStencilCell`, `wenoZQBasis`, `wenoZQPolyEval`,
  `wenoZQOptCoeffs`, `wenoZQOptPoly`, `wenoZQDirCoeffs`, `wenoZQDirPoly`.
- `\label{eq:rewrite_q0}`: `wenoZQDefaultGamma`, `wenoZQCentralPoly`,
  `wenoZQOptPoly_eq_cweno_combination`.
- `\label{eq:smoothness_indicator_expre}`: `wenoZQSmoothnessIntegral`, `wenoZQBeta0`,
  `wenoZQBetaDir`, `wenoZQBeta`, `wenoZQSmoothnessIntegral_optPoly`,
  `wenoZQSmoothnessIntegral_dirPoly`.
- `\label{eq:tau}`,
  `\label{eq:final_construction_poly}`: `wenoZQTau`, `wenoZQWeight`, `wenoZQReconPoly`,
  `wenoZQReconPoly_sub_exact`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open NumericalAnalysis.FiniteVolume

namespace Papers.arxiv_2406_01479

/-! ### 1. Uniform Eulerian Cell, 9-Cell Stencil Geometry, and Partial Derivatives -/

section StencilGeometry

/-- Closed rectangular Eulerian finite-volume cell
`[xi - dx / 2, xi + dx / 2] × [yj - dy / 2, yj + dy / 2]` centered at `(xi, yj)`. -/
noncomputable def eulerianCellCenterRect (xi yj dx dy : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (xi - dx / 2) (xi + dx / 2) ×ˢ Set.Icc (yj - dy / 2) (yj + dy / 2)

/-- Two-dimensional Lebesgue cell average `(dx * dy)⁻¹ * ∫_{I} f(p) dp` over
`eulerianCellCenterRect xi yj dx dy`. -/
noncomputable def rectCellAvg (xi yj dx dy : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  (dx * dy)⁻¹ * ∫ p in eulerianCellCenterRect xi yj dx dy, f p

/-- Integer grid offset `(ox, oy) ∈ {-1, 0, 1} × {-1, 0, 1}` for the 9-cell WENO-ZQ stencil. -/
def wenoZQStencilOffset (s : Fin 9) : ℤ × ℤ :=
  ((s.val % 3 : ℤ) - 1, (s.val / 3 : ℤ) - 1)

/-- The `s`-th rectangular cell of the $3 \times 3$ WENO-ZQ stencil around `(xi, yj)`. -/
noncomputable def wenoZQStencilCell (xi yj dx dy : ℝ) (s : Fin 9) : Set (ℝ × ℝ) :=
  eulerianCellCenterRect
    (xi + (wenoZQStencilOffset s).1 * dx) (yj + (wenoZQStencilOffset s).2 * dy) dx dy

/-- Cell average of `f` over the `s`-th cell of the $3 \times 3$ WENO-ZQ stencil. -/
noncomputable def wenoZQStencilAvg (xi yj dx dy : ℝ) (f : ℝ × ℝ → ℝ) (s : Fin 9) : ℝ :=
  rectCellAvg
    (xi + (wenoZQStencilOffset s).1 * dx) (yj + (wenoZQStencilOffset s).2 * dy) dx dy f

/-- Iterated coordinate partial derivative $\partial_x^{l_1} \partial_y^{l_2} f(p)$ on `ℝ × ℝ`. -/
noncomputable def partialDeriv2D (l₁ l₂ : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv l₁ (fun x ↦ iteratedDeriv l₂ (fun y ↦ f (x, y)) p.2) p.1

theorem eulerianCellCenterRect_def (xi yj dx dy : ℝ) : eulerianCellCenterRect xi yj dx dy =
    Set.Icc (xi - dx / 2) (xi + dx / 2) ×ˢ Set.Icc (yj - dy / 2) (yj + dy / 2) := rfl
theorem rectCellAvg_def (xi yj dx dy : ℝ) (f : ℝ × ℝ → ℝ) : rectCellAvg xi yj dx dy f =
    (dx * dy)⁻¹ * ∫ p in eulerianCellCenterRect xi yj dx dy, f p := rfl
theorem wenoZQStencilOffset_def (s : Fin 9) :
    wenoZQStencilOffset s = ((s.val % 3 : ℤ) - 1, (s.val / 3 : ℤ) - 1) := rfl
theorem wenoZQStencilCell_def (xi yj dx dy : ℝ) (s : Fin 9) :
    wenoZQStencilCell xi yj dx dy s = eulerianCellCenterRect
      (xi + (wenoZQStencilOffset s).1 * dx) (yj + (wenoZQStencilOffset s).2 * dy) dx dy := rfl
theorem wenoZQStencilAvg_def (xi yj dx dy : ℝ) (f : ℝ × ℝ → ℝ) (s : Fin 9) :
    wenoZQStencilAvg xi yj dx dy f s = rectCellAvg
      (xi + (wenoZQStencilOffset s).1 * dx) (yj + (wenoZQStencilOffset s).2 * dy) dx dy f := rfl
theorem partialDeriv2D_def (l₁ l₂ : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : partialDeriv2D l₁ l₂ f p =
    iteratedDeriv l₁ (fun x ↦ iteratedDeriv l₂ (fun y ↦ f (x, y)) p.2) p.1 := rfl

@[simp, grind =] theorem mem_eulerianCellCenterRect {xi yj dx dy : ℝ} {p : ℝ × ℝ} :
    p ∈ eulerianCellCenterRect xi yj dx dy ↔
      (xi - dx / 2 ≤ p.1 ∧ p.1 ≤ xi + dx / 2) ∧ (yj - dy / 2 ≤ p.2 ∧ p.2 ≤ yj + dy / 2) := by
  simp only [eulerianCellCenterRect, mem_prod, mem_Icc]
@[simp, grind =] theorem partialDeriv2D_zero_zero (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 0 0 f p = f p := by simp [partialDeriv2D]
@[simp, grind =] theorem wenoZQStencilOffset_four : wenoZQStencilOffset 4 = (0, 0) := by decide
@[simp, grind =] theorem wenoZQStencilCell_four (xi yj dx dy : ℝ) :
    wenoZQStencilCell xi yj dx dy 4 = eulerianCellCenterRect xi yj dx dy := by
  simp [wenoZQStencilCell]
@[simp, grind =] theorem wenoZQStencilAvg_four (xi yj dx dy : ℝ) (f : ℝ × ℝ → ℝ) :
    wenoZQStencilAvg xi yj dx dy f 4 = rectCellAvg xi yj dx dy f := by simp [wenoZQStencilAvg]

/-- Every stencil cell index `s : Fin 9` has integer offsets bounded by `1` in magnitude. -/
theorem abs_wenoZQStencilOffset_le_one (s : Fin 9) :
    |((wenoZQStencilOffset s).1 : ℝ)| ≤ 1 ∧ |((wenoZQStencilOffset s).2 : ℝ)| ≤ 1 := by
  fin_cases s <;> norm_num [wenoZQStencilOffset]

/-- Every point of any cell in the $3 \times 3$ stencil lies within `3 * dx / 2` and `3 * dy / 2`
of `(xi, yj)`. -/
theorem mem_wenoZQStencilCell_abs_sub_le (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 ≤ dx) (hdy : 0 ≤ dy)
    (s : Fin 9) {p : ℝ × ℝ} (hp : p ∈ wenoZQStencilCell xi yj dx dy s) :
    |p.1 - xi| ≤ 3 / 2 * dx ∧ |p.2 - yj| ≤ 3 / 2 * dy := by
  rw [wenoZQStencilCell_def, mem_eulerianCellCenterRect] at hp
  obtain ⟨hx1, hy1⟩ := abs_wenoZQStencilOffset_le_one s
  rw [abs_le] at hx1 hy1
  exact ⟨abs_le.mpr ⟨by nlinarith [hp.1.1, hx1.1], by nlinarith [hp.1.2, hx1.2]⟩,
    abs_le.mpr ⟨by nlinarith [hp.2.1, hy1.1], by nlinarith [hp.2.2, hy1.2]⟩⟩

private lemma integral_Icc_scaled (xc : ℝ) {dx : ℝ} (hdx : 0 < dx) (f : ℝ → ℝ) :
    ∫ x in Set.Icc (xc - dx / 2) (xc + dx / 2), f ((x - xc) / dx) =
      dx * ∫ μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f μ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : xc - dx / 2 ≤ xc + dx / 2)]
  simp_rw [show ∀ x : ℝ, (x - xc) / dx = dx⁻¹ * x + (-xc / dx) from fun _ ↦ by ring]
  rw [intervalIntegral.integral_comp_mul_add f (inv_ne_zero (ne_of_gt hdx)) (-xc / dx)]
  have ha : dx⁻¹ * (xc - dx / 2) + -xc / dx = -1 / 2 := by field_simp [ne_of_gt hdx]; ring
  have hb : dx⁻¹ * (xc + dx / 2) + -xc / dx = 1 / 2 := by field_simp [ne_of_gt hdx]; ring
  rw [inv_inv, ha, hb, smul_eq_mul]

private lemma integral_rect_scaled_mul (xc yc : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (f g : ℝ → ℝ) :
    ∫ p in eulerianCellCenterRect xc yc dx dy, f ((p.1 - xc) / dx) * g ((p.2 - yc) / dy) =
      dx * dy * (∫ μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f μ) *
        (∫ ν in (-1 / 2 : ℝ)..(1 / 2 : ℝ), g ν) := by
  rw [eulerianCellCenterRect_def, Measure.volume_eq_prod]
  have hprod := setIntegral_prod_mul (μ := volume) (ν := volume)
    (fun x : ℝ ↦ f ((x - xc) / dx)) (fun y : ℝ ↦ g ((y - yc) / dy))
    (Set.Icc (xc - dx / 2) (xc + dx / 2)) (Set.Icc (yc - dy / 2) (yc + dy / 2))
  rw [hprod, integral_Icc_scaled xc hdx, integral_Icc_scaled yc hdy]; ring

@[simp] theorem rectCellAvg_zero (xi yj dx dy : ℝ) : rectCellAvg xi yj dx dy (fun _ ↦ 0) = 0 := by
  simp [rectCellAvg]

/-- The rectangular cell average of a constant `c` equals `c` whenever `0 < dx` and `0 < dy`. -/
theorem rectCellAvg_const (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (c : ℝ) :
    rectCellAvg xi yj dx dy (fun _ ↦ c) = c := by
  have h1 : (fun _ : ℝ × ℝ ↦ c) =
      fun p ↦ (fun _ : ℝ ↦ c) ((p.1 - xi) / dx) * (fun _ : ℝ ↦ (1 : ℝ)) ((p.2 - yj) / dy) := by
    ext; simp
  rw [rectCellAvg_def, h1, integral_rect_scaled_mul xi yj hdx hdy (fun _ ↦ c) (fun _ ↦ 1)]
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [ne_of_gt hdx, ne_of_gt hdy]; ring

/-- Additivity of `rectCellAvg` for integrable functions on `eulerianCellCenterRect`. -/
theorem rectCellAvg_add {xi yj dx dy : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (eulerianCellCenterRect xi yj dx dy))
    (hg : IntegrableOn g (eulerianCellCenterRect xi yj dx dy)) :
    rectCellAvg xi yj dx dy (fun p ↦ f p + g p) =
      rectCellAvg xi yj dx dy f + rectCellAvg xi yj dx dy g := by
  rw [rectCellAvg_def, integral_add hf hg, mul_add, ← rectCellAvg_def, ← rectCellAvg_def]

/-- Subtraction linearity of `rectCellAvg` for integrable functions on `eulerianCellCenterRect`. -/
theorem rectCellAvg_sub {xi yj dx dy : ℝ} {f g : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (eulerianCellCenterRect xi yj dx dy))
    (hg : IntegrableOn g (eulerianCellCenterRect xi yj dx dy)) :
    rectCellAvg xi yj dx dy (fun p ↦ f p - g p) =
      rectCellAvg xi yj dx dy f - rectCellAvg xi yj dx dy g := by
  rw [rectCellAvg_def, integral_sub hf hg, mul_sub, ← rectCellAvg_def, ← rectCellAvg_def]

/-- Scalar homogeneity of `rectCellAvg`. -/
theorem rectCellAvg_const_mul (xi yj dx dy c : ℝ) (f : ℝ × ℝ → ℝ) :
    rectCellAvg xi yj dx dy (fun p ↦ c * f p) = c * rectCellAvg xi yj dx dy f := by
  rw [rectCellAvg_def, integral_const_mul, ← mul_assoc, mul_comm (dx * dy)⁻¹ c, mul_assoc,
    ← rectCellAvg_def]

/-- Uniform pointwise bound implies the same bound on the rectangular cell average. -/
theorem abs_rectCellAvg_le (xi yj : ℝ) {dx dy M : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {f : ℝ × ℝ → ℝ} (hcont : ContinuousOn f (eulerianCellCenterRect xi yj dx dy))
    (hbound : ∀ p ∈ eulerianCellCenterRect xi yj dx dy, |f p| ≤ M) :
    |rectCellAvg xi yj dx dy f| ≤ M := by
  have hcomp : IsCompact (eulerianCellCenterRect xi yj dx dy) := isCompact_Icc.prod isCompact_Icc
  have hint : IntegrableOn f (eulerianCellCenterRect xi yj dx dy) :=
    hcont.integrableOn_compact hcomp
  have hM_int : IntegrableOn (fun _ : ℝ × ℝ ↦ M) (eulerianCellCenterRect xi yj dx dy) volume :=
    (continuousOn_const (c := M)).integrableOn_compact hcomp
  have hvol_pos : 0 < (dx * dy)⁻¹ := inv_pos.mpr (mul_pos hdx hdy)
  rw [rectCellAvg_def, abs_mul, abs_of_pos hvol_pos]
  calc
    (dx * dy)⁻¹ * |∫ p in eulerianCellCenterRect xi yj dx dy, f p|
      ≤ (dx * dy)⁻¹ * ∫ p in eulerianCellCenterRect xi yj dx dy, |f p| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hvol_pos.le
    _ ≤ (dx * dy)⁻¹ * ∫ _ in eulerianCellCenterRect xi yj dx dy, M :=
        mul_le_mul_of_nonneg_left
          (setIntegral_mono_on hint.abs hM_int
            (measurableSet_Icc.prod measurableSet_Icc) hbound) hvol_pos.le
    _ = M := rectCellAvg_const xi yj hdx hdy M

end StencilGeometry

/-! ### 2. Local Scaled Orthogonal $P^2$ Basis and Shifted Stencil Averages -/

section OrthogonalBasis

/-- The six local scaled orthogonal $P^2$ basis polynomials $\{P_l^{(i,j)}(x, y)\}_{l=1}^6$
(`0`-indexed as `Fin 6`) on `I_{i,j}`. -/
noncomputable def wenoZQBasis (xi yj dx dy : ℝ) (l : Fin 6) (p : ℝ × ℝ) : ℝ :=
  let μ := (p.1 - xi) / dx; let ν := (p.2 - yj) / dy
  match l with | 0 => 1 | 1 => μ | 2 => ν | 3 => μ ^ 2 - 1 / 12 | 4 => μ * ν | 5 => ν ^ 2 - 1 / 12

/-- Evaluation $\sum_{l=0}^5 a_l P_{l+1}^{(i,j)}(p)$ in the local scaled orthogonal basis. -/
noncomputable def wenoZQPolyEval (xi yj dx dy : ℝ) (a : Fin 6 → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ l : Fin 6, a l * wenoZQBasis xi yj dx dy l p

/-- Exact $L^2(I_{i,j})$ squared norms of `wenoZQBasis`. -/
noncomputable def wenoZQBasisNormSq (dx dy : ℝ) : Fin 6 → ℝ :=
  ![dx * dy, dx * dy / 12, dx * dy / 12, dx * dy / 180, dx * dy / 144, dx * dy / 180]

theorem wenoZQBasis_def (xi yj dx dy : ℝ) (l : Fin 6) (p : ℝ × ℝ) :
    wenoZQBasis xi yj dx dy l p = match l with
      | 0 => 1 | 1 => (p.1 - xi) / dx | 2 => (p.2 - yj) / dy
      | 3 => ((p.1 - xi) / dx) ^ 2 - 1 / 12 | 4 => ((p.1 - xi) / dx) * ((p.2 - yj) / dy)
      | 5 => ((p.2 - yj) / dy) ^ 2 - 1 / 12 := rfl
theorem wenoZQPolyEval_def (xi yj dx dy : ℝ) (a : Fin 6 → ℝ) (p : ℝ × ℝ) :
    wenoZQPolyEval xi yj dx dy a p = ∑ l : Fin 6, a l * wenoZQBasis xi yj dx dy l p := rfl
theorem wenoZQBasisNormSq_def (dx dy : ℝ) : wenoZQBasisNormSq dx dy =
    ![dx * dy, dx * dy / 12, dx * dy / 12, dx * dy / 180, dx * dy / 144, dx * dy / 180] := rfl

@[simp, grind =] theorem wenoZQBasis_zero (xi yj dx dy : ℝ) (p : ℝ × ℝ) :
    wenoZQBasis xi yj dx dy 0 p = 1 := rfl
@[simp, grind =] theorem wenoZQBasis_one (xi yj dx dy : ℝ) (p : ℝ × ℝ) :
    wenoZQBasis xi yj dx dy 1 p = (p.1 - xi) / dx := rfl
@[simp, grind =] theorem wenoZQBasis_two (xi yj dx dy : ℝ) (p : ℝ × ℝ) :
    wenoZQBasis xi yj dx dy 2 p = (p.2 - yj) / dy := rfl
@[simp, grind =] theorem wenoZQBasis_three (xi yj dx dy : ℝ) (p : ℝ × ℝ) :
    wenoZQBasis xi yj dx dy 3 p = ((p.1 - xi) / dx) ^ 2 - 1 / 12 := rfl
@[simp, grind =] theorem wenoZQBasis_four (xi yj dx dy : ℝ) (p : ℝ × ℝ) :
    wenoZQBasis xi yj dx dy 4 p = ((p.1 - xi) / dx) * ((p.2 - yj) / dy) := rfl
@[simp, grind =] theorem wenoZQBasis_five (xi yj dx dy : ℝ) (p : ℝ × ℝ) :
    wenoZQBasis xi yj dx dy 5 p = ((p.2 - yj) / dy) ^ 2 - 1 / 12 := rfl
@[simp, grind =] theorem wenoZQPolyEval_zero (xi yj dx dy : ℝ) (p : ℝ × ℝ) :
    wenoZQPolyEval xi yj dx dy 0 p = 0 := by simp [wenoZQPolyEval]

theorem wenoZQPolyEval_add (xi yj dx dy : ℝ) (a b : Fin 6 → ℝ) (p : ℝ × ℝ) :
    wenoZQPolyEval xi yj dx dy (a + b) p =
      wenoZQPolyEval xi yj dx dy a p + wenoZQPolyEval xi yj dx dy b p := by
  simp [wenoZQPolyEval, add_mul, Finset.sum_add_distrib]
theorem wenoZQPolyEval_sub (xi yj dx dy : ℝ) (a b : Fin 6 → ℝ) (p : ℝ × ℝ) :
    wenoZQPolyEval xi yj dx dy (a - b) p =
      wenoZQPolyEval xi yj dx dy a p - wenoZQPolyEval xi yj dx dy b p := by
  simp [wenoZQPolyEval, sub_mul, Finset.sum_sub_distrib]
theorem wenoZQPolyEval_smul (xi yj dx dy c : ℝ) (a : Fin 6 → ℝ) (p : ℝ × ℝ) :
    wenoZQPolyEval xi yj dx dy (c • a) p = c * wenoZQPolyEval xi yj dx dy a p := by
  simp [wenoZQPolyEval, mul_assoc, Finset.mul_sum]

private noncomputable def basisFactorX : Fin 6 → ℝ → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun μ ↦ μ | 2 => fun _ ↦ 1
  | 3 => fun μ ↦ μ ^ 2 - 1 / 12 | 4 => fun μ ↦ μ | 5 => fun _ ↦ 1
private noncomputable def basisFactorY : Fin 6 → ℝ → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun _ ↦ 1 | 2 => fun ν ↦ ν
  | 3 => fun _ ↦ 1 | 4 => fun ν ↦ ν | 5 => fun ν ↦ ν ^ 2 - 1 / 12
private lemma wenoZQBasis_eq_mul_factors (xi yj dx dy : ℝ) (l : Fin 6) (p : ℝ × ℝ) :
    wenoZQBasis xi yj dx dy l p =
      basisFactorX l ((p.1 - xi) / dx) * basisFactorY l ((p.2 - yj) / dy) := by
  fin_cases l <;> simp [wenoZQBasis, basisFactorX, basisFactorY]

private lemma continuous_wenoZQBasis (xi yj dx dy : ℝ) (l : Fin 6) :
    Continuous (wenoZQBasis xi yj dx dy l) := by
  fin_cases l
  · exact continuous_const
  · exact (continuous_fst.sub continuous_const).div_const _
  · exact (continuous_snd.sub continuous_const).div_const _
  · exact (((continuous_fst.sub continuous_const).div_const _).pow 2).sub continuous_const
  · exact ((continuous_fst.sub continuous_const).div_const _).mul
      ((continuous_snd.sub continuous_const).div_const _)
  · exact (((continuous_snd.sub continuous_const).div_const _).pow 2).sub continuous_const

private lemma integral_unit_quartic (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ),
        (c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4) = c₀ + c₂ / 12 + c₄ / 80 := by
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume (-1 / 2) (1 / 2) :=
    fun _ hf ↦ hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    show ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), t =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), t ^ 1 from by simp,
    integral_pow, integral_pow, integral_pow, integral_pow]
  norm_num; ring

private lemma integral_unit_one : ∫ _ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) = 1 := by
  simpa using integral_unit_quartic 1 0 0 0 0
private lemma integral_unit_id : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), t = 0 := by
  simpa using integral_unit_quartic 0 1 0 0 0
private lemma integral_unit_sq : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), t ^ 2 = 1 / 12 := by
  simpa using integral_unit_quartic 0 0 1 0 0
private lemma integral_unit_leg2 : ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (t ^ 2 - 1 / 12) = 0 := by
  have h := integral_unit_quartic (-1 / 12) 0 1 0 0
  rw [show (fun t : ℝ ↦ t ^ 2 - 1 / 12) =
    fun t ↦ -1 / 12 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 by ext; ring, h]; ring
private lemma integral_unit_id_mul_leg2 :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), t * (t ^ 2 - 1 / 12) = 0 := by
  have h := integral_unit_quartic 0 (-1 / 12) 0 1 0
  rw [show (fun t : ℝ ↦ t * (t ^ 2 - 1 / 12)) =
    fun t ↦ 0 + (-1 / 12) * t + 0 * t ^ 2 + 1 * t ^ 3 + 0 * t ^ 4 by ext; ring, h]; ring
private lemma integral_unit_leg2_mul_id :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (t ^ 2 - 1 / 12) * t = 0 := by
  simp_rw [mul_comm (_ ^ 2 - _), integral_unit_id_mul_leg2]
private lemma integral_unit_leg2_sq :
    ∫ t in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (t ^ 2 - 1 / 12) ^ 2 = 1 / 180 := by
  have h := integral_unit_quartic (1 / 144) 0 (-1 / 6) 0 1
  rw [show (fun t : ℝ ↦ (t ^ 2 - 1 / 12) ^ 2) =
    fun t ↦ 1 / 144 + 0 * t + (-1 / 6) * t ^ 2 + 0 * t ^ 3 + 1 * t ^ 4 by ext; ring, h]; ring

/-- Exact pairwise $L^2(I_{i,j})$ orthogonality of the six local WENO-ZQ basis polynomials. -/
theorem integral_wenoZQBasis_mul_of_ne (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {l m : Fin 6} (hne : l ≠ m) :
    ∫ p in eulerianCellCenterRect xi yj dx dy,
        wenoZQBasis xi yj dx dy l p * wenoZQBasis xi yj dx dy m p = 0 := by
  have hmul : (fun p : ℝ × ℝ ↦ wenoZQBasis xi yj dx dy l p * wenoZQBasis xi yj dx dy m p) =
      fun p ↦ (basisFactorX l ((p.1 - xi) / dx) * basisFactorX m ((p.1 - xi) / dx)) *
        (basisFactorY l ((p.2 - yj) / dy) * basisFactorY m ((p.2 - yj) / dy)) := by
    ext p; rw [wenoZQBasis_eq_mul_factors, wenoZQBasis_eq_mul_factors]; ring
  rw [hmul, integral_rect_scaled_mul xi yj hdx hdy
    (fun μ ↦ basisFactorX l μ * basisFactorX m μ) (fun ν ↦ basisFactorY l ν * basisFactorY m ν)]
  fin_cases l <;> fin_cases m
  all_goals try exact absurd rfl hne
  all_goals
    simp only [basisFactorX, basisFactorY, one_mul, mul_one, integral_unit_id, integral_unit_leg2,
      integral_unit_id_mul_leg2, integral_unit_leg2_mul_id, mul_zero, zero_mul]

/-- Exact positive $L^2(I_{i,j})$ squared norms of all six local WENO-ZQ basis polynomials. -/
theorem integral_wenoZQBasis_sq (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (l : Fin 6) :
    ∫ p in eulerianCellCenterRect xi yj dx dy, (wenoZQBasis xi yj dx dy l p) ^ 2 =
      wenoZQBasisNormSq dx dy l := by
  have hsq : (fun p : ℝ × ℝ ↦ (wenoZQBasis xi yj dx dy l p) ^ 2) =
      fun p ↦ (basisFactorX l ((p.1 - xi) / dx)) ^ 2 *
        (basisFactorY l ((p.2 - yj) / dy)) ^ 2 := by
    ext p; rw [wenoZQBasis_eq_mul_factors, mul_pow]
  rw [hsq, integral_rect_scaled_mul xi yj hdx hdy
    (fun μ ↦ (basisFactorX l μ) ^ 2) (fun ν ↦ (basisFactorY l ν) ^ 2)]
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, basisFactorX, basisFactorY,
      wenoZQBasisNormSq, one_pow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      integral_unit_one, integral_unit_sq, integral_unit_leg2_sq] <;> ring

/-- Every local basis function has strictly positive $L^2(I_{i,j})$ squared norm when `0 < dx` and
`0 < dy`. -/
theorem wenoZQBasisNormSq_pos {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) (l : Fin 6) :
    0 < wenoZQBasisNormSq dx dy l := by
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wenoZQBasisNormSq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> positivity

/-- Linear independence over `ℝ` of the six local WENO-ZQ basis polynomials for `0 < dx` and
`0 < dy`. -/
theorem linearIndependent_wenoZQBasis (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy) :
    LinearIndependent ℝ (wenoZQBasis xi yj dx dy) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc m
  have hzero : ∀ p : ℝ × ℝ,
      (∑ l : Fin 6, c l * (wenoZQBasis xi yj dx dy l p * wenoZQBasis xi yj dx dy m p)) = 0 := by
    intro p; have hp := congr_fun hc p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
    rw [show (∑ l : Fin 6, c l * (wenoZQBasis xi yj dx dy l p * wenoZQBasis xi yj dx dy m p)) =
      (∑ l : Fin 6, c l * wenoZQBasis xi yj dx dy l p) * wenoZQBasis xi yj dx dy m p by
        rw [Finset.sum_mul]; simp only [mul_assoc], hp, zero_mul]
  have hint : ∀ l ∈ (Finset.univ : Finset (Fin 6)),
      IntegrableOn (fun p ↦ c l * (wenoZQBasis xi yj dx dy l p * wenoZQBasis xi yj dx dy m p))
        (eulerianCellCenterRect xi yj dx dy) := fun l _ ↦
    (continuous_const.mul ((continuous_wenoZQBasis xi yj dx dy l).mul
      (continuous_wenoZQBasis xi yj dx dy m))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hint_eq : ∫ p in eulerianCellCenterRect xi yj dx dy,
      ∑ l : Fin 6, c l * (wenoZQBasis xi yj dx dy l p * wenoZQBasis xi yj dx dy m p) = 0 := by
    simp [hzero]
  rw [integral_finsetSum Finset.univ hint] at hint_eq
  have hterm : ∀ l : Fin 6,
      ∫ p in eulerianCellCenterRect xi yj dx dy,
        c l * (wenoZQBasis xi yj dx dy l p * wenoZQBasis xi yj dx dy m p) =
      if l = m then c m * wenoZQBasisNormSq dx dy m else 0 := by
    intro l; rw [integral_const_mul]
    by_cases hlm : l = m
    · subst hlm; simp only [↓reduceIte, ← sq, integral_wenoZQBasis_sq xi yj hdx hdy]
    · simp only [hlm, ↓reduceIte, integral_wenoZQBasis_mul_of_ne xi yj hdx hdy hlm, mul_zero]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hint_eq
  exact (mul_eq_zero.mp hint_eq).resolve_right (ne_of_gt (wenoZQBasisNormSq_pos hdx hdy m))

private lemma integral_unit_shift_id (o : ℝ) :
    ∫ μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), (μ + o) = o := by
  have h := integral_unit_quartic o 1 0 0 0
  rw [show (fun μ : ℝ ↦ μ + o) =
    fun μ ↦ o + 1 * μ + 0 * μ ^ 2 + 0 * μ ^ 3 + 0 * μ ^ 4 by ext; ring, h]; ring

private lemma integral_unit_shift_leg2 (o : ℝ) :
    ∫ μ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((μ + o) ^ 2 - 1 / 12) = o ^ 2 := by
  have h := integral_unit_quartic (o ^ 2 - 1 / 12) (2 * o) 1 0 0
  rw [show (fun μ : ℝ ↦ (μ + o) ^ 2 - 1 / 12) =
    fun μ ↦ (o ^ 2 - 1 / 12) + (2 * o) * μ + 1 * μ ^ 2 + 0 * μ ^ 3 + 0 * μ ^ 4 by ext; ring,
    h]; ring

/-- Exact cell-average formula for any local $P^2$ polynomial `wenoZQPolyEval xi yj dx dy a` over
any shifted cell centered at `(xi + ox * dx, yj + oy * dy)`. -/
theorem rectCellAvg_wenoZQPolyEval_shift (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (a : Fin 6 → ℝ) (ox oy : ℝ) :
    rectCellAvg (xi + ox * dx) (yj + oy * dy) dx dy (wenoZQPolyEval xi yj dx dy a) =
      a 0 + a 1 * ox + a 2 * oy + a 3 * ox ^ 2 + a 4 * ox * oy + a 5 * oy ^ 2 := by
  have hbasis : ∀ l : Fin 6,
      rectCellAvg (xi + ox * dx) (yj + oy * dy) dx dy (wenoZQBasis xi yj dx dy l) =
        match l with
        | 0 => 1 | 1 => ox | 2 => oy | 3 => ox ^ 2 | 4 => ox * oy | 5 => oy ^ 2 := by
    intro l; rw [rectCellAvg_def]
    have hshift : ∀ p : ℝ × ℝ, wenoZQBasis xi yj dx dy l p =
        basisFactorX l ((p.1 - (xi + ox * dx)) / dx + ox) *
          basisFactorY l ((p.2 - (yj + oy * dy)) / dy + oy) := by
      intro p; rw [wenoZQBasis_eq_mul_factors]
      congr 2 <;> [field_simp [ne_of_gt hdx]; field_simp [ne_of_gt hdy]] <;> ring
    simp_rw [hshift]
    rw [integral_rect_scaled_mul (xi + ox * dx) (yj + oy * dy) hdx hdy
      (fun μ ↦ basisFactorX l (μ + ox)) (fun ν ↦ basisFactorY l (ν + oy))]
    fin_cases l <;>
      simp only [basisFactorX, basisFactorY, integral_unit_one, integral_unit_shift_id,
        integral_unit_shift_leg2] <;> field_simp [ne_of_gt hdx, ne_of_gt hdy]
  rw [rectCellAvg_def]; simp_rw [wenoZQPolyEval_def]
  have hint : ∀ l ∈ (Finset.univ : Finset (Fin 6)),
      IntegrableOn (fun p ↦ a l * wenoZQBasis xi yj dx dy l p)
        (eulerianCellCenterRect (xi + ox * dx) (yj + oy * dy) dx dy) := fun l _ ↦
    (continuous_const.mul (continuous_wenoZQBasis xi yj dx dy l)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [integral_finsetSum Finset.univ hint, Finset.mul_sum]
  have hterm : ∀ l : Fin 6,
      (dx * dy)⁻¹ * ∫ p in eulerianCellCenterRect (xi + ox * dx) (yj + oy * dy) dx dy,
        a l * wenoZQBasis xi yj dx dy l p =
      a l * rectCellAvg (xi + ox * dx) (yj + oy * dy) dx dy (wenoZQBasis xi yj dx dy l) := by
    intro l; rw [integral_const_mul, rectCellAvg_def]; ring
  simp_rw [hterm, hbasis, Fin.sum_univ_six]; ring

/-- The cell average of `wenoZQPolyEval` on the central cell `I_{i,j}` equals `a 0`. -/
@[simp, grind =] theorem rectCellAvg_wenoZQPolyEval_center (xi yj : ℝ) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (a : Fin 6 → ℝ) :
    rectCellAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) = a 0 := by
  simpa using rectCellAvg_wenoZQPolyEval_shift xi yj hdx hdy a 0 0

/-- Exact evaluation of the `s`-th stencil cell average of `wenoZQPolyEval xi yj dx dy a`. -/
theorem wenoZQStencilAvg_polyEval (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (a : Fin 6 → ℝ) (s : Fin 9) :
    wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) s =
      let ox : ℝ := (wenoZQStencilOffset s).1; let oy : ℝ := (wenoZQStencilOffset s).2
      a 0 + a 1 * ox + a 2 * oy + a 3 * ox ^ 2 + a 4 * ox * oy + a 5 * oy ^ 2 :=
  rectCellAvg_wenoZQPolyEval_shift xi yj hdx hdy a
    (wenoZQStencilOffset s).1 (wenoZQStencilOffset s).2

private lemma hasDerivAt_quad_scaled {xi dx : ℝ} (hdx : dx ≠ 0) (c₀ c₁ c₂ x : ℝ) :
    HasDerivAt (fun t ↦ c₀ + c₁ * ((t - xi) / dx) + c₂ * ((t - xi) / dx) ^ 2)
      ((c₁ + 2 * c₂ * ((x - xi) / dx)) / dx) x := by
  have hlin : HasDerivAt (fun t ↦ (t - xi) / dx) (1 / dx) x :=
    ((hasDerivAt_id x).sub_const xi).div_const dx
  convert ((hasDerivAt_const x c₀).add (hlin.const_mul c₁)).add ((hlin.pow 2).const_mul c₂) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hdx]; ring

/-- Exact first $x$-partial derivative of `wenoZQPolyEval xi yj dx dy a`. -/
theorem partialDeriv2D_one_zero_polyEval (xi yj : ℝ) {dx : ℝ} (dy : ℝ) (hdx : dx ≠ 0)
    (a : Fin 6 → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy a) p =
      (a 1 + 2 * a 3 * ((p.1 - xi) / dx) + a 4 * ((p.2 - yj) / dy)) / dx := by
  rw [partialDeriv2D_def, iteratedDeriv_one]; simp only [iteratedDeriv_zero]
  have hfun : (fun x ↦ wenoZQPolyEval xi yj dx dy a (x, p.2)) =
      fun x ↦ (a 0 + a 2 * ((p.2 - yj) / dy) - a 3 / 12 +
          a 5 * (((p.2 - yj) / dy) ^ 2 - 1 / 12)) +
        (a 1 + a 4 * ((p.2 - yj) / dy)) * ((x - xi) / dx) + a 3 * ((x - xi) / dx) ^ 2 := by
    ext x; simp only [wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis]; ring
  rw [hfun, (hasDerivAt_quad_scaled hdx _ _ _ p.1).deriv]; ring

/-- Exact first $y$-partial derivative of `wenoZQPolyEval xi yj dx dy a`. -/
theorem partialDeriv2D_zero_one_polyEval (xi yj dx : ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (a : Fin 6 → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy a) p =
      (a 2 + a 4 * ((p.1 - xi) / dx) + 2 * a 5 * ((p.2 - yj) / dy)) / dy := by
  rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one]
  have hfun : (fun y ↦ wenoZQPolyEval xi yj dx dy a (p.1, y)) =
      fun y ↦ (a 0 + a 1 * ((p.1 - xi) / dx) + a 3 * (((p.1 - xi) / dx) ^ 2 - 1 / 12) -
          a 5 / 12) +
        (a 2 + a 4 * ((p.1 - xi) / dx)) * ((y - yj) / dy) + a 5 * ((y - yj) / dy) ^ 2 := by
    ext y; simp only [wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis]; ring
  rw [hfun, (hasDerivAt_quad_scaled hdy _ _ _ p.2).deriv]

/-- Exact second $x$-partial derivative of `wenoZQPolyEval xi yj dx dy a`. -/
theorem partialDeriv2D_two_zero_polyEval (xi yj : ℝ) {dx : ℝ} (dy : ℝ) (hdx : dx ≠ 0)
    (a : Fin 6 → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 2 0 (wenoZQPolyEval xi yj dx dy a) p = 2 * a 3 / dx ^ 2 := by
  rw [partialDeriv2D_def, iteratedDeriv_succ, iteratedDeriv_one]; simp only [iteratedDeriv_zero]
  have h1 : deriv (fun x ↦ wenoZQPolyEval xi yj dx dy a (x, p.2)) =
      fun x ↦ ((a 1 + a 4 * ((p.2 - yj) / dy)) / dx) +
        (2 * a 3 / dx) * ((x - xi) / dx) + 0 * ((x - xi) / dx) ^ 2 := by
    ext x
    have hx := partialDeriv2D_one_zero_polyEval xi yj dy hdx a (x, p.2)
    rw [partialDeriv2D_def, iteratedDeriv_one] at hx; simp only [iteratedDeriv_zero] at hx
    rw [hx]; ring
  rw [h1, (hasDerivAt_quad_scaled hdx _ _ _ p.1).deriv]; field_simp [hdx]; ring

/-- Exact mixed second partial derivative of `wenoZQPolyEval xi yj dx dy a`. -/
theorem partialDeriv2D_one_one_polyEval (xi yj : ℝ) {dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (a : Fin 6 → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 1 1 (wenoZQPolyEval xi yj dx dy a) p = a 4 / (dx * dy) := by
  rw [partialDeriv2D_def, iteratedDeriv_one]
  have h1 : (fun x ↦ iteratedDeriv 1 (fun y ↦ wenoZQPolyEval xi yj dx dy a (x, y)) p.2) =
      fun x ↦ ((a 2 + 2 * a 5 * ((p.2 - yj) / dy)) / dy) +
        (a 4 / dy) * ((x - xi) / dx) + 0 * ((x - xi) / dx) ^ 2 := by
    ext x
    have hy := partialDeriv2D_zero_one_polyEval xi yj dx hdy a (x, p.2)
    rw [partialDeriv2D_def, iteratedDeriv_zero] at hy; rw [hy]; ring
  rw [h1, (hasDerivAt_quad_scaled hdx _ _ _ p.1).deriv]; field_simp [hdx, hdy]; ring

/-- Exact second $y$-partial derivative of `wenoZQPolyEval xi yj dx dy a`. -/
theorem partialDeriv2D_zero_two_polyEval (xi yj dx : ℝ) {dy : ℝ} (hdy : dy ≠ 0)
    (a : Fin 6 → ℝ) (p : ℝ × ℝ) :
    partialDeriv2D 0 2 (wenoZQPolyEval xi yj dx dy a) p = 2 * a 5 / dy ^ 2 := by
  rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun y ↦ wenoZQPolyEval xi yj dx dy a (p.1, y)) =
      fun y ↦ ((a 2 + a 4 * ((p.1 - xi) / dx)) / dy) +
        (2 * a 5 / dy) * ((y - yj) / dy) + 0 * ((y - yj) / dy) ^ 2 := by
    ext y
    have hy := partialDeriv2D_zero_one_polyEval xi yj dx hdy a (p.1, y)
    rw [partialDeriv2D_def, iteratedDeriv_zero, iteratedDeriv_one] at hy; rw [hy]; ring
  rw [h1, (hasDerivAt_quad_scaled hdy _ _ _ p.2).deriv]; field_simp [hdy]; ring

end OrthogonalBasis

/-! ### 3. Step 1: Constrained Least-Squares Central Quadratic Polynomial $q_0$ -/

section Step1CentralQuadratic

/-- The five axial cross stencil indices `{1, 3, 4, 5, 7}` (serial cells `2, 4, 5, 6, 8`). -/
def wenoZQCrossIndices : Finset (Fin 9) := {1, 3, 4, 5, 7}

/-- The four corner stencil indices `{0, 2, 6, 8}` (serial cells `1, 3, 7, 9`). -/
def wenoZQCornerIndices : Finset (Fin 9) := {0, 2, 6, 8}

/-- Affine constraint set `V` of quadratic basis coefficients matching the five cross cell averages
`ubar s` (`s ∈ {1, 3, 4, 5, 7}`) exactly. -/
def wenoZQCrossSet (xi yj dx dy : ℝ) (ubar : Fin 9 → ℝ) : Set (Fin 6 → ℝ) :=
  {a | ∀ s ∈ wenoZQCrossIndices,
    wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) s = ubar s}

/-- Corner least-squares residual functional on the four diagonal corner cells. -/
noncomputable def wenoZQCornerError (xi yj dx dy : ℝ) (ubar : Fin 9 → ℝ) (a : Fin 6 → ℝ) : ℝ :=
  Real.sqrt (∑ s ∈ wenoZQCornerIndices,
    (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) s - ubar s) ^ 2)

/-- Closed-form basis coefficients `a^{q_0}` of the constrained least-squares quadratic polynomial
`q_0`. -/
noncomputable def wenoZQOptCoeffs (ubar : Fin 9 → ℝ) : Fin 6 → ℝ :=
  ![ubar 4, (ubar 5 - ubar 3) / 2, (ubar 7 - ubar 1) / 2,
    (ubar 3 - 2 * ubar 4 + ubar 5) / 2, (ubar 8 - ubar 6 - ubar 2 + ubar 0) / 4,
    (ubar 1 - 2 * ubar 4 + ubar 7) / 2]

/-- The central constrained least-squares quadratic polynomial $q_0(x, y)$. -/
noncomputable def wenoZQOptPoly (xi yj dx dy : ℝ) (ubar : Fin 9 → ℝ) : ℝ × ℝ → ℝ :=
  wenoZQPolyEval xi yj dx dy (wenoZQOptCoeffs ubar)

theorem wenoZQCrossSet_def (xi yj dx dy : ℝ) (ubar : Fin 9 → ℝ) :
    wenoZQCrossSet xi yj dx dy ubar = {a | ∀ s ∈ wenoZQCrossIndices,
      wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) s = ubar s} := rfl
theorem wenoZQCornerError_def (xi yj dx dy : ℝ) (ubar : Fin 9 → ℝ) (a : Fin 6 → ℝ) :
    wenoZQCornerError xi yj dx dy ubar a = Real.sqrt (∑ s ∈ wenoZQCornerIndices,
      (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) s - ubar s) ^ 2) := rfl
theorem wenoZQOptCoeffs_def (ubar : Fin 9 → ℝ) : wenoZQOptCoeffs ubar =
    ![ubar 4, (ubar 5 - ubar 3) / 2, (ubar 7 - ubar 1) / 2, (ubar 3 - 2 * ubar 4 + ubar 5) / 2,
      (ubar 8 - ubar 6 - ubar 2 + ubar 0) / 4, (ubar 1 - 2 * ubar 4 + ubar 7) / 2] := rfl
theorem wenoZQOptPoly_def (xi yj dx dy : ℝ) (ubar : Fin 9 → ℝ) :
    wenoZQOptPoly xi yj dx dy ubar = wenoZQPolyEval xi yj dx dy (wenoZQOptCoeffs ubar) := rfl

@[simp, grind =] theorem wenoZQOptCoeffs_zero_idx (ubar : Fin 9 → ℝ) :
    wenoZQOptCoeffs ubar 0 = ubar 4 := rfl
@[simp, grind =] theorem wenoZQOptCoeffs_one_idx (ubar : Fin 9 → ℝ) :
    wenoZQOptCoeffs ubar 1 = (ubar 5 - ubar 3) / 2 := rfl
@[simp, grind =] theorem wenoZQOptCoeffs_two_idx (ubar : Fin 9 → ℝ) :
    wenoZQOptCoeffs ubar 2 = (ubar 7 - ubar 1) / 2 := rfl
@[simp, grind =] theorem wenoZQOptCoeffs_three_idx (ubar : Fin 9 → ℝ) :
    wenoZQOptCoeffs ubar 3 = (ubar 3 - 2 * ubar 4 + ubar 5) / 2 := rfl
@[simp, grind =] theorem wenoZQOptCoeffs_four_idx (ubar : Fin 9 → ℝ) :
    wenoZQOptCoeffs ubar 4 = (ubar 8 - ubar 6 - ubar 2 + ubar 0) / 4 := rfl
@[simp, grind =] theorem wenoZQOptCoeffs_five_idx (ubar : Fin 9 → ℝ) :
    wenoZQOptCoeffs ubar 5 = (ubar 1 - 2 * ubar 4 + ubar 7) / 2 := rfl
theorem wenoZQOptCoeffs_sub (u v : Fin 9 → ℝ) (l : Fin 6) :
    wenoZQOptCoeffs (u - v) l = wenoZQOptCoeffs u l - wenoZQOptCoeffs v l := by
  fin_cases l <;> simp [wenoZQOptCoeffs] <;> ring

/-- Exact algebraic characterization of membership in `wenoZQCrossSet`. -/
theorem mem_wenoZQCrossSet_iff (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (ubar : Fin 9 → ℝ) (a : Fin 6 → ℝ) :
    a ∈ wenoZQCrossSet xi yj dx dy ubar ↔
      a 0 = ubar 4 ∧ a 1 = (ubar 5 - ubar 3) / 2 ∧ a 2 = (ubar 7 - ubar 1) / 2 ∧
      a 3 = (ubar 3 - 2 * ubar 4 + ubar 5) / 2 ∧
      a 5 = (ubar 1 - 2 * ubar 4 + ubar 7) / 2 := by
  rw [wenoZQCrossSet_def]
  constructor
  · intro ha
    have h1 := ha 1 (by decide); have h3 := ha 3 (by decide); have h4 := ha 4 (by decide)
    have h5 := ha 5 (by decide); have h7 := ha 7 (by decide)
    simp only [wenoZQStencilAvg_polyEval xi yj hdx hdy, wenoZQStencilOffset] at h1 h3 h4 h5 h7
    norm_num at h1 h3 h4 h5 h7
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h5⟩ s hs
    simp only [wenoZQCrossIndices, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;>
      simp only [wenoZQStencilAvg_polyEval xi yj hdx hdy, wenoZQStencilOffset,
        h0, h1, h2, h3, h5] <;> norm_num <;> ring

/-- `wenoZQOptCoeffs ubar` satisfies all five axial cross cell-average constraints. -/
theorem wenoZQOptCoeffs_mem_crossSet (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (ubar : Fin 9 → ℝ) : wenoZQOptCoeffs ubar ∈ wenoZQCrossSet xi yj dx dy ubar := by
  rw [mem_wenoZQCrossSet_iff xi yj hdx hdy]; simp

/-- Exact orthogonal Pythagorean decomposition of the squared corner error over `wenoZQCrossSet`. -/
theorem wenoZQCornerError_sq_eq (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (ubar : Fin 9 → ℝ) {a : Fin 6 → ℝ} (ha : a ∈ wenoZQCrossSet xi yj dx dy ubar) :
    wenoZQCornerError xi yj dx dy ubar a ^ 2 =
      wenoZQCornerError xi yj dx dy ubar (wenoZQOptCoeffs ubar) ^ 2 +
        4 * (a 4 - wenoZQOptCoeffs ubar 4) ^ 2 := by
  obtain ⟨h0, h1, h2, h3, h5⟩ := (mem_wenoZQCrossSet_iff xi yj hdx hdy ubar a).mp ha
  have hsq_nonneg : ∀ b : Fin 6 → ℝ, 0 ≤ ∑ s ∈ wenoZQCornerIndices,
      (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy b) s - ubar s) ^ 2 :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [wenoZQCornerError_def, wenoZQCornerError_def,
    Real.sq_sqrt (hsq_nonneg a), Real.sq_sqrt (hsq_nonneg _)]
  have hsum : ∀ b : Fin 6 → ℝ, ∑ s ∈ wenoZQCornerIndices,
        (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy b) s - ubar s) ^ 2 =
      (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy b) 0 - ubar 0) ^ 2 +
      (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy b) 2 - ubar 2) ^ 2 +
      (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy b) 6 - ubar 6) ^ 2 +
      (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy b) 8 - ubar 8) ^ 2 := by
    intro b
    simp only [wenoZQCornerIndices,
      Finset.sum_insert (by decide : (0 : Fin 9) ∉ ({2, 6, 8} : Finset (Fin 9))),
      Finset.sum_insert (by decide : (2 : Fin 9) ∉ ({6, 8} : Finset (Fin 9))),
      Finset.sum_insert (by decide : (6 : Fin 9) ∉ ({8} : Finset (Fin 9))),
      Finset.sum_singleton]; ring
  rw [hsum a, hsum (wenoZQOptCoeffs ubar)]
  simp only [wenoZQStencilAvg_polyEval xi yj hdx hdy, wenoZQStencilOffset, h0, h1, h2, h3, h5,
    wenoZQOptCoeffs_zero_idx, wenoZQOptCoeffs_one_idx, wenoZQOptCoeffs_two_idx,
    wenoZQOptCoeffs_three_idx, wenoZQOptCoeffs_four_idx, wenoZQOptCoeffs_five_idx]
  norm_num; ring

/-- `wenoZQOptCoeffs ubar` minimizes `wenoZQCornerError` over `wenoZQCrossSet`. -/
theorem wenoZQCornerError_optCoeffs_le (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (ubar : Fin 9 → ℝ) {a : Fin 6 → ℝ} (ha : a ∈ wenoZQCrossSet xi yj dx dy ubar) :
    wenoZQCornerError xi yj dx dy ubar (wenoZQOptCoeffs ubar) ≤
      wenoZQCornerError xi yj dx dy ubar a := by
  have hnonneg : 0 ≤ wenoZQCornerError xi yj dx dy ubar a := Real.sqrt_nonneg _
  nlinarith [wenoZQCornerError_sq_eq xi yj hdx hdy ubar ha,
    sq_nonneg (a 4 - wenoZQOptCoeffs ubar 4)]

/-- Strict unique global minimization of `wenoZQCornerError` over `wenoZQCrossSet`. -/
theorem wenoZQCornerError_optCoeffs_lt_of_ne (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx)
    (hdy : 0 < dy) (ubar : Fin 9 → ℝ) {a : Fin 6 → ℝ}
    (ha : a ∈ wenoZQCrossSet xi yj dx dy ubar) (hne : a ≠ wenoZQOptCoeffs ubar) :
    wenoZQCornerError xi yj dx dy ubar (wenoZQOptCoeffs ubar) <
      wenoZQCornerError xi yj dx dy ubar a := by
  obtain ⟨h0, h1, h2, h3, h5⟩ := (mem_wenoZQCrossSet_iff xi yj hdx hdy ubar a).mp ha
  have ha4 : a 4 ≠ wenoZQOptCoeffs ubar 4 := fun h4 ↦ hne (by
    ext l; fin_cases l <;> simp [h0, h1, h2, h3, h4, h5])
  have hpos : 0 < (a 4 - wenoZQOptCoeffs ubar 4) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ha4)
  have hnonneg_a : 0 ≤ wenoZQCornerError xi yj dx dy ubar a := Real.sqrt_nonneg _
  nlinarith [wenoZQCornerError_sq_eq xi yj hdx hdy ubar ha]

/-- Existence and uniqueness of the constrained least-squares minimizer `q_0` in
`wenoZQCrossSet`. -/
theorem existsUnique_wenoZQOptCoeffs (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (ubar : Fin 9 → ℝ) :
    ∃! a : Fin 6 → ℝ, a ∈ wenoZQCrossSet xi yj dx dy ubar ∧
      ∀ b ∈ wenoZQCrossSet xi yj dx dy ubar,
        wenoZQCornerError xi yj dx dy ubar a ≤ wenoZQCornerError xi yj dx dy ubar b := by
  refine ⟨wenoZQOptCoeffs ubar, ⟨wenoZQOptCoeffs_mem_crossSet xi yj hdx hdy ubar,
    fun b hb ↦ wenoZQCornerError_optCoeffs_le xi yj hdx hdy ubar hb⟩, ?_⟩
  rintro a ⟨ha, hmin⟩
  by_contra hne
  exact not_lt_of_ge (hmin _ (wenoZQOptCoeffs_mem_crossSet xi yj hdx hdy ubar))
    (wenoZQCornerError_optCoeffs_lt_of_ne xi yj hdx hdy ubar ha hne)

/-- Exact cell-average conservation of `wenoZQOptPoly` on `I_5` (`s = 4`). -/
@[simp, grind =] theorem rectCellAvg_wenoZQOptPoly_center (xi yj : ℝ) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (ubar : Fin 9 → ℝ) :
    rectCellAvg xi yj dx dy (wenoZQOptPoly xi yj dx dy ubar) = ubar 4 := by
  rw [wenoZQOptPoly_def, rectCellAvg_wenoZQPolyEval_center xi yj hdx hdy, wenoZQOptCoeffs_zero_idx]

/-- Exact recovery of basis coefficients `a` from the nine stencil cell averages of
`wenoZQPolyEval xi yj dx dy a`. -/
theorem wenoZQOptCoeffs_polyEval (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (a : Fin 6 → ℝ) :
    wenoZQOptCoeffs (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a)) = a := by
  ext l
  fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wenoZQOptCoeffs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      wenoZQStencilAvg_polyEval xi yj hdx hdy, wenoZQStencilOffset] <;> norm_num <;> ring

/-- Exact $P^2$ polynomial reproduction of `wenoZQOptPoly` on arbitrary bivariate quadratics. -/
theorem wenoZQOptPoly_reproduces_quadratic (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (c₀ c₁ c₂ c₃ c₄ c₅ : ℝ) (p : ℝ × ℝ) :
    let P : ℝ × ℝ → ℝ := fun q ↦
      c₀ + c₁ * q.1 + c₂ * q.2 + c₃ * q.1 ^ 2 + c₄ * q.1 * q.2 + c₅ * q.2 ^ 2
    wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy P) p = P p := by
  intro P
  let aP : Fin 6 → ℝ :=
    ![c₀ + c₁ * xi + c₂ * yj + c₃ * xi ^ 2 + c₄ * xi * yj + c₅ * yj ^ 2 +
        (c₃ * dx ^ 2 + c₅ * dy ^ 2) / 12,
      (c₁ + 2 * c₃ * xi + c₄ * yj) * dx, (c₂ + c₄ * xi + 2 * c₅ * yj) * dy,
      c₃ * dx ^ 2, c₄ * dx * dy, c₅ * dy ^ 2]
  have hP : P = wenoZQPolyEval xi yj dx dy aP := by
    ext q
    simp only [P, aP, wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [ne_of_gt hdx, ne_of_gt hdy]; ring
  rw [hP, wenoZQOptPoly_def, wenoZQOptCoeffs_polyEval xi yj hdx hdy aP]

end Step1CentralQuadratic

/-! ### 4. Step 2: Eight Linear Directional Polynomials $\{q_k\}_{k=1}^8$ -/

section Step2DirectionalLinear

/-- Predicate characterizing affine coefficient vectors (`a 3 = a 4 = a 5 = 0`). -/
def IsWenoZQLinearCoeffs (a : Fin 6 → ℝ) : Prop := a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0

/-- Pair of neighbor stencil cell indices `(s₁, s₂)` matched alongside cell `4` by `q_{k+1}`. -/
def wenoZQDirCells : Fin 8 → Fin 9 × Fin 9
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 5) | 3 => (5, 8)
  | 4 => (7, 8) | 5 => (6, 7) | 6 => (3, 6) | 7 => (0, 3)

/-- Closed-form basis coefficients `a^{q_k} : Fin 6 → ℝ` of the eight directional linear
polynomials `{q_k}_{k=1}^8`. -/
def wenoZQDirCoeffs (ubar : Fin 9 → ℝ) (k : Fin 8) : Fin 6 → ℝ :=
  match k with
  | 0 => ![ubar 4, ubar 1 - ubar 0, ubar 4 - ubar 1, 0, 0, 0]
  | 1 => ![ubar 4, ubar 2 - ubar 1, ubar 4 - ubar 1, 0, 0, 0]
  | 2 => ![ubar 4, ubar 5 - ubar 4, ubar 5 - ubar 2, 0, 0, 0]
  | 3 => ![ubar 4, ubar 5 - ubar 4, ubar 8 - ubar 5, 0, 0, 0]
  | 4 => ![ubar 4, ubar 8 - ubar 7, ubar 7 - ubar 4, 0, 0, 0]
  | 5 => ![ubar 4, ubar 7 - ubar 6, ubar 7 - ubar 4, 0, 0, 0]
  | 6 => ![ubar 4, ubar 4 - ubar 3, ubar 6 - ubar 3, 0, 0, 0]
  | 7 => ![ubar 4, ubar 4 - ubar 3, ubar 3 - ubar 0, 0, 0, 0]

/-- The `k`-th linear directional polynomial $q_{k+1}(x, y)$. -/
noncomputable def wenoZQDirPoly (xi yj dx dy : ℝ) (ubar : Fin 9 → ℝ) (k : Fin 8) :
    ℝ × ℝ → ℝ :=
  wenoZQPolyEval xi yj dx dy (wenoZQDirCoeffs ubar k)

theorem isWenoZQLinearCoeffs_def (a : Fin 6 → ℝ) :
    IsWenoZQLinearCoeffs a ↔ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 := Iff.rfl
@[simp, grind =] theorem isWenoZQLinearCoeffs_iff (a : Fin 6 → ℝ) :
    IsWenoZQLinearCoeffs a ↔ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0 := Iff.rfl
theorem wenoZQDirCoeffs_def (ubar : Fin 9 → ℝ) (k : Fin 8) : wenoZQDirCoeffs ubar k =
    match k with
    | 0 => ![ubar 4, ubar 1 - ubar 0, ubar 4 - ubar 1, 0, 0, 0]
    | 1 => ![ubar 4, ubar 2 - ubar 1, ubar 4 - ubar 1, 0, 0, 0]
    | 2 => ![ubar 4, ubar 5 - ubar 4, ubar 5 - ubar 2, 0, 0, 0]
    | 3 => ![ubar 4, ubar 5 - ubar 4, ubar 8 - ubar 5, 0, 0, 0]
    | 4 => ![ubar 4, ubar 8 - ubar 7, ubar 7 - ubar 4, 0, 0, 0]
    | 5 => ![ubar 4, ubar 7 - ubar 6, ubar 7 - ubar 4, 0, 0, 0]
    | 6 => ![ubar 4, ubar 4 - ubar 3, ubar 6 - ubar 3, 0, 0, 0]
    | 7 => ![ubar 4, ubar 4 - ubar 3, ubar 3 - ubar 0, 0, 0, 0] := rfl
theorem wenoZQDirPoly_def (xi yj dx dy : ℝ) (ubar : Fin 9 → ℝ) (k : Fin 8) :
    wenoZQDirPoly xi yj dx dy ubar k = wenoZQPolyEval xi yj dx dy (wenoZQDirCoeffs ubar k) := rfl

@[simp, grind =] theorem wenoZQDirCoeffs_zero_idx (ubar : Fin 9 → ℝ) (k : Fin 8) :
    wenoZQDirCoeffs ubar k 0 = ubar 4 := by fin_cases k <;> rfl
@[simp, grind =] theorem wenoZQDirCoeffs_three_idx (ubar : Fin 9 → ℝ) (k : Fin 8) :
    wenoZQDirCoeffs ubar k 3 = 0 := by fin_cases k <;> rfl
@[simp, grind =] theorem wenoZQDirCoeffs_four_idx (ubar : Fin 9 → ℝ) (k : Fin 8) :
    wenoZQDirCoeffs ubar k 4 = 0 := by fin_cases k <;> rfl
@[simp, grind =] theorem wenoZQDirCoeffs_five_idx (ubar : Fin 9 → ℝ) (k : Fin 8) :
    wenoZQDirCoeffs ubar k 5 = 0 := by fin_cases k <;> rfl
theorem isWenoZQLinearCoeffs_dirCoeffs (ubar : Fin 9 → ℝ) (k : Fin 8) :
    IsWenoZQLinearCoeffs (wenoZQDirCoeffs ubar k) := by simp
theorem wenoZQDirCoeffs_sub (u v : Fin 9 → ℝ) (k : Fin 8) (l : Fin 6) :
    wenoZQDirCoeffs (u - v) k l = wenoZQDirCoeffs u k l - wenoZQDirCoeffs v k l := by
  fin_cases k <;> fin_cases l <;> simp [wenoZQDirCoeffs] <;> ring

/-- Exact cell-average conservation of every directional polynomial `wenoZQDirPoly` on `I_5`. -/
@[simp, grind =] theorem rectCellAvg_wenoZQDirPoly_center (xi yj : ℝ) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (ubar : Fin 9 → ℝ) (k : Fin 8) :
    rectCellAvg xi yj dx dy (wenoZQDirPoly xi yj dx dy ubar k) = ubar 4 := by
  rw [wenoZQDirPoly_def, rectCellAvg_wenoZQPolyEval_center xi yj hdx hdy, wenoZQDirCoeffs_zero_idx]

/-- Every directional linear polynomial `wenoZQDirPoly` matches the prescribed cell averages on
`4`, `(wenoZQDirCells k).1`, and `(wenoZQDirCells k).2`. -/
theorem wenoZQDirPoly_matches_stencil (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (ubar : Fin 9 → ℝ) (k : Fin 8) :
    wenoZQStencilAvg xi yj dx dy (wenoZQDirPoly xi yj dx dy ubar k) 4 = ubar 4 ∧
      wenoZQStencilAvg xi yj dx dy (wenoZQDirPoly xi yj dx dy ubar k) (wenoZQDirCells k).1 =
        ubar (wenoZQDirCells k).1 ∧
      wenoZQStencilAvg xi yj dx dy (wenoZQDirPoly xi yj dx dy ubar k) (wenoZQDirCells k).2 =
        ubar (wenoZQDirCells k).2 := by
  rw [wenoZQDirPoly_def]
  fin_cases k <;>
    simp only [wenoZQDirCells, wenoZQStencilAvg_polyEval xi yj hdx hdy, wenoZQDirCoeffs,
      wenoZQStencilOffset, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  all_goals refine ⟨?_, ?_, ?_⟩
  all_goals norm_num
  all_goals ring

/-- Existence and uniqueness of each of the eight directional $P^1$ polynomials. -/
theorem existsUnique_wenoZQDirCoeffs (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (ubar : Fin 9 → ℝ) (k : Fin 8) :
    ∃! a : Fin 6 → ℝ, IsWenoZQLinearCoeffs a ∧
      wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) 4 = ubar 4 ∧
      wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) (wenoZQDirCells k).1 =
        ubar (wenoZQDirCells k).1 ∧
      wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a) (wenoZQDirCells k).2 =
        ubar (wenoZQDirCells k).2 := by
  refine ⟨wenoZQDirCoeffs ubar k,
    ⟨isWenoZQLinearCoeffs_dirCoeffs ubar k, by
      simpa only [← wenoZQDirPoly_def] using wenoZQDirPoly_matches_stencil xi yj hdx hdy ubar k⟩,
    ?_⟩
  rintro a ⟨⟨ha3, ha4, ha5⟩, hc4, hc1, hc2⟩
  ext l; fin_cases k
  all_goals
    simp only [wenoZQDirCells, wenoZQStencilAvg_polyEval xi yj hdx hdy,
      wenoZQStencilOffset, ha3, ha4, ha5] at hc4 hc1 hc2
    norm_num at hc4 hc1 hc2
    fin_cases l
    · simpa [wenoZQDirCoeffs] using hc4
    · simp only [Fin.mk_one, wenoZQDirCoeffs, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    · simp only [Fin.reduceFinMk, wenoZQDirCoeffs, Matrix.cons_val]; linarith
    · simpa [wenoZQDirCoeffs] using ha3
    · simpa [wenoZQDirCoeffs] using ha4
    · simpa [wenoZQDirCoeffs] using ha5

/-- Exact recovery of linear basis coefficients `a` (`IsWenoZQLinearCoeffs a`) by all eight
directional operators `wenoZQDirCoeffs`. -/
theorem wenoZQDirCoeffs_polyEval_of_linear (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {a : Fin 6 → ℝ} (ha : IsWenoZQLinearCoeffs a) (k : Fin 8) :
    wenoZQDirCoeffs (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a)) k = a :=
  (existsUnique_wenoZQDirCoeffs xi yj hdx hdy
    (wenoZQStencilAvg xi yj dx dy (wenoZQPolyEval xi yj dx dy a)) k).unique
    ⟨isWenoZQLinearCoeffs_dirCoeffs _ k, by
      simpa only [← wenoZQDirPoly_def] using wenoZQDirPoly_matches_stencil xi yj hdx hdy _ k⟩
    ⟨ha, rfl, rfl, rfl⟩

/-- Exact $P^1$ affine polynomial reproduction for all eight directional polynomials. -/
theorem wenoZQDirPoly_reproduces_affine (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (c₀ c₁ c₂ : ℝ) (k : Fin 8) (p : ℝ × ℝ) :
    let P : ℝ × ℝ → ℝ := fun q ↦ c₀ + c₁ * q.1 + c₂ * q.2
    wenoZQDirPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy P) k p = P p := by
  intro P
  let aP : Fin 6 → ℝ := ![c₀ + c₁ * xi + c₂ * yj, c₁ * dx, c₂ * dy, 0, 0, 0]
  have hP : P = wenoZQPolyEval xi yj dx dy aP := by
    ext q
    simp only [P, aP, wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [ne_of_gt hdx, ne_of_gt hdy]; ring
  rw [hP, wenoZQDirPoly_def, wenoZQDirCoeffs_polyEval_of_linear xi yj hdx hdy (by simp [aP]) k]

end Step2DirectionalLinear

/-! ### 5. Step 3: Optimal Linear Weights and CWENO Central Polynomial -/

section Step3LinearWeights

/-- Default positive linear weights `γ₀ = 3 / 5` (`0.6`) and `γ₁ = … = γ₈ = 1 / 20` (`0.05`). -/
noncomputable def wenoZQDefaultGamma : Fin 9 → ℝ := Fin.cases (3 / 5) (fun _ ↦ 1 / 20)

/-- Basis coefficients of the CWENO central polynomial. -/
noncomputable def wenoZQCentralCoeffs (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) : Fin 6 → ℝ :=
  cwenoCentral γ (wenoZQOptCoeffs ubar) (wenoZQDirCoeffs ubar)

/-- Evaluation of the CWENO central polynomial
`(1 / γ₀) q_0(x, y) - ∑_{k=1}^8 (γ_k / γ₀) q_k(x, y)`. -/
noncomputable def wenoZQCentralPoly (xi yj dx dy : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    ℝ × ℝ → ℝ :=
  cwenoCentral γ (wenoZQOptPoly xi yj dx dy ubar) (wenoZQDirPoly xi yj dx dy ubar)

theorem wenoZQDefaultGamma_def : wenoZQDefaultGamma = Fin.cases (3 / 5) (fun _ ↦ 1 / 20) := rfl
theorem wenoZQCentralCoeffs_def (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    wenoZQCentralCoeffs γ ubar = cwenoCentral γ (wenoZQOptCoeffs ubar) (wenoZQDirCoeffs ubar) := rfl
theorem wenoZQCentralPoly_def (xi yj dx dy : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    wenoZQCentralPoly xi yj dx dy γ ubar =
      cwenoCentral γ (wenoZQOptPoly xi yj dx dy ubar) (wenoZQDirPoly xi yj dx dy ubar) := rfl

@[simp, grind =] theorem wenoZQDefaultGamma_zero : wenoZQDefaultGamma 0 = 3 / 5 := rfl
@[simp, grind =] theorem wenoZQDefaultGamma_succ (k : Fin 8) :
    wenoZQDefaultGamma k.succ = 1 / 20 := rfl

/-- Every default linear weight `wenoZQDefaultGamma k` is strictly positive. -/
theorem wenoZQDefaultGamma_pos (k : Fin 9) : 0 < wenoZQDefaultGamma k := by
  refine Fin.cases ?_ (fun _ ↦ ?_) k <;> norm_num [wenoZQDefaultGamma_def]

/-- Every default linear weight `wenoZQDefaultGamma k` is nonnegative. -/
theorem wenoZQDefaultGamma_nonneg (k : Fin 9) : 0 ≤ wenoZQDefaultGamma k :=
  le_of_lt (wenoZQDefaultGamma_pos k)

/-- The nine default linear weights sum to `1`. -/
@[simp, grind =] theorem sum_wenoZQDefaultGamma : ∑ k : Fin 9, wenoZQDefaultGamma k = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [wenoZQDefaultGamma_zero, wenoZQDefaultGamma_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]; norm_num

/-- `wenoZQCentralPoly` lies in $P^2(I_{i,j})$ with basis coefficients `wenoZQCentralCoeffs`. -/
theorem wenoZQCentralPoly_eq_polyEval (xi yj dx dy : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    wenoZQCentralPoly xi yj dx dy γ ubar =
      wenoZQPolyEval xi yj dx dy (wenoZQCentralCoeffs γ ubar) := by
  ext p
  rw [wenoZQCentralPoly_def, wenoZQCentralCoeffs_def, cwenoCentral_def, cwenoCentral_def,
    wenoZQPolyEval_smul, wenoZQPolyEval_sub, wenoZQOptPoly_def]
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, wenoZQDirPoly_def]
  congr 2
  simp only [wenoZQPolyEval_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact CWENO decomposition of `q_0(x, y)` in terms of `wenoZQCentralPoly` and `wenoZQDirPoly`
whenever `γ 0 ≠ 0`. -/
theorem wenoZQOptPoly_eq_cweno_combination (xi yj dx dy : ℝ) {γ : Fin 9 → ℝ} (hγ0 : γ 0 ≠ 0)
    (ubar : Fin 9 → ℝ) (p : ℝ × ℝ) :
    γ 0 * wenoZQCentralPoly xi yj dx dy γ ubar p +
        ∑ k : Fin 8, γ k.succ * wenoZQDirPoly xi yj dx dy ubar k p =
      wenoZQOptPoly xi yj dx dy ubar p := by
  have hcomb := congr_fun (cweno_optimal_combination hγ0
    (wenoZQOptPoly xi yj dx dy ubar) (wenoZQDirPoly xi yj dx dy ubar)) p
  rw [Fin.sum_univ_succ] at hcomb
  simpa only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cwenoStencils_zero, cwenoStencils_succ, ← wenoZQCentralPoly_def] using hcomb

end Step3LinearWeights

/-! ### 6. Step 4: Jiang–Shu Smoothness Indicators and Exact 2D Lebesgue Evaluation -/

section Step4SmoothnessIndicators

/-- Scaled two-dimensional Jiang–Shu smoothness indicator functional of derivative order `r` over
`eulerianCellCenterRect xi yj dx dy`. -/
noncomputable def wenoZQSmoothnessIntegral (xi yj dx dy : ℝ) (r : ℕ) (f : ℝ × ℝ → ℝ) : ℝ :=
  (dx * dy)⁻¹ *
    ∑ l ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
        (fun l ↦ 1 ≤ l.1 + l.2 ∧ l.1 + l.2 ≤ r),
      ∫ p in eulerianCellCenterRect xi yj dx dy,
        (dx ^ l.1 * dy ^ l.2 * partialDeriv2D l.1 l.2 f p) ^ 2

/-- Closed-form quadratic smoothness indicator
`a 1 ^ 2 + a 2 ^ 2 + (13 / 3) * a 3 ^ 2 + (7 / 6) * a 4 ^ 2 + (13 / 3) * a 5 ^ 2`. -/
noncomputable def wenoZQPolyBeta (a : Fin 6 → ℝ) : ℝ :=
  a 1 ^ 2 + a 2 ^ 2 + 13 / 3 * a 3 ^ 2 + 7 / 6 * a 4 ^ 2 + 13 / 3 * a 5 ^ 2

/-- Closed-form smoothness indicator `β₀` of `q_0`. -/
noncomputable def wenoZQBeta0 (ubar : Fin 9 → ℝ) : ℝ := wenoZQPolyBeta (wenoZQOptCoeffs ubar)

/-- Closed-form smoothness indicator `β_{k+1} = (a_1^{q_k})^2 + (a_2^{q_k})^2`. -/
noncomputable def wenoZQBetaDir (ubar : Fin 9 → ℝ) (k : Fin 8) : ℝ :=
  (wenoZQDirCoeffs ubar k 1) ^ 2 + (wenoZQDirCoeffs ubar k 2) ^ 2

/-- Assembled 9-component smoothness indicator vector `(β₀, β₁, …, β₈) : Fin 9 → ℝ`. -/
noncomputable def wenoZQBeta (ubar : Fin 9 → ℝ) : Fin 9 → ℝ :=
  Fin.cases (wenoZQBeta0 ubar) (wenoZQBetaDir ubar)

theorem wenoZQSmoothnessIntegral_def (xi yj dx dy : ℝ) (r : ℕ) (f : ℝ × ℝ → ℝ) :
    wenoZQSmoothnessIntegral xi yj dx dy r f = (dx * dy)⁻¹ *
      ∑ l ∈ (Finset.range (r + 1) ×ˢ Finset.range (r + 1)).filter
          (fun l ↦ 1 ≤ l.1 + l.2 ∧ l.1 + l.2 ≤ r),
        ∫ p in eulerianCellCenterRect xi yj dx dy,
          (dx ^ l.1 * dy ^ l.2 * partialDeriv2D l.1 l.2 f p) ^ 2 := rfl
theorem wenoZQPolyBeta_def (a : Fin 6 → ℝ) : wenoZQPolyBeta a =
    a 1 ^ 2 + a 2 ^ 2 + 13 / 3 * a 3 ^ 2 + 7 / 6 * a 4 ^ 2 + 13 / 3 * a 5 ^ 2 := rfl
theorem wenoZQBeta0_def (ubar : Fin 9 → ℝ) :
    wenoZQBeta0 ubar = wenoZQPolyBeta (wenoZQOptCoeffs ubar) := rfl
theorem wenoZQBetaDir_def (ubar : Fin 9 → ℝ) (k : Fin 8) : wenoZQBetaDir ubar k =
    (wenoZQDirCoeffs ubar k 1) ^ 2 + (wenoZQDirCoeffs ubar k 2) ^ 2 := rfl
theorem wenoZQBeta_def (ubar : Fin 9 → ℝ) :
    wenoZQBeta ubar = Fin.cases (wenoZQBeta0 ubar) (wenoZQBetaDir ubar) := rfl

@[simp, grind =] theorem wenoZQBeta_zero (ubar : Fin 9 → ℝ) :
    wenoZQBeta ubar 0 = wenoZQBeta0 ubar := rfl
@[simp, grind =] theorem wenoZQBeta_succ (ubar : Fin 9 → ℝ) (k : Fin 8) :
    wenoZQBeta ubar k.succ = wenoZQBetaDir ubar k := rfl
theorem wenoZQPolyBeta_nonneg (a : Fin 6 → ℝ) : 0 ≤ wenoZQPolyBeta a := by
  rw [wenoZQPolyBeta_def]; positivity
theorem wenoZQBeta0_nonneg (ubar : Fin 9 → ℝ) : 0 ≤ wenoZQBeta0 ubar := wenoZQPolyBeta_nonneg _
theorem wenoZQBetaDir_nonneg (ubar : Fin 9 → ℝ) (k : Fin 8) : 0 ≤ wenoZQBetaDir ubar k := by
  rw [wenoZQBetaDir_def]; positivity

/-- Every component of `wenoZQBeta ubar` is nonnegative. -/
theorem wenoZQBeta_nonneg (ubar : Fin 9 → ℝ) (k : Fin 9) : 0 ≤ wenoZQBeta ubar k :=
  Fin.cases (wenoZQBeta0_nonneg ubar) (wenoZQBetaDir_nonneg ubar) k

@[simp] theorem wenoZQBeta0_const (c : ℝ) : wenoZQBeta0 (fun _ ↦ c) = 0 := by
  simp only [wenoZQBeta0_def, wenoZQPolyBeta_def, wenoZQOptCoeffs_one_idx,
    wenoZQOptCoeffs_two_idx, wenoZQOptCoeffs_three_idx, wenoZQOptCoeffs_four_idx,
    wenoZQOptCoeffs_five_idx]; ring
@[simp] theorem wenoZQBetaDir_const (c : ℝ) (k : Fin 8) : wenoZQBetaDir (fun _ ↦ c) k = 0 := by
  fin_cases k <;> simp [wenoZQBetaDir_def, wenoZQDirCoeffs]
@[simp] theorem wenoZQBeta_const (c : ℝ) (k : Fin 9) : wenoZQBeta (fun _ ↦ c) k = 0 := by
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp

private lemma integral_rect_affine_sq (xi yj : ℝ) {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (c₀ c₁ c₂ : ℝ) :
    ∫ p in eulerianCellCenterRect xi yj dx dy,
        (c₀ + c₁ * ((p.1 - xi) / dx) + c₂ * ((p.2 - yj) / dy)) ^ 2 =
      dx * dy * (c₀ ^ 2 + (c₁ ^ 2 + c₂ ^ 2) / 12) := by
  let a : Fin 6 → ℝ :=
    ![c₀ ^ 2 + (c₁ ^ 2 + c₂ ^ 2) / 12, 2 * c₀ * c₁, 2 * c₀ * c₂, c₁ ^ 2, 2 * c₁ * c₂, c₂ ^ 2]
  have hrew : (fun p : ℝ × ℝ ↦ (c₀ + c₁ * ((p.1 - xi) / dx) + c₂ * ((p.2 - yj) / dy)) ^ 2) =
      wenoZQPolyEval xi yj dx dy a := by
    ext p; simp only [a, wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have havg := rectCellAvg_wenoZQPolyEval_center xi yj hdx hdy a
  rw [rectCellAvg_def] at havg
  rw [hrew, show ∫ p in eulerianCellCenterRect xi yj dx dy, wenoZQPolyEval xi yj dx dy a p =
    dx * dy * ((dx * dy)⁻¹ * ∫ p in eulerianCellCenterRect xi yj dx dy,
      wenoZQPolyEval xi yj dx dy a p) by field_simp [ne_of_gt hdx, ne_of_gt hdy], havg]
  rfl

/-- Exact 2D Lebesgue derivation of the quadratic smoothness indicator formula. -/
theorem wenoZQSmoothnessIntegral_polyEval_two (xi yj : ℝ) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (a : Fin 6 → ℝ) :
    wenoZQSmoothnessIntegral xi yj dx dy 2 (wenoZQPolyEval xi yj dx dy a) = wenoZQPolyBeta a := by
  have hset : ((Finset.range 3 ×ˢ Finset.range 3).filter
      (fun l : ℕ × ℕ ↦ 1 ≤ l.1 + l.2 ∧ l.1 + l.2 ≤ 2)) =
      {(1, 0), (0, 1), (2, 0), (1, 1), (0, 2)} := by decide
  rw [wenoZQSmoothnessIntegral_def, hset]
  simp only [Finset.sum_insert (by decide : ((1 : ℕ), 0) ∉ {(0, 1), (2, 0), (1, 1), (0, 2)}),
    Finset.sum_insert (by decide : ((0 : ℕ), 1) ∉ {(2, 0), (1, 1), (0, 2)}),
    Finset.sum_insert (by decide : ((2 : ℕ), 0) ∉ {(1, 1), (0, 2)}),
    Finset.sum_insert (by decide : ((1 : ℕ), 1) ∉ ({(0, 2)} : Finset (ℕ × ℕ))),
    Finset.sum_singleton]
  have hdx0 := ne_of_gt hdx; have hdy0 := ne_of_gt hdy
  have h10 : (fun p : ℝ × ℝ ↦
      (dx ^ 1 * dy ^ 0 * partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy a) p) ^ 2) =
      fun p ↦ (a 1 + 2 * a 3 * ((p.1 - xi) / dx) + a 4 * ((p.2 - yj) / dy)) ^ 2 := by
    ext p; rw [partialDeriv2D_one_zero_polyEval xi yj dy hdx0]; field_simp [hdx0]
  have h01 : (fun p : ℝ × ℝ ↦
      (dx ^ 0 * dy ^ 1 * partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy a) p) ^ 2) =
      fun p ↦ (a 2 + a 4 * ((p.1 - xi) / dx) + 2 * a 5 * ((p.2 - yj) / dy)) ^ 2 := by
    ext p; rw [partialDeriv2D_zero_one_polyEval xi yj dx hdy0]; field_simp [hdy0]
  have h20 : (fun p : ℝ × ℝ ↦
      (dx ^ 2 * dy ^ 0 * partialDeriv2D 2 0 (wenoZQPolyEval xi yj dx dy a) p) ^ 2) =
      fun p ↦ (2 * a 3 + 0 * ((p.1 - xi) / dx) + 0 * ((p.2 - yj) / dy)) ^ 2 := by
    ext p; rw [partialDeriv2D_two_zero_polyEval xi yj dy hdx0]; field_simp [hdx0]; ring
  have h11 : (fun p : ℝ × ℝ ↦
      (dx ^ 1 * dy ^ 1 * partialDeriv2D 1 1 (wenoZQPolyEval xi yj dx dy a) p) ^ 2) =
      fun p ↦ (a 4 + 0 * ((p.1 - xi) / dx) + 0 * ((p.2 - yj) / dy)) ^ 2 := by
    ext p; rw [partialDeriv2D_one_one_polyEval xi yj hdx0 hdy0]; field_simp [hdx0, hdy0]; ring
  have h02 : (fun p : ℝ × ℝ ↦
      (dx ^ 0 * dy ^ 2 * partialDeriv2D 0 2 (wenoZQPolyEval xi yj dx dy a) p) ^ 2) =
      fun p ↦ (2 * a 5 + 0 * ((p.1 - xi) / dx) + 0 * ((p.2 - yj) / dy)) ^ 2 := by
    ext p; rw [partialDeriv2D_zero_two_polyEval xi yj dx hdy0]; field_simp [hdy0]; ring
  rw [h10, h01, h20, h11, h02, integral_rect_affine_sq xi yj hdx hdy,
    integral_rect_affine_sq xi yj hdx hdy, integral_rect_affine_sq xi yj hdx hdy,
    integral_rect_affine_sq xi yj hdx hdy, integral_rect_affine_sq xi yj hdx hdy,
    wenoZQPolyBeta_def]
  field_simp [hdx0, hdy0]; ring

/-- Exact 2D Lebesgue derivation of the first-order smoothness indicator on affine polynomials. -/
theorem wenoZQSmoothnessIntegral_polyEval_one_of_linear (xi yj : ℝ) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) {a : Fin 6 → ℝ} (ha : IsWenoZQLinearCoeffs a) :
    wenoZQSmoothnessIntegral xi yj dx dy 1 (wenoZQPolyEval xi yj dx dy a) =
      a 1 ^ 2 + a 2 ^ 2 := by
  obtain ⟨ha3, ha4, ha5⟩ := ha
  have hset : ((Finset.range 2 ×ˢ Finset.range 2).filter
      (fun l : ℕ × ℕ ↦ 1 ≤ l.1 + l.2 ∧ l.1 + l.2 ≤ 1)) = {(1, 0), (0, 1)} := by decide
  rw [wenoZQSmoothnessIntegral_def, hset, Finset.sum_pair (by decide : ((1 : ℕ), 0) ≠ (0, 1))]
  have hdx0 := ne_of_gt hdx; have hdy0 := ne_of_gt hdy
  have h10 : (fun p : ℝ × ℝ ↦
      (dx ^ 1 * dy ^ 0 * partialDeriv2D 1 0 (wenoZQPolyEval xi yj dx dy a) p) ^ 2) =
      fun p ↦ (a 1 + 0 * ((p.1 - xi) / dx) + 0 * ((p.2 - yj) / dy)) ^ 2 := by
    ext p; rw [partialDeriv2D_one_zero_polyEval xi yj dy hdx0, ha3, ha4]; field_simp [hdx0]; ring
  have h01 : (fun p : ℝ × ℝ ↦
      (dx ^ 0 * dy ^ 1 * partialDeriv2D 0 1 (wenoZQPolyEval xi yj dx dy a) p) ^ 2) =
      fun p ↦ (a 2 + 0 * ((p.1 - xi) / dx) + 0 * ((p.2 - yj) / dy)) ^ 2 := by
    ext p; rw [partialDeriv2D_zero_one_polyEval xi yj dx hdy0, ha4, ha5]; field_simp [hdy0]; ring
  rw [h10, h01, integral_rect_affine_sq xi yj hdx hdy, integral_rect_affine_sq xi yj hdx hdy]
  field_simp [hdx0, hdy0]; ring

/-- The 2D Lebesgue Jiang–Shu smoothness integral of `q_0` equals `wenoZQBeta0 ubar`. -/
theorem wenoZQSmoothnessIntegral_optPoly (xi yj : ℝ) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (ubar : Fin 9 → ℝ) :
    wenoZQSmoothnessIntegral xi yj dx dy 2 (wenoZQOptPoly xi yj dx dy ubar) = wenoZQBeta0 ubar :=
  wenoZQSmoothnessIntegral_polyEval_two xi yj hdx hdy (wenoZQOptCoeffs ubar)

/-- The 2D Lebesgue Jiang–Shu smoothness integral of `q_k` equals `wenoZQBetaDir ubar k`. -/
theorem wenoZQSmoothnessIntegral_dirPoly (xi yj : ℝ) {dx dy : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (ubar : Fin 9 → ℝ) (k : Fin 8) :
    wenoZQSmoothnessIntegral xi yj dx dy 1 (wenoZQDirPoly xi yj dx dy ubar k) =
      wenoZQBetaDir ubar k :=
  wenoZQSmoothnessIntegral_polyEval_one_of_linear xi yj hdx hdy
    (isWenoZQLinearCoeffs_dirCoeffs ubar k)

end Step4SmoothnessIndicators

/-! ### 7. Steps 5–6: WENO-Z Nonlinear Weights, Final Reconstruction, and Conservation -/

section Steps5And6Reconstruction

/-- Global WENO-ZQ smoothness difference parameter
$\tau = \frac{1}{8} \sum_{k=1}^8 |\beta_0 - \beta_k|$. -/
noncomputable def wenoZQTau (ubar : Fin 9 → ℝ) : ℝ :=
  (∑ k : Fin 8, |wenoZQBeta0 ubar - wenoZQBetaDir ubar k|) / 8

/-- Normalized WENO-ZQ nonlinear weight `ω_k` using `τ ^ (5 / 4)` in the WENO-Z weight formula. -/
noncomputable def wenoZQWeight (ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) (k : Fin 9) : ℝ :=
  wenoZWeight ε (wenoZQTau ubar ^ ((5 : ℝ) / 4)) γ (wenoZQBeta ubar) k

/-- Basis coefficients of the nonlinear WENO-ZQ reconstruction polynomial `u_{i,j}^{\mathrm{WENO}}`
in the local scaled orthogonal $P^2$ basis. -/
noncomputable def wenoZQReconCoeffs (ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) : Fin 6 → ℝ :=
  cwenoRecon ε (wenoZQTau ubar ^ ((5 : ℝ) / 4)) γ (wenoZQBeta ubar)
    (wenoZQOptCoeffs ubar) (wenoZQDirCoeffs ubar)

/-- Final WENO-ZQ reconstruction polynomial $u_{i,j}^{\mathrm{WENO}}(x, y)$ on cell $I_{i,j}$. -/
noncomputable def wenoZQReconPoly (xi yj dx dy ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    ℝ × ℝ → ℝ :=
  cwenoRecon ε (wenoZQTau ubar ^ ((5 : ℝ) / 4)) γ (wenoZQBeta ubar)
    (wenoZQOptPoly xi yj dx dy ubar) (wenoZQDirPoly xi yj dx dy ubar)

theorem wenoZQTau_def (ubar : Fin 9 → ℝ) :
    wenoZQTau ubar = (∑ k : Fin 8, |wenoZQBeta0 ubar - wenoZQBetaDir ubar k|) / 8 := rfl
theorem wenoZQWeight_def (ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) (k : Fin 9) :
    wenoZQWeight ε γ ubar k =
      wenoZWeight ε (wenoZQTau ubar ^ ((5 : ℝ) / 4)) γ (wenoZQBeta ubar) k := rfl
theorem wenoZQReconCoeffs_def (ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    wenoZQReconCoeffs ε γ ubar = cwenoRecon ε (wenoZQTau ubar ^ ((5 : ℝ) / 4)) γ
      (wenoZQBeta ubar) (wenoZQOptCoeffs ubar) (wenoZQDirCoeffs ubar) := rfl
theorem wenoZQReconPoly_def (xi yj dx dy ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    wenoZQReconPoly xi yj dx dy ε γ ubar = cwenoRecon ε (wenoZQTau ubar ^ ((5 : ℝ) / 4)) γ
      (wenoZQBeta ubar) (wenoZQOptPoly xi yj dx dy ubar) (wenoZQDirPoly xi yj dx dy ubar) := rfl

theorem wenoZQTau_nonneg (ubar : Fin 9 → ℝ) : 0 ≤ wenoZQTau ubar := by
  rw [wenoZQTau_def]; exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by norm_num)
theorem wenoZQTau_rpow_nonneg (ubar : Fin 9 → ℝ) : 0 ≤ wenoZQTau ubar ^ ((5 : ℝ) / 4) :=
  Real.rpow_nonneg (wenoZQTau_nonneg ubar) _
@[simp] theorem wenoZQTau_const (c : ℝ) : wenoZQTau (fun _ ↦ c) = 0 := by simp [wenoZQTau_def]

/-- Positivity of every normalized WENO-ZQ nonlinear weight `wenoZQWeight`. -/
theorem wenoZQWeight_pos {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l)
    (ubar : Fin 9 → ℝ) {k : Fin 9} (hγk : 0 < γ k) : 0 < wenoZQWeight ε γ ubar k :=
  wenoZWeight_pos hγ hγk (wenoZQTau_rpow_nonneg ubar) hε (wenoZQBeta_nonneg ubar)

/-- Nonnegativity of every normalized WENO-ZQ nonlinear weight `wenoZQWeight`. -/
theorem wenoZQWeight_nonneg {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l)
    (hsum : 0 < ∑ l : Fin 9, γ l) (ubar : Fin 9 → ℝ) (k : Fin 9) :
    0 ≤ wenoZQWeight ε γ ubar k :=
  wenoZWeight_nonneg hγ hsum (wenoZQTau_rpow_nonneg ubar) hε (wenoZQBeta_nonneg ubar) k

/-- Upper bound `wenoZQWeight ≤ 1`. -/
theorem wenoZQWeight_le_one {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l)
    (hsum : 0 < ∑ l : Fin 9, γ l) (ubar : Fin 9 → ℝ) (k : Fin 9) :
    wenoZQWeight ε γ ubar k ≤ 1 :=
  wenoZWeight_le_one hγ hsum (wenoZQTau_rpow_nonneg ubar) hε (wenoZQBeta_nonneg ubar) k

/-- Partition of unity `∑ k, wenoZQWeight ε γ ubar k = 1`. -/
theorem sum_wenoZQWeight_eq_one {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l)
    (hsum : 0 < ∑ l : Fin 9, γ l) (ubar : Fin 9 → ℝ) :
    ∑ k : Fin 9, wenoZQWeight ε γ ubar k = 1 :=
  sum_wenoZWeight_eq_one hγ hsum (wenoZQTau_rpow_nonneg ubar) hε (wenoZQBeta_nonneg ubar)

/-- `wenoZQReconPoly` lies in $P^2(I_{i,j})$, coinciding identically with `wenoZQPolyEval`
applied to the blended coefficient vector `wenoZQReconCoeffs ε γ ubar`. -/
theorem wenoZQReconPoly_eq_polyEval (xi yj dx dy ε : ℝ) (γ : Fin 9 → ℝ) (ubar : Fin 9 → ℝ) :
    wenoZQReconPoly xi yj dx dy ε γ ubar =
      wenoZQPolyEval xi yj dx dy (wenoZQReconCoeffs ε γ ubar) := by
  ext p
  rw [wenoZQReconPoly_def, wenoZQReconCoeffs_def, cwenoRecon_def, cwenoRecon_def,
    wenoZBlend_def, wenoZBlend_def]
  have hstencils : ∀ k : Fin 9,
      cwenoStencils γ (wenoZQOptPoly xi yj dx dy ubar) (wenoZQDirPoly xi yj dx dy ubar) k p =
      wenoZQPolyEval xi yj dx dy
        (cwenoStencils γ (wenoZQOptCoeffs ubar) (wenoZQDirCoeffs ubar) k) p := by
    intro k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp only [cwenoStencils_zero, ← wenoZQCentralPoly_def, ← wenoZQCentralCoeffs_def,
        wenoZQCentralPoly_eq_polyEval]
    · simp only [cwenoStencils_succ, wenoZQDirPoly_def]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hstencils,
    wenoZQPolyEval_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Exact cell-average conservation of `wenoZQReconPoly` on the central cell `I_{i,j}`:
`(dx * dy)⁻¹ ∫_{I_{i,j}} u_{i,j}^{WENO} = ubar 4`. -/
theorem rectCellAvg_wenoZQReconPoly_center (xi yj : ℝ) {dx dy ε : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1)
    (hγ0 : γ 0 ≠ 0) (ubar : Fin 9 → ℝ) :
    rectCellAvg xi yj dx dy (wenoZQReconPoly xi yj dx dy ε γ ubar) = ubar 4 := by
  let a := wenoZQReconCoeffs ε γ ubar
  have ha0 : a 0 = ubar 4 := by
    let L : (Fin 6 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
    exact cwenoRecon_map_linear L hγ hsum hγ0 (wenoZQTau_rpow_nonneg ubar) hε
      (wenoZQBeta_nonneg ubar) rfl (fun k ↦ wenoZQDirCoeffs_zero_idx ubar k)
  rw [wenoZQReconPoly_eq_polyEval, rectCellAvg_wenoZQPolyEval_center xi yj hdx hdy]; exact ha0

/-- Exact Lebesgue mass conservation `∫_{I_{i,j}} u_{i,j}^{WENO} = dx * dy * ubar 4`. -/
theorem integral_wenoZQReconPoly_center (xi yj : ℝ) {dx dy ε : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1)
    (hγ0 : γ 0 ≠ 0) (ubar : Fin 9 → ℝ) :
    ∫ p in eulerianCellCenterRect xi yj dx dy, wenoZQReconPoly xi yj dx dy ε γ ubar p =
      dx * dy * ubar 4 := by
  have havg := rectCellAvg_wenoZQReconPoly_center xi yj hdx hdy hε hγ hsum hγ0 ubar
  rw [rectCellAvg_def] at havg
  have hvol : dx * dy ≠ 0 := mul_ne_zero (ne_of_gt hdx) (ne_of_gt hdy)
  calc
    ∫ p in eulerianCellCenterRect xi yj dx dy, wenoZQReconPoly xi yj dx dy ε γ ubar p
      = dx * dy * ((dx * dy)⁻¹ * ∫ p in eulerianCellCenterRect xi yj dx dy,
          wenoZQReconPoly xi yj dx dy ε γ ubar p) := by field_simp [hvol]
    _ = dx * dy * ubar 4 := by rw [havg]

/-- Constant state exactness of `wenoZQReconPoly` on constant stencil averages. -/
theorem wenoZQReconPoly_const (xi yj dx dy : ℝ) {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : γ 0 ≠ 0) (c : ℝ) (p : ℝ × ℝ) :
    wenoZQReconPoly xi yj dx dy ε γ (fun _ ↦ c) p = c := by
  have hopt : wenoZQOptPoly xi yj dx dy (fun _ ↦ c) = fun _ ↦ c := by
    ext q
    simp only [wenoZQOptPoly_def, wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis,
      wenoZQOptCoeffs_zero_idx, wenoZQOptCoeffs_one_idx, wenoZQOptCoeffs_two_idx,
      wenoZQOptCoeffs_three_idx, wenoZQOptCoeffs_four_idx, wenoZQOptCoeffs_five_idx]; ring
  have hdir : ∀ k : Fin 8, wenoZQDirPoly xi yj dx dy (fun _ ↦ c) k = fun _ ↦ c := by
    intro k; ext q
    fin_cases k <;> simp [wenoZQDirPoly_def, wenoZQPolyEval_def, Fin.sum_univ_six, wenoZQBasis,
      wenoZQDirCoeffs]
  rw [wenoZQReconPoly_def, hopt, show wenoZQDirPoly xi yj dx dy (fun _ ↦ c) = fun _ _ ↦ c from
    funext hdir]
  exact congr_fun (cwenoRecon_const hγ hsum hγ0 (wenoZQTau_rpow_nonneg _) hε
    (wenoZQBeta_nonneg _) (fun _ ↦ c)) p

/-- Exact affine reproduction of `wenoZQReconPoly` on any bivariate affine function
`P(x, y) = c₀ + c₁ x + c₂ y`. -/
theorem wenoZQReconPoly_reproduces_affine (xi yj : ℝ) {dx dy ε : ℝ} (hdx : 0 < dx)
    (hdy : 0 < dy) (hε : 0 < ε) {γ : Fin 9 → ℝ} (hγ : ∀ l, 0 ≤ γ l)
    (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : γ 0 ≠ 0) (c₀ c₁ c₂ : ℝ) (p : ℝ × ℝ) :
    let P : ℝ × ℝ → ℝ := fun q ↦ c₀ + c₁ * q.1 + c₂ * q.2
    wenoZQReconPoly xi yj dx dy ε γ (wenoZQStencilAvg xi yj dx dy P) p = P p := by
  intro P
  have hopt : wenoZQOptPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy P) = P := by
    ext q; simpa only [P, zero_mul, add_zero] using
      wenoZQOptPoly_reproduces_quadratic xi yj hdx hdy c₀ c₁ c₂ 0 0 0 q
  have hdir : ∀ k : Fin 8, wenoZQDirPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy P) k = P := by
    intro k; ext q; exact wenoZQDirPoly_reproduces_affine xi yj hdx hdy c₀ c₁ c₂ k q
  rw [wenoZQReconPoly_def, hopt,
    show wenoZQDirPoly xi yj dx dy (wenoZQStencilAvg xi yj dx dy P) = fun _ ↦ P from funext hdir]
  exact congr_fun (cwenoRecon_const hγ hsum hγ0 (wenoZQTau_rpow_nonneg _) hε
    (wenoZQBeta_nonneg _) P) p

/-- Exact Remark A.1 algebraic decomposition of the WENO-ZQ reconstruction error
`u_{i,j}^{WENO}(p) - u_val`. -/
theorem wenoZQReconPoly_sub_exact (xi yj dx dy : ℝ) {ε : ℝ} (hε : 0 < ε) {γ : Fin 9 → ℝ}
    (hγ : ∀ l, 0 ≤ γ l) (hsum : ∑ l : Fin 9, γ l = 1) (hγ0 : γ 0 ≠ 0)
    (ubar : Fin 9 → ℝ) (u_val : ℝ) (p : ℝ × ℝ) :
    wenoZQReconPoly xi yj dx dy ε γ ubar p - u_val =
      (wenoZQOptPoly xi yj dx dy ubar p - u_val) +
        (wenoZQWeight ε γ ubar 0 - γ 0) *
          ((γ 0)⁻¹ * (wenoZQOptPoly xi yj dx dy ubar p - u_val) -
            ∑ k : Fin 8, (γ k.succ / γ 0) * (wenoZQDirPoly xi yj dx dy ubar k p - u_val)) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
          (wenoZQDirPoly xi yj dx dy ubar k p - u_val) := by
  have hsub := congr_fun (cwenoRecon_sub_pOpt (ε := ε) (τ := wenoZQTau ubar ^ ((5 : ℝ) / 4))
    (lam := γ) (si := wenoZQBeta ubar) hγ0 (wenoZQOptPoly xi yj dx dy ubar)
    (wenoZQDirPoly xi yj dx dy ubar)) p
  have hsum_w : ∑ k : Fin 9, wenoZQWeight ε γ ubar k = 1 :=
    sum_wenoZQWeight_eq_one hε hγ (by linarith) ubar
  have hsum_diff : ∑ k : Fin 9, (wenoZQWeight ε γ ubar k - γ k) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_w, hsum, sub_self]
  have hcent : wenoZQCentralPoly xi yj dx dy γ ubar p =
      (γ 0)⁻¹ * wenoZQOptPoly xi yj dx dy ubar p -
        ∑ k : Fin 8, (γ k.succ / γ 0) * wenoZQDirPoly xi yj dx dy ubar k p := by
    rw [wenoZQCentralPoly_def, cwenoCentral_def]
    simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have htail_g : (γ 0)⁻¹ - ∑ k : Fin 8, γ k.succ / γ 0 = 1 := by
    have hsplit : γ 0 + ∑ k : Fin 8, γ k.succ = 1 := by rw [← Fin.sum_univ_succ, hsum]
    rw [← Finset.sum_div]; field_simp [hγ0]; linarith
  have hsub' : wenoZQReconPoly xi yj dx dy ε γ ubar p - u_val =
      (wenoZQOptPoly xi yj dx dy ubar p - u_val) +
        (wenoZQWeight ε γ ubar 0 - γ 0) * (wenoZQCentralPoly xi yj dx dy γ ubar p - u_val) +
        ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
          (wenoZQDirPoly xi yj dx dy ubar k p - u_val) := by
    have hdiff_recon : wenoZQReconPoly xi yj dx dy ε γ ubar p - wenoZQOptPoly xi yj dx dy ubar p =
          (∑ k : Fin 9, (wenoZWeight ε (wenoZQTau ubar ^ ((5 : ℝ) / 4)) γ (wenoZQBeta ubar) k -
            γ k) • cwenoStencils γ (wenoZQOptPoly xi yj dx dy ubar)
              (wenoZQDirPoly xi yj dx dy ubar) k) p := hsub
    rw [show wenoZQReconPoly xi yj dx dy ε γ ubar p - u_val =
        (wenoZQReconPoly xi yj dx dy ε γ ubar p - wenoZQOptPoly xi yj dx dy ubar p) +
          (wenoZQOptPoly xi yj dx dy ubar p - u_val) by ring, hdiff_recon]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_succ]
    simp only [cwenoStencils_zero, cwenoStencils_succ, ← wenoZQCentralPoly_def, ← wenoZQWeight_def]
    have hdiff_cancel : (wenoZQWeight ε γ ubar 0 - γ 0) * u_val +
          ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * u_val = 0 := by
      rw [← Finset.sum_mul, ← add_mul,
        ← Fin.sum_univ_succ (f := fun k ↦ wenoZQWeight ε γ ubar k - γ k), hsum_diff, zero_mul]
    have hsub_u : ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
            (wenoZQDirPoly xi yj dx dy ubar k p - u_val) =
          ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) *
            wenoZQDirPoly xi yj dx dy ubar k p -
          ∑ k : Fin 8, (wenoZQWeight ε γ ubar k.succ - γ k.succ) * u_val := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsub_u]; linarith [hdiff_cancel]
  rw [hsub', hcent]
  have hs1 : ∑ k : Fin 8, (γ k.succ / γ 0) * (wenoZQDirPoly xi yj dx dy ubar k p - u_val) =
      ∑ k : Fin 8, (γ k.succ / γ 0) * wenoZQDirPoly xi yj dx dy ubar k p -
        (∑ k : Fin 8, γ k.succ / γ 0) * u_val := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hs1]
  have hcent_u :
      (γ 0)⁻¹ * wenoZQOptPoly xi yj dx dy ubar p -
          ∑ k : Fin 8, (γ k.succ / γ 0) * wenoZQDirPoly xi yj dx dy ubar k p - u_val =
        (γ 0)⁻¹ * (wenoZQOptPoly xi yj dx dy ubar p - u_val) -
          (∑ k : Fin 8, (γ k.succ / γ 0) * wenoZQDirPoly xi yj dx dy ubar k p -
            (∑ k : Fin 8, γ k.succ / γ 0) * u_val) := by
    have hmul := congrArg (· * u_val) htail_g
    linarith [show (γ 0)⁻¹ * (wenoZQOptPoly xi yj dx dy ubar p - u_val) =
      (γ 0)⁻¹ * wenoZQOptPoly xi yj dx dy ubar p - (γ 0)⁻¹ * u_val from by ring,
      show ((γ 0)⁻¹ - ∑ k : Fin 8, γ k.succ / γ 0) * u_val =
        (γ 0)⁻¹ * u_val - (∑ k : Fin 8, γ k.succ / γ 0) * u_val from by ring]
  rw [hcent_u]

end Steps5And6Reconstruction

end Papers.arxiv_2406_01479
