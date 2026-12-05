module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rik Hoekstra, Daan Crommelin, Wouter
   Edeling, "Reduced Data-Driven Turbulence Closure for Capturing Long-Term Statistics",
   arXiv:2407.14132, https://arxiv.org/abs/2407.14132, DOI:
   https://doi.org/10.1016/j.compfluid.2024.106469. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2407_14132.BarotropicVorticity

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physics-Based Smagorinsky Eddy-Viscosity Closure

Formalization of the physics-based Smagorinsky eddy-viscosity subgrid-scale (SGS) closure model
from Hoekstra, Crommelin, and Edeling (*Reduced Data-Driven Turbulence Closure for Capturing
Long-Term Statistics*, `main.tex`, Section 4, lines 467–497).

## Main declarations

- `Papers.arxiv_2407_14132.strainRateTensor`,
  `Papers.arxiv_2407_14132.streamStrainRateTensor`,
  `Papers.arxiv_2407_14132.strainRateNormSq`: planar strain-rate tensor, symmetry, trace-free
  streamfunction form, and doubled contraction invariant.
- `Papers.arxiv_2407_14132.smagorinskyConstant`,
  `Papers.arxiv_2407_14132.smagorinskyConstant_pos`,
  `Papers.arxiv_2407_14132.smagorinskyConstant_1_4_pos`,
  `Papers.arxiv_2407_14132.smagEddyViscosityVel`,
  `Papers.arxiv_2407_14132.smagEddyViscosity`: Lilly-Kolmogorov constant and eddy viscosity.
- `Papers.arxiv_2407_14132.curriedTensorDivX`, `Papers.arxiv_2407_14132.curriedTensorDivY`,
  `Papers.arxiv_2407_14132.smagViscousStress`, `Papers.arxiv_2407_14132.smagSubgridTendency`,
  `Papers.arxiv_2407_14132.scalarCurl2D_tensorDiv_const_viscosity`,
  `Papers.arxiv_2407_14132.scalarCurl2D_tensorDiv_smagViscousStress`,
  `Papers.arxiv_2407_14132.scalarCurl2D_tensorDiv_smagViscousStress_vorticity`,
  `Papers.arxiv_2407_14132.isFilteredLesClosureSol_smagorinsky_iff`,
  `Papers.arxiv_2407_14132.scalarCurl2D_tensorDiv_const_viscosity_barotropicForcing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14132

/-! ### Private Calculus Helpers -/

private lemma curriedPartialX_add {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hg : DifferentiableAt ℝ (fun x' ↦ g x' y) x) :
    curriedPartialX (fun x' y' ↦ f x' y' + g x' y') x y =
      curriedPartialX f x y + curriedPartialX g x y := by
  simpa only [curriedPartialX_apply] using deriv_fun_add hf hg

private lemma curriedPartialY_add {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hg : DifferentiableAt ℝ (fun y' ↦ g x y') y) :
    curriedPartialY (fun x' y' ↦ f x' y' + g x' y') x y =
      curriedPartialY f x y + curriedPartialY g x y := by
  simpa only [curriedPartialY_apply] using deriv_fun_add hf hg

private lemma curriedPartialX_sub {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun x' ↦ f x' y) x)
    (hg : DifferentiableAt ℝ (fun x' ↦ g x' y) x) :
    curriedPartialX (fun x' y' ↦ f x' y' - g x' y') x y =
      curriedPartialX f x y - curriedPartialX g x y := by
  simpa only [curriedPartialX_apply] using deriv_fun_sub hf hg

private lemma curriedPartialY_sub {f g : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : DifferentiableAt ℝ (fun y' ↦ f x y') y)
    (hg : DifferentiableAt ℝ (fun y' ↦ g x y') y) :
    curriedPartialY (fun x' y' ↦ f x' y' - g x' y') x y =
      curriedPartialY f x y - curriedPartialY g x y := by
  simpa only [curriedPartialY_apply] using deriv_fun_sub hf hg

private lemma curriedPartialX_div_const (f : ℝ → ℝ → ℝ) (c x y : ℝ) :
    curriedPartialX (fun x' y' ↦ f x' y' / c) x y = curriedPartialX f x y / c := by
  simp only [div_eq_mul_inv, curriedPartialX_apply]; exact deriv_mul_const_field c⁻¹

private lemma curriedPartialY_div_const (f : ℝ → ℝ → ℝ) (c x y : ℝ) :
    curriedPartialY (fun x' y' ↦ f x' y' / c) x y = curriedPartialY f x y / c := by
  simp only [div_eq_mul_inv, curriedPartialY_apply]; exact deriv_mul_const_field c⁻¹

private lemma curriedDiv2D_const_mul (c : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedDiv2D (fun x' y' ↦ c * u x' y') (fun x' y' ↦ c * v x' y') x y =
      c * curriedDiv2D u v x y := by
  simp only [curriedDiv2D_apply, curriedPartialX_const_mul, curriedPartialY_const_mul]; ring

private lemma curriedScalarCurl2D_const_mul (c : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    curriedScalarCurl2D (fun x' y' ↦ c * u x' y') (fun x' y' ↦ c * v x' y') x y =
      c * curriedScalarCurl2D u v x y := by
  simp only [curriedScalarCurl2D_apply, curriedPartialX_const_mul, curriedPartialY_const_mul]
  ring

private lemma curriedScalarCurl2D_sub {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ} {x y : ℝ}
    (hv₁ : DifferentiableAt ℝ (fun x' ↦ v₁ x' y) x)
    (hv₂ : DifferentiableAt ℝ (fun x' ↦ v₂ x' y) x)
    (hu₁ : DifferentiableAt ℝ (fun y' ↦ u₁ x y') y)
    (hu₂ : DifferentiableAt ℝ (fun y' ↦ u₂ x y') y) :
    curriedScalarCurl2D (fun x' y' ↦ u₁ x' y' - u₂ x' y')
      (fun x' y' ↦ v₁ x' y' - v₂ x' y') x y =
      curriedScalarCurl2D u₁ v₁ x y - curriedScalarCurl2D u₂ v₂ x y := by
  rw [curriedScalarCurl2D_apply, curriedScalarCurl2D_apply, curriedScalarCurl2D_apply,
    curriedPartialX_sub hv₁ hv₂, curriedPartialY_sub hu₁ hu₂]; ring

private lemma curriedPartialX_affine (a b c x y : ℝ) :
    curriedPartialX (fun x' y' ↦ a * x' + b * y' + c) x y = a := by
  apply curriedPartialX_eq_of_hasDerivAt
  have h1 : HasDerivAt (fun x' : ℝ ↦ a * x') a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  simpa only [add_zero] using
    (h1.fun_add (hasDerivAt_const x (b * y))).fun_add (hasDerivAt_const x c)

private lemma curriedPartialY_affine (a b c x y : ℝ) :
    curriedPartialY (fun x' y' ↦ a * x' + b * y' + c) x y = b := by
  apply curriedPartialY_eq_of_hasDerivAt
  have h2 : HasDerivAt (fun y' : ℝ ↦ b * y') b y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul b
  simpa only [zero_add, add_zero] using
    ((hasDerivAt_const y (a * x)).fun_add h2).fun_add (hasDerivAt_const y c)

private lemma curriedPartialXX_affine (a b c x y : ℝ) :
    curriedPartialXX (fun x' y' ↦ a * x' + b * y' + c) x y = 0 := by
  rw [← curriedPartialX_curriedPartialX,
    show curriedPartialX (fun x' y' ↦ a * x' + b * y' + c) = fun _ _ ↦ a from
      funext fun x' ↦ funext fun y' ↦ curriedPartialX_affine a b c x' y', curriedPartialX_const]

private lemma curriedPartialYY_affine (a b c x y : ℝ) :
    curriedPartialYY (fun x' y' ↦ a * x' + b * y' + c) x y = 0 := by
  rw [← curriedPartialY_curriedPartialY,
    show curriedPartialY (fun x' y' ↦ a * x' + b * y' + c) = fun _ _ ↦ b from
      funext fun x' ↦ funext fun y' ↦ curriedPartialY_affine a b c x' y', curriedPartialY_const]

private lemma curriedPartialXY_affine (a b c x y : ℝ) :
    curriedPartialXY (fun x' y' ↦ a * x' + b * y' + c) x y = 0 := by
  rw [← curriedPartialX_curriedPartialY,
    show curriedPartialY (fun x' y' ↦ a * x' + b * y' + c) = fun _ _ ↦ b from
      funext fun x' ↦ funext fun y' ↦ curriedPartialY_affine a b c x' y', curriedPartialX_const]

private lemma hasDerivAt_cos_five_mul (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (5 * u)) (-Real.sin (5 * z) * 5) z :=
  (Real.hasDerivAt_cos (5 * z)).comp z
    (by simpa only [mul_one] using (hasDerivAt_id' z).const_mul (5 : ℝ))

private lemma hasDerivAt_sin_five_mul (z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sin (5 * u)) (Real.cos (5 * z) * 5) z :=
  (Real.hasDerivAt_sin (5 * z)).comp z
    (by simpa only [mul_one] using (hasDerivAt_id' z).const_mul (5 : ℝ))

/-! ### Physics-Based Smagorinsky Closure Model -/

section SmagorinskyClosure

/-- Let $u, v : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$. The
planar strain-rate tensor $S_{ij} = \frac{1}{2}(\partial_{x_j} u_i + \partial_{x_i} u_j)$ at
$(x, y)$ is represented as a $2 \times 2$ real matrix. -/
noncomputable def strainRateTensor (u v : ℝ → ℝ → ℝ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => curriedPartialX u x y
    | 0, 1 => (curriedPartialY u x y + curriedPartialX v x y) / 2
    | 1, 0 => (curriedPartialX v x y + curriedPartialY u x y) / 2
    | 1, 1 => curriedPartialY v x y

lemma strainRateTensor_def (u v : ℝ → ℝ → ℝ) :
    strainRateTensor u v = fun x y ↦ Matrix.of fun i j ↦ match i, j with
      | 0, 0 => curriedPartialX u x y
      | 0, 1 => (curriedPartialY u x y + curriedPartialX v x y) / 2
      | 1, 0 => (curriedPartialX v x y + curriedPartialY u x y) / 2
      | 1, 1 => curriedPartialY v x y := by rfl

@[simp, grind =]
lemma strainRateTensor_apply_00 (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    strainRateTensor u v x y 0 0 = curriedPartialX u x y := by rfl

@[simp, grind =]
lemma strainRateTensor_apply_01 (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    strainRateTensor u v x y 0 1 = (curriedPartialY u x y + curriedPartialX v x y) / 2 := by rfl

@[simp, grind =]
lemma strainRateTensor_apply_10 (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    strainRateTensor u v x y 1 0 = (curriedPartialX v x y + curriedPartialY u x y) / 2 := by rfl

@[simp, grind =]
lemma strainRateTensor_apply_11 (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    strainRateTensor u v x y 1 1 = curriedPartialY v x y := by rfl

/-- The planar strain-rate tensor $S(x, y)$ is symmetric. -/
theorem strainRateTensor_isSymm (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    (strainRateTensor u v x y).IsSymm := by
  rw [Matrix.IsSymm.ext_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

/-- The trace of the strain-rate tensor equals $\partial_x u + \partial_y v$. -/
theorem strainRateTensor_trace (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    Matrix.trace (strainRateTensor u v x y) = curriedDiv2D u v x y := by
  simp [Matrix.trace, Fin.sum_univ_two, curriedDiv2D_apply]

/-- The coarse strain-rate tensor associated with $(-\partial_y \psi, \partial_x \psi)$ is
$\bar{S}(\psi) = S(-\partial_y \psi, \partial_x \psi)$. -/
noncomputable def streamStrainRateTensor (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  strainRateTensor (barotropicVelU ψ) (barotropicVelV ψ) x y

lemma streamStrainRateTensor_def (ψ : ℝ → ℝ → ℝ) :
    streamStrainRateTensor ψ = fun x y ↦
      strainRateTensor (barotropicVelU ψ) (barotropicVelV ψ) x y := by rfl

@[grind =]
lemma streamStrainRateTensor_apply (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamStrainRateTensor ψ x y =
      strainRateTensor (barotropicVelU ψ) (barotropicVelV ψ) x y := by rfl

/-- The $(1, 1)$-entry of $\bar{S}(\psi)$ is $-\partial_{xy} \psi(x, y)$. -/
@[simp, grind =]
theorem streamStrainRateTensor_00 (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamStrainRateTensor ψ x y 0 0 = -curriedPartialXY ψ x y := by
  rw [streamStrainRateTensor_apply, strainRateTensor_apply_00, barotropicVelU_def,
    curriedPartialX_neg, curriedPartialX_curriedPartialY]

/-- The $(2, 2)$-entry of $\bar{S}(\psi)$ is $\partial_{yx} \psi(x, y)$. -/
@[simp, grind =]
theorem streamStrainRateTensor_11 (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamStrainRateTensor ψ x y 1 1 = curriedPartialYX ψ x y := by
  rw [streamStrainRateTensor_apply, strainRateTensor_apply_11, barotropicVelV_def,
    curriedPartialY_curriedPartialX]

/-- When $\partial_{xy} \psi = \partial_{yx} \psi$, $\bar{S}_{22} = \partial_{xy} \psi$. -/
theorem streamStrainRateTensor_11_of_comm (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    streamStrainRateTensor ψ x y 1 1 = curriedPartialXY ψ x y := by
  rw [streamStrainRateTensor_11, ← hcomm]

/-- The $(1, 2)$-entry of $\bar{S}(\psi)$ is
$\frac{1}{2}(\partial_{xx}\psi - \partial_{yy}\psi)$. -/
@[simp, grind =]
theorem streamStrainRateTensor_01 (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamStrainRateTensor ψ x y 0 1 = (curriedPartialXX ψ x y - curriedPartialYY ψ x y) / 2 := by
  rw [streamStrainRateTensor_apply, strainRateTensor_apply_01, barotropicVelU_def,
    barotropicVelV_def, curriedPartialY_neg, curriedPartialY_curriedPartialY,
    curriedPartialX_curriedPartialX]; ring

/-- The $(2, 1)$-entry of $\bar{S}(\psi)$ is
$\frac{1}{2}(\partial_{xx}\psi - \partial_{yy}\psi)$. -/
@[simp, grind =]
theorem streamStrainRateTensor_10 (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    streamStrainRateTensor ψ x y 1 0 = (curriedPartialXX ψ x y - curriedPartialYY ψ x y) / 2 := by
  rw [streamStrainRateTensor_apply, strainRateTensor_apply_10, barotropicVelU_def,
    barotropicVelV_def, curriedPartialY_neg, curriedPartialY_curriedPartialY,
    curriedPartialX_curriedPartialX]; ring

/-- When $\partial_{xy} \psi = \partial_{yx} \psi$, $\mathrm{tr}(\bar{S}(\psi)(x, y)) = 0$. -/
theorem streamStrainRateTensor_trace_eq_zero_of_comm (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    Matrix.trace (streamStrainRateTensor ψ x y) = 0 := by
  rw [streamStrainRateTensor_apply, strainRateTensor_trace,
    div2D_barotropicVel_eq_zero_of_comm ψ x y hcomm]

/-- When $\partial_{xy} \psi = \partial_{yx} \psi$, $\bar{S}_{11} + \bar{S}_{22} = 0$. -/
theorem streamStrainRateTensor_00_add_11_eq_zero_of_comm (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    streamStrainRateTensor ψ x y 0 0 + streamStrainRateTensor ψ x y 1 1 = 0 := by
  rw [streamStrainRateTensor_00, streamStrainRateTensor_11_of_comm ψ x y hcomm, neg_add_cancel]

/-- The doubled strain-rate contraction invariant $2 \sum_{i,j} S_{ij}(x, y) S_{ji}(x, y)$. -/
noncomputable def strainRateNormSq (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  2 * ∑ i : Fin 2, ∑ j : Fin 2, strainRateTensor u v x y i j * strainRateTensor u v x y j i

lemma strainRateNormSq_def (u v : ℝ → ℝ → ℝ) : strainRateNormSq u v = fun x y ↦
    2 * ∑ i : Fin 2, ∑ j : Fin 2,
      strainRateTensor u v x y i j * strainRateTensor u v x y j i := by rfl

@[grind =]
lemma strainRateNormSq_apply (u v : ℝ → ℝ → ℝ) (x y : ℝ) : strainRateNormSq u v x y =
    2 * ∑ i : Fin 2, ∑ j : Fin 2,
      strainRateTensor u v x y i j * strainRateTensor u v x y j i := by rfl

/-- The contraction invariant $2 \sum_{i,j} S_{ij} S_{ji}$ equals $2\,\mathrm{tr}(S^2)$. -/
theorem strainRateNormSq_eq_two_mul_trace_sq (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    strainRateNormSq u v x y =
      2 * Matrix.trace (strainRateTensor u v x y * strainRateTensor u v x y) := by
  simp [strainRateNormSq_apply, Matrix.trace, Matrix.mul_apply]

/-- Because $S$ is symmetric, $2 \sum_{i,j} S_{ij} S_{ji} \ge 0$. -/
theorem strainRateNormSq_nonneg (u v : ℝ → ℝ → ℝ) (x y : ℝ) : 0 ≤ strainRateNormSq u v x y := by
  rw [strainRateNormSq_apply]
  have hsym := Matrix.IsSymm.ext_iff.mp (strainRateTensor_isSymm u v x y)
  have hsum : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      strainRateTensor u v x y i j * strainRateTensor u v x y j i :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
      rw [hsym i j]; exact mul_self_nonneg _
  linarith

/-- When $\partial_{xy} \psi = \partial_{yx} \psi$, $2 \sum_{i,j} \bar{S}_{ij} \bar{S}_{ji} =
4(\partial_{xy} \psi)^2 + (\partial_{xx} \psi - \partial_{yy} \psi)^2$. -/
theorem strainRateNormSq_barotropicVel_of_comm (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    strainRateNormSq (barotropicVelU ψ) (barotropicVelV ψ) x y =
      4 * (curriedPartialXY ψ x y) ^ 2 +
        (curriedPartialXX ψ x y - curriedPartialYY ψ x y) ^ 2 := by
  rw [strainRateNormSq_apply]
  simp only [Fin.sum_univ_two, ← streamStrainRateTensor_apply, streamStrainRateTensor_00,
    streamStrainRateTensor_01, streamStrainRateTensor_10,
    streamStrainRateTensor_11_of_comm ψ x y hcomm]
  ring

/-- The isotropic-turbulence Lilly-Smagorinsky constant
$C_s = \frac{1}{\pi}\left(\frac{3 C_k}{2}\right)^{-3/4}$. -/
noncomputable def smagorinskyConstant (Ck : ℝ) : ℝ :=
  (1 / Real.pi) * (3 * Ck / 2) ^ (-(3 : ℝ) / 4)

lemma smagorinskyConstant_def :
    smagorinskyConstant = fun Ck ↦ (1 / Real.pi) * (3 * Ck / 2) ^ (-(3 : ℝ) / 4) := by rfl

@[grind =]
lemma smagorinskyConstant_apply (Ck : ℝ) :
    smagorinskyConstant Ck = (1 / Real.pi) * (3 * Ck / 2) ^ (-(3 : ℝ) / 4) := by rfl

/-- For any Kolmogorov constant $C_k > 0$, $C_s(C_k) > 0$. -/
theorem smagorinskyConstant_pos {Ck : ℝ} (hCk : 0 < Ck) : 0 < smagorinskyConstant Ck := by
  rw [smagorinskyConstant_apply]
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg : 0 < 3 * Ck / 2 := by linarith
  positivity

/-- For $C_k = 1.4$, `smagorinskyConstant 1.4` is strictly positive. -/
theorem smagorinskyConstant_1_4_pos : 0 < smagorinskyConstant 1.4 :=
  smagorinskyConstant_pos (by norm_num)

/-- The velocity-form Smagorinsky eddy viscosity
$\nu_s = (C_s \Delta)^2 (2 \sum_{i,j} \bar{S}_{ij} \bar{S}_{ji})^{1/2}$. -/
noncomputable def smagEddyViscosityVel (Cs Δ : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (Cs * Δ) ^ 2 * Real.sqrt (strainRateNormSq u v x y)

lemma smagEddyViscosityVel_def (Cs Δ : ℝ) (u v : ℝ → ℝ → ℝ) : smagEddyViscosityVel Cs Δ u v =
    fun x y ↦ (Cs * Δ) ^ 2 * Real.sqrt (strainRateNormSq u v x y) := by rfl

@[grind =]
lemma smagEddyViscosityVel_apply (Cs Δ : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagEddyViscosityVel Cs Δ u v x y =
      (Cs * Δ) ^ 2 * Real.sqrt (strainRateNormSq u v x y) := by rfl

/-- The velocity-form Smagorinsky eddy viscosity is nonnegative. -/
theorem smagEddyViscosityVel_nonneg (Cs Δ : ℝ) (u v : ℝ → ℝ → ℝ) (x y : ℝ) :
    0 ≤ smagEddyViscosityVel Cs Δ u v x y := by rw [smagEddyViscosityVel_apply]; positivity

/-- The streamfunction-form Smagorinsky eddy viscosity
$\nu_s(\psi) = (C_s \Delta)^2 \sqrt{4(\partial_{xy} \psi)^2 +
(\partial_{xx} \psi - \partial_{yy} \psi)^2}$. -/
noncomputable def smagEddyViscosity (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (Cs * Δ) ^ 2 * Real.sqrt (4 * (curriedPartialXY ψ x y) ^ 2 +
    (curriedPartialXX ψ x y - curriedPartialYY ψ x y) ^ 2)

lemma smagEddyViscosity_def (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) :
    smagEddyViscosity Cs Δ ψ = fun x y ↦ (Cs * Δ) ^ 2 * Real.sqrt
      (4 * (curriedPartialXY ψ x y) ^ 2 +
        (curriedPartialXX ψ x y - curriedPartialYY ψ x y) ^ 2) := by rfl

@[grind =]
lemma smagEddyViscosity_apply (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagEddyViscosity Cs Δ ψ x y = (Cs * Δ) ^ 2 * Real.sqrt (4 * (curriedPartialXY ψ x y) ^ 2 +
      (curriedPartialXX ψ x y - curriedPartialYY ψ x y) ^ 2) := by rfl

/-- When $\partial_{xy} \psi = \partial_{yx} \psi$, the velocity-form eddy viscosity equals
$\nu_s(\psi)$. -/
theorem smagEddyViscosityVel_barotropicVel_eq_of_comm (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hcomm : curriedPartialXY ψ x y = curriedPartialYX ψ x y) :
    smagEddyViscosityVel Cs Δ (barotropicVelU ψ) (barotropicVelV ψ) x y =
      smagEddyViscosity Cs Δ ψ x y := by
  rw [smagEddyViscosityVel_apply, smagEddyViscosity_apply,
    strainRateNormSq_barotropicVel_of_comm ψ x y hcomm]

/-- The streamfunction-form Smagorinsky eddy viscosity is nonnegative. -/
theorem smagEddyViscosity_nonneg (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    0 ≤ smagEddyViscosity Cs Δ ψ x y := by rw [smagEddyViscosity_apply]; positivity

@[simp]
theorem smagEddyViscosity_zero_left (Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagEddyViscosity 0 Δ ψ x y = 0 := by simp [smagEddyViscosity_apply]

@[simp]
theorem smagEddyViscosity_zero_right (Cs : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagEddyViscosity Cs 0 ψ x y = 0 := by simp [smagEddyViscosity_apply]

/-- Scaling $C_s \mapsto \alpha C_s$ scales `smagEddyViscosity` by $\alpha^2$. -/
theorem smagEddyViscosity_scale_Cs (α Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagEddyViscosity (α * Cs) Δ ψ x y = α ^ 2 * smagEddyViscosity Cs Δ ψ x y := by
  rw [smagEddyViscosity_apply, smagEddyViscosity_apply]; ring

/-- Scaling $\Delta \mapsto \alpha \Delta$ scales `smagEddyViscosity` by $\alpha^2$. -/
theorem smagEddyViscosity_scale_delta (α Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagEddyViscosity Cs (α * Δ) ψ x y = α ^ 2 * smagEddyViscosity Cs Δ ψ x y := by
  rw [smagEddyViscosity_apply, smagEddyViscosity_apply]; ring

/-- Scaling $\psi \mapsto c \psi$ scales `smagEddyViscosity` by $|c|$. -/
theorem smagEddyViscosity_const_mul (c Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagEddyViscosity Cs Δ (fun x' y' ↦ c * ψ x' y') x y =
      |c| * smagEddyViscosity Cs Δ ψ x y := by
  rw [smagEddyViscosity_apply, smagEddyViscosity_apply]
  simp only [curriedPartialXY_const_mul, curriedPartialXX_const_mul, curriedPartialYY_const_mul]
  have hfac : 4 * (c * curriedPartialXY ψ x y) ^ 2 +
      (c * curriedPartialXX ψ x y - c * curriedPartialYY ψ x y) ^ 2 =
      c ^ 2 * (4 * (curriedPartialXY ψ x y) ^ 2 +
        (curriedPartialXX ψ x y - curriedPartialYY ψ x y) ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]; ring

@[simp]
theorem smagEddyViscosity_const (Cs Δ c x y : ℝ) :
    smagEddyViscosity Cs Δ (fun _ _ ↦ c) x y = 0 := by simp [smagEddyViscosity_apply]

/-- The Smagorinsky eddy viscosity vanishes on any affine streamfunction $a x' + b y' + c$. -/
theorem smagEddyViscosity_affine (Cs Δ a b c x y : ℝ) :
    smagEddyViscosity Cs Δ (fun x' y' ↦ a * x' + b * y' + c) x y = 0 := by
  rw [smagEddyViscosity_apply, curriedPartialXY_affine, curriedPartialXX_affine,
    curriedPartialYY_affine]; norm_num

/-- First component of row-wise planar tensor divergence $\nabla \cdot T$:
$\partial_x T_{11} + \partial_y T_{12}$. -/
noncomputable def curriedTensorDivX (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  curriedDiv2D (fun x' y' ↦ T x' y' 0 0) (fun x' y' ↦ T x' y' 0 1) x y

lemma curriedTensorDivX_def (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : curriedTensorDivX T =
    curriedDiv2D (fun x' y' ↦ T x' y' 0 0) (fun x' y' ↦ T x' y' 0 1) := by rfl

@[grind =]
lemma curriedTensorDivX_apply (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    curriedTensorDivX T x y =
      curriedPartialX (fun x' y' ↦ T x' y' 0 0) x y +
        curriedPartialY (fun x' y' ↦ T x' y' 0 1) x y := by rfl

/-- Second component of row-wise planar tensor divergence $\nabla \cdot T$:
$\partial_x T_{21} + \partial_y T_{22}$. -/
noncomputable def curriedTensorDivY (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) : ℝ :=
  curriedDiv2D (fun x' y' ↦ T x' y' 1 0) (fun x' y' ↦ T x' y' 1 1) x y

lemma curriedTensorDivY_def (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) : curriedTensorDivY T =
    curriedDiv2D (fun x' y' ↦ T x' y' 1 0) (fun x' y' ↦ T x' y' 1 1) := by rfl

@[grind =]
lemma curriedTensorDivY_apply (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    curriedTensorDivY T x y =
      curriedPartialX (fun x' y' ↦ T x' y' 1 0) x y +
        curriedPartialY (fun x' y' ↦ T x' y' 1 1) x y := by rfl

@[simp]
theorem curriedTensorDivX_const_smul (c : ℝ) (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    curriedTensorDivX (fun x' y' ↦ c • T x' y') x y = c * curriedTensorDivX T x y := by
  simpa only [curriedTensorDivX_def, Matrix.smul_apply, smul_eq_mul] using
    curriedDiv2D_const_mul c (fun x' y' ↦ T x' y' 0 0) (fun x' y' ↦ T x' y' 0 1) x y

@[simp]
theorem curriedTensorDivY_const_smul (c : ℝ) (T : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    curriedTensorDivY (fun x' y' ↦ c • T x' y') x y = c * curriedTensorDivY T x y := by
  simpa only [curriedTensorDivY_def, Matrix.smul_apply, smul_eq_mul] using
    curriedDiv2D_const_mul c (fun x' y' ↦ T x' y' 1 0) (fun x' y' ↦ T x' y' 1 1) x y

/-- The Smagorinsky viscous stress tensor $2(\nu - \nu_s(x, y))\,\bar{S}(\psi)(x, y)$. -/
noncomputable def smagViscousStress (ν : ℝ) (νs ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * (ν - νs x y)) • streamStrainRateTensor ψ x y

lemma smagViscousStress_def (ν : ℝ) (νs ψ : ℝ → ℝ → ℝ) : smagViscousStress ν νs ψ =
    fun x y ↦ (2 * (ν - νs x y)) • streamStrainRateTensor ψ x y := by rfl

@[grind =]
lemma smagViscousStress_apply (ν : ℝ) (νs ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagViscousStress ν νs ψ x y = (2 * (ν - νs x y)) • streamStrainRateTensor ψ x y := by rfl

/-- The Smagorinsky subgrid-scale vorticity tendency
$\tilde{r}_{\mathrm{Smag}}(\psi) = 2\,\nabla \times [\nabla \cdot (\nu_s(\psi)\,\bar{S}(\psi))]$.
-/
noncomputable def smagSubgridTendency (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  2 * curriedScalarCurl2D
    (curriedTensorDivX (fun x' y' ↦
      smagEddyViscosity Cs Δ ψ x' y' • streamStrainRateTensor ψ x' y'))
    (curriedTensorDivY (fun x' y' ↦
      smagEddyViscosity Cs Δ ψ x' y' • streamStrainRateTensor ψ x' y')) x y

lemma smagSubgridTendency_def (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) :
    smagSubgridTendency Cs Δ ψ = fun x y ↦ 2 * curriedScalarCurl2D
      (curriedTensorDivX (fun x' y' ↦
        smagEddyViscosity Cs Δ ψ x' y' • streamStrainRateTensor ψ x' y'))
      (curriedTensorDivY (fun x' y' ↦
        smagEddyViscosity Cs Δ ψ x' y' • streamStrainRateTensor ψ x' y')) x y := by rfl

@[grind =]
lemma smagSubgridTendency_apply (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagSubgridTendency Cs Δ ψ x y = 2 * curriedScalarCurl2D
      (curriedTensorDivX (fun x' y' ↦
        smagEddyViscosity Cs Δ ψ x' y' • streamStrainRateTensor ψ x' y'))
      (curriedTensorDivY (fun x' y' ↦
        smagEddyViscosity Cs Δ ψ x' y' • streamStrainRateTensor ψ x' y')) x y := by rfl

/-- Moving $2$ inside curl and divergence gives
$\tilde{r}_{\mathrm{Smag}}(\psi) = \nabla \times [\nabla \cdot (2\,\nu_s(\psi)\,\bar{S}(\psi))]$.
-/
theorem smagSubgridTendency_eq_curl_div_two_mul (Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagSubgridTendency Cs Δ ψ x y =
      curriedScalarCurl2D
        (curriedTensorDivX (fun x' y' ↦
          (2 * smagEddyViscosity Cs Δ ψ x' y') • streamStrainRateTensor ψ x' y'))
        (curriedTensorDivY (fun x' y' ↦
          (2 * smagEddyViscosity Cs Δ ψ x' y') • streamStrainRateTensor ψ x' y')) x y := by
  have hsmul : (fun x'' y'' ↦
      (2 * smagEddyViscosity Cs Δ ψ x'' y'') • streamStrainRateTensor ψ x'' y'') = fun x'' y'' ↦
      (2 : ℝ) • (smagEddyViscosity Cs Δ ψ x'' y'' • streamStrainRateTensor ψ x'' y'') := by
    ext x'' y'' i j; simp [mul_assoc]
  have hx : curriedTensorDivX (fun u v ↦
      (2 * smagEddyViscosity Cs Δ ψ u v) • streamStrainRateTensor ψ u v) = fun x' y' ↦
      2 * curriedTensorDivX (fun u v ↦
        smagEddyViscosity Cs Δ ψ u v • streamStrainRateTensor ψ u v) x' y' := by
    rw [hsmul]; ext x' y'; exact curriedTensorDivX_const_smul 2 _ x' y'
  have hy : curriedTensorDivY (fun u v ↦
      (2 * smagEddyViscosity Cs Δ ψ u v) • streamStrainRateTensor ψ u v) = fun x' y' ↦
      2 * curriedTensorDivY (fun u v ↦
        smagEddyViscosity Cs Δ ψ u v • streamStrainRateTensor ψ u v) x' y' := by
    rw [hsmul]; ext x' y'; exact curriedTensorDivY_const_smul 2 _ x' y'
  rw [hx, hy, curriedScalarCurl2D_const_mul, smagSubgridTendency_apply]

private lemma smagSubgridTendency_eq_zero_of_eddyViscosity_eq_zero {Cs Δ : ℝ}
    {ψ : ℝ → ℝ → ℝ} (hν : ∀ x' y', smagEddyViscosity Cs Δ ψ x' y' = 0) (x y : ℝ) :
    smagSubgridTendency Cs Δ ψ x y = 0 := by
  have hz : (fun x' y' ↦
      smagEddyViscosity Cs Δ ψ x' y' • streamStrainRateTensor ψ x' y') = fun _ _ ↦ 0 := by
    ext x' y' i j; simp [hν x' y']
  rw [smagSubgridTendency_apply, hz,
    show curriedTensorDivX (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ _ ↦ 0 from
      funext fun x' ↦ funext fun y' ↦ by simp [curriedTensorDivX_apply],
    show curriedTensorDivY (fun _ _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) = fun _ _ ↦ 0 from
      funext fun x' ↦ funext fun y' ↦ by simp [curriedTensorDivY_apply],
    curriedScalarCurl2D_const, mul_zero]

@[simp]
theorem smagSubgridTendency_zero_left (Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagSubgridTendency 0 Δ ψ x y = 0 :=
  smagSubgridTendency_eq_zero_of_eddyViscosity_eq_zero (smagEddyViscosity_zero_left Δ ψ) x y

@[simp]
theorem smagSubgridTendency_zero_right (Cs : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ) :
    smagSubgridTendency Cs 0 ψ x y = 0 :=
  smagSubgridTendency_eq_zero_of_eddyViscosity_eq_zero (smagEddyViscosity_zero_right Cs ψ) x y

/-- The Smagorinsky subgrid tendency vanishes on any affine streamfunction $a x' + b y' + c$. -/
theorem smagSubgridTendency_affine (Cs Δ a b c x y : ℝ) :
    smagSubgridTendency Cs Δ (fun x' y' ↦ a * x' + b * y' + c) x y = 0 :=
  smagSubgridTendency_eq_zero_of_eddyViscosity_eq_zero (smagEddyViscosity_affine Cs Δ a b c) x y

/-- Under $y$-differentiability of $\partial_{xx} \psi, \partial_{yy} \psi$ and
$\partial_x \partial_{xy} \psi = \partial_y \partial_{xx} \psi$, the $x$-divergence of
$2 \nu_0 \bar{S}(\psi)$ is $\nu_0\,u(\Delta \psi)(x, y)$. -/
theorem curriedTensorDivX_two_mul_streamStrainRateTensor (ν₀ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hxx : DifferentiableAt ℝ (fun y' ↦ curriedPartialXX ψ x y') y)
    (hyy : DifferentiableAt ℝ (fun y' ↦ curriedPartialYY ψ x y') y)
    (hcomm : curriedPartialX (curriedPartialXY ψ) x y =
      curriedPartialY (curriedPartialXX ψ) x y) :
    curriedTensorDivX (fun x' y' ↦ (2 * ν₀) • streamStrainRateTensor ψ x' y') x y =
      ν₀ * barotropicVelU (curriedLaplacian2D ψ) x y := by
  rw [curriedTensorDivX_const_smul, curriedTensorDivX_apply,
    show (fun x' y' ↦ streamStrainRateTensor ψ x' y' 0 0) =
      fun x' y' ↦ -curriedPartialXY ψ x' y' from
      funext fun x' ↦ funext fun y' ↦ streamStrainRateTensor_00 ψ x' y',
    show (fun x' y' ↦ streamStrainRateTensor ψ x' y' 0 1) =
      fun x' y' ↦ (curriedPartialXX ψ x' y' - curriedPartialYY ψ x' y') / 2 from
      funext fun x' ↦ funext fun y' ↦ streamStrainRateTensor_01 ψ x' y',
    curriedPartialX_neg, curriedPartialY_div_const, curriedPartialY_sub hxx hyy,
    hcomm, barotropicVelU_apply, curriedLaplacian2D_def, curriedPartialY_add hxx hyy]; ring

/-- Under $x$-differentiability of $\partial_{xx} \psi, \partial_{yy} \psi$ and
$\partial_y \partial_{yx} \psi = \partial_x \partial_{yy} \psi$, the $y$-divergence of
$2 \nu_0 \bar{S}(\psi)$ is $\nu_0\,v(\Delta \psi)(x, y)$. -/
theorem curriedTensorDivY_two_mul_streamStrainRateTensor (ν₀ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hxx : DifferentiableAt ℝ (fun x' ↦ curriedPartialXX ψ x' y) x)
    (hyy : DifferentiableAt ℝ (fun x' ↦ curriedPartialYY ψ x' y) x)
    (hcomm : curriedPartialY (curriedPartialYX ψ) x y =
      curriedPartialX (curriedPartialYY ψ) x y) :
    curriedTensorDivY (fun x' y' ↦ (2 * ν₀) • streamStrainRateTensor ψ x' y') x y =
      ν₀ * barotropicVelV (curriedLaplacian2D ψ) x y := by
  rw [curriedTensorDivY_const_smul, curriedTensorDivY_apply,
    show (fun x' y' ↦ streamStrainRateTensor ψ x' y' 1 0) =
      fun x' y' ↦ (curriedPartialXX ψ x' y' - curriedPartialYY ψ x' y') / 2 from
      funext fun x' ↦ funext fun y' ↦ streamStrainRateTensor_10 ψ x' y',
    show (fun x' y' ↦ streamStrainRateTensor ψ x' y' 1 1) = curriedPartialYX ψ from
      funext fun x' ↦ funext fun y' ↦ streamStrainRateTensor_11 ψ x' y',
    curriedPartialX_div_const, curriedPartialX_sub hxx hyy,
    hcomm, barotropicVelV_apply, curriedLaplacian2D_def, curriedPartialX_add hxx hyy]; ring

/-- Under differentiability of $\partial_{xx} \psi, \partial_{yy} \psi$ and third-order symmetry,
$\nabla \times [\nabla \cdot (2 \nu_0 \bar{S}(\psi))] = \nu_0 \Delta(\Delta \psi)(x, y)$. -/
theorem scalarCurl2D_tensorDiv_const_viscosity (ν₀ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hx_xx : ∀ x', DifferentiableAt ℝ (fun s ↦ curriedPartialXX ψ s y) x')
    (hx_yy : ∀ x', DifferentiableAt ℝ (fun s ↦ curriedPartialYY ψ s y) x')
    (hy_xx : ∀ y', DifferentiableAt ℝ (fun t ↦ curriedPartialXX ψ x t) y')
    (hy_yy : ∀ y', DifferentiableAt ℝ (fun t ↦ curriedPartialYY ψ x t) y')
    (hcommX : ∀ y', curriedPartialX (curriedPartialXY ψ) x y' =
      curriedPartialY (curriedPartialXX ψ) x y')
    (hcommY : ∀ x', curriedPartialY (curriedPartialYX ψ) x' y =
      curriedPartialX (curriedPartialYY ψ) x' y) :
    curriedScalarCurl2D
      (curriedTensorDivX (fun x' y' ↦ (2 * ν₀) • streamStrainRateTensor ψ x' y'))
      (curriedTensorDivY (fun x' y' ↦ (2 * ν₀) • streamStrainRateTensor ψ x' y')) x y =
      ν₀ * curriedLaplacian2D (curriedLaplacian2D ψ) x y := by
  have hY : (fun x' ↦ curriedTensorDivY
      (fun u v ↦ (2 * ν₀) • streamStrainRateTensor ψ u v) x' y) =
      fun x' ↦ ν₀ * barotropicVelV (curriedLaplacian2D ψ) x' y :=
    funext fun x' ↦ curriedTensorDivY_two_mul_streamStrainRateTensor ν₀ ψ x' y
      (hx_xx x') (hx_yy x') (hcommY x')
  have hX : (fun y' ↦ curriedTensorDivX
      (fun u v ↦ (2 * ν₀) • streamStrainRateTensor ψ u v) x y') =
      fun y' ↦ ν₀ * barotropicVelU (curriedLaplacian2D ψ) x y' :=
    funext fun y' ↦ curriedTensorDivX_two_mul_streamStrainRateTensor ν₀ ψ x y'
      (hy_xx y') (hy_yy y') (hcommX y')
  rw [curriedScalarCurl2D_apply, curriedPartialX_apply, curriedPartialY_apply, hY, hX]
  change curriedPartialX (fun x' y' ↦ ν₀ * barotropicVelV (curriedLaplacian2D ψ) x' y') x y -
    curriedPartialY (fun x' y' ↦ ν₀ * barotropicVelU (curriedLaplacian2D ψ) x' y') x y = _
  rw [← curriedScalarCurl2D_apply, curriedScalarCurl2D_const_mul,
    scalarCurl2D_barotropicVel_eq_laplacian2D]

/-- Under $\Delta \psi = \omega$, $\nabla \times [\nabla \cdot (2 \nu_0 \bar{S}(\psi))] =
\nu_0 \Delta \omega(x, y)$. -/
theorem scalarCurl2D_tensorDiv_const_viscosity_vorticity (ν₀ : ℝ)
    (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) (hω : curriedLaplacian2D ψ = ω)
    (hx_xx : ∀ x', DifferentiableAt ℝ (fun s ↦ curriedPartialXX ψ s y) x')
    (hx_yy : ∀ x', DifferentiableAt ℝ (fun s ↦ curriedPartialYY ψ s y) x')
    (hy_xx : ∀ y', DifferentiableAt ℝ (fun t ↦ curriedPartialXX ψ x t) y')
    (hy_yy : ∀ y', DifferentiableAt ℝ (fun t ↦ curriedPartialYY ψ x t) y')
    (hcommX : ∀ y', curriedPartialX (curriedPartialXY ψ) x y' =
      curriedPartialY (curriedPartialXX ψ) x y')
    (hcommY : ∀ x', curriedPartialY (curriedPartialYX ψ) x' y =
      curriedPartialX (curriedPartialYY ψ) x' y) :
    curriedScalarCurl2D
      (curriedTensorDivX (fun x' y' ↦ (2 * ν₀) • streamStrainRateTensor ψ x' y'))
      (curriedTensorDivY (fun x' y' ↦ (2 * ν₀) • streamStrainRateTensor ψ x' y')) x y =
      ν₀ * curriedLaplacian2D ω x y := by
  rw [← hω]
  exact scalarCurl2D_tensorDiv_const_viscosity ν₀ ψ x y hx_xx hx_yy hy_xx hy_yy hcommX hcommY

/-- Planar scalar curl of the Smagorinsky viscous stress term equals
$\nu \Delta(\Delta \psi) - \tilde{r}_{\mathrm{Smag}}(\psi)$. -/
theorem scalarCurl2D_tensorDiv_smagViscousStress (ν Cs Δ : ℝ) (ψ : ℝ → ℝ → ℝ) (x y : ℝ)
    (hx_xx : ∀ x', DifferentiableAt ℝ (fun s ↦ curriedPartialXX ψ s y) x')
    (hx_yy : ∀ x', DifferentiableAt ℝ (fun s ↦ curriedPartialYY ψ s y) x')
    (hy_xx : ∀ y', DifferentiableAt ℝ (fun t ↦ curriedPartialXX ψ x t) y')
    (hy_yy : ∀ y', DifferentiableAt ℝ (fun t ↦ curriedPartialYY ψ x t) y')
    (hcommX : ∀ y', curriedPartialX (curriedPartialXY ψ) x y' =
      curriedPartialY (curriedPartialXX ψ) x y')
    (hcommY : ∀ x', curriedPartialY (curriedPartialYX ψ) x' y =
      curriedPartialX (curriedPartialYY ψ) x' y)
    (h00 : ∀ y', DifferentiableAt ℝ (fun s ↦ ((2 * ν) • streamStrainRateTensor ψ s y') 0 0) x)
    (h00s : ∀ y', DifferentiableAt ℝ (fun s ↦
      ((2 * smagEddyViscosity Cs Δ ψ s y') • streamStrainRateTensor ψ s y') 0 0) x)
    (h01 : ∀ y', DifferentiableAt ℝ (fun t ↦ ((2 * ν) • streamStrainRateTensor ψ x t) 0 1) y')
    (h01s : ∀ y', DifferentiableAt ℝ (fun t ↦
      ((2 * smagEddyViscosity Cs Δ ψ x t) • streamStrainRateTensor ψ x t) 0 1) y')
    (h10 : ∀ x', DifferentiableAt ℝ (fun s ↦ ((2 * ν) • streamStrainRateTensor ψ s y) 1 0) x')
    (h10s : ∀ x', DifferentiableAt ℝ (fun s ↦
      ((2 * smagEddyViscosity Cs Δ ψ s y) • streamStrainRateTensor ψ s y) 1 0) x')
    (h11 : ∀ x', DifferentiableAt ℝ (fun t ↦ ((2 * ν) • streamStrainRateTensor ψ x' t) 1 1) y)
    (h11s : ∀ x', DifferentiableAt ℝ (fun t ↦
      ((2 * smagEddyViscosity Cs Δ ψ x' t) • streamStrainRateTensor ψ x' t) 1 1) y)
    (hdivX_mol : DifferentiableAt ℝ (fun t ↦
      curriedTensorDivX (fun u v ↦ (2 * ν) • streamStrainRateTensor ψ u v) x t) y)
    (hdivX_sgs : DifferentiableAt ℝ (fun t ↦ curriedTensorDivX (fun u v ↦
      (2 * smagEddyViscosity Cs Δ ψ u v) • streamStrainRateTensor ψ u v) x t) y)
    (hdivY_mol : DifferentiableAt ℝ (fun s ↦
      curriedTensorDivY (fun u v ↦ (2 * ν) • streamStrainRateTensor ψ u v) s y) x)
    (hdivY_sgs : DifferentiableAt ℝ (fun s ↦ curriedTensorDivY (fun u v ↦
      (2 * smagEddyViscosity Cs Δ ψ u v) • streamStrainRateTensor ψ u v) s y) x) :
    curriedScalarCurl2D
      (curriedTensorDivX (smagViscousStress ν (smagEddyViscosity Cs Δ ψ) ψ))
      (curriedTensorDivY (smagViscousStress ν (smagEddyViscosity Cs Δ ψ) ψ)) x y =
      ν * curriedLaplacian2D (curriedLaplacian2D ψ) x y - smagSubgridTendency Cs Δ ψ x y := by
  let νs := smagEddyViscosity Cs Δ ψ
  have hsplit : ∀ u v i j, smagViscousStress ν νs ψ u v i j =
      ((2 * ν) • streamStrainRateTensor ψ u v) i j -
        ((2 * νs u v) • streamStrainRateTensor ψ u v) i j := by
    intro u v i j; simp only [smagViscousStress_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hX : (fun y' ↦ curriedTensorDivX (smagViscousStress ν νs ψ) x y') = fun y' ↦
      curriedTensorDivX (fun u v ↦ (2 * ν) • streamStrainRateTensor ψ u v) x y' -
        curriedTensorDivX (fun u v ↦ (2 * νs u v) • streamStrainRateTensor ψ u v) x y' := by
    ext y'; rw [curriedTensorDivX_apply, curriedTensorDivX_apply, curriedTensorDivX_apply,
      show (fun s v ↦ smagViscousStress ν νs ψ s v 0 0) = fun s v ↦ ((2 * ν) •
        streamStrainRateTensor ψ s v) 0 0 - ((2 * νs s v) • streamStrainRateTensor ψ s v) 0 0
        from funext fun s ↦ funext fun v ↦ hsplit s v 0 0,
      show (fun s v ↦ smagViscousStress ν νs ψ s v 0 1) = fun s v ↦ ((2 * ν) •
        streamStrainRateTensor ψ s v) 0 1 - ((2 * νs s v) • streamStrainRateTensor ψ s v) 0 1
        from funext fun s ↦ funext fun v ↦ hsplit s v 0 1,
      curriedPartialX_sub (h00 y') (h00s y'), curriedPartialY_sub (h01 y') (h01s y')]; ring
  have hY : (fun x' ↦ curriedTensorDivY (smagViscousStress ν νs ψ) x' y) = fun x' ↦
      curriedTensorDivY (fun u v ↦ (2 * ν) • streamStrainRateTensor ψ u v) x' y -
        curriedTensorDivY (fun u v ↦ (2 * νs u v) • streamStrainRateTensor ψ u v) x' y := by
    ext x'; rw [curriedTensorDivY_apply, curriedTensorDivY_apply, curriedTensorDivY_apply,
      show (fun s v ↦ smagViscousStress ν νs ψ s v 1 0) = fun s v ↦ ((2 * ν) •
        streamStrainRateTensor ψ s v) 1 0 - ((2 * νs s v) • streamStrainRateTensor ψ s v) 1 0
        from funext fun s ↦ funext fun v ↦ hsplit s v 1 0,
      show (fun s v ↦ smagViscousStress ν νs ψ s v 1 1) = fun s v ↦ ((2 * ν) •
        streamStrainRateTensor ψ s v) 1 1 - ((2 * νs s v) • streamStrainRateTensor ψ s v) 1 1
        from funext fun s ↦ funext fun v ↦ hsplit s v 1 1,
      curriedPartialX_sub (h10 x') (h10s x'), curriedPartialY_sub (h11 x') (h11s x')]; ring
  have hsub := curriedScalarCurl2D_sub hdivY_mol hdivY_sgs hdivX_mol hdivX_sgs
  rw [curriedScalarCurl2D_apply, curriedPartialX_apply, curriedPartialY_apply] at hsub
  rw [curriedScalarCurl2D_apply, curriedPartialX_apply, curriedPartialY_apply, hY, hX, hsub,
    scalarCurl2D_tensorDiv_const_viscosity ν ψ x y hx_xx hx_yy hy_xx hy_yy hcommX hcommY,
    ← smagSubgridTendency_eq_curl_div_two_mul]

/-- Vorticity-form Smagorinsky curl reduction under $\Delta \psi = \omega$: recovers
$\nu \Delta \omega - \tilde{r}_{\mathrm{Smag}}(\psi)$. -/
theorem scalarCurl2D_tensorDiv_smagViscousStress_vorticity (ν Cs Δ : ℝ)
    (ψ ω : ℝ → ℝ → ℝ) (x y : ℝ) (hω : curriedLaplacian2D ψ = ω)
    (hx_xx : ∀ x', DifferentiableAt ℝ (fun s ↦ curriedPartialXX ψ s y) x')
    (hx_yy : ∀ x', DifferentiableAt ℝ (fun s ↦ curriedPartialYY ψ s y) x')
    (hy_xx : ∀ y', DifferentiableAt ℝ (fun t ↦ curriedPartialXX ψ x t) y')
    (hy_yy : ∀ y', DifferentiableAt ℝ (fun t ↦ curriedPartialYY ψ x t) y')
    (hcommX : ∀ y', curriedPartialX (curriedPartialXY ψ) x y' =
      curriedPartialY (curriedPartialXX ψ) x y')
    (hcommY : ∀ x', curriedPartialY (curriedPartialYX ψ) x' y =
      curriedPartialX (curriedPartialYY ψ) x' y)
    (h00 : ∀ y', DifferentiableAt ℝ (fun s ↦ ((2 * ν) • streamStrainRateTensor ψ s y') 0 0) x)
    (h00s : ∀ y', DifferentiableAt ℝ (fun s ↦
      ((2 * smagEddyViscosity Cs Δ ψ s y') • streamStrainRateTensor ψ s y') 0 0) x)
    (h01 : ∀ y', DifferentiableAt ℝ (fun t ↦ ((2 * ν) • streamStrainRateTensor ψ x t) 0 1) y')
    (h01s : ∀ y', DifferentiableAt ℝ (fun t ↦
      ((2 * smagEddyViscosity Cs Δ ψ x t) • streamStrainRateTensor ψ x t) 0 1) y')
    (h10 : ∀ x', DifferentiableAt ℝ (fun s ↦ ((2 * ν) • streamStrainRateTensor ψ s y) 1 0) x')
    (h10s : ∀ x', DifferentiableAt ℝ (fun s ↦
      ((2 * smagEddyViscosity Cs Δ ψ s y) • streamStrainRateTensor ψ s y) 1 0) x')
    (h11 : ∀ x', DifferentiableAt ℝ (fun t ↦ ((2 * ν) • streamStrainRateTensor ψ x' t) 1 1) y)
    (h11s : ∀ x', DifferentiableAt ℝ (fun t ↦
      ((2 * smagEddyViscosity Cs Δ ψ x' t) • streamStrainRateTensor ψ x' t) 1 1) y)
    (hdivX_mol : DifferentiableAt ℝ (fun t ↦
      curriedTensorDivX (fun u v ↦ (2 * ν) • streamStrainRateTensor ψ u v) x t) y)
    (hdivX_sgs : DifferentiableAt ℝ (fun t ↦ curriedTensorDivX (fun u v ↦
      (2 * smagEddyViscosity Cs Δ ψ u v) • streamStrainRateTensor ψ u v) x t) y)
    (hdivY_mol : DifferentiableAt ℝ (fun s ↦
      curriedTensorDivY (fun u v ↦ (2 * ν) • streamStrainRateTensor ψ u v) s y) x)
    (hdivY_sgs : DifferentiableAt ℝ (fun s ↦ curriedTensorDivY (fun u v ↦
      (2 * smagEddyViscosity Cs Δ ψ u v) • streamStrainRateTensor ψ u v) s y) x) :
    curriedScalarCurl2D
      (curriedTensorDivX (smagViscousStress ν (smagEddyViscosity Cs Δ ψ) ψ))
      (curriedTensorDivY (smagViscousStress ν (smagEddyViscosity Cs Δ ψ) ψ)) x y =
      ν * curriedLaplacian2D ω x y - smagSubgridTendency Cs Δ ψ x y := by
  rw [← hω]
  exact scalarCurl2D_tensorDiv_smagViscousStress ν Cs Δ ψ x y hx_xx hx_yy hy_xx hy_yy hcommX
    hcommY h00 h00s h01 h01s h10 h10s h11 h11s hdivX_mol hdivX_sgs hdivY_mol hdivY_sgs

/-- Algebraic consistency with `IsFilteredLesClosureSol`: replacing $\nu \Delta \bar{\omega}$ by
the curl of `smagViscousStress` recovers $\nu \Delta \bar{\omega} - \tilde{r}_{\mathrm{Smag}}$. -/
theorem isFilteredLesClosureSol_smagorinsky_iff
    (filter : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ) (ν μ Cs Δ : ℝ) (F : ℝ → ℝ → ℝ)
    (ω ψ : ℝ → ℝ → ℝ → ℝ)
    (hx_xx : ∀ t y x', DifferentiableAt ℝ (fun s ↦ curriedPartialXX (filter (ψ t)) s y) x')
    (hx_yy : ∀ t y x', DifferentiableAt ℝ (fun s ↦ curriedPartialYY (filter (ψ t)) s y) x')
    (hy_xx : ∀ t x y', DifferentiableAt ℝ (fun s ↦ curriedPartialXX (filter (ψ t)) x s) y')
    (hy_yy : ∀ t x y', DifferentiableAt ℝ (fun s ↦ curriedPartialYY (filter (ψ t)) x s) y')
    (hcommX : ∀ t x y', curriedPartialX (curriedPartialXY (filter (ψ t))) x y' =
      curriedPartialY (curriedPartialXX (filter (ψ t))) x y')
    (hcommY : ∀ t y x', curriedPartialY (curriedPartialYX (filter (ψ t))) x' y =
      curriedPartialX (curriedPartialYY (filter (ψ t))) x' y)
    (h00 : ∀ t x y', DifferentiableAt ℝ (fun s ↦
      ((2 * ν) • streamStrainRateTensor (filter (ψ t)) s y') 0 0) x)
    (h00s : ∀ t x y', DifferentiableAt ℝ (fun s ↦ ((2 * smagEddyViscosity Cs Δ
      (filter (ψ t)) s y') • streamStrainRateTensor (filter (ψ t)) s y') 0 0) x)
    (h01 : ∀ t x y', DifferentiableAt ℝ (fun s ↦
      ((2 * ν) • streamStrainRateTensor (filter (ψ t)) x s) 0 1) y')
    (h01s : ∀ t x y', DifferentiableAt ℝ (fun s ↦ ((2 * smagEddyViscosity Cs Δ
      (filter (ψ t)) x s) • streamStrainRateTensor (filter (ψ t)) x s) 0 1) y')
    (h10 : ∀ t y x', DifferentiableAt ℝ (fun s ↦
      ((2 * ν) • streamStrainRateTensor (filter (ψ t)) s y) 1 0) x')
    (h10s : ∀ t y x', DifferentiableAt ℝ (fun s ↦ ((2 * smagEddyViscosity Cs Δ
      (filter (ψ t)) s y) • streamStrainRateTensor (filter (ψ t)) s y) 1 0) x')
    (h11 : ∀ t y x', DifferentiableAt ℝ (fun s ↦
      ((2 * ν) • streamStrainRateTensor (filter (ψ t)) x' s) 1 1) y)
    (h11s : ∀ t y x', DifferentiableAt ℝ (fun s ↦ ((2 * smagEddyViscosity Cs Δ
      (filter (ψ t)) x' s) • streamStrainRateTensor (filter (ψ t)) x' s) 1 1) y)
    (hdivX_mol : ∀ t x y, DifferentiableAt ℝ (fun s ↦ curriedTensorDivX
      (fun u v ↦ (2 * ν) • streamStrainRateTensor (filter (ψ t)) u v) x s) y)
    (hdivX_sgs : ∀ t x y, DifferentiableAt ℝ (fun s ↦ curriedTensorDivX (fun u v ↦
      (2 * smagEddyViscosity Cs Δ (filter (ψ t)) u v) •
        streamStrainRateTensor (filter (ψ t)) u v) x s) y)
    (hdivY_mol : ∀ t x y, DifferentiableAt ℝ (fun s ↦ curriedTensorDivY
      (fun u v ↦ (2 * ν) • streamStrainRateTensor (filter (ψ t)) u v) s y) x)
    (hdivY_sgs : ∀ t x y, DifferentiableAt ℝ (fun s ↦ curriedTensorDivY (fun u v ↦
      (2 * smagEddyViscosity Cs Δ (filter (ψ t)) u v) •
        streamStrainRateTensor (filter (ψ t)) u v) s y) x) :
    IsFilteredLesClosureSol filter ν μ F ω ψ
      (fun t ↦ smagSubgridTendency Cs Δ (filter (ψ t))) ↔
      (∀ t x y, deriv (fun t' ↦ filter (ω t') x y) t +
          barotropicJacobian (filter (ψ t)) (filter (ω t)) x y =
        curriedScalarCurl2D
          (curriedTensorDivX
            (smagViscousStress ν (smagEddyViscosity Cs Δ (filter (ψ t))) (filter (ψ t))))
          (curriedTensorDivY
            (smagViscousStress ν (smagEddyViscosity Cs Δ (filter (ψ t))) (filter (ψ t))))
          x y + μ * (F x y - filter (ω t) x y)) ∧
      (∀ t x y, curriedLaplacian2D (filter (ψ t)) x y = filter (ω t) x y) := by
  rw [isFilteredLesClosureSol_iff]
  have hid : ∀ (hpoiss : ∀ t x y, curriedLaplacian2D (filter (ψ t)) x y = filter (ω t) x y)
      t x y, curriedScalarCurl2D
        (curriedTensorDivX
          (smagViscousStress ν (smagEddyViscosity Cs Δ (filter (ψ t))) (filter (ψ t))))
        (curriedTensorDivY
          (smagViscousStress ν (smagEddyViscosity Cs Δ (filter (ψ t))) (filter (ψ t)))) x y =
        ν * curriedLaplacian2D (filter (ω t)) x y -
          smagSubgridTendency Cs Δ (filter (ψ t)) x y :=
    fun hpoiss t x y ↦ scalarCurl2D_tensorDiv_smagViscousStress_vorticity ν Cs Δ (filter (ψ t))
      (filter (ω t)) x y (funext fun x' ↦ funext fun y' ↦ hpoiss t x' y')
      (hx_xx t y) (hx_yy t y) (hy_xx t x) (hy_yy t x) (hcommX t x) (hcommY t y)
      (h00 t x) (h00s t x) (h01 t x) (h01s t x) (h10 t y) (h10s t y)
      (h11 t y) (h11s t y) (hdivX_mol t x y) (hdivX_sgs t x y)
      (hdivY_mol t x y) (hdivY_sgs t x y)
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun t x y ↦ by rw [hid h2 t x y]; linarith [h1 t x y], h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t x y ↦ by have h := h1 t x y; rw [hid h2 t x y] at h; linarith, h2⟩

/-- Concrete verification of `scalarCurl2D_tensorDiv_const_viscosity` on `barotropicForcing`:
$\nabla \times [\nabla \cdot (2 \nu_0 \bar{S}(F))] = 2500\,\nu_0\,F$. -/
theorem scalarCurl2D_tensorDiv_const_viscosity_barotropicForcing (ν₀ x y : ℝ) :
    curriedScalarCurl2D
      (curriedTensorDivX (fun x' y' ↦ (2 * ν₀) • streamStrainRateTensor barotropicForcing x' y'))
      (curriedTensorDivY (fun x' y' ↦ (2 * ν₀) • streamStrainRateTensor barotropicForcing x' y'))
      x y = 2500 * ν₀ * barotropicForcing x y := by
  have hF_xy : curriedPartialXY barotropicForcing =
      fun x' y' ↦ 25 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sin (5 * x') * Real.sin (5 * y') := by
    ext x' y'
    rw [← curriedPartialX_curriedPartialY, show curriedPartialY barotropicForcing =
      fun u v ↦ -5 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * u) * Real.sin (5 * v) from
      funext fun u ↦ funext fun v ↦ curriedPartialY_barotropicForcing u v]
    apply curriedPartialX_eq_of_hasDerivAt
    convert ((hasDerivAt_cos_five_mul x').const_mul
      (-5 * (2 : ℝ) ^ ((3 : ℝ) / 2))).mul_const (Real.sin (5 * y')) using 1; ring
  have hF_yx : curriedPartialYX barotropicForcing =
      fun x' y' ↦ 25 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sin (5 * x') * Real.sin (5 * y') := by
    ext x' y'
    rw [← curriedPartialY_curriedPartialX, show curriedPartialX barotropicForcing =
      fun u v ↦ -5 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sin (5 * u) * Real.cos (5 * v) from
      funext fun u ↦ funext fun v ↦ curriedPartialX_barotropicForcing u v]
    apply curriedPartialY_eq_of_hasDerivAt
    convert (hasDerivAt_cos_five_mul y').const_mul
      (-5 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sin (5 * x')) using 1; ring
  have hF_xx : curriedPartialXX barotropicForcing = fun x' y' ↦ -25 * barotropicForcing x' y' :=
    funext fun x' ↦ funext fun y' ↦ curriedPartialXX_barotropicForcing x' y'
  have hF_yy : curriedPartialYY barotropicForcing = fun x' y' ↦ -25 * barotropicForcing x' y' :=
    funext fun x' ↦ funext fun y' ↦ curriedPartialYY_barotropicForcing x' y'
  have hdiffX : ∀ x' y', DifferentiableAt ℝ (fun s ↦ barotropicForcing s y') x' := fun x' y' ↦ by
    simp only [barotropicForcing_def]
    exact (((hasDerivAt_cos_five_mul x').const_mul ((2 : ℝ) ^ ((3 : ℝ) / 2))).mul_const
      (Real.cos (5 * y'))).differentiableAt
  have hdiffY : ∀ x' y', DifferentiableAt ℝ (fun t ↦ barotropicForcing x' t) y' := fun x' y' ↦ by
    simp only [barotropicForcing_def]
    exact ((hasDerivAt_cos_five_mul y').const_mul
      ((2 : ℝ) ^ ((3 : ℝ) / 2) * Real.cos (5 * x'))).differentiableAt
  have hcommX : ∀ y', curriedPartialX (curriedPartialXY barotropicForcing) x y' =
      curriedPartialY (curriedPartialXX barotropicForcing) x y' := by
    intro y'; rw [hF_xy, hF_xx, curriedPartialY_const_mul, curriedPartialY_barotropicForcing]
    apply curriedPartialX_eq_of_hasDerivAt
    convert ((hasDerivAt_sin_five_mul x).const_mul
      (25 * (2 : ℝ) ^ ((3 : ℝ) / 2))).mul_const (Real.sin (5 * y')) using 1; ring
  have hcommY : ∀ x', curriedPartialY (curriedPartialYX barotropicForcing) x' y =
      curriedPartialX (curriedPartialYY barotropicForcing) x' y := by
    intro x'; rw [hF_yx, hF_yy, curriedPartialX_const_mul, curriedPartialX_barotropicForcing]
    apply curriedPartialY_eq_of_hasDerivAt
    convert (hasDerivAt_sin_five_mul y).const_mul
      (25 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sin (5 * x')) using 1; ring
  have hmain := scalarCurl2D_tensorDiv_const_viscosity ν₀ barotropicForcing x y
    (fun x' ↦ by rw [hF_xx]; exact (hdiffX x' y).const_mul (-25))
    (fun x' ↦ by rw [hF_yy]; exact (hdiffX x' y).const_mul (-25))
    (fun y' ↦ by rw [hF_xx]; exact (hdiffY x y').const_mul (-25))
    (fun y' ↦ by rw [hF_yy]; exact (hdiffY x y').const_mul (-25)) hcommX hcommY
  have hbih : curriedLaplacian2D (curriedLaplacian2D barotropicForcing) x y =
      2500 * barotropicForcing x y := by
    have hlap : curriedLaplacian2D barotropicForcing =
        fun x' y' ↦ -50 * barotropicForcing x' y' :=
      funext fun x' ↦ funext fun y' ↦ curriedLaplacian2D_barotropicForcing x' y'
    rw [hlap, curriedLaplacian2D_const_mul, curriedLaplacian2D_barotropicForcing]; ring
  rw [hmain, hbih]; ring

end SmagorinskyClosure

end Papers.arxiv_2407_14132
