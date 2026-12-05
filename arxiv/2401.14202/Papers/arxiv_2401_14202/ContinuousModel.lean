module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Nitzsche, Bernadette N Hahn,
   "Dynamic image reconstruction in MPI with RESESOP-Kaczmarz", arXiv:2401.14202,
   https://arxiv.org/abs/2401.14202. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Determinant

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Continuous Dynamic Magnetic Particle Imaging Forward Model

Formalization of the continuous stationary and dynamic Magnetic Particle Imaging (MPI) forward
models from Sections 1 and 2.1 of Marius Nitzsche and Bernadette N. Hahn,
*Dynamic image reconstruction in MPI with RESESOP-Kaczmarz* (`arXiv:2401.14202`), in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Stationary forward model (Section 1):
  - `systemKernel`, `systemKernel_def`, `systemKernel_apply`
  - `systemKernel_eq_neg_integral`, `neg_filtered_eq_systemKernel`, `systemKernel_eq_neg_mu_mul`
  - `systemKernel_add_filter`, `systemKernel_smul_filter`, `systemKernel_add_coil`,
    `systemKernel_smul_coil`, `systemKernel_const_filter_linear_moment`
  - `staticVoltage`, `staticVoltage_def`, `staticVoltage_apply`, `staticVoltage_nonneg`,
    `staticVoltage_add`, `staticVoltage_smul`, `staticVoltage_eq_filtered`,
    `staticVoltage_filtered_swap`
  - 3D unit-box witnesses `unitBox`, `volume_unitBox`, `staticVoltage_unitBox_const`,
    `staticVoltage_unitBox_const_systemKernel`, `staticVoltage_unitBox_linear_conc`
- Dynamic concentration & piecewise-constant temporal partition (Section 2.1):
  - `dynamicVoltage`, `dynamicVoltage_def`, `dynamicVoltage_apply`,
    `dynamicVoltage_const_time`, `dynamicVoltage_add`, `dynamicVoltage_smul`
  - `coarseTime`, `coarseTime_def`, `coarseTime_apply_of_mem_Ico`, `coarseTime_eq_node_of_mem`,
    `mem_Ico_coarseTime`, `subinterval_pairwiseDisjoint`, `subinterval_iUnion_eq`
  - `IsPiecewiseConstInTime`, `isPiecewiseConstInTime_def`, `isPiecewiseConstInTime_iff`,
    `isPiecewiseConstInTime_eq_coarseTime`, `dynamicVoltage_eq_piecewiseStatic`,
    `dynamicVoltage_coarseTime_eq_staticVoltage`
- Motion model and coordinate-change operator equivalence (Section 2.1.2):
  - `motionConcentration`, `motionConcentration_def`, `motionConcentration_apply`
  - `motionSystemKernel`, `motionSystemKernel_def`, `motionSystemKernel_apply`
  - `dynamicVoltage_motion_eq_referenceVoltage`, `dynamicVoltage_motion_eq_staticVoltage`,
    `dynamicVoltage_coarseMotion_eq_referenceVoltage`
  - Rigid affine and rotating-ball witnesses: `rigidMotion`, `rigidMotionInv`,
    `dynamicVoltage_rigidMotion_eq`, `rotZ`, `dynamicVoltage_rotZ_ball_eq`

## Source correspondence (exact `arXiv:2401.14202`)

- Section 1 (`equ:basic`): `systemKernel`, `staticVoltage`, `staticVoltage_eq_filtered`.
- Section 2.1 (`equ:time_con`, `equ:time_con2`): `dynamicVoltage`, `coarseTime`,
  `IsPiecewiseConstInTime`, `dynamicVoltage_eq_piecewiseStatic`,
  `dynamicVoltage_coarseTime_eq_staticVoltage`.
- Section 2.1.2 (motion model `\Gamma_t`): `motionConcentration`, `motionSystemKernel`,
  `dynamicVoltage_motion_eq_referenceVoltage`, `dynamicVoltage_motion_eq_staticVoltage`,
  and `rotZ` / `dynamicVoltage_rotZ_ball_eq` (modeling the rotating cylinder of Section 1.1).
-/

@[expose] public section

namespace Papers.arxiv_2401_14202

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Stationary MPI system kernel and forward voltage operator -/

/-- The continuous MPI system kernel `S(x, t)` obtained by convolving the temporal analog filter
`a : [-T, T] → ℝ` against `-μ₀ * ⟪pR x, ∂_t mBar(x, ·)⟫_ℝ` at position `x ∈ ℝ³` and time `t`. -/
noncomputable def systemKernel (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ s in Set.Icc (-T) T, a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ)

/-- Definitional expansion of `systemKernel`. -/
theorem systemKernel_def (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ a pR mBar x t =
      ∫ s in Set.Icc (-T) T, a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ) :=
  rfl

/-- Application lemma for `systemKernel`. -/
@[simp, grind =]
theorem systemKernel_apply (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ a pR mBar x t =
      ∫ s in Set.Icc (-T) T, a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ) :=
  rfl

/-- Moving the overall minus sign outside the temporal filter convolution gives
`systemKernel T μ₀ a pR mBar x t = - ∫ s in [-T, T], a s * (μ₀ * ⟪pR x, ∂_t mBar(x, t - s)⟫_ℝ)`. -/
theorem systemKernel_eq_neg_integral (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ a pR mBar x t =
      -∫ s in Set.Icc (-T) T, a s * (μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ) := by
  rw [systemKernel_def, ← integral_neg]
  congr 1
  ext s
  ring

/-- Sign-cancellation equivalence for the negated filter convolution
`-(a * (μ₀ * ⟪pR x, ∂_t mBar(x, ·)⟫_ℝ))(t)`. -/
theorem neg_filtered_eq_systemKernel (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    -(∫ s in Set.Icc (-T) T, a s * (μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ)) =
      systemKernel T μ₀ a pR mBar x t :=
  (systemKernel_eq_neg_integral T μ₀ a pR mBar x t).symm

/-- Factoring the constant `-μ₀` out of the temporal convolution integral in `systemKernel`. -/
theorem systemKernel_eq_neg_mu_mul (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ a pR mBar x t =
      -μ₀ * ∫ s in Set.Icc (-T) T, a s * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ := by
  rw [systemKernel_def, ← integral_const_mul]
  congr 1
  ext s
  ring

/-- Zero analog filter produces a vanishing system kernel. -/
theorem systemKernel_zero_filter (T μ₀ : ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ (fun _ ↦ 0) pR mBar x t = 0 := by
  simp

/-- Zero receive-coil sensitivity produces a vanishing system kernel. -/
theorem systemKernel_zero_coil (T μ₀ : ℝ) (a : ℝ → ℝ)
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ a (fun _ ↦ 0) mBar x t = 0 := by
  simp

/-- Additivity of `systemKernel` in the temporal analog filter `a`. -/
theorem systemKernel_add_filter (T μ₀ : ℝ) (a₁ a₂ : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (ha₁ : IntegrableOn (fun s ↦ a₁ s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ))
      (Set.Icc (-T) T))
    (ha₂ : IntegrableOn (fun s ↦ a₂ s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ))
      (Set.Icc (-T) T)) :
    systemKernel T μ₀ (fun s ↦ a₁ s + a₂ s) pR mBar x t =
      systemKernel T μ₀ a₁ pR mBar x t + systemKernel T μ₀ a₂ pR mBar x t := by
  simp only [systemKernel_def, add_mul]
  exact integral_add ha₁ ha₂

/-- Scalar homogeneity of `systemKernel` in the temporal analog filter `a`. -/
theorem systemKernel_smul_filter (T μ₀ r : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ (fun s ↦ r * a s) pR mBar x t =
      r * systemKernel T μ₀ a pR mBar x t := by
  simp only [systemKernel_def, mul_assoc]
  exact integral_const_mul r _

/-- Additivity of `systemKernel` in the receive-coil sensitivity `pR`. -/
theorem systemKernel_add_coil (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR₁ pR₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hp₁ : IntegrableOn (fun s ↦ a s * (-μ₀ * ⟪pR₁ x, deriv (mBar x) (t - s)⟫_ℝ))
      (Set.Icc (-T) T))
    (hp₂ : IntegrableOn (fun s ↦ a s * (-μ₀ * ⟪pR₂ x, deriv (mBar x) (t - s)⟫_ℝ))
      (Set.Icc (-T) T)) :
    systemKernel T μ₀ a (fun y ↦ pR₁ y + pR₂ y) mBar x t =
      systemKernel T μ₀ a pR₁ mBar x t + systemKernel T μ₀ a pR₂ mBar x t := by
  simp only [systemKernel_def, inner_add_left, mul_add]
  exact integral_add hp₁ hp₂

/-- Scalar homogeneity of `systemKernel` in the receive-coil sensitivity `pR`. -/
theorem systemKernel_smul_coil (T μ₀ r : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ a (fun y ↦ r • pR y) mBar x t =
      r * systemKernel T μ₀ a pR mBar x t := by
  simp only [systemKernel_def, real_inner_smul_left]
  have hcongr :
      (fun s ↦ a s * (-μ₀ * (r * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ))) =
        fun s ↦ r * (a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ)) := by
    ext s
    ring
  rw [hcongr]
  exact integral_const_mul r _

/-- When `T < 0`, the filter support `[-T, T]` is empty and `systemKernel` vanishes. -/
theorem systemKernel_of_neg {T : ℝ} (hT : T < 0) (μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ a pR mBar x t = 0 := by
  have hempty : Set.Icc (-T) T = ∅ := Set.Icc_eq_empty (by linarith)
  simp [hempty]

/-- Time derivative of a linear magnetization trajectory `τ ↦ τ • v` equals `v`. -/
theorem deriv_linear_magnetization (v : EuclideanSpace ℝ (Fin 3)) (τ₀ : ℝ) :
    deriv (fun τ : ℝ ↦ τ • v) τ₀ = v := by
  have h : HasDerivAt (fun τ : ℝ ↦ τ • v) ((1 : ℝ) • v) τ₀ :=
    (hasDerivAt_id τ₀).smul_const v
  simpa using h.deriv

/-- Concrete closed-form evaluation of `systemKernel` for a constant analog filter `a _ = a₀`
over `[-T, T]` (`0 ≤ T`) and a linear magnetization `mBar x τ = τ • v`. -/
theorem systemKernel_const_filter_linear_moment {T : ℝ} (hT : 0 ≤ T) (μ₀ a₀ : ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    systemKernel T μ₀ (fun _ ↦ a₀) pR (fun _ τ ↦ τ • v) x t =
      2 * T * (a₀ * (-μ₀ * ⟪pR x, v⟫_ℝ)) := by
  simp_rw [systemKernel_def, deriv_linear_magnetization, setIntegral_const, smul_eq_mul,
    measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ T - -T)]
  ring

/-- The stationary MPI forward voltage operator
`v^P(t) = ∫ x in Ω, c(x) * S(x, t) dx` over field of view `Ω ⊆ ℝ³`. -/
noncomputable def staticVoltage (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, c x * S x t

/-- Definitional expansion of `staticVoltage`. -/
theorem staticVoltage_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    staticVoltage Ω c S t = ∫ x in Ω, c x * S x t :=
  rfl

/-- Application lemma for `staticVoltage`. -/
@[simp, grind =]
theorem staticVoltage_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    staticVoltage Ω c S t = ∫ x in Ω, c x * S x t :=
  rfl

/-- Zero particle concentration induces zero static voltage. -/
theorem staticVoltage_zero_conc (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    staticVoltage Ω (fun _ ↦ 0) S t = 0 := by
  simp

/-- Zero system kernel induces zero static voltage. -/
theorem staticVoltage_zero_kernel (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ) (t : ℝ) :
    staticVoltage Ω c (fun _ _ ↦ 0) t = 0 := by
  simp

/-- Nonnegativity of `staticVoltage` when `c` and `S(·, t)` are nonnegative on measurable `Ω`. -/
theorem staticVoltage_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {c : EuclideanSpace ℝ (Fin 3) → ℝ} {S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {t : ℝ}
    (hc : ∀ x ∈ Ω, 0 ≤ c x) (hS : ∀ x ∈ Ω, 0 ≤ S x t) :
    0 ≤ staticVoltage Ω c S t :=
  setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hc x hx) (hS x hx)

/-- Pointwise nonnegativity of `staticVoltage` without measurability assumptions on `Ω`. -/
theorem staticVoltage_nonneg_of_pointwise (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {c : EuclideanSpace ℝ (Fin 3) → ℝ} {S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {t : ℝ}
    (hc : ∀ x, 0 ≤ c x) (hS : ∀ x, 0 ≤ S x t) :
    0 ≤ staticVoltage Ω c S t :=
  integral_nonneg fun x ↦ mul_nonneg (hc x) (hS x)

/-- Additivity of `staticVoltage` in the concentration `c`. -/
theorem staticVoltage_add (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ)
    (hc₁ : IntegrableOn (fun x ↦ c₁ x * S x t) Ω)
    (hc₂ : IntegrableOn (fun x ↦ c₂ x * S x t) Ω) :
    staticVoltage Ω (fun x ↦ c₁ x + c₂ x) S t =
      staticVoltage Ω c₁ S t + staticVoltage Ω c₂ S t := by
  simp only [staticVoltage_def, add_mul]
  exact integral_add hc₁ hc₂

/-- Scalar homogeneity of `staticVoltage` in the concentration `c`. -/
theorem staticVoltage_smul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (r : ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    staticVoltage Ω (fun x ↦ r * c x) S t = r * staticVoltage Ω c S t := by
  simp only [staticVoltage_def, mul_assoc]
  exact integral_const_mul r _

/-- Additivity of `staticVoltage` in the system kernel `S`. -/
theorem staticVoltage_add_kernel (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S₁ S₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ)
    (hS₁ : IntegrableOn (fun x ↦ c x * S₁ x t) Ω)
    (hS₂ : IntegrableOn (fun x ↦ c x * S₂ x t) Ω) :
    staticVoltage Ω c (fun x s ↦ S₁ x s + S₂ x s) t =
      staticVoltage Ω c S₁ t + staticVoltage Ω c S₂ t := by
  simp only [staticVoltage_def, mul_add]
  exact integral_add hS₁ hS₂

/-- Scalar homogeneity of `staticVoltage` in the system kernel `S`. -/
theorem staticVoltage_smul_kernel (Ω : Set (EuclideanSpace ℝ (Fin 3))) (r : ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    staticVoltage Ω c (fun x s ↦ r * S x s) t = r * staticVoltage Ω c S t := by
  simp only [staticVoltage_def, mul_left_comm]
  exact integral_const_mul r _

/-- Monotonicity of `staticVoltage` with respect to concentration under a nonnegative kernel. -/
theorem staticVoltage_mono {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {c₁ c₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {t : ℝ}
    (hle : ∀ x ∈ Ω, c₁ x ≤ c₂ x) (hS : ∀ x ∈ Ω, 0 ≤ S x t)
    (hc₁ : IntegrableOn (fun x ↦ c₁ x * S x t) Ω)
    (hc₂ : IntegrableOn (fun x ↦ c₂ x * S x t) Ω) :
    staticVoltage Ω c₁ S t ≤ staticVoltage Ω c₂ S t :=
  setIntegral_mono_on hc₁ hc₂ hΩ fun x hx ↦ mul_le_mul_of_nonneg_right (hle x hx) (hS x hx)

/-- Fundamental stationary MPI forward equation combining `staticVoltage` with
`systemKernel`. -/
theorem staticVoltage_eq_filtered (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ) (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    staticVoltage Ω c (systemKernel T μ₀ a pR mBar) t =
      ∫ x in Ω, c x * ∫ s in Set.Icc (-T) T, a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ) :=
  rfl

/-- Fundamental stationary MPI forward equation with `-μ₀` factored out of the temporal
convolution integral. -/
theorem staticVoltage_eq_filtered_neg_mul (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ) (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    staticVoltage Ω c (systemKernel T μ₀ a pR mBar) t =
      ∫ x in Ω, c x * (-μ₀ * ∫ s in Set.Icc (-T) T, a s * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ) := by
  simp_rw [staticVoltage_def, systemKernel_eq_neg_mu_mul]

/-- Fubini exchange for the stationary MPI forward equation on `Ω × [-T, T]` when the joint
spatial-temporal integrand is integrable. -/
theorem staticVoltage_filtered_swap (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ) (T μ₀ : ℝ) (a : ℝ → ℝ)
    (pR : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (mBar : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hint : IntegrableOn
      (fun z : EuclideanSpace ℝ (Fin 3) × ℝ ↦
        c z.1 * (a z.2 * (-μ₀ * ⟪pR z.1, deriv (mBar z.1) (t - z.2)⟫_ℝ)))
      (Ω ×ˢ Set.Icc (-T) T)) :
    staticVoltage Ω c (systemKernel T μ₀ a pR mBar) t =
      ∫ s in Set.Icc (-T) T,
        a s * ∫ x in Ω, c x * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ) := by
  have hint' :
      IntegrableOn
        (fun z : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          c z.1 * (a z.2 * (-μ₀ * ⟪pR z.1, deriv (mBar z.1) (t - z.2)⟫_ℝ)))
        (Ω ×ˢ Set.Icc (-T) T) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have hprod :
      (∫ x in Ω, ∫ s in Set.Icc (-T) T,
        c x * (a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ))) =
        ∫ s in Set.Icc (-T) T, ∫ x in Ω,
          c x * (a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ)) := by
    rw [← setIntegral_prod _ hint', ← setIntegral_prod_swap]
    exact setIntegral_prod _ hint'.swap
  calc
    staticVoltage Ω c (systemKernel T μ₀ a pR mBar) t
      = ∫ x in Ω, ∫ s in Set.Icc (-T) T,
          c x * (a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ)) := by
        simp_rw [staticVoltage_def, systemKernel_def, ← integral_const_mul]
    _ = ∫ s in Set.Icc (-T) T, ∫ x in Ω,
          c x * (a s * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ)) := hprod
    _ = ∫ s in Set.Icc (-T) T,
          a s * ∫ x in Ω, c x * (-μ₀ * ⟪pR x, deriv (mBar x) (t - s)⟫_ℝ) := by
        congr 1
        ext s
        rw [← integral_const_mul]
        congr 1
        ext x
        ring

/-- The 3D unit cube `[0, 1]³ ⊂ ℝ³`. -/
def unitBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i, x i ∈ Set.Icc 0 1}

/-- Membership characterization for `unitBox`. -/
@[simp, grind =]
theorem mem_unitBox_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ unitBox ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 :=
  Iff.rfl

private theorem unitBox_eq_preimage_Icc :
    unitBox = WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 3 → ℝ) 1 := by
  ext x
  simp [unitBox, Pi.le_def, forall_and]

/-- `unitBox` is Borel measurable in `EuclideanSpace ℝ (Fin 3)`. -/
theorem measurableSet_unitBox : MeasurableSet unitBox := by
  rw [unitBox_eq_preimage_Icc]
  exact measurableSet_Icc.preimage (PiLp.volume_preserving_ofLp (Fin 3)).measurable

/-- The 3D unit cube `[0, 1]³` has Lebesgue volume `1`. -/
theorem volume_unitBox : volume unitBox = 1 := by
  rw [unitBox_eq_preimage_Icc,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

/-- The real-valued volume of the 3D unit cube `[0, 1]³` equals `1`. -/
theorem volume_real_unitBox : volume.real unitBox = 1 := by
  simp [measureReal_def, volume_unitBox]

/-- Concrete integral witness on `[0, 1]³`: constant concentration `c₀` and spatially constant,
temporally linear kernel `s₀ * t`. -/
theorem staticVoltage_unitBox_const (c₀ s₀ t : ℝ) :
    staticVoltage unitBox (fun _ ↦ c₀) (fun _ τ ↦ s₀ * τ) t = c₀ * (s₀ * t) := by
  simp [smul_eq_mul, volume_real_unitBox]

/-- Concrete 3D witness combining `staticVoltage` on `[0, 1]³` with `systemKernel` for constant
concentration `c₀`, constant coil sensitivity `p₀`, constant filter `a₀`, and linear
magnetization `τ ↦ τ • v`. -/
theorem staticVoltage_unitBox_const_systemKernel {T : ℝ} (hT : 0 ≤ T) (μ₀ a₀ c₀ : ℝ)
    (p₀ v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    staticVoltage unitBox (fun _ ↦ c₀)
        (systemKernel T μ₀ (fun _ ↦ a₀) (fun _ ↦ p₀) (fun _ τ ↦ τ • v)) t =
      c₀ * (2 * T * (a₀ * (-μ₀ * ⟪p₀, v⟫_ℝ))) := by
  simp_rw [staticVoltage_def, systemKernel_const_filter_linear_moment hT]
  simp [smul_eq_mul, volume_real_unitBox]

/-- Concrete spatially linear integral witness on `[0, 1]³`: `c(x) = x₀` with constant kernel
`S(x, t) = s₀` evaluates to `s₀ / 2`. -/
theorem staticVoltage_unitBox_linear_conc (s₀ t : ℝ) :
    staticVoltage unitBox (fun x ↦ x 0) (fun _ _ ↦ s₀) t = (1 / 2 : ℝ) * s₀ := by
  have hmem_emb : MeasurableEmbedding (@WithLp.toLp 2 (Fin 3 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  have hpre :
      ((@WithLp.toLp 2 (Fin 3 → ℝ)) '' Set.Icc (0 : Fin 3 → ℝ) 1) = unitBox := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro i
      exact ⟨hy.1 i, hy.2 i⟩
    · intro hx
      refine ⟨x.ofLp, ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩, rfl⟩
  have hcoord :
      (∫ x in unitBox, x 0) = ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, y 0 := by
    rw [← hpre, (PiLp.volume_preserving_toLp (Fin 3)).setIntegral_image_emb hmem_emb]
  have hpi :
      (∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, y 0) =
        ∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 2 → ℝ) 1, z.1 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
    have he_img :
        e '' Set.Icc (0 : Fin 3 → ℝ) 1 = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 2 → ℝ) 1 := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨hy.1 0, hy.2 0⟩, fun i ↦ hy.1 i.succ, fun i ↦ hy.2 i.succ⟩
      · rintro ⟨hz1, hz2⟩
        refine ⟨e.symm z, ⟨?_, ?_⟩, e.apply_symm_apply z⟩
        · intro i
          refine Fin.cases hz1.1 (fun j ↦ hz2.1 j) i
        · intro i
          refine Fin.cases hz1.2 (fun j ↦ hz2.2 j) i
    rw [← he_img, hmp.setIntegral_image_emb e.measurableEmbedding]
    rfl
  have hmul_one :
      (∫ z in Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin 2 → ℝ) 1, z.1) =
        (∫ u in Set.Icc (0 : ℝ) 1, u) * ∫ v in Set.Icc (0 : Fin 2 → ℝ) 1, (1 : ℝ) := by
    have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin 2 → ℝ)))
      (fun u : ℝ ↦ u) (fun _ : Fin 2 → ℝ ↦ (1 : ℝ))
      (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : Fin 2 → ℝ) 1)
    rw [← Measure.volume_eq_prod ℝ (Fin 2 → ℝ)] at hprod
    simpa only [mul_one] using hprod
  have h_id : (∫ u in Set.Icc (0 : ℝ) 1, u) = (1 / 2 : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  have h_tail : (∫ _ in Set.Icc (0 : Fin 2 → ℝ) 1, (1 : ℝ)) = 1 := by
    simp [measureReal_def, Real.volume_Icc_pi]
  rw [staticVoltage_def]
  simp_rw [integral_mul_const]
  rw [hcoord, hpi, hmul_one, h_id, h_tail, mul_one]

/-! ### 2. Dynamic concentration and piecewise-constant time partition -/

/-- The dynamic MPI forward voltage operator `v^P(t) = ∫ x in Ω, c(x, t) * S(x, t) dx` for a
time-dependent particle concentration `c(x, t)`. -/
noncomputable def dynamicVoltage (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, c x t * S x t

/-- Definitional expansion of `dynamicVoltage`. -/
theorem dynamicVoltage_def (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    dynamicVoltage Ω c S t = ∫ x in Ω, c x t * S x t :=
  rfl

/-- Application lemma for `dynamicVoltage`. -/
@[simp, grind =]
theorem dynamicVoltage_apply (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    dynamicVoltage Ω c S t = ∫ x in Ω, c x t * S x t :=
  rfl

/-- A time-independent concentration `c(x, t) = c(x)` reduces `dynamicVoltage` to
`staticVoltage`. -/
@[simp]
theorem dynamicVoltage_const_time (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    dynamicVoltage Ω (fun x _ ↦ c x) S t = staticVoltage Ω c S t :=
  rfl

/-- Additivity of `dynamicVoltage` in the time-dependent concentration `c`. -/
theorem dynamicVoltage_add (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ)
    (hc₁ : IntegrableOn (fun x ↦ c₁ x t * S x t) Ω)
    (hc₂ : IntegrableOn (fun x ↦ c₂ x t * S x t) Ω) :
    dynamicVoltage Ω (fun x s ↦ c₁ x s + c₂ x s) S t =
      dynamicVoltage Ω c₁ S t + dynamicVoltage Ω c₂ S t := by
  simp only [dynamicVoltage_def, add_mul]
  exact integral_add hc₁ hc₂

/-- Scalar homogeneity of `dynamicVoltage` in the time-dependent concentration `c`. -/
theorem dynamicVoltage_smul (Ω : Set (EuclideanSpace ℝ (Fin 3))) (r : ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    dynamicVoltage Ω (fun x s ↦ r * c x s) S t = r * dynamicVoltage Ω c S t := by
  simp only [dynamicVoltage_def, mul_assoc]
  exact integral_const_mul r _

/-- Nonnegativity of `dynamicVoltage` when `c(·, t)` and `S(·, t)` are nonnegative on measurable
`Ω`. -/
theorem dynamicVoltage_nonneg {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    {c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} {t : ℝ}
    (hc : ∀ x ∈ Ω, 0 ≤ c x t) (hS : ∀ x ∈ Ω, 0 ≤ S x t) :
    0 ≤ dynamicVoltage Ω c S t :=
  setIntegral_nonneg hΩ fun x hx ↦ mul_nonneg (hc x hx) (hS x hx)

/-- The coarse temporal coupling map `γ(t) = τ_i` on each subinterval `I_i = [τ_i, τ_{i+1})`,
totalized to `0` outside the union `⋃ i, [τ_i, τ_{i+1})`. -/
noncomputable def coarseTime {Nτ : ℕ} (τ : Fin (Nτ + 1) → ℝ) (t : ℝ) : ℝ :=
  @dite ℝ (∃ i : Fin Nτ, t ∈ Set.Ico (τ i.castSucc) (τ i.succ))
    (Classical.propDecidable _) (fun h ↦ τ h.choose.castSucc) (fun _ ↦ 0)

/-- Definitional expansion of `coarseTime`. -/
theorem coarseTime_def {Nτ : ℕ} (τ : Fin (Nτ + 1) → ℝ) (t : ℝ) :
    coarseTime τ t =
      @dite ℝ (∃ i : Fin Nτ, t ∈ Set.Ico (τ i.castSucc) (τ i.succ))
        (Classical.propDecidable _) (fun h ↦ τ h.choose.castSucc) (fun _ ↦ 0) :=
  rfl

/-- The half-open subintervals `[τ_i, τ_{i+1})` of an interval subdivision are pairwise disjoint. -/
theorem subinterval_pairwiseDisjoint {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) :
    (Set.univ : Set (Fin Nτ)).PairwiseDisjoint
      fun i : Fin Nτ ↦ Set.Ico (τ i.castSucc) (τ i.succ) :=
  Order.pairwiseDisjoint_Ico_castSucc_succ hτ.isIntervalSubdivision.monotone

/-- The half-open subintervals `[τ_i, τ_{i+1})` of an interval subdivision partition `[0, T)`. -/
theorem subinterval_iUnion_eq {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) :
    (⋃ i : Fin Nτ, Set.Ico (τ i.castSucc) (τ i.succ)) = Set.Ico 0 T :=
  hτ.isIntervalSubdivision.iUnion_Ico_castSucc_succ

/-- Appending the right endpoint `{T}` to `⋃ i, [τ_i, τ_{i+1})` recovers the closed interval
`[0, T]`. -/
theorem subinterval_iUnion_union_singleton {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) :
    (⋃ i : Fin Nτ, Set.Ico (τ i.castSucc) (τ i.succ)) ∪ {T} = Set.Icc 0 T :=
  hτ.isIntervalSubdivision.iUnion_Ico_castSucc_succ_union_singleton

/-- Every `t ∈ [0, T)` lies in a unique subinterval `[τ_i, τ_{i+1})` of `τ`. -/
theorem subinterval_existsUnique_mem {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T t : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) (ht : t ∈ Set.Ico 0 T) :
    ∃! i : Fin Nτ, t ∈ Set.Ico (τ i.castSucc) (τ i.succ) :=
  hτ.isIntervalSubdivision.existsUnique_mem_Ico ht

/-- On each subinterval `I_i = [τ_i, τ_{i+1})`, `coarseTime τ t` evaluates to the left endpoint
`τ_i`. -/
theorem coarseTime_eq_node_of_mem {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) {i : Fin Nτ} {t : ℝ}
    (ht : t ∈ Set.Ico (τ i.castSucc) (τ i.succ)) :
    coarseTime τ t = τ i.castSucc := by
  have hex : ∃ j : Fin Nτ, t ∈ Set.Ico (τ j.castSucc) (τ j.succ) := ⟨i, ht⟩
  rw [coarseTime, dite_eq_left hex]
  have htIco : t ∈ Set.Ico 0 T := by
    rw [← subinterval_iUnion_eq hτ]
    exact Set.mem_iUnion.2 ⟨i, ht⟩
  obtain ⟨k, _, hk_uniq⟩ := subinterval_existsUnique_mem hτ htIco
  have h1 : hex.choose = k := hk_uniq hex.choose hex.choose_spec
  have h2 : i = k := hk_uniq i ht
  rw [h1, h2]

/-- Evaluating `coarseTime τ t` on `[0, T)` via the unique cell index chosen by
`Order.IsIntervalSubdivision.existsUnique_mem_Ico`. -/
theorem coarseTime_apply_of_mem_Ico {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T t : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) (ht : t ∈ Set.Ico 0 T) :
    coarseTime τ t =
      τ ((hτ.isIntervalSubdivision.existsUnique_mem_Ico ht).choose).castSucc := by
  have hi := (hτ.isIntervalSubdivision.existsUnique_mem_Ico ht).choose_spec.1
  exact coarseTime_eq_node_of_mem hτ hi

/-- Every `t ∈ [0, T)` belongs to some cell `I_i` on which `coarseTime τ t = τ_i`. -/
theorem coarseTime_exists_mem_Ico {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T t : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) (ht : t ∈ Set.Ico 0 T) :
    ∃ i : Fin Nτ, t ∈ Set.Ico (τ i.castSucc) (τ i.succ) ∧ coarseTime τ t = τ i.castSucc := by
  let i := (hτ.isIntervalSubdivision.existsUnique_mem_Ico ht).choose
  have hi : t ∈ Set.Ico (τ i.castSucc) (τ i.succ) :=
    (hτ.isIntervalSubdivision.existsUnique_mem_Ico ht).choose_spec.1
  exact ⟨i, hi, coarseTime_eq_node_of_mem hτ hi⟩

/-- Outside `[0, T)`, `coarseTime τ t` is totalized to `0`. -/
theorem coarseTime_apply_of_not_mem_Ico {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T t : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) (ht : t ∉ Set.Ico 0 T) :
    coarseTime τ t = 0 := by
  have hnex : ¬ ∃ i : Fin Nτ, t ∈ Set.Ico (τ i.castSucc) (τ i.succ) := by
    rintro ⟨i, hi⟩
    apply ht
    rw [← subinterval_iUnion_eq hτ]
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  rw [coarseTime, dite_eq_right hnex]

/-- For `t ∈ [0, T)`, the coarse time `coarseTime τ t` also lies in `[0, T)`. -/
theorem mem_Ico_coarseTime {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T t : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) (ht : t ∈ Set.Ico 0 T) :
    coarseTime τ t ∈ Set.Ico 0 T := by
  obtain ⟨i, hi, hct⟩ := coarseTime_exists_mem_Ico hτ ht
  rw [hct]
  exact ⟨(hτ.isIntervalSubdivision.mem_Icc i.castSucc).1,
    lt_of_le_of_lt hi.1 (lt_of_lt_of_le hi.2 (hτ.isIntervalSubdivision.mem_Icc i.succ).2)⟩

/-- For `t ∈ [0, T)`, `coarseTime τ t ≤ t`. -/
theorem coarseTime_le_self {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T t : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) (ht : t ∈ Set.Ico 0 T) :
    coarseTime τ t ≤ t := by
  obtain ⟨i, hi, hct⟩ := coarseTime_exists_mem_Ico hτ ht
  exact hct ▸ hi.1

/-- On a strict subdivision `τ`, `coarseTime τ` fixes every left subinterval node `τ_i`. -/
theorem coarseTime_node_eq {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) (i : Fin Nτ) :
    coarseTime τ (τ i.castSucc) = τ i.castSucc :=
  coarseTime_eq_node_of_mem hτ ⟨le_rfl, hτ.apply_castSucc_lt_succ i⟩

/-- On `[0, T)`, `coarseTime τ` is idempotent. -/
theorem coarseTime_idem {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T t : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T) (ht : t ∈ Set.Ico 0 T) :
    coarseTime τ (coarseTime τ t) = coarseTime τ t := by
  obtain ⟨i, _, hct⟩ := coarseTime_exists_mem_Ico hτ ht
  rw [hct, coarseTime_node_eq hτ i]

/-- A time-dependent concentration `c(x, t)` is piecewise constant with respect to a temporal
partition `τ` if on every half-open cell `I_i = [τ_i, τ_{i+1})` it equals `c(x, τ_i)`. -/
def IsPiecewiseConstInTime {Nτ : ℕ} (τ : Fin (Nτ + 1) → ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ i : Fin Nτ, ∀ t ∈ Set.Ico (τ i.castSucc) (τ i.succ), ∀ x, c x t = c x (τ i.castSucc)

/-- Definitional expansion of `IsPiecewiseConstInTime`. -/
theorem isPiecewiseConstInTime_def {Nτ : ℕ} (τ : Fin (Nτ + 1) → ℝ)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsPiecewiseConstInTime τ c =
      (∀ i : Fin Nτ, ∀ t ∈ Set.Ico (τ i.castSucc) (τ i.succ), ∀ x, c x t = c x (τ i.castSucc)) :=
  rfl

/-- Characterization of `IsPiecewiseConstInTime`. -/
@[simp, grind =]
theorem isPiecewiseConstInTime_iff {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ}
    {c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} :
    IsPiecewiseConstInTime τ c ↔
      ∀ i : Fin Nτ, ∀ t ∈ Set.Ico (τ i.castSucc) (τ i.succ), ∀ x, c x t = c x (τ i.castSucc) :=
  Iff.rfl

/-- Any concentration `c` that is piecewise constant on `τ` satisfies `c(x, t) = c(x, γ(t))`
for every `t ∈ [0, T)`. -/
theorem isPiecewiseConstInTime_eq_coarseTime {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T)
    {c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hc : IsPiecewiseConstInTime τ c)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (x : EuclideanSpace ℝ (Fin 3)) :
    c x t = c x (coarseTime τ t) := by
  obtain ⟨i, hi, hct⟩ := coarseTime_exists_mem_Ico hτ ht
  rw [hct]
  exact hc i t hi x

/-- Sampling any concentration `c` along `coarseTime τ` yields a piecewise-constant concentration
on `τ`. -/
theorem isPiecewiseConstInTime_coarseTime {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T)
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsPiecewiseConstInTime τ (fun x t ↦ c x (coarseTime τ t)) := by
  intro i t ht x
  dsimp only
  rw [coarseTime_eq_node_of_mem hτ ht, coarseTime_node_eq hτ i]

/-- For a piecewise-constant concentration `c`, the dynamic MPI voltage on `I_i = [τ_i, τ_{i+1})`
reduces to the static forward voltage with frozen concentration `x ↦ c(x, τ_i)`. -/
theorem dynamicVoltage_eq_piecewiseStatic {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ}
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hc : IsPiecewiseConstInTime τ c)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) {i : Fin Nτ} {t : ℝ}
    (ht : t ∈ Set.Ico (τ i.castSucc) (τ i.succ)) :
    dynamicVoltage Ω c S t = staticVoltage Ω (fun x ↦ c x (τ i.castSucc)) S t := by
  simp only [dynamicVoltage_def, staticVoltage_def]
  congr 1
  ext x
  rw [hc i t ht x]

/-- Equivalence between `dynamicVoltage` for piecewise-constant `c` and the coarse-time
coupled forward model `v^P(t) = ∫ Ω c(x, γ(t)) S(x, t) dx` on `[0, T)`. -/
theorem dynamicVoltage_eq_coarseTime {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    {c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hc : IsPiecewiseConstInTime τ c)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) {t : ℝ} (ht : t ∈ Set.Ico 0 T) :
    dynamicVoltage Ω c S t = dynamicVoltage Ω (fun x s ↦ c x (coarseTime τ s)) S t := by
  simp only [dynamicVoltage_def]
  congr 1
  ext x
  rw [isPiecewiseConstInTime_eq_coarseTime hτ hc ht x]

/-- On each subinterval `I_i = [τ_i, τ_{i+1})`, the coarse-time dynamic voltage
`dynamicVoltage Ω (fun x s ↦ c x (coarseTime τ s)) S t` reduces to `staticVoltage` at `τ_i`. -/
theorem dynamicVoltage_coarseTime_eq_staticVoltage {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) {i : Fin Nτ} {t : ℝ}
    (ht : t ∈ Set.Ico (τ i.castSucc) (τ i.succ)) :
    dynamicVoltage Ω (fun x s ↦ c x (coarseTime τ s)) S t =
      staticVoltage Ω (fun x ↦ c x (τ i.castSucc)) S t := by
  simp only [dynamicVoltage_def, staticVoltage_def]
  congr 1
  ext x
  rw [coarseTime_eq_node_of_mem hτ ht]

/-- At any time `t`, the coarse-time dynamic voltage equals the static voltage evaluated at
concentration `x ↦ c(x, coarseTime τ t)`. -/
theorem dynamicVoltage_coarseTime_eq_staticVoltage_of_mem_Ico {Nτ : ℕ} (τ : Fin (Nτ + 1) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    dynamicVoltage Ω (fun x s ↦ c x (coarseTime τ s)) S t =
      staticVoltage Ω (fun x ↦ c x (coarseTime τ t)) S t :=
  rfl

/-- Uniform temporal partition of `[0, T]` into `Nτ` subintervals of equal length `T / Nτ`. -/
noncomputable def uniformPartition (Nτ : ℕ) (T : ℝ) (i : Fin (Nτ + 1)) : ℝ :=
  (i.val : ℝ) / Nτ * T

/-- Non-vacuity witness: for `0 < Nτ` and `0 < T`, `uniformPartition Nτ T` is a strict interval
subdivision of `[0, T]`. -/
theorem isStrictIntervalSubdivision_uniformPartition {Nτ : ℕ} (hN : 0 < Nτ) {T : ℝ} (hT : 0 < T) :
    Order.IsStrictIntervalSubdivision (uniformPartition Nτ T) 0 T := by
  have hNpos : (0 : ℝ) < Nτ := Nat.cast_pos.2 hN
  rw [Order.isStrictIntervalSubdivision_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    simp only [uniformPartition]
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.2 (Fin.lt_def.1 hij)) hNpos) hT
  · simp [uniformPartition]
  · simp [uniformPartition, hNpos.ne']

/-- Non-vacuity witness for `IsPiecewiseConstInTime` over `uniformPartition`. -/
theorem isPiecewiseConstInTime_uniformPartition_witness {Nτ : ℕ} (hN : 0 < Nτ) {T : ℝ}
    (hT : 0 < T) (c : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsPiecewiseConstInTime (uniformPartition Nτ T)
      (fun x t ↦ c x (coarseTime (uniformPartition Nτ T) t)) :=
  isPiecewiseConstInTime_coarseTime (isStrictIntervalSubdivision_uniformPartition hN hT) c

/-! ### 3. Motion model and coordinate-change operator equivalence -/

/-- Motion-coupled concentration `c(x, t) = c₀(Γ_t(x))` induced by a reference concentration `c₀`
and a time-dependent spatial motion family `Γ_t : ℝ³ → ℝ³`. -/
def motionConcentration (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Γ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  c₀ (Γ t x)

/-- Definitional expansion of `motionConcentration`. -/
theorem motionConcentration_def (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Γ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    motionConcentration c₀ Γ x t = c₀ (Γ t x) :=
  rfl

/-- Application lemma for `motionConcentration`. -/
@[simp, grind =]
theorem motionConcentration_apply (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Γ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    motionConcentration c₀ Γ x t = c₀ (Γ t x) :=
  rfl

/-- Motion-adapted continuous system kernel
`S_Γ(y, t) = |jacDet(t, y)| * S(Γ_t⁻¹(y), t)` obtained by changing spatial coordinates to the
reference frame. -/
noncomputable def motionSystemKernel (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (Γinv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (jacDet : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  |jacDet t y| * S (Γinv t y) t

/-- Definitional expansion of `motionSystemKernel`. -/
theorem motionSystemKernel_def (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (Γinv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (jacDet : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    motionSystemKernel S Γinv jacDet y t = |jacDet t y| * S (Γinv t y) t :=
  rfl

/-- Application lemma for `motionSystemKernel`. -/
@[simp, grind =]
theorem motionSystemKernel_apply (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (Γinv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (jacDet : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    motionSystemKernel S Γinv jacDet y t = |jacDet t y| * S (Γinv t y) t :=
  rfl

/-- Coordinate-change equivalence in the inverse-diffeomorphism formulation: if `Γinv t` maps `Ω`
diffeomorphically onto `Ω` with `Γ t (Γinv t y) = y` on `Ω` and Fréchet derivative `Dinv t y`,
then the dynamic voltage of `c₀(Γ_t(x))` equals the static voltage of the reference concentration
`c₀` against the motion-adapted kernel `motionSystemKernel`. -/
theorem dynamicVoltage_motion_eq_referenceVoltage
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Γ Γinv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Dinv : ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ)
    (hInj : Set.InjOn (Γinv t) Ω)
    (hImg : (Γinv t) '' Ω = Ω)
    (hDeriv : ∀ y ∈ Ω, HasFDerivWithinAt (Γinv t) (Dinv t y) Ω y)
    (hInv : ∀ y ∈ Ω, Γ t (Γinv t y) = y) :
    dynamicVoltage Ω (motionConcentration c₀ Γ) S t =
      staticVoltage Ω c₀ (motionSystemKernel S Γinv (fun r y ↦ (Dinv r y).det)) t := by
  have hcov :
      (∫ x in (Γinv t) '' Ω, c₀ (Γ t x) * S x t) =
        ∫ y in Ω, |(Dinv t y).det| * (c₀ (Γ t (Γinv t y)) * S (Γinv t y) t) := by
    simpa only [smul_eq_mul] using
      integral_image_eq_integral_abs_det_fderiv_smul volume hΩ hDeriv hInj
        (fun x ↦ c₀ (Γ t x) * S x t)
  simp only [dynamicVoltage_def, motionConcentration_apply, staticVoltage_def]
  conv_lhs => rw [← hImg, hcov]
  refine setIntegral_congr_fun hΩ fun y hy ↦ ?_
  rw [motionSystemKernel_apply, hInv y hy]
  ring

/-- Explicit integral form of `dynamicVoltage_motion_eq_referenceVoltage`. -/
theorem dynamicVoltage_motion_eq_integral_inv
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Γ Γinv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Dinv : ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ)
    (hInj : Set.InjOn (Γinv t) Ω)
    (hImg : (Γinv t) '' Ω = Ω)
    (hDeriv : ∀ y ∈ Ω, HasFDerivWithinAt (Γinv t) (Dinv t y) Ω y)
    (hInv : ∀ y ∈ Ω, Γ t (Γinv t y) = y) :
    dynamicVoltage Ω (motionConcentration c₀ Γ) S t =
      ∫ y in Ω, c₀ y * (|(Dinv t y).det| * S (Γinv t y) t) :=
  dynamicVoltage_motion_eq_referenceVoltage hΩ c₀ Γ Γinv Dinv S t hInj hImg hDeriv hInv

/-- Coordinate-change equivalence in the forward-diffeomorphism formulation: if `Γ t` maps `Ω`
diffeomorphically onto `Ω` with inverse `Γinv t`, Fréchet derivative `DΓ t x`, and nonvanishing
Jacobian determinant on `Ω`, then the dynamic voltage of `c₀(Γ_t(x))` equals the static voltage
of `c₀` against `y ↦ |(DΓ t (Γinv t y)).det|⁻¹ * S(Γinv t y, t)`. -/
theorem dynamicVoltage_motion_eq_staticVoltage
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Γ Γinv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (DΓ : ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ)
    (hInj : Set.InjOn (Γ t) Ω)
    (hImg : (Γ t) '' Ω = Ω)
    (hDeriv : ∀ x ∈ Ω, HasFDerivWithinAt (Γ t) (DΓ t x) Ω x)
    (hDet : ∀ x ∈ Ω, (DΓ t x).det ≠ 0)
    (hInv : ∀ x ∈ Ω, Γinv t (Γ t x) = x) :
    dynamicVoltage Ω (motionConcentration c₀ Γ) S t =
      ∫ y in Ω, c₀ y * (|(DΓ t (Γinv t y)).det|⁻¹ * S (Γinv t y) t) := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun y ↦ c₀ y * (|(DΓ t (Γinv t y)).det|⁻¹ * S (Γinv t y) t)
  have hcov :
      (∫ y in (Γ t) '' Ω, g y) = ∫ x in Ω, |(DΓ t x).det| * g (Γ t x) := by
    simpa only [smul_eq_mul] using
      integral_image_eq_integral_abs_det_fderiv_smul volume hΩ hDeriv hInj g
  change dynamicVoltage Ω (motionConcentration c₀ Γ) S t = ∫ y in Ω, g y
  rw [dynamicVoltage_def]
  conv_rhs => rw [← hImg, hcov]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  have hdet_ne : |(DΓ t x).det| ≠ 0 := abs_ne_zero.2 (hDet x hx)
  simp only [motionConcentration_apply, g, hInv x hx]
  calc
    c₀ (Γ t x) * S x t =
        (|(DΓ t x).det| * |(DΓ t x).det|⁻¹) * (c₀ (Γ t x) * S x t) := by
      rw [mul_inv_cancel₀ hdet_ne, one_mul]
    _ = |(DΓ t x).det| * (c₀ (Γ t x) * (|(DΓ t x).det|⁻¹ * S x t)) := by ring

/-- Algebraic Jacobian determinant identity: if `Dinv ∘L DΓ = id`, then `|Dinv.det| = |DΓ.det|⁻¹`
and `DΓ.det ≠ 0`. -/
theorem abs_det_inv_of_comp_eq_id
    {Dinv DΓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hcomp : Dinv.comp DΓ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) :
    |Dinv.det| = |DΓ.det|⁻¹ ∧ DΓ.det ≠ 0 := by
  have hlin : (Dinv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ
      (DΓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap hcomp
  have hmul : Dinv.det * DΓ.det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp, hlin,
      LinearMap.det_id]
  have hne : DΓ.det ≠ 0 := right_ne_zero_of_mul_eq_one hmul
  refine ⟨?_, hne⟩
  rw [eq_inv_of_mul_eq_one_left hmul, abs_inv]

/-- Coupling the coarse temporal partition `coarseTime τ` with a motion model `Γ`: on each
subinterval `I_i = [τ_i, τ_{i+1})`, the piecewise-constant dynamic voltage equals the static
reference integral against the time-frozen inverse motion kernel at `τ_i`. -/
theorem dynamicVoltage_coarseMotion_eq_referenceVoltage {Nτ : ℕ} {τ : Fin (Nτ + 1) → ℝ} {T : ℝ}
    (hτ : Order.IsStrictIntervalSubdivision τ 0 T)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : MeasurableSet Ω)
    (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Γ Γinv : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (Dinv : ℝ → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) {i : Fin Nτ} {t : ℝ}
    (ht : t ∈ Set.Ico (τ i.castSucc) (τ i.succ))
    (hInj : Set.InjOn (Γinv (τ i.castSucc)) Ω)
    (hImg : (Γinv (τ i.castSucc)) '' Ω = Ω)
    (hDeriv : ∀ y ∈ Ω, HasFDerivWithinAt (Γinv (τ i.castSucc)) (Dinv (τ i.castSucc) y) Ω y)
    (hInv : ∀ y ∈ Ω, Γ (τ i.castSucc) (Γinv (τ i.castSucc) y) = y) :
    dynamicVoltage Ω (fun x s ↦ motionConcentration c₀ Γ x (coarseTime τ s)) S t =
      ∫ y in Ω, c₀ y * (|(Dinv (τ i.castSucc) y).det| * S (Γinv (τ i.castSucc) y) t) := by
  have hfreeze :
      dynamicVoltage Ω (fun x s ↦ motionConcentration c₀ Γ x (coarseTime τ s)) S t =
        dynamicVoltage Ω (motionConcentration c₀ (fun _ ↦ Γ (τ i.castSucc))) S t := by
    simp only [dynamicVoltage_def, motionConcentration_apply, coarseTime_eq_node_of_mem hτ ht]
  rw [hfreeze]
  exact dynamicVoltage_motion_eq_integral_inv hΩ c₀ (fun _ ↦ Γ (τ i.castSucc))
    (fun _ ↦ Γinv (τ i.castSucc)) (fun _ ↦ Dinv (τ i.castSucc)) S t hInj hImg hDeriv hInv

/-- Every linear isometry equivalence of `ℝ³` has unit Jacobian determinant magnitude. -/
theorem abs_det_linearIsometryEquiv
    (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    |R.toContinuousLinearMap.det| = 1 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcoe :
      ⇑(b.map R) = (R.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        b.toBasis :=
    rfl
  have hdet :
      R.toContinuousLinearMap.det = b.toBasis.det (b.map R) := by
    have hcomp := b.toBasis.det_comp
      (R.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) b.toBasis
    rw [b.toBasis.det_self, mul_one, ← hcoe] at hcomp
    exact hcomp.symm
  rw [hdet]
  rcases OrthonormalBasis.det_to_matrix_orthonormalBasis_real b (b.map R) with h1 | h1
  · simp [h1]
  · simp [h1]

/-- Rigid affine motion in `ℝ³`: `Γ_t(x) = R_t(x) + b(t)`. -/
noncomputable def rigidMotion (R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  R t x + b t

/-- Inverse rigid affine motion in `ℝ³`: `Γ_t⁻¹(y) = R_t⁻¹(y - b(t))`. -/
noncomputable def rigidMotionInv (R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (R t).symm (y - b t)

/-- Rigid-motion coordinate change over `ℝ³`: since rigid motions are volume-preserving, the
dynamic voltage equals the reference integral with unit Jacobian factor. -/
theorem dynamicVoltage_rigidMotion_eq
    (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : ℝ → EuclideanSpace ℝ (Fin 3))
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    dynamicVoltage Set.univ (motionConcentration c₀ (rigidMotion R b)) S t =
      ∫ y in Set.univ, c₀ y * S (rigidMotionInv R b t y) t := by
  have hInj : Set.InjOn (rigidMotionInv R b t) Set.univ := by
    intro y₁ _ y₂ _ h
    simp only [rigidMotionInv] at h
    exact sub_left_inj.1 ((R t).symm.injective h)
  have hImg : (rigidMotionInv R b t) '' Set.univ = Set.univ := by
    ext x
    constructor
    · intro _
      exact Set.mem_univ x
    · intro _
      refine ⟨R t x + b t, Set.mem_univ _, ?_⟩
      simp [rigidMotionInv]
  have hDeriv : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      HasFDerivWithinAt (rigidMotionInv R b t) (R t).symm.toContinuousLinearMap Set.univ y := by
    intro y _
    have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z - b t)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) y :=
      (hasFDerivAt_id y).sub_const (b t)
    have hcomp : HasFDerivAt (rigidMotionInv R b t)
        ((R t).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) y :=
      (R t).symm.toContinuousLinearMap.hasFDerivAt.comp y hsub
    simpa only [ContinuousLinearMap.comp_id] using hcomp.hasFDerivWithinAt
  have hInv : ∀ y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))),
      rigidMotion R b t (rigidMotionInv R b t y) = y := by
    intro y _
    simp [rigidMotion, rigidMotionInv]
  have heq :=
    dynamicVoltage_motion_eq_integral_inv MeasurableSet.univ c₀ (rigidMotion R b)
      (rigidMotionInv R b) (fun s _ ↦ (R s).symm.toContinuousLinearMap) S t hInj hImg
      hDeriv hInv
  simpa only [abs_det_linearIsometryEquiv, one_mul] using heq

/-- Concrete translation motion witness on `ℝ³`: `Γ_t(x) = x + u(t)`. -/
theorem dynamicVoltage_translation_eq
    (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 3))
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    dynamicVoltage Set.univ (motionConcentration c₀ (fun s x ↦ x + u s)) S t =
      ∫ y in Set.univ, c₀ y * S (y - u t) t := by
  have heq := dynamicVoltage_rigidMotion_eq c₀ (fun _ ↦ LinearIsometryEquiv.refl ℝ _) u S t
  change dynamicVoltage Set.univ (motionConcentration c₀ (fun s x ↦ x + u s)) S t =
    ∫ y in Set.univ, c₀ y * S (y - u t) t at heq
  exact heq

private lemma rotZ_coord_cancel (θ x₀ x₁ : ℝ) :
    Real.cos (-θ) * (Real.cos θ * x₀ - Real.sin θ * x₁) -
        Real.sin (-θ) * (Real.sin θ * x₀ + Real.cos θ * x₁) = x₀ ∧
      Real.sin (-θ) * (Real.cos θ * x₀ - Real.sin θ * x₁) +
        Real.cos (-θ) * (Real.sin θ * x₀ + Real.cos θ * x₁) = x₁ := by
  have hs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_neg, Real.sin_neg]
  constructor
  · calc
      Real.cos θ * (Real.cos θ * x₀ - Real.sin θ * x₁) -
          -Real.sin θ * (Real.sin θ * x₀ + Real.cos θ * x₁)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x₀ := by ring
      _ = x₀ := by rw [hs, one_mul]
  · calc
      -Real.sin θ * (Real.cos θ * x₀ - Real.sin θ * x₁) +
          Real.cos θ * (Real.sin θ * x₀ + Real.cos θ * x₁)
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * x₁ := by ring
      _ = x₁ := by rw [hs, one_mul]

/-- 3D rotation around the `z`-axis by angle `θ` as a linear isometry equivalence of `ℝ³`. -/
noncomputable def rotZ (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x :=
    !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2]
  invFun x :=
    !₂[Real.cos (-θ) * x 0 - Real.sin (-θ) * x 1, Real.sin (-θ) * x 0 + Real.cos (-θ) * x 1, x 2]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply] <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply] <;> ring
  left_inv x := by
    ext i
    fin_cases i
    · exact (rotZ_coord_cancel θ (x 0) (x 1)).1
    · exact (rotZ_coord_cancel θ (x 0) (x 1)).2
    · rfl
  right_inv x := by
    ext i
    fin_cases i
    · simpa [neg_neg] using (rotZ_coord_cancel (-θ) (x 0) (x 1)).1
    · simpa [neg_neg] using (rotZ_coord_cancel (-θ) (x 0) (x 1)).2
    · rfl
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    have hs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
        (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 + x 2 ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    calc
      (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
          (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 + x 2 ^ 2
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (x 0 ^ 2 + x 1 ^ 2) + x 2 ^ 2 := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hs, one_mul]

/-- The inverse of `rotZ θ` is `rotZ (-θ)`. -/
@[simp]
theorem rotZ_symm (θ : ℝ) : (rotZ θ).symm = rotZ (-θ) := by
  ext x
  rfl

/-- Application formula for `rotZ θ`. -/
@[simp]
theorem rotZ_apply (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    rotZ θ x =
      !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1, x 2] :=
  rfl

/-- Any 3D open ball centered at the origin is invariant under `rotZ θ`. -/
theorem rotZ_image_ball (θ r : ℝ) :
    (rotZ θ) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r = Metric.ball 0 r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    simpa [Metric.mem_ball, dist_zero_right] using hx
  · intro hy
    refine ⟨rotZ (-θ) y, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
      simpa [Metric.mem_ball, dist_zero_right] using hy
    · rw [← rotZ_symm θ, LinearIsometryEquiv.apply_symm_apply]

/-- Bounded-domain rotating-cylinder witness: for a spatial ball `Ω = ball 0 r` in `ℝ³` under
uniform rotation `Γ_t = rotZ (ω * t)`, the dynamic MPI voltage equals the reference static
integral with rotated sensitivity kernel `S(rotZ (-(ω * t)) y, t)`. -/
theorem dynamicVoltage_rotZ_ball_eq (r ω : ℝ)
    (c₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (S : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) (t : ℝ) :
    dynamicVoltage (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
        (motionConcentration c₀ (fun s x ↦ rotZ (ω * s) x)) S t =
      ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r, c₀ y * S (rotZ (-(ω * t)) y) t := by
  have hInj :
      Set.InjOn (rotZ (-(ω * t))) (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r) :=
    (rotZ (-(ω * t))).injective.injOn
  have hImg :
      (rotZ (-(ω * t))) '' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r :=
    rotZ_image_ball (-(ω * t)) r
  have hDeriv :
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        HasFDerivWithinAt (rotZ (-(ω * t))) (rotZ (-(ω * t))).toContinuousLinearMap
          (Metric.ball 0 r) y :=
    fun y _ ↦ (rotZ (-(ω * t))).toContinuousLinearMap.hasFDerivWithinAt
  have hInv :
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r,
        rotZ (ω * t) (rotZ (-(ω * t)) y) = y := by
    intro y _
    rw [← rotZ_symm (ω * t), LinearIsometryEquiv.apply_symm_apply]
  have heq :=
    dynamicVoltage_motion_eq_integral_inv measurableSet_ball c₀
      (fun s x ↦ rotZ (ω * s) x) (fun s y ↦ rotZ (-(ω * s)) y)
      (fun s _ ↦ (rotZ (-(ω * s))).toContinuousLinearMap) S t hInj hImg hDeriv hInv
  simpa only [abs_det_linearIsometryEquiv, one_mul] using heq

end Papers.arxiv_2401_14202
