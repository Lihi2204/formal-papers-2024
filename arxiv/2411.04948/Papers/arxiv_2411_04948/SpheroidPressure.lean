/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Bonavia, S. Chockalingam, T. Cohen,
   "On the Nonlinear Eshelby Inclusion Problem and its Isomorphic Growth Limit",
   arXiv:2411.04948 (v1), https://arxiv.org/abs/2411.04948. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04948.Defs
public import Papers.arxiv_2411_04948.SurfaceCalculus
public import Papers.arxiv_2411_04948.SpheroidSolution

import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spheroidal Inclusion Pressure Derivation

Formalizes the inclusion-pressure derivation for a growing spheroid under standard Lean axioms,
covering the interface kinematics `∂x/∂J*_I`, outward unit normal `n`, deviatoric traction
`B^d n`, the surface integral `∫_{∂𝒟_I} (B^d n · ∂x/∂J*_I) da`, and the dimensional and
dimensionless inclusion pressure identities `p_I` and `p_I / μ`.

## Main declarations

* `Papers.arxiv_2411_04948.spheroidDeformedAspect`: deformed aspect ratio
  `φ₀(J) = J Φ₀ / α₀(J)³`.
* `Papers.arxiv_2411_04948.spheroidSurfParam`: deformed spheroidal interface parameterization.
* `Papers.arxiv_2411_04948.spheroidDxdJStar`, `hasDerivAt_spheroidSurfParam_JStar`: interface
  growth-rate vector `∂x/∂J*_I` and exact `HasDerivAt` proof.
* `Papers.arxiv_2411_04948.spheroidOutwardNormal`, `spheroidOutwardNormal_parallel_cross`:
  outward unit normal `n` and its parallel relation to coordinate tangent cross products.
* `Papers.arxiv_2411_04948.spheroidBn_eq`, `spheroidBndot_eq`,
  `spheroidBn_surface_integral_eq`: exact deviatoric traction `B^d n`, inner product
  `B^d n · ∂x/∂J*_I`, and 2D Hausdorff surface integral over `∂𝒟_I`.
* `Papers.arxiv_2411_04948.spheroidPressure_eq`: dimensional and dimensionless inclusion
  pressure identities `p_I` and `p_I / μ`.

## Source correspondence

Corresponds to `arXiv:2411.04948v1`:
* Section 3.6: Eqs. (38c) and (38f).
* Appendix A: Eqs. (A.6)–(A.11).
-/

public section

namespace Papers.arxiv_2411_04948

noncomputable section

open MeasureTheory Filter Set Real Matrix
open scoped Topology Interval

private lemma volume_preserving_e2 :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1))
      volume (volume.prod volume) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) = e by ext p <;> rfl]
  exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private lemma e2_measurableEmbedding :
    MeasurableEmbedding (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  rw [show (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) = e by ext p <;> rfl]
  exact e.measurableEmbedding

private lemma setIntegral_Ioo_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Ioc_eq_integral_Ioo]

private lemma integrableOn_interfaceSurface_of_prod {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hgi : IntegrableOn (fun p : ℝ × ℝ ↦
      sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
        sin p.2 ^ 2 * sin p.1 ^ 2 / φ₂ ^ 2 + cos p.2 ^ 2 / φ₃ ^ 2) *
        g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![p.1, p.2])))
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume)) :
    IntegrableOn g (interfaceSurface a₁ φ₂ φ₃) μHE[2] := by
  let box₂ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Ioo 0 (2 * π) ∧ p 1 ∈ Ioo 0 π}
  have hbox₂_m : MeasurableSet box₂ :=
    (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable).inter
      (measurableSet_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.measurable)
  obtain ⟨hinj, hae⟩ := ellipsoidSurfParam_injOn_and_ae_eq ha₁ hφ₂ hφ₃
  have hdiff : ∀ p ∈ box₂, DifferentiableAt ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p :=
    fun p _ ↦ (hasFDerivAt_ellipsoidSurfParam a₁ φ₂ φ₃ p).differentiableAt
  have hfinj : ∀ p ∈ box₂, Function.Injective (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p) :=
    fun p hp ↦ by
      refine (LinearMap.normDet_ne_zero_tfae
        (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p : _ →ₗ[ℝ] _)).out 1 5 |>.mp ?_
      rw [normDet_fderiv_ellipsoidSurfParam ha₁ hφ₂ hφ₃ hp.2]
      have hsinv := Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2
      have hrad := ellipsoidNormalSq_pos hφ₂.ne' hφ₃.ne' (p 0) (p 1)
      positivity
  rw [integrableOn_congr_set_ae hae.symm]
  change IntegrableOn g (ellipsoidSurfParam a₁ φ₂ φ₃ '' box₂) μHE[2]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hInt_eq := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul
    hbox₂_m hdiff hfinj hinj g
  rw [hfin] at hInt_eq
  rw [hInt_eq]
  have hbox₂_eq : box₂ = (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) ⁻¹'
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) := by ext p; simp [box₂, mem_prod]
  let h : ℝ × ℝ → ℝ := fun q ↦ φ₂ * φ₃ * a₁ ^ 2 *
    (sin q.2 * Real.sqrt (sin q.2 ^ 2 * cos q.1 ^ 2 +
      sin q.2 ^ 2 * sin q.1 ^ 2 / φ₂ ^ 2 + cos q.2 ^ 2 / φ₃ ^ 2) *
      g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2])))
  have hInt_h : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ h (p 0, p 1)) box₂ := by
    rw [hbox₂_eq]
    change IntegrableOn (h ∘ fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1))
      ((fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) ⁻¹' (Ioo 0 (2 * π) ×ˢ Ioo 0 π))
    rw [volume_preserving_e2.integrableOn_comp_preimage e2_measurableEmbedding]
    exact hgi.const_mul (φ₂ * φ₃ * a₁ ^ 2)
  refine hInt_h.congr_fun (fun p hp ↦ ?_) hbox₂_m
  have hp_eq : WithLp.toLp 2 ![p 0, p 1] = p := by ext j; fin_cases j <;> simp
  rw [normDet_fderiv_ellipsoidSurfParam ha₁ hφ₂ hφ₃ hp.2, smul_eq_mul]
  dsimp [h]; rw [hp_eq]; ring

/-! ### 1. Deformed Aspect Ratio, Interface Parameterization & Growth Velocity -/

/-- Deformed spheroidal aspect ratio `φ₀(J) = J Φ₀ / α₀(J)³` solving Eq. (38c). -/
def spheroidDeformedAspect (Φ₀ : ℝ) (α₀ : ℝ → ℝ) (J : ℝ) : ℝ :=
  J * Φ₀ / α₀ J ^ 3

/-- Definitional unfolding of `spheroidDeformedAspect`. -/
theorem spheroidDeformedAspect_def (Φ₀ : ℝ) (α₀ : ℝ → ℝ) (J : ℝ) :
    spheroidDeformedAspect Φ₀ α₀ J = J * Φ₀ / α₀ J ^ 3 := by
  rfl

/-- Parameterization of the deformed spheroidal interface `∂𝒟_I` at `Λ = 1`
(Eq. (A.1b) with `a₁ = A₁ α₀(J)` and aspect ratios `(1, 1, φ₀(J))`). -/
def spheroidSurfParam (A₁ Φ₀ : ℝ) (α₀ : ℝ → ℝ) (J : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  ellipsoidSurfParam (A₁ * α₀ J) 1 (spheroidDeformedAspect Φ₀ α₀ J) p

/-- Definitional unfolding of `spheroidSurfParam`. -/
theorem spheroidSurfParam_def (A₁ Φ₀ : ℝ) (α₀ : ℝ → ℝ) (J : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spheroidSurfParam A₁ Φ₀ α₀ J p =
      ellipsoidSurfParam (A₁ * α₀ J) 1 (spheroidDeformedAspect Φ₀ α₀ J) p := by
  rfl

@[simp]
theorem spheroidSurfParam_zero (A₁ Φ₀ : ℝ) (α₀ : ℝ → ℝ) (J : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spheroidSurfParam A₁ Φ₀ α₀ J p 0 = A₁ * α₀ J * sin (p 1) * cos (p 0) := by
  rw [spheroidSurfParam_def, ellipsoidSurfParam_zero]

@[simp]
theorem spheroidSurfParam_one (A₁ Φ₀ : ℝ) (α₀ : ℝ → ℝ) (J : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spheroidSurfParam A₁ Φ₀ α₀ J p 1 = A₁ * α₀ J * sin (p 1) * sin (p 0) := by
  rw [spheroidSurfParam_def, ellipsoidSurfParam_one, mul_one]

@[simp]
theorem spheroidSurfParam_two (A₁ Φ₀ : ℝ) (α₀ : ℝ → ℝ) (J : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spheroidSurfParam A₁ Φ₀ α₀ J p 2 =
      A₁ * α₀ J * spheroidDeformedAspect Φ₀ α₀ J * cos (p 1) := by
  rw [spheroidSurfParam_def, ellipsoidSurfParam_two]

/-- `spheroidSurfParam` agrees with `spheroidDefCoord` at `Λ = 1` (Eq. (A.1b)). -/
theorem spheroidSurfParam_eq_spheroidDefCoord (A₁ Φ₀ : ℝ) (α₀ : ℝ → ℝ) (J : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    spheroidSurfParam A₁ Φ₀ α₀ J p =
      spheroidDefCoord A₁ α₀ (spheroidDeformedAspect Φ₀ α₀) J (p 0) (p 1) := by
  ext j; fin_cases j <;> simp [spheroidDefCoord_def]

/-- Interface growth-rate vector `∂x/∂J*_I` for a spheroid (Appendix A, Eq. (A.6)). -/
def spheroidDxdJStar (A₁ Φ₀ α₀Val dα₀ JStarI u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let φ₀ := JStarI * Φ₀ / α₀Val ^ 3
  WithLp.toLp 2 ![A₁ * dα₀ * sin v * cos u, A₁ * dα₀ * sin v * sin u,
    A₁ * (α₀Val / JStarI - 2 * dα₀) * φ₀ * cos v]

/-- Definitional unfolding of `spheroidDxdJStar`. -/
theorem spheroidDxdJStar_def (A₁ Φ₀ α₀Val dα₀ JStarI u v : ℝ) :
    spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI u v =
      let φ₀ := JStarI * Φ₀ / α₀Val ^ 3
      WithLp.toLp 2 ![A₁ * dα₀ * sin v * cos u, A₁ * dα₀ * sin v * sin u,
        A₁ * (α₀Val / JStarI - 2 * dα₀) * φ₀ * cos v] := by
  rfl

@[simp]
theorem spheroidDxdJStar_zero (A₁ Φ₀ α₀Val dα₀ JStarI u v : ℝ) :
    spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI u v 0 = A₁ * dα₀ * sin v * cos u := by
  rfl

@[simp]
theorem spheroidDxdJStar_one (A₁ Φ₀ α₀Val dα₀ JStarI u v : ℝ) :
    spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI u v 1 = A₁ * dα₀ * sin v * sin u := by
  rfl

@[simp]
theorem spheroidDxdJStar_two (A₁ Φ₀ α₀Val dα₀ JStarI u v : ℝ) :
    spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI u v 2 =
      A₁ * (α₀Val / JStarI - 2 * dα₀) * (JStarI * Φ₀ / α₀Val ^ 3) * cos v := by
  rfl

/-- Exact `J*_I`-derivative of `spheroidSurfParam` (Appendix A, Eq. (A.6)). -/
theorem hasDerivAt_spheroidSurfParam_JStar {A₁ Φ₀ JStarI dα₀ : ℝ} {α₀ : ℝ → ℝ}
    (hα₀_pos : 0 < α₀ JStarI) (hJ : JStarI ≠ 0) (hdα₀ : HasDerivAt α₀ dα₀ JStarI)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun J ↦ spheroidSurfParam A₁ Φ₀ α₀ J p)
      (spheroidDxdJStar A₁ Φ₀ (α₀ JStarI) dα₀ JStarI (p 0) (p 1)) JStarI := by
  have hd0 : HasDerivAt (fun J ↦ A₁ * α₀ J * sin (p 1) * cos (p 0))
      (A₁ * dα₀ * sin (p 1) * cos (p 0)) JStarI :=
    ((hdα₀.const_mul A₁).mul_const (sin (p 1))).mul_const (cos (p 0))
  have hd1 : HasDerivAt (fun J ↦ A₁ * α₀ J * sin (p 1) * sin (p 0))
      (A₁ * dα₀ * sin (p 1) * sin (p 0)) JStarI :=
    ((hdα₀.const_mul A₁).mul_const (sin (p 1))).mul_const (sin (p 0))
  have hnum : HasDerivAt (fun J ↦ J * Φ₀) Φ₀ JStarI := by
    simpa using (hasDerivAt_id JStarI).mul_const Φ₀
  have hden : HasDerivAt (fun J ↦ α₀ J ^ 3) (3 * α₀ JStarI ^ 2 * dα₀) JStarI := by
    have h := (hasDerivAt_pow 3 (α₀ JStarI)).comp JStarI hdα₀
    simpa [Function.comp_def, Nat.cast_ofNat] using h
  have hφ : HasDerivAt (spheroidDeformedAspect Φ₀ α₀)
      ((Φ₀ * α₀ JStarI ^ 3 - (JStarI * Φ₀) * (3 * α₀ JStarI ^ 2 * dα₀)) /
        (α₀ JStarI ^ 3) ^ 2) JStarI :=
    hnum.div hden (pow_ne_zero 3 hα₀_pos.ne')
  have hd2_raw : HasDerivAt (fun J ↦ A₁ * α₀ J * spheroidDeformedAspect Φ₀ α₀ J * cos (p 1))
      ((A₁ * dα₀ * spheroidDeformedAspect Φ₀ α₀ JStarI +
        A₁ * α₀ JStarI * ((Φ₀ * α₀ JStarI ^ 3 - (JStarI * Φ₀) * (3 * α₀ JStarI ^ 2 * dα₀)) /
          (α₀ JStarI ^ 3) ^ 2)) * cos (p 1)) JStarI :=
    (((hdα₀.const_mul A₁).mul hφ).mul_const (cos (p 1)))
  have hd2 : HasDerivAt (fun J ↦ A₁ * α₀ J * spheroidDeformedAspect Φ₀ α₀ J * cos (p 1))
      (A₁ * (α₀ JStarI / JStarI - 2 * dα₀) * (JStarI * Φ₀ / α₀ JStarI ^ 3) * cos (p 1))
      JStarI := by
    refine hd2_raw.congr_deriv ?_
    rw [spheroidDeformedAspect_def]
    field_simp [hα₀_pos.ne', hJ]
    ring
  let e0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let e2 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  refine (((hd0.smul_const e0).add (hd1.smul_const e1)).add
      (hd2.smul_const e2)).congr_of_eventuallyEq (Eventually.of_forall fun J ↦ ?_)
      |>.congr_deriv ?_
  · ext j; fin_cases j <;> simp [e0, e1, e2]
  · ext j; fin_cases j <;> simp [e0, e1, e2]

/-! ### 2. Spheroidal Outward Unit Normal & Tangent Cross Product -/

/-- Outward unit normal `n` to the spheroidal interface with aspect ratio `φ₀` at `(u, v)`
(Appendix A, Eq. (A.7)). -/
def spheroidOutwardNormal (φ₀ u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ellipsoidOutwardNormal 1 φ₀ u v

/-- Definitional unfolding of `spheroidOutwardNormal`. -/
theorem spheroidOutwardNormal_def (φ₀ u v : ℝ) :
    spheroidOutwardNormal φ₀ u v = ellipsoidOutwardNormal 1 φ₀ u v := by
  rfl

/-- Explicit simplified formula for `spheroidOutwardNormal` (Appendix A, Eq. (A.7)). -/
theorem spheroidOutwardNormal_eq (φ₀ u v : ℝ) :
    spheroidOutwardNormal φ₀ u v =
      let s := Real.sqrt (sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2)
      WithLp.toLp 2 ![sin v * cos u / s, sin v * sin u / s, cos v / (φ₀ * s)] := by
  rw [spheroidOutwardNormal_def, ellipsoidOutwardNormal_def]
  have hrad : sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / 1 ^ 2 + cos v ^ 2 / φ₀ ^ 2 =
      sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2 := by
    rw [one_pow, div_one]; linear_combination sin v ^ 2 * cos_sq_add_sin_sq u
  simp only [hrad, one_mul]

/-- `spheroidOutwardNormal φ₀ u v` has unit norm whenever `φ₀ ≠ 0`. -/
theorem norm_spheroidOutwardNormal {φ₀ : ℝ} (hφ₀ : φ₀ ≠ 0) (u v : ℝ) :
    ‖spheroidOutwardNormal φ₀ u v‖ = 1 :=
  norm_ellipsoidOutwardNormal one_ne_zero hφ₀ u v

/-- Cross products of the tangent vectors `∂x/∂u` and `∂x/∂v` of `ellipsoidSurfParam a₁ 1 φ₀`
are parallel to `spheroidOutwardNormal` (Appendix A, Eq. (A.7)). -/
theorem spheroidOutwardNormal_parallel_cross {a₁ φ₀ : ℝ} (hφ₀ : φ₀ ≠ 0) (u v : ℝ) :
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
    let dxdu := (fderiv ℝ (ellipsoidSurfParam a₁ 1 φ₀) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp
    let dxdv := (fderiv ℝ (ellipsoidSurfParam a₁ 1 φ₀) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp
    let s := Real.sqrt (sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2)
    crossProduct dxdu dxdv =
        (-(φ₀ * a₁ ^ 2 * sin v * s)) • (spheroidOutwardNormal φ₀ u v).ofLp ∧
      crossProduct dxdv dxdu =
        (φ₀ * a₁ ^ 2 * sin v * s) • (spheroidOutwardNormal φ₀ u v).ofLp := by
  intro p dxdu dxdv s
  have hrad : sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / 1 ^ 2 + cos v ^ 2 / φ₀ ^ 2 =
      sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2 := by
    rw [one_pow, div_one]; linear_combination sin v ^ 2 * cos_sq_add_sin_sq u
  have h := ellipsoidOutwardNormal_parallel_cross (a₁ := a₁) one_ne_zero hφ₀ u v
  dsimp only at h
  dsimp only [p, dxdu, dxdv, s]
  simpa only [spheroidOutwardNormal_def, hrad, one_mul] using h

/-- Cross products of the tangent vectors of `spheroidSurfParam A₁ Φ₀ α₀ J` are parallel to
`spheroidOutwardNormal` (Appendix A, Eq. (A.7)). -/
theorem spheroidSurfParam_parallel_cross {A₁ Φ₀ J : ℝ} {α₀ : ℝ → ℝ}
    (hΦ₀ : Φ₀ ≠ 0) (hα₀ : α₀ J ≠ 0) (hJ : J ≠ 0) (u v : ℝ) :
    let φ₀ := spheroidDeformedAspect Φ₀ α₀ J
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
    let dxdu := (fderiv ℝ (spheroidSurfParam A₁ Φ₀ α₀ J) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp
    let dxdv := (fderiv ℝ (spheroidSurfParam A₁ Φ₀ α₀ J) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp
    let s := Real.sqrt (sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2)
    crossProduct dxdu dxdv =
        (-(φ₀ * (A₁ * α₀ J) ^ 2 * sin v * s)) • (spheroidOutwardNormal φ₀ u v).ofLp ∧
      crossProduct dxdv dxdu =
        (φ₀ * (A₁ * α₀ J) ^ 2 * sin v * s) • (spheroidOutwardNormal φ₀ u v).ofLp := by
  intro φ₀ p dxdu dxdv s
  have hφ₀ : φ₀ ≠ 0 := by
    dsimp [φ₀]; rw [spheroidDeformedAspect_def]
    exact div_ne_zero (mul_ne_zero hJ hΦ₀) (pow_ne_zero 3 hα₀)
  have hfn : spheroidSurfParam A₁ Φ₀ α₀ J = ellipsoidSurfParam (A₁ * α₀ J) 1 φ₀ :=
    funext fun q ↦ spheroidSurfParam_def A₁ Φ₀ α₀ J q
  dsimp [dxdu, dxdv]; rw [hfn]
  exact spheroidOutwardNormal_parallel_cross (a₁ := A₁ * α₀ J) hφ₀ u v

/-! ### 3. Deviatoric Traction, Inner Product & Surface Integral (Appendix A, Eqs. (A.8)–(A.10)) -/

/-- Exact deviatoric traction vector `B^d n` on the spheroidal inclusion interface
(Appendix A, Eq. (A.8)). -/
theorem spheroidBn_eq {Φ₀ φ₀ : ℝ} (hΦ₀ : 0 < Φ₀) (hφ₀ : 0 < φ₀) (u v : ℝ) :
    let B := leftCauchyGreen (spheroidInclusionFe Φ₀ φ₀)
    let n := spheroidOutwardNormal φ₀ u v
    let s := Real.sqrt (sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2)
    Elasticity.deviatoric B *ᵥ n =
      (((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) / (3 * s)) •
        ![sin v * cos u, sin v * sin u, -(2 / φ₀) * cos v] := by
  intro B n s
  have hrad_pos : 0 < sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2 := by
    have h := ellipsoidNormalSq_pos one_ne_zero hφ₀.ne' u v
    rwa [one_pow, div_one,
      show sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 + cos v ^ 2 / φ₀ ^ 2 =
        sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2 by
      linear_combination sin v ^ 2 * cos_sq_add_sin_sq u] at h
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  have hr1 : (Φ₀ / φ₀) ^ (1 / 3 : ℝ) * (Φ₀ / φ₀) ^ (1 / 3 : ℝ) = (Φ₀ / φ₀) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add (div_pos hΦ₀ hφ₀)]; norm_num
  have hr2 : (φ₀ / Φ₀) ^ (2 / 3 : ℝ) * (φ₀ / Φ₀) ^ (2 / 3 : ℝ) = (φ₀ / Φ₀) ^ (4 / 3 : ℝ) := by
    rw [← Real.rpow_add (div_pos hφ₀ hΦ₀)]; norm_num
  have hn_eq : n = WithLp.toLp 2 ![sin v * cos u / s, sin v * sin u / s, cos v / (φ₀ * s)] :=
    spheroidOutwardNormal_eq φ₀ u v
  have hB_diag : B = Matrix.diagonal
      ![(Φ₀ / φ₀) ^ (2 / 3 : ℝ), (Φ₀ / φ₀) ^ (2 / 3 : ℝ), (φ₀ / Φ₀) ^ (4 / 3 : ℝ)] := by
    dsimp [B]
    rw [leftCauchyGreen_def, spheroidInclusionFe_def, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext j; fin_cases j
    · simpa [one_div] using hr1
    · simpa [one_div] using hr1
    · simpa using hr2
  have htr : B.trace = 2 * (Φ₀ / φ₀) ^ (2 / 3 : ℝ) + (φ₀ / Φ₀) ^ (4 / 3 : ℝ) := by
    rw [hB_diag, Matrix.trace_diagonal, Fin.sum_univ_three]
    simp; ring
  rw [deviatoric_fin3_eq, htr, hB_diag, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hn_eq]
  ext j; fin_cases j
  · simp [Matrix.mulVec_diagonal]; field_simp [hs_ne]; ring
  · simp [Matrix.mulVec_diagonal]; field_simp [hs_ne]; ring
  · simp [Matrix.mulVec_diagonal]; field_simp [hφ₀.ne', hs_ne]; ring

private lemma bndot_alg {A₁ a b dα₀ α₀Val JStarI φ₀ sv cv cu su s : ℝ}
    (hφ₀ : φ₀ ≠ 0) (hs : s ≠ 0) (hcs : cu ^ 2 + su ^ 2 = 1) :
    ((a - b) / (3 * s)) *
        (sv * cu * (A₁ * dα₀ * sv * cu) + sv * su * (A₁ * dα₀ * sv * su) +
          (-(2 / φ₀) * cv) * (A₁ * (α₀Val / JStarI - 2 * dα₀) * φ₀ * cv)) =
      A₁ * (a - b) * ((dα₀ * sv ^ 2 - 2 * (α₀Val / JStarI - 2 * dα₀) * cv ^ 2) / (3 * s)) := by
  field_simp [hφ₀, hs]
  linear_combination A₁ * (a - b) * dα₀ * sv ^ 2 * hcs

/-- Pointwise normal inner product `B^d n · ∂x/∂J*_I` (Appendix A, Eq. (A.9)). -/
theorem spheroidBndot_eq {A₁ Φ₀ α₀Val dα₀ JStarI : ℝ}
    (hΦ₀ : 0 < Φ₀) (hα₀ : 0 < α₀Val) (hJ : 0 < JStarI) (u v : ℝ) :
    let φ₀ := JStarI * Φ₀ / α₀Val ^ 3
    let B := leftCauchyGreen (spheroidInclusionFe Φ₀ φ₀)
    let n := spheroidOutwardNormal φ₀ u v
    let dx := spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI u v
    let s := Real.sqrt (sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2)
    dotProduct (Elasticity.deviatoric B *ᵥ n) dx =
      A₁ * ((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) *
        ((dα₀ * sin v ^ 2 - 2 * (α₀Val / JStarI - 2 * dα₀) * cos v ^ 2) / (3 * s)) := by
  intro φ₀ B n dx s
  have hφ₀_pos : 0 < φ₀ := by dsimp [φ₀]; positivity
  have hrad_pos : 0 < sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2 := by
    have h := ellipsoidNormalSq_pos one_ne_zero hφ₀_pos.ne' u v
    rwa [one_pow, div_one,
      show sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 + cos v ^ 2 / φ₀ ^ 2 =
        sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2 by
      linear_combination sin v ^ 2 * cos_sq_add_sin_sq u] at h
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hrad_pos).ne'
  rw [spheroidBn_eq hΦ₀ hφ₀_pos u v, smul_dotProduct, smul_eq_mul,
    dotProduct, Fin.sum_univ_three]
  simp only [dx, Fin.isValue, spheroidDxdJStar_zero, spheroidDxdJStar_one, spheroidDxdJStar_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact bndot_alg hφ₀_pos.ne' hs_ne (cos_sq_add_sin_sq u)

private lemma spheroid_arg_cos_sin {a₁ φ₀ : ℝ} (u v : ℝ) (ha₁ : 0 < a₁) (hφ₀ : φ₀ ≠ 0)
    (hv : v ∈ Ioo 0 π) :
    let x := ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![u, v])
    cos (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩) = cos u ∧
      sin (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩) = sin u ∧
      Real.arccos (x 2 / (a₁ * φ₀)) = v := by
  intro x
  have hsinv : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  let z : ℂ := ⟨x 0 / a₁, x 1 / a₁⟩
  have hz_eq : z = ⟨sin v * cos u, sin v * sin u⟩ := by
    dsimp [z, x]
    refine Complex.ext ?_ ?_ <;> simp <;> field_simp [ha₁.ne']
  have hz_norm : ‖z‖ = sin v := by
    have hsq : ‖z‖ ^ 2 = sin v ^ 2 := by
      rw [hz_eq, Complex.sq_norm, Complex.normSq_apply]
      calc (sin v * cos u) * (sin v * cos u) + (sin v * sin u) * (sin v * sin u)
          = sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) := by ring
        _ = sin v ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; exact hsinv.ne' hz_norm.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.cos_arg hz_ne, hz_norm, hz_eq]; dsimp; rw [mul_div_cancel_left₀ _ hsinv.ne']
  · rw [Complex.sin_arg z, hz_norm, hz_eq]; dsimp; rw [mul_div_cancel_left₀ _ hsinv.ne']
  · dsimp [x]; simp only [ellipsoidSurfParam_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show a₁ * φ₀ * cos v / (a₁ * φ₀) = cos v by field_simp [ha₁.ne', hφ₀],
      Real.arccos_cos hv.1.le hv.2.le]

private lemma bndot_pullback_match {a₁ A₁ Φ₀ α₀Val dα₀ JStarI u v : ℝ}
    (ha₁ : 0 < a₁) (hΦ₀ : 0 < Φ₀) (hα₀ : 0 < α₀Val) (hJ : 0 < JStarI) (hv : v ∈ Ioo 0 π) :
    let φ₀ := JStarI * Φ₀ / α₀Val ^ 3
    let B := leftCauchyGreen (spheroidInclusionFe Φ₀ φ₀)
    let x := ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![u, v])
    let u' := Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩
    let v' := Real.arccos (x 2 / (a₁ * φ₀))
    sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 +
        sin v ^ 2 * sin u ^ 2 / 1 ^ 2 + cos v ^ 2 / φ₀ ^ 2) *
      dotProduct (Elasticity.deviatoric B *ᵥ spheroidOutwardNormal φ₀ u' v')
        (spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI u' v') =
      (A₁ * ((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) / 3) *
        (dα₀ * sin v ^ 3 - 2 * (α₀Val / JStarI - 2 * dα₀) * (sin v * cos v ^ 2)) := by
  intro φ₀ B x u' v'
  have hφ₀_pos : 0 < φ₀ := by dsimp [φ₀]; positivity
  obtain ⟨hcu, hsu, harc⟩ := spheroid_arg_cos_sin u v ha₁ hφ₀_pos.ne' hv
  have hn_eq : spheroidOutwardNormal φ₀ u' v' = spheroidOutwardNormal φ₀ u v := by
    rw [spheroidOutwardNormal_eq, spheroidOutwardNormal_eq]
    dsimp only [u', v', x]
    simp only [hcu, hsu, harc]
  have hdx_eq : spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI u' v' =
      spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI u v := by
    dsimp only [u', v', x]
    rw [spheroidDxdJStar_def, spheroidDxdJStar_def, hcu, hsu, harc]
  rw [hn_eq, hdx_eq, spheroidBndot_eq hΦ₀ hα₀ hJ u v]
  have hrad : sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / 1 ^ 2 + cos v ^ 2 / φ₀ ^ 2 =
      sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2 := by
    rw [one_pow, div_one]; linear_combination sin v ^ 2 * cos_sq_add_sin_sq u
  rw [hrad]
  set s := Real.sqrt (sin v ^ 2 + cos v ^ 2 / φ₀ ^ 2)
  have hs_pos : 0 < s := by
    refine Real.sqrt_pos.mpr ?_
    have h := ellipsoidNormalSq_pos one_ne_zero hφ₀_pos.ne' u v
    rwa [hrad] at h
  calc sin v * s * (A₁ * ((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) *
          ((dα₀ * sin v ^ 2 - 2 * (α₀Val / JStarI - 2 * dα₀) * cos v ^ 2) / (3 * s)))
      = (s / s) * (A₁ * ((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) / 3) *
          (dα₀ * sin v ^ 3 - 2 * (α₀Val / JStarI - 2 * dα₀) * (sin v * cos v ^ 2)) := by ring
    _ = _ := by rw [div_self hs_pos.ne', one_mul]

private lemma spheroidBndot_pullback_integrableOn {a₁ A₁ Φ₀ α₀Val dα₀ JStarI : ℝ}
    (ha₁ : 0 < a₁) (hΦ₀ : 0 < Φ₀) (hα₀ : 0 < α₀Val) (hJ : 0 < JStarI) :
    let φ₀ := JStarI * Φ₀ / α₀Val ^ 3
    IntegrableOn (fun p : ℝ × ℝ ↦
      sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
        sin p.2 ^ 2 * sin p.1 ^ 2 / 1 ^ 2 + cos p.2 ^ 2 / φ₀ ^ 2) *
        dotProduct
          (Elasticity.deviatoric (leftCauchyGreen (spheroidInclusionFe Φ₀ φ₀)) *ᵥ
            spheroidOutwardNormal φ₀
              (Complex.arg ⟨(ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2])) 0 / a₁,
                (ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2])) 1 / a₁⟩)
              (Real.arccos
                ((ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2])) 2 / (a₁ * φ₀))))
          (spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI
            (Complex.arg ⟨(ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2])) 0 / a₁,
              (ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2])) 1 / a₁⟩)
            (Real.arccos
              ((ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2])) 2 / (a₁ * φ₀)))))
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) := by
  intro φ₀
  let G_trig : ℝ → ℝ → ℝ := fun _u v ↦
    (A₁ * ((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) / 3) *
      (dα₀ * sin v ^ 3 - 2 * (α₀Val / JStarI - 2 * dα₀) * (sin v * cos v ^ 2))
  have htrig_int : IntegrableOn (fun p : ℝ × ℝ ↦ G_trig p.1 p.2)
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) :=
    ((by dsimp [G_trig]; fun_prop : Continuous (fun p : ℝ × ℝ ↦ G_trig p.1 p.2)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact htrig_int.congr_fun
    (fun p hp ↦ (bndot_pullback_match ha₁ hΦ₀ hα₀ hJ hp.2).symm)
    (measurableSet_Ioo.prod measurableSet_Ioo)

/-- Surface integral of `B^d n · ∂x/∂J*_I` over the spheroidal interface `∂𝒟_I`
(Appendix A, Eq. (A.10)). -/
theorem spheroidBn_surface_integral_eq {a₁ A₁ Φ₀ α₀Val dα₀ JStarI : ℝ}
    (ha₁ : 0 < a₁) (hΦ₀ : 0 < Φ₀) (hα₀ : 0 < α₀Val) (hJ : 0 < JStarI) :
    let φ₀ := JStarI * Φ₀ / α₀Val ^ 3
    let B := leftCauchyGreen (spheroidInclusionFe Φ₀ φ₀)
    let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
      spheroidOutwardNormal φ₀ (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩)
        (Real.arccos (x 2 / (a₁ * φ₀)))
    let dx : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
      spheroidDxdJStar A₁ Φ₀ α₀Val dα₀ JStarI (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩)
        (Real.arccos (x 2 / (a₁ * φ₀)))
    ∫ x in interfaceSurface a₁ 1 φ₀, dotProduct (Elasticity.deviatoric B *ᵥ n x) (dx x) ∂μHE[2] =
      (8 * π / 3) * φ₀ * A₁ * a₁ ^ 2 *
        ((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) *
        (dα₀ - (1 / 3 : ℝ) * (α₀Val / JStarI)) := by
  intro φ₀ B n dx
  have hφ₀_pos : 0 < φ₀ := by dsimp [φ₀]; positivity
  let C : ℝ := A₁ * ((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) / 3
  let G_trig : ℝ → ℝ → ℝ := fun _u v ↦
    C * (dα₀ * sin v ^ 3 - 2 * (α₀Val / JStarI - 2 * dα₀) * (sin v * cos v ^ 2))
  have hgi := spheroidBndot_pullback_integrableOn (A₁ := A₁) (dα₀ := dα₀) ha₁ hΦ₀ hα₀ hJ
  rw [surfaceIntegral_ellipsoid ha₁ one_pos hφ₀_pos _ hgi]
  have hint_eq : ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π),
        sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 +
          sin v ^ 2 * sin u ^ 2 / 1 ^ 2 + cos v ^ 2 / φ₀ ^ 2) *
          dotProduct
            (Elasticity.deviatoric B *ᵥ n (ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![u, v])))
            (dx (ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![u, v]))) =
      ∫ v in (0 : ℝ)..π, ∫ u in (0 : ℝ)..(2 * π), G_trig u v := by
    rw [← setIntegral_Ioo_eq_interval pi_pos.le, ← setIntegral_Ioo_eq_interval pi_pos.le]
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    rw [← setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π),
      ← setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ bndot_pullback_match ha₁ hΦ₀ hα₀ hJ hv
  rw [hint_eq]
  have hinner : ∀ v : ℝ, (∫ u in (0 : ℝ)..(2 * π), G_trig u v) =
      (2 * π * C * dα₀) * sin v ^ 3 -
        (4 * π * C * (α₀Val / JStarI - 2 * dα₀)) * (sin v * cos v ^ 2) := fun v ↦ by
    dsimp [G_trig]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  simp_rw [hinner]
  have hi1 : IntervalIntegrable (fun v ↦ (2 * π * C * dα₀) * sin v ^ 3) volume 0 π :=
    (by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable 0 π
  have hi2 : IntervalIntegrable
      (fun v ↦ (4 * π * C * (α₀Val / JStarI - 2 * dα₀)) * (sin v * cos v ^ 2)) volume 0 π :=
    (by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable 0 π
  have hv_sin3 : ∫ v in (0 : ℝ)..π, sin v ^ 3 = 4 / 3 := by
    rw [integral_sin_pow_three]; norm_num
  have hv_sincos2 : ∫ v in (0 : ℝ)..π, sin v * cos v ^ 2 = 2 / 3 := by
    rw [integral_sin_mul_cos_sq]; norm_num
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hv_sin3, hv_sincos2]
  dsimp [C]
  ring

/-! ### 4. Inclusion Pressure Identity (Appendix A, Eq. (A.11); Section 3.6, Eq. (38f)) -/

private lemma spheroid_ndot_integrableOn {A₁ Φ₀ JStarI dα₀ : ℝ} {α₀ : ℝ → ℝ}
    (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀) (hJ : 0 < JStarI) (hα₀_pos : 0 < α₀ JStarI) :
    let a₁ := A₁ * α₀ JStarI
    let φ₀ := spheroidDeformedAspect Φ₀ α₀ JStarI
    let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
      spheroidOutwardNormal φ₀ (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩)
        (Real.arccos (x 2 / (a₁ * φ₀)))
    let dx : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
      spheroidDxdJStar A₁ Φ₀ (α₀ JStarI) dα₀ JStarI (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩)
        (Real.arccos (x 2 / (a₁ * φ₀)))
    IntegrableOn (fun x ↦ dotProduct (n x) (dx x)) (interfaceSurface a₁ 1 φ₀) μHE[2] := by
  intro a₁ φ₀ n dx
  have ha₁_pos : 0 < a₁ := mul_pos hA₁ hα₀_pos
  have hφ₀_pos : 0 < φ₀ := by dsimp [φ₀]; rw [spheroidDeformedAspect_def]; positivity
  let F_trig : ℝ → ℝ → ℝ := fun _u v ↦
    A₁ * sin v * (dα₀ * sin v ^ 2 + (α₀ JStarI / JStarI - 2 * dα₀) * cos v ^ 2)
  have htrig_int : IntegrableOn (fun p : ℝ × ℝ ↦ F_trig p.1 p.2)
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) :=
    ((by dsimp [F_trig]; fun_prop : Continuous (fun p : ℝ × ℝ ↦ F_trig p.1 p.2)).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hmatch : ∀ p ∈ Ioo 0 (2 * π) ×ˢ Ioo 0 π,
      sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
          sin p.2 ^ 2 * sin p.1 ^ 2 / 1 ^ 2 + cos p.2 ^ 2 / φ₀ ^ 2) *
        dotProduct (n (ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2])))
          (dx (ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2]))) =
      F_trig p.1 p.2 := by
    intro p hp
    obtain ⟨hcu, hsu, harc⟩ := spheroid_arg_cos_sin p.1 p.2 ha₁_pos hφ₀_pos.ne' hp.2
    let x := ellipsoidSurfParam a₁ 1 φ₀ (WithLp.toLp 2 ![p.1, p.2])
    let u' := Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩
    let v' := Real.arccos (x 2 / (a₁ * φ₀))
    have hn_eq : n x = spheroidOutwardNormal φ₀ p.1 p.2 := by
      dsimp only [n, u', v', x]; rw [spheroidOutwardNormal_eq, spheroidOutwardNormal_eq]
      simp only [hcu, hsu, harc]
    have hdx_eq : dx x = spheroidDxdJStar A₁ Φ₀ (α₀ JStarI) dα₀ JStarI p.1 p.2 := by
      dsimp only [dx, u', v', x]
      rw [spheroidDxdJStar_def, spheroidDxdJStar_def, hcu, hsu, harc]
    change sin p.2 * Real.sqrt (sin p.2 ^ 2 * cos p.1 ^ 2 +
        sin p.2 ^ 2 * sin p.1 ^ 2 / 1 ^ 2 + cos p.2 ^ 2 / φ₀ ^ 2) *
      dotProduct (n x) (dx x) = F_trig p.1 p.2
    rw [hn_eq, hdx_eq, spheroidOutwardNormal_eq, spheroidDxdJStar_def]
    have hrad : sin p.2 ^ 2 * cos p.1 ^ 2 + sin p.2 ^ 2 * sin p.1 ^ 2 / 1 ^ 2 +
        cos p.2 ^ 2 / φ₀ ^ 2 = sin p.2 ^ 2 + cos p.2 ^ 2 / φ₀ ^ 2 := by
      rw [one_pow, div_one]; linear_combination sin p.2 ^ 2 * cos_sq_add_sin_sq p.1
    rw [hrad]
    set s := Real.sqrt (sin p.2 ^ 2 + cos p.2 ^ 2 / φ₀ ^ 2)
    have hs_pos : 0 < s := by
      refine Real.sqrt_pos.mpr ?_
      have h := ellipsoidNormalSq_pos one_ne_zero hφ₀_pos.ne' p.1 p.2
      rwa [hrad] at h
    rw [dotProduct, Fin.sum_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hφ_eq : JStarI * Φ₀ / α₀ JStarI ^ 3 = φ₀ :=
      (spheroidDeformedAspect_def Φ₀ α₀ JStarI).symm
    rw [hφ_eq]
    dsimp [F_trig]
    calc sin p.2 * s * (sin p.2 * cos p.1 / s * (A₁ * dα₀ * sin p.2 * cos p.1) +
            sin p.2 * sin p.1 / s * (A₁ * dα₀ * sin p.2 * sin p.1) +
            cos p.2 / (φ₀ * s) * (A₁ * (α₀ JStarI / JStarI - 2 * dα₀) * φ₀ * cos p.2))
        = (s / s) * (A₁ * sin p.2 * (dα₀ * sin p.2 ^ 2 * (cos p.1 ^ 2 + sin p.1 ^ 2) +
            (φ₀ / φ₀) * (α₀ JStarI / JStarI - 2 * dα₀) * cos p.2 ^ 2)) := by ring
      _ = A₁ * sin p.2 * (dα₀ * sin p.2 ^ 2 + (α₀ JStarI / JStarI - 2 * dα₀) * cos p.2 ^ 2) := by
          rw [div_self hs_pos.ne', div_self hφ₀_pos.ne', cos_sq_add_sin_sq, mul_one,
            one_mul, one_mul]
  have hgi := htrig_int.congr_fun (fun p hp ↦ (hmatch p hp).symm)
    (measurableSet_Ioo.prod measurableSet_Ioo)
  exact integrableOn_interfaceSurface_of_prod ha₁_pos one_pos hφ₀_pos _ hgi

private lemma spheroid_prefactor_eq {A₁ Φ₀ α₀Val lamStar JStarI : ℝ}
    (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀) (hα₀ : 0 < α₀Val) (hlam : 0 < lamStar)
    (hJ : JStarI = lamStar ^ 3) :
    let φ₀ := JStarI * Φ₀ / α₀Val ^ 3
    (8 * π / 3) * φ₀ * A₁ * (A₁ * α₀Val) ^ 2 *
        ((Φ₀ / φ₀) ^ (2 / 3 : ℝ) - (φ₀ / Φ₀) ^ (4 / 3 : ℝ)) =
      2 * inclusionVolume A₁ 1 Φ₀ * lamStar ^ 2 *
        ((Φ₀ / φ₀) ^ (1 / 3 : ℝ) - (φ₀ / Φ₀) ^ (5 / 3 : ℝ)) := by
  intro φ₀
  have hr1 : 0 < α₀Val / lamStar := div_pos hα₀ hlam
  have hr2 : 0 < lamStar / α₀Val := div_pos hlam hα₀
  have hq1 : Φ₀ / φ₀ = (α₀Val / lamStar) ^ (3 : ℕ) := by
    dsimp [φ₀]; rw [hJ]; field_simp [hΦ₀.ne', hα₀.ne', hlam.ne']
  have hq2 : φ₀ / Φ₀ = (lamStar / α₀Val) ^ (3 : ℕ) := by
    dsimp [φ₀]; rw [hJ]; field_simp [hΦ₀.ne', hα₀.ne', hlam.ne']
  have hp23 : (Φ₀ / φ₀) ^ (2 / 3 : ℝ) = (α₀Val / lamStar) ^ 2 := by
    rw [hq1, ← Real.rpow_natCast (α₀Val / lamStar) 3, ← Real.rpow_mul hr1.le]
    norm_num
  have hp43 : (φ₀ / Φ₀) ^ (4 / 3 : ℝ) = (lamStar / α₀Val) ^ 4 := by
    rw [hq2, ← Real.rpow_natCast (lamStar / α₀Val) 3, ← Real.rpow_mul hr2.le]
    norm_num
  have hp13 : (Φ₀ / φ₀) ^ (1 / 3 : ℝ) = α₀Val / lamStar := by
    rw [hq1, ← Real.rpow_natCast (α₀Val / lamStar) 3, ← Real.rpow_mul hr1.le]
    norm_num
  have hp53 : (φ₀ / Φ₀) ^ (5 / 3 : ℝ) = (lamStar / α₀Val) ^ 5 := by
    rw [hq2, ← Real.rpow_natCast (lamStar / α₀Val) 3, ← Real.rpow_mul hr2.le]
    norm_num
  rw [hp23, hp43, hp13, hp53, inclusionVolume_def]
  dsimp [φ₀]; rw [hJ]
  field_simp [hA₁.ne', hΦ₀.ne', hα₀.ne', hlam.ne']
  ring

/-- Dimensional and dimensionless inclusion pressure identities for a growing spheroid
(Appendix A, Eq. (A.11) and Section 3.6, Eq. (38f)). -/
theorem spheroidPressure_eq {A₁ Φ₀ JStarI lamStar μ pI dPsiM_dJ dPsiBarM_dJ dα₀ : ℝ}
    {α₀ : ℝ → ℝ} (hA₁ : 0 < A₁) (hΦ₀ : 0 < Φ₀) (hlam : 0 < lamStar) (hμ : μ ≠ 0)
    (hJ_eq : JStarI = lamStar ^ 3) (hα₀_pos : 0 < α₀ JStarI)
    (hdα₀ : HasDerivAt α₀ dα₀ JStarI)
    (hdim : dPsiM_dJ = (μ * inclusionVolume A₁ 1 Φ₀ / 2) * dPsiBarM_dJ)
    (hbal :
      let a₁ := A₁ * α₀ JStarI
      let φ₀ := spheroidDeformedAspect Φ₀ α₀ JStarI
      let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
        spheroidOutwardNormal φ₀ (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩)
          (Real.arccos (x 2 / (a₁ * φ₀)))
      let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
        deriv (fun J ↦ spheroidSurfParam A₁ Φ₀ α₀ J
          (WithLp.toLp 2 ![Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩,
            Real.arccos (x 2 / (a₁ * φ₀))])) JStarI
      dPsiM_dJ = -∫ x in interfaceSurface a₁ 1 φ₀,
        dotProduct (neoHookeanCauchyStress μ pI (spheroidInclusionFe Φ₀ φ₀) *ᵥ n x)
          (v x) ∂μHE[2]) :
    let φ₀ := spheroidDeformedAspect Φ₀ α₀ JStarI
    let V₀ := inclusionVolume A₁ 1 Φ₀
    pI = (dPsiM_dJ + 2 * μ * V₀ * lamStar ^ 2 *
        ((Φ₀ / φ₀) ^ (1 / 3 : ℝ) - (φ₀ / Φ₀) ^ (5 / 3 : ℝ)) *
        (dα₀ - (1 / 3 : ℝ) * (α₀ JStarI / JStarI))) / V₀ ∧
      pI / μ = (1 / 2 : ℝ) * dPsiBarM_dJ + 2 * lamStar ^ 2 *
        ((Φ₀ / φ₀) ^ (1 / 3 : ℝ) - (φ₀ / Φ₀) ^ (5 / 3 : ℝ)) *
        (dα₀ - (1 / 3 : ℝ) * (α₀ JStarI / JStarI)) := by
  intro φ₀ V₀
  have hJ_pos : 0 < JStarI := by rw [hJ_eq]; positivity
  have ha₁_pos : 0 < A₁ * α₀ JStarI := mul_pos hA₁ hα₀_pos
  have hφ₀_pos : 0 < φ₀ := by dsimp [φ₀]; rw [spheroidDeformedAspect_def]; positivity
  have hV₀_pos : 0 < V₀ := by dsimp [V₀]; rw [inclusionVolume_def]; positivity
  let a₁ := A₁ * α₀ JStarI
  let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    spheroidOutwardNormal φ₀ (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩)
      (Real.arccos (x 2 / (a₁ * φ₀)))
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    deriv (fun J ↦ spheroidSurfParam A₁ Φ₀ α₀ J
      (WithLp.toLp 2 ![Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩,
        Real.arccos (x 2 / (a₁ * φ₀))])) JStarI
  let dx : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    spheroidDxdJStar A₁ Φ₀ (α₀ JStarI) dα₀ JStarI (Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩)
      (Real.arccos (x 2 / (a₁ * φ₀)))
  have hv_eq : ∀ x : EuclideanSpace ℝ (Fin 3), v x = dx x := fun x ↦ by
    dsimp [v, dx]
    have hd := hasDerivAt_spheroidSurfParam_JStar (A₁ := A₁) (Φ₀ := Φ₀) hα₀_pos hJ_pos.ne'
      hdα₀ (WithLp.toLp 2 ![Complex.arg ⟨x 0 / a₁, x 1 / a₁⟩, Real.arccos (x 2 / (a₁ * φ₀))])
    simpa using hd.deriv
  have hBd_int : IntegrableOn
      (fun x ↦ dotProduct (Elasticity.deviatoric (leftCauchyGreen (spheroidInclusionFe Φ₀ φ₀)) *ᵥ
        n x) (v x)) (interfaceSurface a₁ 1 φ₀) μHE[2] := by
    simp_rw [hv_eq]
    refine integrableOn_interfaceSurface_of_prod ha₁_pos one_pos hφ₀_pos _ ?_
    simpa only [φ₀, spheroidDeformedAspect_def, a₁, n, dx] using
      spheroidBndot_pullback_integrableOn (a₁ := a₁) (A₁ := A₁) (Φ₀ := Φ₀)
        (α₀Val := α₀ JStarI) (dα₀ := dα₀) (JStarI := JStarI) ha₁_pos hΦ₀ hα₀_pos hJ_pos
  have hnv_int : IntegrableOn (fun x ↦ dotProduct (n x) (v x))
      (interfaceSurface a₁ 1 φ₀) μHE[2] := by
    simp_rw [hv_eq]
    exact spheroid_ndot_integrableOn hA₁ hΦ₀ hJ_pos hα₀_pos
  have hvol : ∫ x in interfaceSurface a₁ 1 φ₀, dotProduct (n x) (v x) ∂μHE[2] = V₀ := by
    have hnum : HasDerivAt (fun J ↦ J * Φ₀) Φ₀ JStarI := by
      simpa using (hasDerivAt_id JStarI).mul_const Φ₀
    have hden : HasDerivAt (fun J ↦ α₀ J ^ 3) (3 * α₀ JStarI ^ 2 * dα₀) JStarI := by
      have h := (hasDerivAt_pow 3 (α₀ JStarI)).comp JStarI hdα₀
      simpa [Function.comp_def, Nat.cast_ofNat] using h
    have hφ_diff : DifferentiableAt ℝ (spheroidDeformedAspect Φ₀ α₀) JStarI :=
      (hnum.div hden (pow_ne_zero 3 hα₀_pos.ne')).differentiableAt
    have hev : ∀ᶠ J in 𝓝 JStarI,
        (4 * π / 3) * (A₁ * α₀ J) ^ 3 * (1 : ℝ) * spheroidDeformedAspect Φ₀ α₀ J =
          J * inclusionVolume A₁ 1 Φ₀ := by
      refine (hdα₀.continuousAt.eventually_ne hα₀_pos.ne').mono fun J hJ_α ↦ ?_
      rw [spheroidDeformedAspect_def, inclusionVolume_def]
      field_simp [hJ_α]
    have hflux := ellipsoid_normal_dot_dxdJStar_eq_inclusionVolume
      (a₁ := fun J ↦ A₁ * α₀ J) (φ₂ := fun _ ↦ (1 : ℝ))
      (φ₃ := spheroidDeformedAspect Φ₀ α₀) (JStarI := JStarI) (A₁ := A₁) (Φ₀₂ := 1) (Φ₀₃ := Φ₀)
      ha₁_pos one_pos hφ₀_pos (hdα₀.const_mul A₁).differentiableAt (differentiableAt_const _)
      hφ_diff hev
    simpa [a₁, φ₀, n, v, V₀, spheroidOutwardNormal_def, spheroidSurfParam_def] using hflux
  have hp_raw := pressure_eq_genqEq_of_powerBalance hV₀_pos.ne' hBd_int hnv_int hvol hbal
  have hBn_int_val : ∫ x in interfaceSurface a₁ 1 φ₀,
      dotProduct (Elasticity.deviatoric (leftCauchyGreen (spheroidInclusionFe Φ₀ φ₀)) *ᵥ n x)
        (v x) ∂μHE[2] =
      2 * V₀ * lamStar ^ 2 * ((Φ₀ / φ₀) ^ (1 / 3 : ℝ) - (φ₀ / Φ₀) ^ (5 / 3 : ℝ)) *
        (dα₀ - (1 / 3 : ℝ) * (α₀ JStarI / JStarI)) := by
    simp_rw [hv_eq]
    have hsurf := spheroidBn_surface_integral_eq (a₁ := a₁) (A₁ := A₁) (Φ₀ := Φ₀)
      (α₀Val := α₀ JStarI) (dα₀ := dα₀) (JStarI := JStarI) ha₁_pos hΦ₀ hα₀_pos hJ_pos
    have hpref := spheroid_prefactor_eq hA₁ hΦ₀ hα₀_pos hlam hJ_eq
    dsimp only [n, dx, φ₀]
    rw [spheroidDeformedAspect_def]
    dsimp only at hsurf hpref
    rw [hsurf]
    dsimp only [a₁, V₀]; rw [hpref]
  rw [hBn_int_val] at hp_raw
  have hp1 : pI = (dPsiM_dJ + 2 * μ * V₀ * lamStar ^ 2 *
      ((Φ₀ / φ₀) ^ (1 / 3 : ℝ) - (φ₀ / Φ₀) ^ (5 / 3 : ℝ)) *
      (dα₀ - (1 / 3 : ℝ) * (α₀ JStarI / JStarI))) / V₀ := by
    rw [hp_raw]; ring
  refine ⟨hp1, ?_⟩
  rw [hp1, hdim]
  field_simp [hμ, hV₀_pos.ne']
  ring

end

end Papers.arxiv_2411_04948
