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
public import Papers.arxiv_2411_04948.IsomorphicLimit

import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Isomorphic Inclusion Pressure and Global Energy Minimization

Formalizes Section 4.2 (Eqs. (42)–(43) and non-spherical minimizer existence) and Appendix B
(Eqs. (B.6)–(B.12)) of Bonavia, Chockalingam, and Cohen (`arXiv:2411.04948v1`):

* Deformed interface parameterization `isoSurfParam`, outward unit normal `isoOutwardNormal`
  parallel to `∂x/∂u × ∂x/∂v` (`isoOutwardNormal_parallel_cross`), and radial sensitivity
  `isoDxdJStar` (`hasDerivAt_isoSurfParam_JStar`).
* Deviatoric traction `isoBn_eq`, work density `isoBndot_eq`, vanishing deviatoric work integral
  `isoBn_surface_integral_eq_zero`, normal velocity flux `isoNormalFlux_eq_inclusionVolume`,
  configurational power-balance pressure determination `isoFinitePressure_eq_of_powerBalance`, and
  large-growth pressure limit `tendsto_isoPressure_eq`.
* Lower pressure bound `isoPressure_ge_five_halves` (`5 / 2 ≤ p_∞ / μ`), AM-GM nonnegativity and
  zero characterization of `isoPsiInclusion`, Erratum 3 sphere counterexample
  `erratum3_sphere_unique_minimizer`, critical-point characterization at `(1, 1)`, and global
  existence of a strictly lower-energy non-spherical minimizer `exists_nonSpherical_minimizer`.
-/

public section

namespace Papers.arxiv_2411_04948

noncomputable section

open MeasureTheory Filter Set Real Matrix
open scoped Topology Interval

private lemma rpow_one_third_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / 3 : ℝ)) ^ 2 = x ^ (2 / 3 : ℝ) := by
  rw [← rpow_natCast _ 2, ← rpow_mul hx]; norm_num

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

private lemma surfParam_angles {a₁ φ₂ φ₃ u v : ℝ} (ha₁ : a₁ ≠ 0) (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0)
    (hv : v ∈ Ioo 0 π) :
    let x := ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v])
    cos (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) = cos u ∧
      sin (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) = sin u ∧
      Real.arccos (x 2 / (a₁ * φ₃)) = v := by
  intro x
  have hsinv : 0 < sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  let z : ℂ := ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩
  have hz_eq : z = ⟨sin v * cos u, sin v * sin u⟩ := by
    dsimp [z, x]; refine Complex.ext ?_ ?_ <;> simp <;> field_simp [ha₁, hφ₂]
  have hz_norm : ‖z‖ = sin v := by
    have hsq : ‖z‖ ^ 2 = sin v ^ 2 := by
      rw [hz_eq, Complex.sq_norm, Complex.normSq_apply]
      calc (sin v * cos u) * (sin v * cos u) + (sin v * sin u) * (sin v * sin u)
          = sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) := by ring
        _ = sin v ^ 2 := by rw [cos_sq_add_sin_sq, mul_one]
    nlinarith [norm_nonneg z]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; exact hsinv.ne' hz_norm.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [show Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩ = Complex.arg z from rfl,
      Complex.cos_arg hz_ne, hz_norm, hz_eq]
    dsimp; rw [mul_div_cancel_left₀ _ hsinv.ne']
  · rw [show Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩ = Complex.arg z from rfl,
      Complex.sin_arg z, hz_norm, hz_eq]
    dsimp; rw [mul_div_cancel_left₀ _ hsinv.ne']
  · dsimp [x]; simp only [ellipsoidSurfParam_two, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show a₁ * φ₃ * cos v / (a₁ * φ₃) = cos v by field_simp [ha₁, hφ₃],
      Real.arccos_cos hv.1.le hv.2.le]

private lemma integrableOn_interfaceSurface_of_pullback {a₁ φ₂ φ₃ : ℝ} (ha₁ : 0 < a₁)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hgi : IntegrableOn (fun q : ℝ × ℝ ↦
      sin q.2 * Real.sqrt (sin q.2 ^ 2 * cos q.1 ^ 2 +
        sin q.2 ^ 2 * sin q.1 ^ 2 / φ₂ ^ 2 + cos q.2 ^ 2 / φ₃ ^ 2) *
        g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2])))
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
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [IntegrableOn, ← Measure.restrict_congr_set hae]
  change IntegrableOn g (ellipsoidSurfParam a₁ φ₂ φ₃ '' box₂) μHE[2]
  let h : ℝ × ℝ → ℝ := fun q ↦ φ₂ * φ₃ * a₁ ^ 2 *
    (sin q.2 * Real.sqrt (sin q.2 ^ 2 * cos q.1 ^ 2 +
      sin q.2 ^ 2 * sin q.1 ^ 2 / φ₂ ^ 2 + cos q.2 ^ 2 / φ₃ ^ 2) *
      g (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2])))
  have hbox₂_eq : box₂ = (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0, p 1)) ⁻¹'
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) := by ext p; simp [box₂, mem_prod]
  have hi_box : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ h (p 0, p 1)) box₂ := by
    rw [hbox₂_eq]
    exact (volume_preserving_e2.integrableOn_comp_preimage e2_measurableEmbedding).mpr
      (hgi.const_mul (φ₂ * φ₃ * a₁ ^ 2))
  have hpull_int : IntegrableOn
      (fun p ↦ (fderiv ℝ (ellipsoidSurfParam a₁ φ₂ φ₃) p).normDet •
        g (ellipsoidSurfParam a₁ φ₂ φ₃ p)) box₂ := by
    refine hi_box.congr_fun (fun p hp ↦ ?_) hbox₂_m
    have hp_eq : WithLp.toLp 2 ![p 0, p 1] = p := by ext j; fin_cases j <;> simp
    rw [normDet_fderiv_ellipsoidSurfParam ha₁ hφ₂ hφ₃ hp.2, smul_eq_mul]
    dsimp [h]; rw [hp_eq]; ring
  have himg := (TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul
    hbox₂_m hdiff hfinj hinj g).mpr hpull_int
  rwa [hfin] at himg

/-! ### 1. Interface Parameterization, Outward Normal & Deviatoric Work (`Appendix B`) -/

/-- Deformed inclusion-matrix interface parameterization
`(u, v) ↦ a₁ (sin v cos u, φ₂ sin v sin u, φ₃ cos v)` with
`a₁ = A₁ (Φ₀₂ Φ₀₃ J*_I / (φ₂ φ₃))^(1/3)` (Eq. (B.1b) at `Λ = 1`). -/
def isoSurfParam (A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  ellipsoidSurfParam (A₁ * (Φ₀₂ * Φ₀₃ * JStarI / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) φ₂ φ₃ p

/-- Definitional unfolding of `isoSurfParam`. -/
theorem isoSurfParam_def (A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    isoSurfParam A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI p =
      ellipsoidSurfParam (A₁ * (Φ₀₂ * Φ₀₃ * JStarI / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) φ₂ φ₃ p := by
  rfl

/-- Outward unit normal `n` on the deformed interface `∂𝒟_I` (Appendix B, Eq. (B.7)). -/
def isoOutwardNormal (φ₂ φ₃ u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ellipsoidOutwardNormal φ₂ φ₃ u v

/-- Definitional unfolding of `isoOutwardNormal`. -/
theorem isoOutwardNormal_def (φ₂ φ₃ u v : ℝ) :
    isoOutwardNormal φ₂ φ₃ u v = ellipsoidOutwardNormal φ₂ φ₃ u v := by
  rfl

/-- `isoOutwardNormal φ₂ φ₃ u v` has unit Euclidean norm whenever `φ₂ ≠ 0, φ₃ ≠ 0`. -/
theorem norm_isoOutwardNormal {φ₂ φ₃ : ℝ} (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0) (u v : ℝ) :
    ‖isoOutwardNormal φ₂ φ₃ u v‖ = 1 := by
  rw [isoOutwardNormal_def]
  exact norm_ellipsoidOutwardNormal hφ₂ hφ₃ u v

/-- `isoOutwardNormal` points strictly outward (`n · x > 0`) on the deformed interface
when `0 < A₁, Φ₀₂, Φ₀₃, φ₂, φ₃, JStarI`. -/
theorem isoOutwardNormal_dot_surfParam_pos {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI : ℝ} (hA₁ : 0 < A₁)
    (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hJ : 0 < JStarI)
    (u v : ℝ) :
    0 < dotProduct (isoOutwardNormal φ₂ φ₃ u v)
      (isoSurfParam A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI (WithLp.toLp 2 ![u, v])) := by
  rw [isoOutwardNormal_def, isoSurfParam_def]
  exact ellipsoidOutwardNormal_dot_surfParam_pos (by positivity) hφ₂ hφ₃ u v

/-- The cross products of the coordinate tangent vectors `∂x/∂u` and `∂x/∂v` of
`isoSurfParam` are scalar multiples of `isoOutwardNormal` (Appendix B, Eq. (B.7)). -/
theorem isoOutwardNormal_parallel_cross {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI : ℝ}
    (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0) (u v : ℝ) :
    let a₁ := A₁ * (Φ₀₂ * Φ₀₃ * JStarI / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
    let dxdu := (fderiv ℝ (isoSurfParam A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)).ofLp
    let dxdv := (fderiv ℝ (isoSurfParam A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI) p
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)).ofLp
    let s := Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
      cos v ^ 2 / φ₃ ^ 2)
    crossProduct dxdu dxdv =
        (-(φ₂ * φ₃ * a₁ ^ 2 * sin v * s)) • (isoOutwardNormal φ₂ φ₃ u v).ofLp ∧
      crossProduct dxdv dxdu =
        (φ₂ * φ₃ * a₁ ^ 2 * sin v * s) • (isoOutwardNormal φ₂ φ₃ u v).ofLp := by
  intro a₁ p dxdu dxdv s
  have hfun : isoSurfParam A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI = ellipsoidSurfParam a₁ φ₂ φ₃ := by
    ext q j; rw [isoSurfParam_def]
  dsimp [dxdu, dxdv, p, s]
  rw [hfun, isoOutwardNormal_def]
  exact ellipsoidOutwardNormal_parallel_cross (a₁ := a₁) hφ₂ hφ₃ u v

/-- Sensitivity `∂x / ∂J*_I` along the deformed interface (Appendix B, Eq. (B.6)). -/
def isoDxdJStar (A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (A₁ / (3 * lamStar ^ 2) * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) •
    WithLp.toLp 2 ![sin v * cos u, φ₂ * sin v * sin u, φ₃ * cos v]

/-- Definitional unfolding of `isoDxdJStar`. -/
theorem isoDxdJStar_def (A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar u v : ℝ) :
    isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar u v =
      (A₁ / (3 * lamStar ^ 2) * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) •
        WithLp.toLp 2 ![sin v * cos u, φ₂ * sin v * sin u, φ₃ * cos v] := by
  rfl

/-- Exact `J*_I`-derivative of `isoSurfParam` at `J*_I = (λ*)³` (Eq. (B.6)). -/
theorem hasDerivAt_isoSurfParam_JStar {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar : ℝ} (hΦ₀₂ : 0 < Φ₀₂)
    (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hlam : 0 < lamStar)
    (p : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun J ↦ isoSurfParam A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ J p)
      (isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar (p 0) (p 1)) (lamStar ^ 3) := by
  let c₀ := Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)
  let c : ℝ := A₁ / (3 * lamStar ^ 2) * c₀ ^ (1 / 3 : ℝ)
  let vec : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![sin (p 1) * cos (p 0), φ₂ * sin (p 1) * sin (p 0), φ₃ * cos (p 1)]
  have hj : 0 < lamStar ^ 3 := pow_pos hlam 3
  have hd_rpow : HasDerivAt (fun J : ℝ ↦ (c₀ * J) ^ (1 / 3 : ℝ))
      (c₀ ^ (1 / 3 : ℝ) / (3 * lamStar ^ 2)) (lamStar ^ 3) := by
    have h1 := ((hasDerivAt_id (lamStar ^ 3)).const_mul c₀).rpow_const (p := (1 / 3 : ℝ))
      (Or.inl (by positivity : c₀ * lamStar ^ 3 ≠ 0))
    refine h1.congr_deriv ?_
    have hm1 : (c₀ * lamStar ^ 3) ^ (-2 / 3 : ℝ) = c₀ ^ (-2 / 3 : ℝ) * lamStar ^ (-2 : ℝ) := by
      rw [mul_rpow (by positivity) hj.le, ← rpow_natCast lamStar 3, ← rpow_mul hlam.le]
      norm_num [show (3 : ℝ) * (-2 / 3) = -2 by norm_num]
    have hc1 : c₀ ^ (-2 / 3 : ℝ) * c₀ = c₀ ^ (1 / 3 : ℝ) := by
      rw [← rpow_add_one (by positivity : c₀ ≠ 0)]; norm_num
    dsimp [id]; rw [show (1 / 3 : ℝ) - 1 = (-2 / 3 : ℝ) by norm_num, hm1]
    calc c₀ * 1 * (1 / 3) * (c₀ ^ (-2 / 3 : ℝ) * lamStar ^ (-2 : ℝ))
        = (c₀ ^ (-2 / 3 : ℝ) * c₀) * lamStar ^ (-2 : ℝ) / 3 := by ring
      _ = c₀ ^ (1 / 3 : ℝ) / (3 * lamStar ^ 2) := by
          rw [hc1, rpow_neg hlam.le, rpow_two]; ring
  have hd_s : HasDerivAt (fun J : ℝ ↦ A₁ * (Φ₀₂ * Φ₀₃ * J / (φ₂ * φ₃)) ^ (1 / 3 : ℝ))
      c (lamStar ^ 3) := by
    refine (hd_rpow.const_mul A₁).congr_of_eventuallyEq (Eventually.of_forall fun J ↦ ?_)
      |>.congr_deriv (by dsimp [c, c₀]; ring)
    congr 2; dsimp [c₀]; ring
  refine (hd_s.smul_const vec).congr_of_eventuallyEq (Eventually.of_forall fun J ↦ ?_)
    |>.congr_deriv (by rw [isoDxdJStar_def])
  ext j; rw [isoSurfParam_def, ellipsoidSurfParam_def]
  fin_cases j <;> simp [vec, PiLp.smul_apply, smul_eq_mul, mul_assoc]

/-- Deviatoric Cauchy-stress vector `B^d n` along the deformed interface (Eq. (B.8)). -/
theorem isoBn_eq {Φ₀₂ Φ₀₃ φ₂ φ₃ u v : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    let B := leftCauchyGreen (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃)
    let n := isoOutwardNormal φ₂ φ₃ u v
    let s := Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
      cos v ^ 2 / φ₃ ^ 2)
    Elasticity.deviatoric B *ᵥ n =
      (3 * s)⁻¹ •
        (((Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) •
            WithLp.toLp 2 ![2 * sin v * cos u, -(sin v * sin u / φ₂), -(cos v / φ₃)]) +
          ((φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ) •
            WithLp.toLp 2 ![-(sin v * cos u), 2 * sin v * sin u / φ₂, -(cos v / φ₃)]) +
          ((Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ) •
            WithLp.toLp 2 ![-(sin v * cos u), -(sin v * sin u / φ₂), 2 * cos v / φ₃])) := by
  intro B n s
  have hi1 : B.trace = (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) +
      (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ) +
      (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ) := by
    rw [← Elasticity.tensorInvariant1_def B]
    exact tensorInvariant1_isoInclusion hΦ₀₂ hΦ₀₃ hφ₂ hφ₃
  have hB : B = Matrix.diagonal
      ![(Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ),
        (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ),
        (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ)] := by
    dsimp [B]; rw [leftCauchyGreen_def, isoInclusionFe_def, Matrix.diagonal_transpose,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext j; fin_cases j <;>
      simpa [sq] using rpow_one_third_sq (by positivity : (0 : ℝ) ≤ _)
  ext j; rw [Elasticity.deviatoric_def, Matrix.sub_mulVec, hi1, hB]
  fin_cases j <;> simp [n, isoOutwardNormal_def, ellipsoidOutwardNormal_def, s,
    Matrix.mulVec_diagonal, Matrix.smul_mulVec, Matrix.one_mulVec] <;> ring

/-- Scalar power density `B^d n · (∂x / ∂J*_I)` along the deformed interface (Eq. (B.9)). -/
theorem isoBndot_eq {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar u v : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    let B := leftCauchyGreen (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃)
    let n := isoOutwardNormal φ₂ φ₃ u v
    let dx := isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar u v
    let s := Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
      cos v ^ 2 / φ₃ ^ 2)
    dotProduct (Elasticity.deviatoric B *ᵥ n) dx =
      A₁ * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) * (9 * lamStar ^ 2 * s)⁻¹ *
        ((Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ) *
            (2 * sin v ^ 2 * cos u ^ 2 - sin v ^ 2 * sin u ^ 2 - cos v ^ 2) +
          (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ) *
            (-(sin v ^ 2 * cos u ^ 2) + 2 * sin v ^ 2 * sin u ^ 2 - cos v ^ 2) +
          (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ) *
            (-(sin v ^ 2 * cos u ^ 2) - sin v ^ 2 * sin u ^ 2 + 2 * cos v ^ 2)) := by
  intro B n dx s
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (ellipsoidNormalSq_pos hφ₂.ne' hφ₃.ne' u v)).ne'
  rw [isoBn_eq hΦ₀₂ hΦ₀₃ hφ₂ hφ₃]; dsimp [dx]
  rw [isoDxdJStar_def, dotProduct, Fin.sum_univ_three]
  simp only [Pi.smul_apply, Pi.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  dsimp [s] at hs_ne ⊢
  generalize Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
    cos v ^ 2 / φ₃ ^ 2) = s' at hs_ne ⊢
  by_cases hlam : lamStar = 0
  · subst hlam; simp
  · field_simp [hφ₂.ne', hφ₃.ne', hs_ne, hlam]; ring

private lemma isoBn_pullback_eq {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar : ℝ} (hA₁ : 0 < A₁)
    (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hlam : 0 < lamStar)
    {u v : ℝ} (hv : v ∈ Ioo 0 π) :
    let a₁ := A₁ * (Φ₀₂ * Φ₀₃ * lamStar ^ 3 / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
    let B := leftCauchyGreen (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃)
    let c₁ := (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ)
    let c₂ := (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ)
    let c₃ := (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ)
    let C := A₁ * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) * (9 * lamStar ^ 2)⁻¹
    let x := ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v])
    sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
        cos v ^ 2 / φ₃ ^ 2) *
      dotProduct
        (Elasticity.deviatoric B *ᵥ isoOutwardNormal φ₂ φ₃
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) (Real.arccos (x 2 / (a₁ * φ₃))))
        (isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) (Real.arccos (x 2 / (a₁ * φ₃)))) =
      C * sin v *
        (c₁ * (2 * sin v ^ 2 * cos u ^ 2 - sin v ^ 2 * sin u ^ 2 - cos v ^ 2) +
         c₂ * (-(sin v ^ 2 * cos u ^ 2) + 2 * sin v ^ 2 * sin u ^ 2 - cos v ^ 2) +
         c₃ * (-(sin v ^ 2 * cos u ^ 2) - sin v ^ 2 * sin u ^ 2 + 2 * cos v ^ 2)) := by
  intro a₁ B c₁ c₂ c₃ C x
  have ha₁ : 0 < a₁ := by positivity
  obtain ⟨hcos, hsin, harccos⟩ := surfParam_angles ha₁.ne' hφ₂.ne' hφ₃.ne' hv
  have hs_pos : 0 < Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
      cos v ^ 2 / φ₃ ^ 2) :=
    Real.sqrt_pos.mpr (ellipsoidNormalSq_pos hφ₂.ne' hφ₃.ne' u v)
  rw [isoBndot_eq hΦ₀₂ hΦ₀₃ hφ₂ hφ₃, harccos, hcos, hsin]
  generalize Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
    cos v ^ 2 / φ₃ ^ 2) = s at hs_pos ⊢
  dsimp [C, c₁, c₂, c₃]; field_simp [hs_pos.ne', hlam.ne']

private lemma isoBn_integrableOn {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar : ℝ} (hA₁ : 0 < A₁)
    (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hlam : 0 < lamStar) :
    let a₁ := A₁ * (Φ₀₂ * Φ₀₃ * lamStar ^ 3 / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
    let B := leftCauchyGreen (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃)
    IntegrableOn (fun q : ℝ × ℝ ↦
      sin q.2 * Real.sqrt (sin q.2 ^ 2 * cos q.1 ^ 2 +
        sin q.2 ^ 2 * sin q.1 ^ 2 / φ₂ ^ 2 + cos q.2 ^ 2 / φ₃ ^ 2) *
        dotProduct
          (Elasticity.deviatoric B *ᵥ isoOutwardNormal φ₂ φ₃
            (Complex.arg ⟨ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2]) 0 / a₁,
              ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2]) 1 / (a₁ * φ₂)⟩)
            (Real.arccos
              (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2]) 2 / (a₁ * φ₃))))
          (isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar
            (Complex.arg ⟨ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2]) 0 / a₁,
              ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2]) 1 / (a₁ * φ₂)⟩)
            (Real.arccos
              (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![q.1, q.2]) 2 / (a₁ * φ₃)))))
      (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) := by
  let c₁ := (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ)
  let c₂ := (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ)
  let c₃ := (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ)
  let C := A₁ * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) * (9 * lamStar ^ 2)⁻¹
  let F : ℝ × ℝ → ℝ := fun q ↦ C * sin q.2 *
    (c₁ * (2 * sin q.2 ^ 2 * cos q.1 ^ 2 - sin q.2 ^ 2 * sin q.1 ^ 2 - cos q.2 ^ 2) +
     c₂ * (-(sin q.2 ^ 2 * cos q.1 ^ 2) + 2 * sin q.2 ^ 2 * sin q.1 ^ 2 - cos q.2 ^ 2) +
     c₃ * (-(sin q.2 ^ 2 * cos q.1 ^ 2) - sin q.2 ^ 2 * sin q.1 ^ 2 + 2 * cos q.2 ^ 2))
  have hF_int : IntegrableOn F (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) :=
    ((by dsimp [F]; fun_prop : Continuous F).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  exact hF_int.congr_fun
    (fun q hq ↦ (isoBn_pullback_eq hA₁ hΦ₀₂ hΦ₀₃ hφ₂ hφ₃ hlam hq.2).symm)
    (measurableSet_Ioo.prod measurableSet_Ioo)

/-- Vanishing of the deviatoric-stress interface work integral (Eq. (B.10)):
`∫_{∂𝒟_I} (B^d n · ∂x / ∂J*_I) dμHE[2] = 0`. -/
theorem isoBn_surface_integral_eq_zero {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar : ℝ} (hA₁ : 0 < A₁)
    (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hlam : 0 < lamStar) :
    let a₁ := A₁ * (Φ₀₂ * Φ₀₃ * lamStar ^ 3 / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
    let B := leftCauchyGreen (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃)
    ∫ x in interfaceSurface a₁ φ₂ φ₃,
      dotProduct
        (Elasticity.deviatoric B *ᵥ isoOutwardNormal φ₂ φ₃
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) (Real.arccos (x 2 / (a₁ * φ₃))))
        (isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩)
          (Real.arccos (x 2 / (a₁ * φ₃)))) ∂μHE[2] = 0 := by
  intro a₁ B
  have ha₁ : 0 < a₁ := by positivity
  have hgi := isoBn_integrableOn hA₁ hΦ₀₂ hΦ₀₃ hφ₂ hφ₃ hlam
  rw [surfaceIntegral_ellipsoid_uv ha₁ hφ₂ hφ₃ _ hgi]
  let c₁ := (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 3 : ℝ)
  let c₂ := (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 3 : ℝ)
  let c₃ := (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ)
  let C := A₁ * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ) * (9 * lamStar ^ 2)⁻¹
  let F : ℝ → ℝ → ℝ := fun u v ↦ C * sin v *
    (c₁ * (2 * sin v ^ 2 * cos u ^ 2 - sin v ^ 2 * sin u ^ 2 - cos v ^ 2) +
     c₂ * (-(sin v ^ 2 * cos u ^ 2) + 2 * sin v ^ 2 * sin u ^ 2 - cos v ^ 2) +
     c₃ * (-(sin v ^ 2 * cos u ^ 2) - sin v ^ 2 * sin u ^ 2 + 2 * cos v ^ 2))
  have hint_eq : (∫ u in (0 : ℝ)..(2 * π), ∫ v in (0 : ℝ)..π,
      sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
        cos v ^ 2 / φ₃ ^ 2) *
        dotProduct
          (Elasticity.deviatoric B *ᵥ isoOutwardNormal φ₂ φ₃
            (Complex.arg ⟨ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v]) 0 / a₁,
              ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v]) 1 / (a₁ * φ₂)⟩)
            (Real.arccos
              (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v]) 2 / (a₁ * φ₃))))
          (isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar
            (Complex.arg ⟨ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v]) 0 / a₁,
              ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v]) 1 / (a₁ * φ₂)⟩)
            (Real.arccos
              (ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v]) 2 / (a₁ * φ₃))))) =
      ∫ u in (0 : ℝ)..(2 * π), ∫ v in (0 : ℝ)..π, F u v := by
    rw [← setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π),
      ← setIntegral_Ioo_eq_interval (by positivity : (0 : ℝ) ≤ 2 * π)]
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    rw [← setIntegral_Ioo_eq_interval pi_pos.le, ← setIntegral_Ioo_eq_interval pi_pos.le]
    exact setIntegral_congr_fun measurableSet_Ioo fun v hv ↦
      isoBn_pullback_eq hA₁ hΦ₀₂ hΦ₀₃ hφ₂ hφ₃ hlam hv
  rw [hint_eq]
  have hu_cos2 : ∫ u in (0 : ℝ)..(2 * π), cos u ^ 2 = π := by
    have h := integral_cos_sq (a := 0) (b := 2 * π)
    simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero] at h; linarith
  have hu_sin2 : ∫ u in (0 : ℝ)..(2 * π), sin u ^ 2 = π := by
    have h := integral_sin_sq (a := 0) (b := 2 * π)
    simp only [Real.sin_two_pi, Real.sin_zero, zero_mul, sub_zero] at h; linarith
  have hv_sin3 : ∫ v in (0 : ℝ)..π, sin v ^ 3 = 4 / 3 := by
    rw [integral_sin_pow_three]; norm_num
  have hv_sincos2 : ∫ v in (0 : ℝ)..π, sin v * cos v ^ 2 = 2 / 3 := by
    rw [integral_sin_mul_cos_sq]; norm_num
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 π :=
    fun _ h ↦ h.intervalIntegrable 0 π
  have hc2 : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 (2 * π) :=
    fun _ h ↦ h.intervalIntegrable 0 (2 * π)
  have hinner : ∀ u : ℝ, (∫ v in (0 : ℝ)..π, F u v) =
      C * (((2 * c₁ - c₂ - c₃) * (4 / 3)) * cos u ^ 2 +
        ((-c₁ + 2 * c₂ - c₃) * (4 / 3)) * sin u ^ 2 + (-c₁ - c₂ + 2 * c₃) * (2 / 3)) := fun u ↦ by
    have hrew : (fun v : ℝ ↦ F u v) = (fun v ↦
        (C * (2 * c₁ - c₂ - c₃) * cos u ^ 2 * sin v ^ 3 +
          C * (-c₁ + 2 * c₂ - c₃) * sin u ^ 2 * sin v ^ 3) +
          C * (-c₁ - c₂ + 2 * c₃) * (sin v * cos v ^ 2)) := by
      ext v; dsimp [F]; ring
    rw [hrew, intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hv_sin3, hv_sincos2]; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc2 _ (by fun_prop)) (hc2 _ (by fun_prop)),
    intervalIntegral.integral_add (hc2 _ (by fun_prop)) (hc2 _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, hu_cos2, hu_sin2]
  simp only [smul_eq_mul, sub_zero]; ring

/-! ### 2. Normal Velocity Flux, Power Balance & Isomorphic Pressure (Eq. (43)) -/

/-- Normal velocity flux identity on the growing isomorphic ellipsoidal interface
(Section 3.5, Eq. (36) and Appendix B): `∫_{∂𝒟_I} (n · ∂x / ∂J*_I) da = V⁰`. -/
theorem isoNormalFlux_eq_inclusionVolume {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar : ℝ}
    (hA₁ : 0 < A₁) (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hlam : 0 < lamStar) :
    let a₁ := A₁ * (Φ₀₂ * Φ₀₃ * lamStar ^ 3 / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
    ∫ x in interfaceSurface a₁ φ₂ φ₃,
      dotProduct
        (isoOutwardNormal φ₂ φ₃
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩)
          (Real.arccos (x 2 / (a₁ * φ₃))))
        (isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩)
          (Real.arccos (x 2 / (a₁ * φ₃)))) ∂μHE[2] =
      inclusionVolume A₁ Φ₀₂ Φ₀₃ := by
  intro a₁
  let a₁_fn : ℝ → ℝ := fun J ↦ A₁ * (Φ₀₂ * Φ₀₃ * J / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
  let φ₂_fn : ℝ → ℝ := fun _ ↦ φ₂
  let φ₃_fn : ℝ → ℝ := fun _ ↦ φ₃
  have hJ₀ : 0 < lamStar ^ 3 := pow_pos hlam 3
  have ha₁_pos : 0 < a₁_fn (lamStar ^ 3) := by dsimp [a₁_fn]; positivity
  have ha₁_diff : DifferentiableAt ℝ a₁_fn (lamStar ^ 3) := by
    have hd : HasDerivAt (fun J : ℝ ↦ Φ₀₂ * Φ₀₃ * J / (φ₂ * φ₃))
        (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) (lamStar ^ 3) := by
      simpa using ((hasDerivAt_id (lamStar ^ 3)).const_mul (Φ₀₂ * Φ₀₃)).div_const (φ₂ * φ₃)
    exact ((hd.rpow_const (p := (1 / 3 : ℝ)) (Or.inl (by positivity))).const_mul A₁
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).differentiableAt
  have hvol : ∀ᶠ J in 𝓝 (lamStar ^ 3),
      (4 * π / 3) * (a₁_fn J) ^ 3 * φ₂_fn J * φ₃_fn J = J * inclusionVolume A₁ Φ₀₂ Φ₀₃ := by
    filter_upwards [Ioi_mem_nhds hJ₀] with J (hJ : 0 < J)
    have hr3 : ((Φ₀₂ * Φ₀₃ * J / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)) ^ 3 =
        Φ₀₂ * Φ₀₃ * J / (φ₂ * φ₃) := by
      rw [← rpow_natCast _ 3, ← rpow_mul (by positivity)]; norm_num
    dsimp [a₁_fn, φ₂_fn, φ₃_fn]
    rw [mul_pow, hr3, inclusionVolume_def]
    field_simp [hφ₂.ne', hφ₃.ne']
  have hvel : ∀ u v : ℝ,
      deriv (fun J ↦ ellipsoidSurfParam (a₁_fn J) (φ₂_fn J) (φ₃_fn J)
        (WithLp.toLp 2 ![u, v])) (lamStar ^ 3) =
      isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar u v := fun u v ↦ by
    have hfun : (fun J ↦ ellipsoidSurfParam (a₁_fn J) (φ₂_fn J) (φ₃_fn J)
        (WithLp.toLp 2 ![u, v])) =
        fun J ↦ isoSurfParam A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ J (WithLp.toLp 2 ![u, v]) := by
      ext J j; rw [isoSurfParam_def]
    rw [hfun]
    simpa using (hasDerivAt_isoSurfParam_JStar hΦ₀₂ hΦ₀₃ hφ₂ hφ₃ hlam
      (WithLp.toLp 2 ![u, v])).deriv
  have hsurf := ellipsoid_normal_dot_dxdJStar_eq_inclusionVolume (A₁ := A₁) (Φ₀₂ := Φ₀₂)
    (Φ₀₃ := Φ₀₃) (JStarI := lamStar ^ 3) ha₁_pos hφ₂ hφ₃ ha₁_diff (differentiableAt_const φ₂)
    (differentiableAt_const φ₃) hvol
  dsimp only at hsurf
  simpa only [a₁_fn, φ₂_fn, φ₃_fn, isoOutwardNormal_def, hvel] using hsurf

private lemma isoNormal_dot_dxdJStar_pullback {A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar : ℝ} (hA₁ : 0 < A₁)
    (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hlam : 0 < lamStar)
    {u v : ℝ} (hv : v ∈ Ioo 0 π) :
    let a₁ := A₁ * (Φ₀₂ * Φ₀₃ * lamStar ^ 3 / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
    let C := A₁ / (3 * lamStar ^ 2) * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
    let x := ellipsoidSurfParam a₁ φ₂ φ₃ (WithLp.toLp 2 ![u, v])
    sin v * Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
        cos v ^ 2 / φ₃ ^ 2) *
      dotProduct
        (isoOutwardNormal φ₂ φ₃
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) (Real.arccos (x 2 / (a₁ * φ₃))))
        (isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) (Real.arccos (x 2 / (a₁ * φ₃)))) =
      C * sin v := by
  intro a₁ C x
  have ha₁ : 0 < a₁ := by positivity
  obtain ⟨hcos, hsin, harccos⟩ := surfParam_angles ha₁.ne' hφ₂.ne' hφ₃.ne' hv
  have hs_pos : 0 < Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
      cos v ^ 2 / φ₃ ^ 2) :=
    Real.sqrt_pos.mpr (ellipsoidNormalSq_pos hφ₂.ne' hφ₃.ne' u v)
  rw [isoOutwardNormal_def, ellipsoidOutwardNormal_def, isoDxdJStar_def, harccos, hcos, hsin,
    dotProduct, Fin.sum_univ_three]
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  generalize Real.sqrt (sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 / φ₂ ^ 2 +
    cos v ^ 2 / φ₃ ^ 2) = s at hs_pos ⊢
  have hcs : sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 + cos v ^ 2 = 1 := by
    calc sin v ^ 2 * cos u ^ 2 + sin v ^ 2 * sin u ^ 2 + cos v ^ 2
        = sin v ^ 2 * (cos u ^ 2 + sin u ^ 2) + cos v ^ 2 := by ring
      _ = 1 := by rw [cos_sq_add_sin_sq, mul_one, sin_sq_add_cos_sq]
  have hdot : (sin v * cos u / s) * (C * (sin v * cos u)) +
      (sin v * sin u / (φ₂ * s)) * (C * (φ₂ * sin v * sin u)) +
      (cos v / (φ₃ * s)) * (C * (φ₃ * cos v)) = C / s := by
    field_simp [hφ₂.ne', hφ₃.ne', hs_pos.ne']
    linear_combination C * hcs
  change sin v * s * ((sin v * cos u / s) * (C * (sin v * cos u)) +
    (sin v * sin u / (φ₂ * s)) * (C * (φ₂ * sin v * sin u)) +
    (cos v / (φ₃ * s)) * (C * (φ₃ * cos v))) = C * sin v
  rw [hdot]; field_simp [hs_pos.ne']

/-- Finite-`Δ` inclusion pressure `p_I = (1 / V⁰) ∂Ψ_M / ∂J*_I` after the vanishing of
`∫_{∂𝒟_I} (B^d n · ∂x / ∂J*_I) da` (Eq. (37) and Appendix B, Eq. (B.11)). -/
def isoFinitePressure (μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI : ℝ) : ℝ :=
  deriv (fun J ↦ isoMatrixEnergy μ A₁ (growthDelta Φ₀₂ Φ₀₃ J) φ₂ φ₃) JStarI /
    inclusionVolume A₁ Φ₀₂ Φ₀₃

/-- Definitional unfolding of `isoFinitePressure`. -/
theorem isoFinitePressure_def (μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI : ℝ) :
    isoFinitePressure μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ JStarI =
      deriv (fun J ↦ isoMatrixEnergy μ A₁ (growthDelta Φ₀₂ Φ₀₃ J) φ₂ φ₃) JStarI /
        inclusionVolume A₁ Φ₀₂ Φ₀₃ := by
  rfl

/-- Configurational power balance (Eq. (35)) on the deformed ellipsoidal interface
`interfaceSurface a₁ φ₂ φ₃` determines the inclusion pressure
`p_I = isoFinitePressure μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ (lamStar ^ 3)` and normalized pressure relation
`p_I / μ = (1 / 2) ∂Ψ̄_M / ∂J*_I` (Appendix B, Eqs. (B.11)–(B.12)). -/
theorem isoFinitePressure_eq_of_powerBalance {μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar pI : ℝ}
    (hμ : μ ≠ 0) (hA₁ : 0 < A₁) (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hlam : 0 < lamStar)
    (hbal :
      let a₁ := A₁ * (Φ₀₂ * Φ₀₃ * lamStar ^ 3 / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
      let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
        isoOutwardNormal φ₂ φ₃ (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩)
          (Real.arccos (x 2 / (a₁ * φ₃)))
      let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
        isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar
          (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) (Real.arccos (x 2 / (a₁ * φ₃)))
      deriv (fun J ↦ isoMatrixEnergy μ A₁ (growthDelta Φ₀₂ Φ₀₃ J) φ₂ φ₃) (lamStar ^ 3) =
        -∫ x in interfaceSurface a₁ φ₂ φ₃,
          dotProduct (neoHookeanCauchyStress μ pI (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃) *ᵥ n x)
            (v x) ∂μHE[2]) :
    pI = isoFinitePressure μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ (lamStar ^ 3) ∧
      pI / μ = (1 / 2 : ℝ) * deriv (fun J ↦
        2 * isoMatrixEnergy μ A₁ (growthDelta Φ₀₂ Φ₀₃ J) φ₂ φ₃ /
          (μ * inclusionVolume A₁ Φ₀₂ Φ₀₃)) (lamStar ^ 3) := by
  let a₁ := A₁ * (Φ₀₂ * Φ₀₃ * lamStar ^ 3 / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
  let n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    isoOutwardNormal φ₂ φ₃ (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩)
      (Real.arccos (x 2 / (a₁ * φ₃)))
  let v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    isoDxdJStar A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ lamStar
      (Complex.arg ⟨x 0 / a₁, x 1 / (a₁ * φ₂)⟩) (Real.arccos (x 2 / (a₁ * φ₃)))
  have ha₁ : 0 < a₁ := by positivity
  have hV₀ : inclusionVolume A₁ Φ₀₂ Φ₀₃ ≠ 0 := by rw [inclusionVolume_def]; positivity
  have hBd_int : IntegrableOn (fun x ↦ dotProduct
      (Elasticity.deviatoric (leftCauchyGreen (isoInclusionFe Φ₀₂ Φ₀₃ φ₂ φ₃)) *ᵥ n x) (v x))
      (interfaceSurface a₁ φ₂ φ₃) μHE[2] :=
    integrableOn_interfaceSurface_of_pullback ha₁ hφ₂ hφ₃ _
      (isoBn_integrableOn hA₁ hΦ₀₂ hΦ₀₃ hφ₂ hφ₃ hlam)
  have hnv_int : IntegrableOn (fun x ↦ dotProduct (n x) (v x))
      (interfaceSurface a₁ φ₂ φ₃) μHE[2] := by
    refine integrableOn_interfaceSurface_of_pullback ha₁ hφ₂ hφ₃ _ ?_
    let C := A₁ / (3 * lamStar ^ 2) * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (1 / 3 : ℝ)
    have hC_int : IntegrableOn (fun q : ℝ × ℝ ↦ C * sin q.2)
        (Ioo 0 (2 * π) ×ˢ Ioo 0 π) (volume.prod volume) :=
      ((continuous_const.mul (continuous_sin.comp continuous_snd)).continuousOn
        |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    exact hC_int.congr_fun
      (fun q hq ↦ (isoNormal_dot_dxdJStar_pullback hA₁ hΦ₀₂ hΦ₀₃ hφ₂ hφ₃ hlam hq.2).symm)
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have hvol : ∫ x in interfaceSurface a₁ φ₂ φ₃, dotProduct (n x) (v x) ∂μHE[2] =
      inclusionVolume A₁ Φ₀₂ Φ₀₃ :=
    isoNormalFlux_eq_inclusionVolume hA₁ hΦ₀₂ hΦ₀₃ hφ₂ hφ₃ hlam
  have hp := pressure_eq_genqEq_of_powerBalance hV₀ hBd_int hnv_int hvol hbal
  rw [isoBn_surface_integral_eq_zero hA₁ hΦ₀₂ hΦ₀₃ hφ₂ hφ₃ hlam, mul_zero, add_zero,
    ← isoFinitePressure_def] at hp
  refine ⟨hp, ?_⟩
  have heq : (fun J ↦ 2 * isoMatrixEnergy μ A₁ (growthDelta Φ₀₂ Φ₀₃ J) φ₂ φ₃ /
      (μ * inclusionVolume A₁ Φ₀₂ Φ₀₃)) =
      fun J ↦ (2 / (μ * inclusionVolume A₁ Φ₀₂ Φ₀₃)) *
        isoMatrixEnergy μ A₁ (growthDelta Φ₀₂ Φ₀₃ J) φ₂ φ₃ := by
    ext J; ring
  rw [heq, deriv_const_mul_field, hp, isoFinitePressure_def]
  field_simp [hμ, hV₀]

private lemma isoPressure_deriv_alg {K Φ₀₂ Φ₀₃ φ₂ φ₃ J u u13 u43 : ℝ}
    (hφ₂ : φ₂ ≠ 0) (hφ₃ : φ₃ ≠ 0)
    (hu : u = 1 + Φ₀₂ * Φ₀₃ * (J - 1) / (φ₂ * φ₃)) (hu_split : u43 * u = u13) :
    (1 / 5 : ℝ) * K * (Φ₀₂ * Φ₀₃) * (1 - u13) +
        (1 / 5 : ℝ) * K * (Φ₀₂ * Φ₀₃ * (J - 1)) *
          -((-1 / 3 : ℝ) * u43 * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃))) +
        5 * (Φ₀₂ * Φ₀₃) + 0 -
        3 * φ₂ * φ₃ * ((2 / 3 : ℝ) * u13 * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃))) -
        (3 * (Φ₀₂ * Φ₀₃) * u13 +
          3 * (Φ₀₂ * Φ₀₃ * (J - 1)) * ((-1 / 3 : ℝ) * u43 * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)))) =
      Φ₀₂ * Φ₀₃ *
        ((1 / 5 : ℝ) * K * (1 - (2 / 3 : ℝ) * u13 - (1 / 3 : ℝ) * u43) +
          (5 - 4 * u13 - u43)) := by
  have h1 : Φ₀₂ * Φ₀₃ * (J - 1) / (φ₂ * φ₃) = u - 1 := by linarith
  have hsub : u43 * (Φ₀₂ * Φ₀₃ * (J - 1) * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃))) =
      Φ₀₂ * Φ₀₃ * (u13 - u43) := by
    calc u43 * (Φ₀₂ * Φ₀₃ * (J - 1) * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)))
        = Φ₀₂ * Φ₀₃ * (u43 * (Φ₀₂ * Φ₀₃ * (J - 1) / (φ₂ * φ₃))) := by ring
      _ = Φ₀₂ * Φ₀₃ * (u43 * (u - 1)) := by rw [h1]
      _ = Φ₀₂ * Φ₀₃ * (u13 - u43) := by linear_combination Φ₀₂ * Φ₀₃ * hu_split
  have h23 : 3 * φ₂ * φ₃ * ((2 / 3 : ℝ) * u13 * (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃))) =
      2 * Φ₀₂ * Φ₀₃ * u13 := by
    field_simp [hφ₂, hφ₃]
  rw [h23]
  linear_combination ((1 / 5 : ℝ) * K / 3 + 1) * hsub

/-- Isomorphic pressure limit `p_∞ / μ = Ψ̃_M / 2 = isoPressureRatio φ₂ φ₃` (Eq. (43)). -/
theorem tendsto_isoPressure_eq {μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hμ : μ ≠ 0) (hA₁ : 0 < A₁)
    (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    Tendsto (fun J ↦ isoFinitePressure μ A₁ Φ₀₂ Φ₀₃ φ₂ φ₃ J / μ) atTop
      (𝓝 (isoPressureRatio φ₂ φ₃)) := by
  let K := isoAnisoCoeff φ₂ φ₃
  let u := fun J : ℝ ↦ 1 + Φ₀₂ * Φ₀₃ * (J - 1) / (φ₂ * φ₃)
  have hu_tend : Tendsto u atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      (((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).const_mul_atTop
        (mul_pos hΦ₀₂ hΦ₀₃)).atTop_div_const (mul_pos hφ₂ hφ₃))
  have hm13 : Tendsto (fun J ↦ (u J) ^ (-1 / 3 : ℝ)) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ ↦ x ^ (-1 / 3 : ℝ)) atTop (𝓝 0) from by
      simpa [show (-1 / 3 : ℝ) = -(1 / 3 : ℝ) by ring] using
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hu_tend
  have hm43 : Tendsto (fun J ↦ (u J) ^ (-4 / 3 : ℝ)) atTop (𝓝 0) :=
    (show Tendsto (fun x : ℝ ↦ x ^ (-4 / 3 : ℝ)) atTop (𝓝 0) from by
      simpa [show (-4 / 3 : ℝ) = -(4 / 3 : ℝ) by ring] using
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 3)).comp hu_tend
  have hlim : Tendsto (fun J ↦
      ((1 / 5 : ℝ) * K * (1 - (2 / 3 : ℝ) * (u J) ^ (-1 / 3 : ℝ) -
          (1 / 3 : ℝ) * (u J) ^ (-4 / 3 : ℝ)) +
        (5 - 4 * (u J) ^ (-1 / 3 : ℝ) - (u J) ^ (-4 / 3 : ℝ))) / 2)
      atTop (𝓝 (isoPressureRatio φ₂ φ₃)) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hm13.const_mul (2 / 3 : ℝ))).sub
      (hm43.const_mul (1 / 3 : ℝ))).const_mul ((1 / 5 : ℝ) * K)).add
      (((tendsto_const_nhds (x := (5 : ℝ))).sub (hm13.const_mul 4)).sub hm43) |>.div_const 2
    convert h using 2
    dsimp [K]; rw [isoPressureRatio_def, isoPsiMatrix_def, isoAnisoCoeff_def]; ring
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop (1 : ℝ)] with J hJ1
  have hJgt : 1 < J := hJ1
  have hu_pos : 0 < u J := by dsimp [u]; positivity
  let f : ℝ → ℝ := fun t ↦ (μ / 2) * (4 * π / 3) * A₁ ^ 3 *
    ((1 / 5 : ℝ) * K * (Φ₀₂ * Φ₀₃ * (t - 1)) * (1 - (u t) ^ (-1 / 3 : ℝ)) +
      5 * (Φ₀₂ * Φ₀₃ * (t - 1)) + 3 * φ₂ * φ₃ - 3 * φ₂ * φ₃ * (u t) ^ (2 / 3 : ℝ) -
      3 * (Φ₀₂ * Φ₀₃ * (t - 1)) * (u t) ^ (-1 / 3 : ℝ))
  have hf_eq : ∀ᶠ t in 𝓝 J, isoMatrixEnergy μ A₁ (growthDelta Φ₀₂ Φ₀₃ t) φ₂ φ₃ = f t := by
    filter_upwards [Ioi_mem_nhds hJgt] with t ht
    have ht1 : 1 < t := ht
    have hΔ : 0 ≤ growthDelta Φ₀₂ Φ₀₃ t := by
      rw [growthDelta_def]; nlinarith [mul_pos hΦ₀₂ hΦ₀₃]
    rw [isoMatrixEnergy_closed_form hA₁ hΔ hφ₂ hφ₃, growthDelta_def]
  have hd_u : HasDerivAt u (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) J := by
    have h := (((hasDerivAt_id J).sub_const 1).const_mul (Φ₀₂ * Φ₀₃)).div_const (φ₂ * φ₃)
      |>.const_add 1
    exact h.congr_deriv (by ring)
  have hd_um13 := ((Real.hasDerivAt_rpow_const (p := (-1 / 3 : ℝ))
    (Or.inl hu_pos.ne')).comp J hd_u).congr_deriv
    (by rw [show (-1 / 3 - 1 : ℝ) = (-4 / 3 : ℝ) by norm_num])
  have hd_u23 := ((Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ))
    (Or.inl hu_pos.ne')).comp J hd_u).congr_deriv
    (by rw [show (2 / 3 - 1 : ℝ) = (-1 / 3 : ℝ) by norm_num])
  have hd_lin : HasDerivAt (fun t ↦ Φ₀₂ * Φ₀₃ * (t - 1)) (Φ₀₂ * Φ₀₃) J := by
    simpa using ((hasDerivAt_id J).sub_const 1).const_mul (Φ₀₂ * Φ₀₃)
  have hd_f : HasDerivAt f
      ((μ / 2) * inclusionVolume A₁ Φ₀₂ Φ₀₃ *
        ((1 / 5 : ℝ) * K * (1 - (2 / 3 : ℝ) * (u J) ^ (-1 / 3 : ℝ) -
            (1 / 3 : ℝ) * (u J) ^ (-4 / 3 : ℝ)) +
          (5 - 4 * (u J) ^ (-1 / 3 : ℝ) - (u J) ^ (-4 / 3 : ℝ)))) J := by
    have hraw :=
      ((((hd_lin.const_mul ((1 / 5 : ℝ) * K)).mul ((hasDerivAt_const J 1).sub hd_um13)).add
        (hd_lin.const_mul 5)).add (hasDerivAt_const J (3 * φ₂ * φ₃))).sub
        (hd_u23.const_mul (3 * φ₂ * φ₃)) |>.sub ((hd_lin.const_mul 3).mul hd_um13)
        |>.const_mul ((μ / 2) * (4 * π / 3) * A₁ ^ 3)
    refine hraw.congr_deriv ?_
    have hu_split : (u J) ^ (-4 / 3 : ℝ) * (u J) = (u J) ^ (-1 / 3 : ℝ) := by
      rw [← rpow_add_one hu_pos.ne']; norm_num
    rw [inclusionVolume_def]
    dsimp only [Function.comp_def, smul_eq_mul, Pi.sub_apply]
    simp only [zero_sub]
    have halg := isoPressure_deriv_alg (K := K) hφ₂.ne' hφ₃.ne' (u := u J) rfl hu_split
    rw [halg]; ring
  have hderiv : deriv (fun t ↦ isoMatrixEnergy μ A₁ (growthDelta Φ₀₂ Φ₀₃ t) φ₂ φ₃) J =
      (μ / 2) * inclusionVolume A₁ Φ₀₂ Φ₀₃ *
        ((1 / 5 : ℝ) * K * (1 - (2 / 3 : ℝ) * (u J) ^ (-1 / 3 : ℝ) -
            (1 / 3 : ℝ) * (u J) ^ (-4 / 3 : ℝ)) +
          (5 - 4 * (u J) ^ (-1 / 3 : ℝ) - (u J) ^ (-4 / 3 : ℝ))) :=
    (hd_f.congr_of_eventuallyEq hf_eq).deriv
  have hV0 : inclusionVolume A₁ Φ₀₂ Φ₀₃ ≠ 0 := by rw [inclusionVolume_def]; positivity
  rw [isoFinitePressure_def, hderiv]; field_simp [hμ, hV0]

/-! ### 3. Pressure Bounds, Erratum 3 & Global Energy Minimization (`Ch. 4.2`) -/

/-- Lower bound on the general ellipsoidal isomorphic pressure: `5 / 2 ≤ p_∞ / μ` (`Ch. 4.2`). -/
theorem isoPressure_ge_five_halves (φ₂ φ₃ : ℝ) : 5 / 2 ≤ isoPressureRatio φ₂ φ₃ := by
  rw [isoPressureRatio_def, isoPsiMatrix_def]
  linarith [show 0 ≤ (1 / 5 : ℝ) * ((φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 + (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 +
    (φ₂ / φ₃ - φ₃ / φ₂) ^ 2) by positivity]

/-- For `φ₂, φ₃ > 0`, equality `p_∞ / μ = 5 / 2` holds if and only if the deformed inclusion
is spherical (`φ₂ = 1 ∧ φ₃ = 1`). -/
theorem isoPressure_eq_five_halves_iff {φ₂ φ₃ : ℝ} (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    isoPressureRatio φ₂ φ₃ = 5 / 2 ↔ φ₂ = 1 ∧ φ₃ = 1 := by
  rw [isoPressureRatio_def, isoPsiMatrix_def]
  constructor
  · intro heq
    have hsum : (φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 + (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 +
        (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 = 0 := by linarith
    have h1 : (φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 = 0 := by
      have ha : 0 ≤ (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 := by positivity
      have hb : 0 ≤ (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 := by positivity
      linarith [show 0 ≤ (φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 by positivity]
    have h2 : (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 = 0 := by
      have ha : 0 ≤ (φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 := by positivity
      have hb : 0 ≤ (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 := by positivity
      linarith [show 0 ≤ (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 by positivity]
    have hs1 : φ₂ ^ 2 = 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h1).resolve_right (by positivity)))
    have hs2 : φ₃ ^ 2 = 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h2).resolve_right (by positivity)))
    exact ⟨(sq_eq_one_iff.mp hs1).resolve_right (by linarith),
      (sq_eq_one_iff.mp hs2).resolve_right (by linarith)⟩
  · rintro ⟨rfl, rfl⟩; norm_num

private lemma isoPsiInclusion_amgm {Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    let x := (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 9 : ℝ)
    let y := (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 9 : ℝ)
    let z := (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 9 : ℝ)
    0 < x ∧ 0 < y ∧ 0 < z ∧ x * y * z = 1 ∧
      isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ =
        (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 := by
  intro x y z
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hz : 0 < z := by positivity
  have h3 : ∀ a : ℝ, 0 ≤ a → ((a ^ (2 / 9 : ℝ)) ^ 3 = a ^ (2 / 3 : ℝ)) := fun a ha ↦ by
    rw [← rpow_natCast _ 3, ← rpow_mul ha]; norm_num
  have hprod : x * y * z = 1 := by
    dsimp [x, y, z]
    rw [← mul_rpow (by positivity) (by positivity), ← mul_rpow (by positivity) (by positivity),
      show (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) * (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) *
        (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) = 1 by field_simp, one_rpow]
  refine ⟨hx, hy, hz, hprod, ?_⟩
  rw [isoPsiInclusion_def, ← h3 _ (by positivity), ← h3 _ (by positivity),
    ← h3 _ (by positivity)]
  linear_combination 3 * hprod

/-- Nonnegativity of `isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃` for positive aspect ratios (via AM-GM). -/
theorem isoPsiInclusion_nonneg {Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) : 0 ≤ isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ := by
  obtain ⟨hx, hy, hz, _, heq⟩ := isoPsiInclusion_amgm hΦ₀₂ hΦ₀₃ hφ₂ hφ₃
  rw [heq]; positivity

/-- For positive aspect ratios, `isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ = 0` iff
`(φ₂, φ₃) = (Φ₀₂, Φ₀₃)`. -/
theorem isoPsiInclusion_eq_zero_iff {Φ₀₂ Φ₀₃ φ₂ φ₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ = 0 ↔ φ₂ = Φ₀₂ ∧ φ₃ = Φ₀₃ := by
  constructor
  · intro heq
    obtain ⟨hx, hy, hz, hprod, hrepr⟩ := isoPsiInclusion_amgm hΦ₀₂ hΦ₀₃ hφ₂ hφ₃
    set x := (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) ^ (2 / 9 : ℝ)
    set y := (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) ^ (2 / 9 : ℝ)
    set z := (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) ^ (2 / 9 : ℝ)
    rw [hrepr] at heq
    have hsq : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 :=
      (mul_eq_zero.mp (div_eq_zero_iff.mp heq |>.resolve_right (by norm_num))).resolve_left
        (by linarith)
    have hxy : x = y :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y - z), sq_nonneg (z - x)]))
    have hyz : y = z :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x - y), sq_nonneg (z - x)]))
    have hx3 : x ^ 3 = 1 := by
      have : x ^ 3 = x * y * z := by rw [← hyz, ← hxy]; ring
      exact this.trans hprod
    have h9 : ∀ {a : ℝ}, 0 < a → a ^ (2 / 9 : ℝ) = 1 → a = 1 := fun {a} ha hpow ↦ by
      have hsq : a ^ 2 = 1 := by
        have h9' : (a ^ (2 / 9 : ℝ)) ^ 9 = a ^ 2 := by
          rw [← rpow_natCast _ 9, ← rpow_mul ha.le]; norm_num [rpow_two]
        rw [← h9', hpow, one_pow]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
    have hx1 : x = 1 := by
      have hfac : (x - 1) * (x ^ 2 + x + 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by nlinarith))
    have h1 := h9 (by positivity) hx1
    have h2 := h9 (by positivity) (hxy.symm.trans hx1)
    have h3 := h9 (by positivity) ((hxy.trans hyz).symm.trans hx1)
    have hφ₂3 : (φ₂ / Φ₀₂) ^ 3 = 1 := by
      calc (φ₂ / Φ₀₂) ^ 3 = (φ₂ ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * φ₃)) / (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) := by
            field_simp
        _ = 1 := by rw [h1, h2, div_one]
    have hφ₃3 : (φ₃ / Φ₀₃) ^ 3 = 1 := by
      calc (φ₃ / Φ₀₃) ^ 3 = (Φ₀₂ * φ₃ ^ 2 / (φ₂ * Φ₀₃ ^ 2)) / (Φ₀₂ * Φ₀₃ / (φ₂ * φ₃)) := by
            field_simp
        _ = 1 := by rw [h1, h3, div_one]
    have hcube1 : ∀ {r : ℝ}, 0 < r → r ^ 3 = 1 → r = 1 := fun {r} hr h3' ↦ by
      have : (r - 1) * (r ^ 2 + r + 1) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by nlinarith))
    exact ⟨(div_eq_one_iff_eq hΦ₀₂.ne').mp (hcube1 (div_pos hφ₂ hΦ₀₂) hφ₂3),
      (div_eq_one_iff_eq hΦ₀₃.ne').mp (hcube1 (div_pos hφ₃ hΦ₀₃) hφ₃3)⟩
  · rintro ⟨rfl, rfl⟩; rw [isoPsiInclusion_def]; field_simp; norm_num

/-- Erratum 3 counterexample: for an initially spherical inclusion (`Φ₀₂ = 1, Φ₀₃ = 1`),
`Φ₀₂ ≠ 0 ∨ Φ₀₃ ≠ 0` holds, yet `(1, 1)` is the unique global minimizer of `isoPsiTotal 1 1`
on `(0, ∞)²`, refuting the literal `Φ₀₂ ≠ 0 ∨ Φ₀₃ ≠ 0` condition in Section 4.2. -/
theorem erratum3_sphere_unique_minimizer {φ₂ φ₃ : ℝ} (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) :
    5 ≤ isoPsiTotal 1 1 φ₂ φ₃ ∧ (isoPsiTotal 1 1 φ₂ φ₃ = 5 ↔ φ₂ = 1 ∧ φ₃ = 1) := by
  have hM : 5 ≤ isoPsiMatrix φ₂ φ₃ := by
    have hp := isoPressure_ge_five_halves φ₂ φ₃; rw [isoPressureRatio_def] at hp; linarith
  have hI : 0 ≤ isoPsiInclusion 1 1 φ₂ φ₃ := isoPsiInclusion_nonneg one_pos one_pos hφ₂ hφ₃
  rw [isoPsiTotal_def]
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩⟩
  · have hM5 : isoPsiMatrix φ₂ φ₃ = 5 := by linarith
    have hp5 : isoPressureRatio φ₂ φ₃ = 5 / 2 := by rw [isoPressureRatio_def, hM5]
    exact (isoPressure_eq_five_halves_iff hφ₂ hφ₃).mp hp5
  · subst h2 h3; rw [isoPsiMatrix_def, isoPsiInclusion_def]; norm_num

private lemma hasFDerivAt_isoPsiTotal_one_one {Φ₀₂ Φ₀₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) :
    let d₁ : ℝ := (2 / 3 : ℝ) * (-(Φ₀₂ * Φ₀₃) ^ (2 / 3 : ℝ) +
      2 * (Φ₀₃ / Φ₀₂ ^ 2) ^ (2 / 3 : ℝ) - (Φ₀₂ / Φ₀₃ ^ 2) ^ (2 / 3 : ℝ))
    let d₂ : ℝ := (2 / 3 : ℝ) * (-(Φ₀₂ * Φ₀₃) ^ (2 / 3 : ℝ) -
      (Φ₀₃ / Φ₀₂ ^ 2) ^ (2 / 3 : ℝ) + 2 * (Φ₀₂ / Φ₀₃ ^ 2) ^ (2 / 3 : ℝ))
    HasFDerivAt (fun p : ℝ × ℝ ↦ isoPsiTotal Φ₀₂ Φ₀₃ p.1 p.2)
      (d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) (1, 1) := by
  intro d₁ d₂
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := ((1, 1) : ℝ × ℝ))
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := ((1, 1) : ℝ × ℝ))
  have hdiv : ∀ {u v : ℝ × ℝ → ℝ} {u' v' : ℝ × ℝ →L[ℝ] ℝ},
      HasFDerivAt u u' (1, 1) → HasFDerivAt v v' (1, 1) → v (1, 1) ≠ 0 →
      HasFDerivAt (fun p ↦ u p / v p)
        (((v (1, 1))⁻¹ • u' - (u (1, 1) / v (1, 1) ^ 2) • v')) (1, 1) := by
    intro u v u' v' hu hv hv0
    have hinv := (hasFDerivAt_inv hv0).comp (1, 1) hv
    refine (hu.mul hinv).congr_fderiv ?_
    ext <;> simp [div_eq_mul_inv, smul_eq_mul] <;> ring
  have hM1 : HasFDerivAt (fun p : ℝ × ℝ ↦ ((p.1 ^ 2 - 1) ^ 2 / p.1 ^ 2))
      (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 1) :=
    (hdiv (((hf.pow 2).sub_const 1).pow 2) (hf.pow 2) (by simp)).congr_fderiv (by ext <;> simp)
  have hM2 : HasFDerivAt (fun p : ℝ × ℝ ↦ ((p.2 ^ 2 - 1) ^ 2 / p.2 ^ 2))
      (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 1) :=
    (hdiv (((hs.pow 2).sub_const 1).pow 2) (hs.pow 2) (by simp)).congr_fderiv (by ext <;> simp)
  have hM3 : HasFDerivAt (fun p : ℝ × ℝ ↦ (p.1 / p.2 - p.2 / p.1) ^ 2)
      (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 1) :=
    (((hdiv hf hs (by simp)).sub (hdiv hs hf (by simp))).pow 2).congr_fderiv (by ext <;> simp)
  have hM : HasFDerivAt (fun p : ℝ × ℝ ↦ isoPsiMatrix p.1 p.2)
      (0 : ℝ × ℝ →L[ℝ] ℝ) (1, 1) := by
    have h := (((hM1.add hM2).add hM3).const_mul (1 / 5 : ℝ)).add_const 5
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv
      (by ext <;> simp)
    dsimp; rw [isoPsiMatrix_def]
  have hterm : ∀ (c : ℝ) (hc : 0 < c) (g : ℝ × ℝ → ℝ) (g' : ℝ × ℝ →L[ℝ] ℝ),
      g (1, 1) = c → HasFDerivAt g g' (1, 1) →
      HasFDerivAt (fun p : ℝ × ℝ ↦ (g p) ^ (2 / 3 : ℝ))
        (((2 / 3 : ℝ) * c ^ (-1 / 3 : ℝ)) • g') (1, 1) := fun c hc g g' hg1 hg ↦ by
    have hr := (Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ))
      (Or.inl (hg1 ▸ hc.ne'))).comp_hasFDerivAt (1, 1) hg
    rw [hg1, show (2 / 3 - 1 : ℝ) = (-1 / 3 : ℝ) by norm_num] at hr
    exact hr.congr_fderiv (by ext <;> simp [smul_eq_mul])
  have hg1 := hterm (Φ₀₂ * Φ₀₃) (by positivity) (fun p ↦ Φ₀₂ * Φ₀₃ / (p.1 * p.2))
    ((-(Φ₀₂ * Φ₀₃)) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ))
    (by simp) (by
      have h := hdiv (hasFDerivAt_const (Φ₀₂ * Φ₀₃) (1, 1)) (hf.mul hs) (by simp)
      refine h.congr_fderiv ?_; ext <;> simp [smul_add])
  have hg2 := hterm (Φ₀₃ / Φ₀₂ ^ 2) (by positivity)
    (fun p ↦ p.1 ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * p.2))
    ((2 * (Φ₀₃ / Φ₀₂ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(Φ₀₃ / Φ₀₂ ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (by simp) (by
      have h := hdiv ((hf.pow 2).mul_const Φ₀₃) (hs.const_mul (Φ₀₂ ^ 2)) (by simp [hΦ₀₂.ne'])
      refine h.congr_fderiv ?_; ext <;> simp <;> field_simp [hΦ₀₂.ne'])
  have hg3 := hterm (Φ₀₂ / Φ₀₃ ^ 2) (by positivity)
    (fun p ↦ Φ₀₂ * p.2 ^ 2 / (p.1 * Φ₀₃ ^ 2))
    ((-(Φ₀₂ / Φ₀₃ ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * (Φ₀₂ / Φ₀₃ ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (by simp) (by
      have h := hdiv ((hs.pow 2).const_mul Φ₀₂) (hf.mul_const (Φ₀₃ ^ 2)) (by simp [hΦ₀₃.ne'])
      refine h.congr_fderiv ?_; ext <;> simp <;> field_simp [hΦ₀₃.ne'])
  have hpow : ∀ c : ℝ, 0 < c → c ^ (-1 / 3 : ℝ) * c = c ^ (2 / 3 : ℝ) := fun c hc ↦ by
    rw [← rpow_add_one hc.ne']; norm_num
  have h1 := hpow _ (mul_pos hΦ₀₂ hΦ₀₃)
  have h2 := hpow _ (div_pos hΦ₀₃ (sq_pos_of_pos hΦ₀₂))
  have h3 := hpow _ (div_pos hΦ₀₂ (sq_pos_of_pos hΦ₀₃))
  have htot := hM.add (((hg1.add hg2).add hg3).sub_const 3)
  refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)).congr_fderiv ?_
  · dsimp; rw [isoPsiTotal_def, isoPsiInclusion_def]
  · refine ContinuousLinearMap.ext fun ⟨a, b⟩ ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, zero_add, d₁, d₂]
    linear_combination a * ((2 / 3 : ℝ) * (-h1 + 2 * h2 - h3)) +
      b * ((2 / 3 : ℝ) * (-h1 - h2 + 2 * h3))

/-- Critical-point characterization at the sphere `(1, 1)`:
`HasFDerivAt (fun p ↦ isoPsiTotal Φ₀₂ Φ₀₃ p.1 p.2) 0 (1, 1) ↔ Φ₀₂ = 1 ∧ Φ₀₃ = 1`. -/
theorem hasFDerivAt_isoPsiTotal_one_one_iff {Φ₀₂ Φ₀₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ isoPsiTotal Φ₀₂ Φ₀₃ p.1 p.2)
      (0 : ℝ × ℝ →L[ℝ] ℝ) ((1, 1) : ℝ × ℝ) ↔ Φ₀₂ = 1 ∧ Φ₀₃ = 1 := by
  let d₁ : ℝ := (2 / 3 : ℝ) * (-(Φ₀₂ * Φ₀₃) ^ (2 / 3 : ℝ) +
    2 * (Φ₀₃ / Φ₀₂ ^ 2) ^ (2 / 3 : ℝ) - (Φ₀₂ / Φ₀₃ ^ 2) ^ (2 / 3 : ℝ))
  let d₂ : ℝ := (2 / 3 : ℝ) * (-(Φ₀₂ * Φ₀₃) ^ (2 / 3 : ℝ) -
    (Φ₀₃ / Φ₀₂ ^ 2) ^ (2 / 3 : ℝ) + 2 * (Φ₀₂ / Φ₀₃ ^ 2) ^ (2 / 3 : ℝ))
  let L : ℝ × ℝ →L[ℝ] ℝ :=
    d₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + d₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfd : HasFDerivAt (fun p : ℝ × ℝ ↦ isoPsiTotal Φ₀₂ Φ₀₃ p.1 p.2) L (1, 1) :=
    hasFDerivAt_isoPsiTotal_one_one hΦ₀₂ hΦ₀₃
  have heq : HasFDerivAt (fun p : ℝ × ℝ ↦ isoPsiTotal Φ₀₂ Φ₀₃ p.1 p.2)
      (0 : ℝ × ℝ →L[ℝ] ℝ) ((1, 1) : ℝ × ℝ) ↔ L = 0 :=
    ⟨fun h0 ↦ hfd.unique h0, fun hL ↦ hL ▸ hfd⟩
  rw [heq]
  constructor
  · intro hL0
    have hd1 : d₁ = 0 := by simpa [L] using congrArg (fun f : ℝ × ℝ →L[ℝ] ℝ ↦ f (1, 0)) hL0
    have hd2 : d₂ = 0 := by simpa [L] using congrArg (fun f : ℝ × ℝ →L[ℝ] ℝ ↦ f (0, 1)) hL0
    let a := Φ₀₂ ^ (2 / 3 : ℝ)
    let b := Φ₀₃ ^ (2 / 3 : ℝ)
    have ha : 0 < a := by positivity
    have hb : 0 < b := by positivity
    have hab : (Φ₀₂ * Φ₀₃) ^ (2 / 3 : ℝ) = a * b := mul_rpow hΦ₀₂.le hΦ₀₃.le
    have hba2 : (Φ₀₃ / Φ₀₂ ^ 2) ^ (2 / 3 : ℝ) = b / a ^ 2 := by
      rw [div_rpow hΦ₀₃.le (sq_nonneg Φ₀₂), ← rpow_natCast Φ₀₂ 2, ← rpow_mul hΦ₀₂.le,
        show ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = (2 / 3 : ℝ) * ((2 : ℕ) : ℝ) by ring,
        rpow_mul hΦ₀₂.le, rpow_natCast]
    have hab2 : (Φ₀₂ / Φ₀₃ ^ 2) ^ (2 / 3 : ℝ) = a / b ^ 2 := by
      rw [div_rpow hΦ₀₂.le (sq_nonneg Φ₀₃), ← rpow_natCast Φ₀₃ 2, ← rpow_mul hΦ₀₃.le,
        show ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = (2 / 3 : ℝ) * ((2 : ℕ) : ℝ) by ring,
        rpow_mul hΦ₀₃.le, rpow_natCast]
    dsimp [d₁] at hd1; dsimp [d₂] at hd2
    rw [hab, hba2, hab2] at hd1 hd2
    have h1 : 2 * b ^ 3 - a ^ 3 * b ^ 3 - a ^ 3 = 0 := by
      have hd1' : -(a * b) + 2 * (b / a ^ 2) - a / b ^ 2 = 0 := by linarith
      calc 2 * b ^ 3 - a ^ 3 * b ^ 3 - a ^ 3
          = a ^ 2 * b ^ 2 * (-(a * b) + 2 * (b / a ^ 2) - a / b ^ 2) := by field_simp; ring
        _ = 0 := by rw [hd1', mul_zero]
    have h2 : 2 * a ^ 3 - a ^ 3 * b ^ 3 - b ^ 3 = 0 := by
      have hd2' : -(a * b) - b / a ^ 2 + 2 * (a / b ^ 2) = 0 := by linarith
      calc 2 * a ^ 3 - a ^ 3 * b ^ 3 - b ^ 3
          = a ^ 2 * b ^ 2 * (-(a * b) - b / a ^ 2 + 2 * (a / b ^ 2)) := by field_simp; ring
        _ = 0 := by rw [hd2', mul_zero]
    have hab3 : a ^ 3 = b ^ 3 := by linarith
    have ha3 : a ^ 3 = 1 := by
      rw [← hab3] at h1
      have hfac : a ^ 3 * (1 - a ^ 3) = 0 := by linear_combination h1
      have hne : a ^ 3 ≠ 0 := pow_ne_zero 3 ha.ne'
      linarith [(mul_eq_zero.mp hfac).resolve_left hne]
    have hb3 : b ^ 3 = 1 := hab3.symm.trans ha3
    have hΦ2 : Φ₀₂ ^ 2 = 1 := by
      have h' : (Φ₀₂ ^ (2 / 3 : ℝ)) ^ 3 = Φ₀₂ ^ 2 := by
        rw [← rpow_natCast _ 3, ← rpow_mul hΦ₀₂.le]; norm_num [rpow_two]
      exact h' ▸ ha3
    have hΦ3 : Φ₀₃ ^ 2 = 1 := by
      have h' : (Φ₀₃ ^ (2 / 3 : ℝ)) ^ 3 = Φ₀₃ ^ 2 := by
        rw [← rpow_natCast _ 3, ← rpow_mul hΦ₀₃.le]; norm_num [rpow_two]
      exact h' ▸ hb3
    exact ⟨(sq_eq_one_iff.mp hΦ2).resolve_right (by linarith),
      (sq_eq_one_iff.mp hΦ3).resolve_right (by linarith)⟩
  · rintro ⟨rfl, rfl⟩
    have hd10 : d₁ = 0 := by dsimp [d₁]; norm_num
    have hd20 : d₂ = 0 := by dsimp [d₂]; norm_num
    simp [L, hd10, hd20]

/-- Repaired non-spherical minimizer theorem (Section 4.2): whenever `Φ₀₂ > 0, Φ₀₃ > 0`
and the initial inclusion is non-spherical (`Φ₀₂ ≠ 1 ∨ Φ₀₃ ≠ 1`), `isoPsiTotal Φ₀₂ Φ₀₃` attains
a global minimum on `(0, ∞)²` at some non-spherical `(φ₂*, φ₃*) ≠ (1, 1)` with strictly lower
free energy than the spherical state `(1, 1)`, at which the isomorphic pressure strictly exceeds
`5 / 2`. -/
theorem exists_nonSpherical_minimizer {Φ₀₂ Φ₀₃ : ℝ} (hΦ₀₂ : 0 < Φ₀₂) (hΦ₀₃ : 0 < Φ₀₃)
    (hne : Φ₀₂ ≠ 1 ∨ Φ₀₃ ≠ 1) :
    ∃ φ₂Star > 0, ∃ φ₃Star > 0, (φ₂Star, φ₃Star) ≠ (1, 1) ∧
      (∀ φ₂ > 0, ∀ φ₃ > 0,
        isoPsiTotal Φ₀₂ Φ₀₃ φ₂Star φ₃Star ≤ isoPsiTotal Φ₀₂ Φ₀₃ φ₂ φ₃) ∧
      isoPsiTotal Φ₀₂ Φ₀₃ φ₂Star φ₃Star < isoPsiTotal Φ₀₂ Φ₀₃ 1 1 ∧
      5 / 2 < isoPressureRatio φ₂Star φ₃Star := by
  let C : ℝ := isoPsiTotal Φ₀₂ Φ₀₃ 1 1
  let M : ℝ := max 2 (5 * |C| + 2)
  have hM : 2 ≤ M := le_max_left _ _
  have hC_lt : 5 * C < (M - 1 / M) ^ 2 := by
    have h1 : 1 / M ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : 5 * |C| + 1 ≤ M - 1 / M := by
      have : 5 * |C| + 2 ≤ M := le_max_right _ _
      linarith
    have hsq : (5 * |C| + 1) ^ 2 ≤ (M - 1 / M) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [abs_nonneg C, le_abs_self C]
  let f : ℝ × ℝ → ℝ := fun p ↦ isoPsiTotal Φ₀₂ Φ₀₃ p.1 p.2
  let K : Set (ℝ × ℝ) := Icc M⁻¹ M ×ˢ Icc M⁻¹ M
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have h1K : ((1, 1) : ℝ × ℝ) ∈ K := ⟨⟨inv_le_one_of_one_le₀ (by linarith), by linarith⟩,
    ⟨inv_le_one_of_one_le₀ (by linarith), by linarith⟩⟩
  have hcont : ContinuousOn f {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    rw [show f = fun p : ℝ × ℝ ↦ isoPsiMatrix p.1 p.2 + isoPsiInclusion Φ₀₂ Φ₀₃ p.1 p.2 from
      funext fun p ↦ isoPsiTotal_def _ _ _ _]
    refine ContinuousOn.add ?_ ?_
    · rw [show (fun p : ℝ × ℝ ↦ isoPsiMatrix p.1 p.2) = fun p ↦
          (1 / 5 : ℝ) * ((p.1 ^ 2 - 1) ^ 2 / p.1 ^ 2 + (p.2 ^ 2 - 1) ^ 2 / p.2 ^ 2 +
            (p.1 / p.2 - p.2 / p.1) ^ 2) + 5 from funext fun p ↦ isoPsiMatrix_def _ _]
      fun_prop (disch := intro p hp; obtain ⟨h1, h2⟩ := hp; positivity)
    · rw [show (fun p : ℝ × ℝ ↦ isoPsiInclusion Φ₀₂ Φ₀₃ p.1 p.2) = fun p ↦
          (Φ₀₂ * Φ₀₃ / (p.1 * p.2)) ^ (2 / 3 : ℝ) +
            (p.1 ^ 2 * Φ₀₃ / (Φ₀₂ ^ 2 * p.2)) ^ (2 / 3 : ℝ) +
            (Φ₀₂ * p.2 ^ 2 / (p.1 * Φ₀₃ ^ 2)) ^ (2 / 3 : ℝ) - 3 from
        funext fun p ↦ isoPsiInclusion_def _ _ _ _]
      intro p hp
      obtain ⟨h1, h2⟩ := hp
      refine (((ContinuousAt.rpow_const (by fun_prop (disch := positivity))
        (Or.inl (by positivity))).add (ContinuousAt.rpow_const
        (by fun_prop (disch := positivity)) (Or.inl (by positivity)))).add
        (ContinuousAt.rpow_const (by fun_prop (disch := positivity))
          (Or.inl (by positivity)))).sub continuousAt_const |>.continuousWithinAt
  have hK_sub : K ⊆ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := fun p hp ↦
    ⟨lt_of_lt_of_le (by positivity) hp.1.1, lt_of_lt_of_le (by positivity) hp.2.1⟩
  obtain ⟨pStar, hpStarK, hpStarmin⟩ := hK_cpt.exists_isMinOn ⟨(1, 1), h1K⟩ (hcont.mono hK_sub)
  have hpStar_pos : 0 < pStar.1 ∧ 0 < pStar.2 := hK_sub hpStarK
  have hcoerc : ∀ {x : ℝ}, 0 < x → x ∉ Icc M⁻¹ M → (M - 1 / M) ^ 2 ≤ (x ^ 2 - 1) ^ 2 / x ^ 2 :=
    fun {x} hx hnot ↦ by
      rw [show (x ^ 2 - 1) ^ 2 / x ^ 2 = (x - 1 / x) ^ 2 by field_simp]
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      have hM1 : 0 ≤ M - 1 / M := by
        nlinarith [show 1 / M ≤ 1 from div_le_one_of_le₀ (by linarith) (by positivity)]
      rcases hnot with hxlt | hxgt
      · have hinv : M < 1 / x := by
          rw [one_div]; exact (lt_inv_comm₀ (by linarith : 0 < M) hx).mpr hxlt
        have hx1 : x < 1 / M := by simpa [one_div] using hxlt
        have hle : M - 1 / M ≤ -(x - 1 / x) := by linarith
        calc (M - 1 / M) ^ 2 ≤ (-(x - 1 / x)) ^ 2 := pow_le_pow_left₀ hM1 hle 2
          _ = (x - 1 / x) ^ 2 := by ring
      · have hinv : 1 / x < 1 / M := one_div_lt_one_div_of_lt (by linarith : 0 < M) hxgt
        have hle : M - 1 / M ≤ x - 1 / x := by linarith
        exact pow_le_pow_left₀ hM1 hle 2
  have hglob : ∀ φ₂ > 0, ∀ φ₃ > 0,
      isoPsiTotal Φ₀₂ Φ₀₃ pStar.1 pStar.2 ≤ isoPsiTotal Φ₀₂ Φ₀₃ φ₂ φ₃ := by
    intro φ₂ hφ₂ φ₃ hφ₃
    by_cases hmem : (φ₂, φ₃) ∈ K
    · exact hpStarmin hmem
    · have hC : isoPsiTotal Φ₀₂ Φ₀₃ pStar.1 pStar.2 ≤ C := hpStarmin h1K
      have hI : 0 ≤ isoPsiInclusion Φ₀₂ Φ₀₃ φ₂ φ₃ := isoPsiInclusion_nonneg hΦ₀₂ hΦ₀₃ hφ₂ hφ₃
      have hM_ge : C < isoPsiMatrix φ₂ φ₃ := by
        rw [mem_prod, not_and_or] at hmem
        rw [isoPsiMatrix_def]
        rcases hmem with hnot1 | hnot2
        · have hb := hcoerc hφ₂ hnot1
          have hpos : 0 ≤ (φ₃ ^ 2 - 1) ^ 2 / φ₃ ^ 2 + (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 := by positivity
          linarith
        · have hb := hcoerc hφ₃ hnot2
          have hpos : 0 ≤ (φ₂ ^ 2 - 1) ^ 2 / φ₂ ^ 2 + (φ₂ / φ₃ - φ₃ / φ₂) ^ 2 := by positivity
          linarith
      simp_rw [isoPsiTotal_def] at hC ⊢; linarith
  have hlt11 : isoPsiTotal Φ₀₂ Φ₀₃ pStar.1 pStar.2 < isoPsiTotal Φ₀₂ Φ₀₃ 1 1 := by
    refine lt_of_le_of_ne (hglob 1 one_pos 1 one_pos) fun heq ↦ ?_
    have hloc : IsLocalMin f (1, 1) := by
      have hop : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} :=
        (isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_const continuous_snd)
      exact Filter.Eventually.mono (hop.mem_nhds ⟨one_pos, one_pos⟩) fun p hp ↦ by
        dsimp [f]; rw [← heq]; exact hglob p.1 hp.1 p.2 hp.2
    have hfd11 := hasFDerivAt_isoPsiTotal_one_one hΦ₀₂ hΦ₀₃
    have hd0 : HasFDerivAt (fun p : ℝ × ℝ ↦ isoPsiTotal Φ₀₂ Φ₀₃ p.1 p.2)
        (0 : ℝ × ℝ →L[ℝ] ℝ) ((1, 1) : ℝ × ℝ) := by
      rw [← hloc.hasFDerivAt_eq_zero hfd11]; exact hfd11
    have h11 := (hasFDerivAt_isoPsiTotal_one_one_iff hΦ₀₂ hΦ₀₃).mp hd0
    rcases hne with h | h <;> exact h (by tauto)
  have hne11 : (pStar.1, pStar.2) ≠ (1, 1) := fun heq ↦ by
    have hp1 : pStar.1 = 1 := congrArg Prod.fst heq
    have hp2 : pStar.2 = 1 := congrArg Prod.snd heq
    rw [hp1, hp2] at hlt11
    exact lt_irrefl _ hlt11
  refine ⟨pStar.1, hpStar_pos.1, pStar.2, hpStar_pos.2, hne11, hglob, hlt11, ?_⟩
  have hge := isoPressure_ge_five_halves pStar.1 pStar.2
  refine lt_of_le_of_ne hge fun heq ↦ hne11 ?_
  have := (isoPressure_eq_five_halves_iff hpStar_pos.1 hpStar_pos.2).mp heq.symm
  ext <;> simp [this]

end

end Papers.arxiv_2411_04948
