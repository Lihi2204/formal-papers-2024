module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, Manabendra
   Sharma, Maxim Yu Khlopov, "Quantum Gravity Corrections to Hawking Radiation via GUP",
   arXiv:2407.19268 (v1), https://arxiv.org/abs/2407.19268. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.Lorentzian.ProductSpacetime
public import PaperLib.Geometry.RobertsonWalker.WarpedProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_19268.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

/-!
# GUP-Corrected Schwarzschild and Painlevé-Gullstrand Spacetime Metrics

Formalizes the 4D Lorentzian spacetime geometry of the GUP-corrected Schwarzschild black hole in
static Schwarzschild (`schwMetric`) and Painlevé-Gullstrand (`pgMetric`) coordinates, their
diffeomorphism (`pgDiffeomorph`) and pullback equivalence on `schwExteriorDomain`, radial null
vectors, light-cone tipping across the outer horizon, and the self-gravitating mass `M - omega`
(`main.tex`, `arXiv:2407.19268v1`, lines 102--157).

## Main declarations

* `schwExteriorDomain`, `pgDomain`, `schwExteriorDomain_subset_pgDomain`.
* `schwMetric`, `isLorentzianMetric_schwMetric`, `isTimelikeVector_schwDt`,
  `isSpacelikeVector_schwDr`.
* `pgMetric`, `isLorentzianMetric_pgMetric`, `pgExteriorMetric`, `pgTimeShift`,
  `pgDiffeomorph`, `pullbackDiffeomorph_pgExteriorMetric`.
* `radialOutgoingNullVec`, `radialIngoingNullVec`, `isLightlikeVector_pgMetric_radial_iff`,
  `isTimelikeVector_pgMetric_dt`, `isLightlikeVector_pgMetric_dt_horizon`,
  `isSpacelikeVector_pgMetric_dt_interior`.

## Source correspondence

* `main.tex` (`arXiv:2407.19268v1`):
  - Section `\ref{1}`, lines 102--130 (`\label{gup}`, `\label{event}`): `schwExteriorDomain`,
    `schwMetric`, `isLorentzianMetric_schwMetric`, `isTimelikeVector_schwDt`,
    `isSpacelikeVector_schwDr`.
  - Section `\ref{1}`, lines 133--140 (`\label{pgtrans}`): `pgDomain`, `pgMetric`,
    `isLorentzianMetric_pgMetric`, `pgExteriorMetric`, `pgTimeShift`, `pgDiffeomorph`,
    `pullbackDiffeomorph_pgExteriorMetric`.
  - Section `\ref{2}`, lines 142--157 (`\label{null}`): `radialOutgoingNullVec`,
    `radialIngoingNullVec`, `isLightlikeVector_pgMetric_radial_iff`, horizon light-cone tipping,
    and the self-gravitating (`M - omega`) metric and null-vector theorems.

-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2407_19268

/-! ### 1. Coordinate Domains -/

/-- Exterior Schwarzschild coordinate domain `{x | outerHorizon M alpha < x 1 ∧ x 2 ∈ Ioo 0 π}`. -/
def schwExteriorDomain (M alpha : ℝ) : Opens (Fin 4 → ℝ) :=
  ⟨{x : Fin 4 → ℝ | outerHorizon M alpha < x 1 ∧ x 2 ∈ Ioo 0 Real.pi},
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_Ioo.preimage (continuous_apply 2))⟩

/-- Definitional equation for `schwExteriorDomain`. -/
theorem schwExteriorDomain_def (M alpha : ℝ) : schwExteriorDomain M alpha =
    ⟨{x : Fin 4 → ℝ | outerHorizon M alpha < x 1 ∧ x 2 ∈ Ioo 0 Real.pi},
      (isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2))⟩ := by rfl

/-- Membership characterization for `schwExteriorDomain`. -/
@[simp, grind =]
theorem mem_schwExteriorDomain_iff (M alpha : ℝ) (x : Fin 4 → ℝ) :
    x ∈ schwExteriorDomain M alpha ↔ outerHorizon M alpha < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi :=
  Iff.rfl

/-- Painlevé-Gullstrand domain `{x | max 0 (alpha / (8 * M)) < x 1 ∧ x 2 ∈ Ioo 0 π}`,
extending `schwExteriorDomain` across both horizons. -/
def pgDomain (M alpha : ℝ) : Opens (Fin 4 → ℝ) :=
  ⟨{x : Fin 4 → ℝ | max 0 (alpha / (8 * M)) < x 1 ∧ x 2 ∈ Ioo 0 Real.pi},
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_Ioo.preimage (continuous_apply 2))⟩

/-- Definitional equation for `pgDomain`. -/
theorem pgDomain_def (M alpha : ℝ) : pgDomain M alpha =
    ⟨{x : Fin 4 → ℝ | max 0 (alpha / (8 * M)) < x 1 ∧ x 2 ∈ Ioo 0 Real.pi},
      (isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2))⟩ := by rfl

/-- Membership characterization for `pgDomain`. -/
@[simp, grind =]
theorem mem_pgDomain_iff (M alpha : ℝ) (x : Fin 4 → ℝ) :
    x ∈ pgDomain M alpha ↔ 0 < x 1 ∧ alpha / (8 * M) < x 1 ∧ 0 < x 2 ∧ x 2 < Real.pi := by
  change max 0 (alpha / (8 * M)) < x 1 ∧ x 2 ∈ Ioo 0 Real.pi ↔ _
  simp only [max_lt_iff, mem_Ioo, and_assoc]

/-- For `0 < M` and `alpha ≤ 4 * M ^ 2`, `schwExteriorDomain M alpha ≤ pgDomain M alpha`. -/
theorem schwExteriorDomain_le_pgDomain {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    schwExteriorDomain M alpha ≤ pgDomain M alpha := fun _ hx ↦ by
  rw [mem_schwExteriorDomain_iff] at hx; rw [mem_pgDomain_iff]
  exact ⟨(outerHorizon_pos hM alpha).trans hx.1,
    (alpha_div_eight_mul_lt_outerHorizon hM h).trans hx.1, hx.2⟩

/-- Set-theoretic inclusion of `schwExteriorDomain M alpha` inside `pgDomain M alpha`. -/
theorem schwExteriorDomain_subset_pgDomain {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    (schwExteriorDomain M alpha : Set (Fin 4 → ℝ)) ⊆ pgDomain M alpha :=
  schwExteriorDomain_le_pgDomain hM h

/-- Standard equatorial witness `(0, outerHorizon M alpha + 1, π / 2, 0)` in the exterior. -/
def schwExteriorWitness (M alpha : ℝ) : Fin 4 → ℝ :=
  ![0, outerHorizon M alpha + 1, Real.pi / 2, 0]

/-- Definitional equation for `schwExteriorWitness`. -/
theorem schwExteriorWitness_def (M alpha : ℝ) :
    schwExteriorWitness M alpha = ![0, outerHorizon M alpha + 1, Real.pi / 2, 0] := by rfl

/-- The exterior witness point belongs to `schwExteriorDomain M alpha`, witnessing nonemptiness. -/
theorem schwExteriorWitness_mem (M alpha : ℝ) :
    schwExteriorWitness M alpha ∈ schwExteriorDomain M alpha := by
  rw [schwExteriorWitness_def, mem_schwExteriorDomain_iff]
  exact ⟨by simp, half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-- The exterior witness point also belongs to `pgDomain M alpha`. -/
theorem schwExteriorWitness_mem_pgDomain {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    schwExteriorWitness M alpha ∈ pgDomain M alpha :=
  schwExteriorDomain_le_pgDomain hM h (schwExteriorWitness_mem M alpha)

/-- The outer-horizon equatorial point belongs to `pgDomain M alpha`. -/
theorem outerHorizon_pt_mem_pgDomain {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    ![0, outerHorizon M alpha, Real.pi / 2, 0] ∈ pgDomain M alpha := by
  rw [mem_pgDomain_iff]
  exact ⟨outerHorizon_pos hM alpha, alpha_div_eight_mul_lt_outerHorizon hM h,
    half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-- The outer-horizon equatorial point does not lie in `schwExteriorDomain M alpha`. -/
theorem outerHorizon_pt_notMem_schwExteriorDomain (M alpha : ℝ) :
    ![0, outerHorizon M alpha, Real.pi / 2, 0] ∉ schwExteriorDomain M alpha := by
  rw [mem_schwExteriorDomain_iff]; simp

/-- In the sub-extremal positive-GUP regime, `alpha / (8 * M) < innerHorizon M alpha`. -/
theorem alpha_div_eight_mul_lt_innerHorizon {M alpha : ℝ} (hM : 0 < M) (ha : 0 < alpha)
    (h : alpha ≤ 4 * M ^ 2) : alpha / (8 * M) < innerHorizon M alpha := by
  have hout_pos := outerHorizon_pos hM alpha
  have hout_lt : outerHorizon M alpha < 2 * M := by
    rw [outerHorizon_def]
    linarith [(Real.sqrt_lt' (by positivity)).mpr (by nlinarith : 4 * M ^ 2 - alpha < (2 * M) ^ 2)]
  have hinner_eq : innerHorizon M alpha = alpha / (4 * outerHorizon M alpha) := by
    field_simp [hout_pos.ne']; linarith [innerHorizon_mul_outerHorizon h]
  rw [hinner_eq]; exact div_lt_div_of_pos_left ha (by positivity) (by linarith)

/-- The inner-horizon equatorial point belongs to `pgDomain M alpha` for `0 < alpha ≤ 4 M²`. -/
theorem innerHorizon_pt_mem_pgDomain {M alpha : ℝ} (hM : 0 < M) (ha : 0 < alpha)
    (h : alpha ≤ 4 * M ^ 2) : ![0, innerHorizon M alpha, Real.pi / 2, 0] ∈ pgDomain M alpha := by
  rw [mem_pgDomain_iff]
  exact ⟨innerHorizon_pos hM ha h, alpha_div_eight_mul_lt_innerHorizon hM ha h,
    half_pos Real.pi_pos, half_lt_self Real.pi_pos⟩

/-- The inner-horizon equatorial point does not lie in `schwExteriorDomain M alpha`. -/
theorem innerHorizon_pt_notMem_schwExteriorDomain (M alpha : ℝ) :
    ![0, innerHorizon M alpha, Real.pi / 2, 0] ∉ schwExteriorDomain M alpha := by
  rw [mem_schwExteriorDomain_iff]; simp [not_lt.mpr (innerHorizon_le_outerHorizon M alpha)]

/-! ### 2. Open-Submanifold Bilinear Metric Construction Helpers -/

private theorem vec4_0 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl
private theorem vec4_1 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl
private theorem vec4_2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
private theorem vec4_3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl

private def toOpenTan {U : Opens (Fin 4 → ℝ)} (x : U) (v : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
    ((NormedSpace.fromTangentSpace x.1).symm v)

private theorem fromTangentSpace_toOpenTan {U : Opens (Fin 4 → ℝ)} (x : U) (v : Fin 4 → ℝ) :
    NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x (toOpenTan x v)) = v := by
  dsimp only [toOpenTan]
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

private theorem toOpenTan_eq {U : Opens (Fin 4 → ℝ)} (x : U) (v : Fin 4 → ℝ) :
    toOpenTan x v = (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply x _).trans
    (NormedSpace.fromTangentSpace_symm_apply x.1 v)

private theorem toOpenTan_dt_ne_zero {U : Opens (Fin 4 → ℝ)} (x : U) (rdot : ℝ) :
    toOpenTan x ![1, rdot, 0, 0] ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun f : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ↦
    NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x f) 0) h0
  rw [fromTangentSpace_toOpenTan, map_zero, map_zero] at h; norm_num at h

private def coordProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def metricBilinForm (a₀ b a₁ a₂ a₃ : ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  a₀ • (coordProj 0).smulRight (coordProj 0) +
    b • ((coordProj 0).smulRight (coordProj 1) + (coordProj 1).smulRight (coordProj 0)) +
    a₁ • (coordProj 1).smulRight (coordProj 1) +
    a₂ • (coordProj 2).smulRight (coordProj 2) +
    a₃ • (coordProj 3).smulRight (coordProj 3)

private theorem metricBilinForm_apply (a₀ b a₁ a₂ a₃ : ℝ) (v w : Fin 4 → ℝ) :
    metricBilinForm a₀ b a₁ a₂ a₃ v w =
      a₀ * (v 0 * w 0) + b * (v 0 * w 1 + v 1 * w 0) +
        a₁ * (v 1 * w 1) + a₂ * (v 2 * w 2) + a₃ * (v 3 * w 3) := by
  simp only [metricBilinForm, coordProj, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

private theorem isSymm_metricBilinForm (a₀ b a₁ a₂ a₃ : ℝ) :
    (metricBilinForm a₀ b a₁ a₂ a₃).toBilinForm.IsSymm := ⟨fun v w ↦ by
  simp only [ContinuousLinearMap.toBilinForm_apply, metricBilinForm_apply]; ring⟩

private theorem nondegenerate_of_isSymm_left {B : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ}
    (hsym : B.toBilinForm.IsSymm) (hleft : ∀ v, (∀ w, B v w = 0) → v = 0) :
    B.toBilinForm.Nondegenerate :=
  ⟨fun v hv ↦ hleft v hv, fun w hw ↦ hleft w fun v ↦ (hsym.eq w v).trans (hw v)⟩

private theorem contDiffAt_metricBilinForm {a₀ b a₁ a₂ a₃ : (Fin 4 → ℝ) → ℝ}
    {x : Fin 4 → ℝ} (ha₀ : ContDiffAt ℝ ∞ a₀ x) (hb : ContDiffAt ℝ ∞ b x)
    (ha₁ : ContDiffAt ℝ ∞ a₁ x) (ha₂ : ContDiffAt ℝ ∞ a₂ x) (ha₃ : ContDiffAt ℝ ∞ a₃ x) :
    ContDiffAt ℝ ∞ (fun y ↦ metricBilinForm (a₀ y) (b y) (a₁ y) (a₂ y) (a₃ y)) x :=
  (((ha₀.smul contDiffAt_const).add (hb.smul contDiffAt_const)).add
    (ha₁.smul contDiffAt_const)).add (ha₂.smul contDiffAt_const) |>.add
      (ha₃.smul contDiffAt_const)

private theorem contDiffAt_gupLapse_coord {M alpha : ℝ} {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ gupLapse M alpha (y 1)) x := by
  have hc : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1) x := (coordProj 1).contDiff.contDiffAt
  rw [show (fun y : Fin 4 → ℝ ↦ gupLapse M alpha (y 1)) =
    fun y : Fin 4 → ℝ ↦ 1 - (2 * M) / y 1 + alpha / (4 * (y 1) ^ 2) from
      funext fun y ↦ gupLapse_def M alpha (y 1)]
  exact (contDiffAt_const.sub (contDiffAt_const.div hc hx)).add
    (contDiffAt_const.div (contDiffAt_const.mul (hc.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)))

private theorem contDiffAt_rSq (x : Fin 4 → ℝ) :
    ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ (y 1) ^ 2) x :=
  ((coordProj 1).contDiff.contDiffAt).pow 2

private theorem contDiffAt_rSqSinSq (x : Fin 4 → ℝ) :
    ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ (y 1) ^ 2 * Real.sin (y 2) ^ 2) x :=
  (contDiffAt_rSq x).mul
    ((Real.contDiff_sin.contDiffAt.comp x (coordProj 2).contDiff.contDiffAt).pow 2)

private def ambientBilinField
    (B : (Fin 4 → ℝ) → ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ)) (y : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ :=
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) y
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (B y)

private theorem ambientBilinField_apply
    (B : (Fin 4 → ℝ) → ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ))
    (y : Fin 4 → ℝ) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) :
    ambientBilinField B y v w =
      B y (NormedSpace.fromTangentSpace y v) (NormedSpace.fromTangentSpace y w) := rfl

private def mkOpenFin4Metric (U : Opens (Fin 4 → ℝ))
    (B : (Fin 4 → ℝ) → ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ))
    (hB_sm : ∀ x : U, ContDiffAt ℝ ∞ B x.1) (hB_symm : ∀ x : U, (B x.1).toBilinForm.IsSymm)
    (hB_nd : ∀ x : U, (B x.1).toBilinForm.Nondegenerate) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U) where
  toContMDiffSection :=
    { toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilinField B) U
      contMDiff_toFun := fun x ↦ by
        refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
        rw [contMDiffAt_section_iff]
        refine (hB_sm x).contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
        simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
          LinearMap.id_apply]
        have hsymm (u : Fin 4 → ℝ) :
            (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x.1).symm y u =
              (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u := by
          have h := (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ))
            x.1).symm_apply_apply_mk (by simp : y ∈ (trivializationAt (Fin 4 → ℝ)
              (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x.1).baseSet)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm u)
          rwa [trivializationAt_model_space_apply, NormedSpace.fromTangentSpace_symm_apply] at h
        rw [hsymm v, hsymm w, ambientBilinField_apply, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearEquiv.apply_symm_apply] }
  symm x := ⟨fun v w ↦ by
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilinField B) U x v w =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilinField B) U x w v
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, ambientBilinField_apply]
    exact (hB_symm x).eq _ _⟩
  nondegenerate x := by
    let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.1)
    have hL (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) (u : Fin 4 → ℝ) :
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear
          (ambientBilinField B) U x v (toOpenTan x u) = B x.1 (e v) u := by
      rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, ambientBilinField_apply,
        fromTangentSpace_toOpenTan]; rfl
    have hR (u : Fin 4 → ℝ) (w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
        TauCeti.Manifold.restrictOpenTangentSpaceBilinear
          (ambientBilinField B) U x (toOpenTan x u) w = B x.1 u (e w) := by
      rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, ambientBilinField_apply,
        fromTangentSpace_toOpenTan]; rfl
    exact ⟨fun v hv ↦ e.injective ((map_zero e).symm ▸
        (hB_nd x).1 (e v) fun u ↦ (hL v u).symm.trans (hv (toOpenTan x u))),
      fun w hw ↦ e.injective ((map_zero e).symm ▸
        (hB_nd x).2 (e w) fun u ↦ (hR u w).symm.trans (hw (toOpenTan x u)))⟩

private theorem mkOpenFin4Metric_apply (U : Opens (Fin 4 → ℝ))
    (B : (Fin 4 → ℝ) → ((Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ))
    (hB_sm : ∀ x : U, ContDiffAt ℝ ∞ B x.1) (hB_symm : ∀ x : U, (B x.1).toBilinForm.IsSymm)
    (hB_nd : ∀ x : U, (B x.1).toBilinForm.Nondegenerate)
    (x : U) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mkOpenFin4Metric U B hB_sm hB_symm hB_nd x v w = B x.1 (v : Fin 4 → ℝ) (w : Fin 4 → ℝ) := by
  rw [show mkOpenFin4Metric U B hB_sm hB_symm hB_nd x v w =
    TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientBilinField B) U x v w from rfl,
    TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, ambientBilinField_apply,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]

private theorem sigPos_lorentzStd :
    sigPos (QuadraticMap.weightedSumSquares ℝ (![-1, 1, 1, 1] : Fin 4 → ℝ)) = 3 := by
  rw [QuadraticForm.sigPos_weightedSumSquares, show {i : Fin 4 | (0 : ℝ) < ![-1, 1, 1, 1] i} =
    (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) by ext i; fin_cases i <;> simp,
    Set.ncard_coe_finset]; decide

private theorem sigNeg_lorentzStd :
    sigNeg (QuadraticMap.weightedSumSquares ℝ (![-1, 1, 1, 1] : Fin 4 → ℝ)) = 1 := by
  rw [QuadraticForm.sigNeg_weightedSumSquares,
    show {i : Fin 4 | (![-1, 1, 1, 1] : Fin 4 → ℝ) i < 0} =
      (({0} : Finset (Fin 4)) : Set (Fin 4)) by ext i; fin_cases i <;> simp,
    Set.ncard_coe_finset]; decide

private theorem isLorentzianMetric_of_weightedSumSquares {U : Opens (Fin 4 → ℝ)}
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := U))
    (hiso : ∀ x : U, ∃ L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ),
      ∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x, g x v v =
        QuadraticMap.weightedSumSquares ℝ (![-1, 1, 1, 1] : Fin 4 → ℝ) (L (v : Fin 4 → ℝ))) :
    TauCeti.Manifold.IsLorentzianMetric 3 g := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]; intro x; obtain ⟨L, hL⟩ := hiso x
  let e : ((g x).toBilinForm.toQuadraticMap).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ (![-1, 1, 1, 1] : Fin 4 → ℝ)) :=
    { toLinearEquiv :=
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).toLinearEquiv.trans
          (NormedSpace.fromTangentSpace x.1).toLinearEquiv).trans L
      map_app' := fun v ↦ by
        change QuadraticMap.weightedSumSquares ℝ (![-1, 1, 1, 1] : Fin 4 → ℝ)
          (L (NormedSpace.fromTangentSpace x.1 (TauCeti.Manifold.tangentSpaceOpenEquiv x v))) =
          g x v v
        rw [NormedSpace.fromTangentSpace_apply, TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
        exact (hL v).symm }
  exact Prod.ext
    (by rw [g.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, sigPos_lorentzStd])
    (by rw [g.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, sigNeg_lorentzStd])

/-! ### 3. 4D Static GUP-Schwarzschild Metric -/

private def schwBilin (M alpha : ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  metricBilinForm (-(gupLapse M alpha (x 1))) 0 (gupLapse M alpha (x 1))⁻¹
    ((x 1) ^ 2) ((x 1) ^ 2 * Real.sin (x 2) ^ 2)

private theorem schwBilin_apply (M alpha : ℝ) (x v w : Fin 4 → ℝ) :
    schwBilin M alpha x v w =
      -(gupLapse M alpha (x 1) * (v 0 * w 0)) + (gupLapse M alpha (x 1))⁻¹ * (v 1 * w 1) +
        (x 1) ^ 2 * (v 2 * w 2 + Real.sin (x 2) ^ 2 * (v 3 * w 3)) := by
  rw [schwBilin, metricBilinForm_apply]; ring

private theorem contDiffAt_schwBilin {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) : ContDiffAt ℝ ∞ (schwBilin M alpha) x.1 := by
  have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
  have hg_pos := gupLapse_pos_of_gt_outerHorizon hM h hx.1
  have hg_sm := contDiffAt_gupLapse_coord (M := M) (alpha := alpha)
    ((outerHorizon_pos hM alpha).trans hx.1).ne'
  exact contDiffAt_metricBilinForm hg_sm.neg contDiffAt_const (hg_sm.inv hg_pos.ne')
    (contDiffAt_rSq x.1) (contDiffAt_rSqSinSq x.1)

private theorem nondegenerate_schwBilin {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) : (schwBilin M alpha x.1).toBilinForm.Nondegenerate := by
  have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
  have hr_pos : 0 < x.1 1 := (outerHorizon_pos hM alpha).trans hx.1
  have hg_pos := gupLapse_pos_of_gt_outerHorizon hM h hx.1
  have hsin_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  refine nondegenerate_of_isSymm_left (isSymm_metricBilinForm _ _ _ _ _) fun v hv ↦ ?_
  have h0 := hv (Pi.single 0 1); have h1 := hv (Pi.single 1 1)
  have h2 := hv (Pi.single 2 1); have h3 := hv (Pi.single 3 1)
  simp only [schwBilin_apply, Pi.single_apply] at h0 h1 h2 h3; norm_num at h0 h1 h2 h3
  ext i; fin_cases i <;> simp [h0.resolve_left hg_pos.ne', h1.resolve_left hg_pos.ne',
    h2.resolve_left hr_pos.ne', (h3.resolve_left hr_pos.ne').resolve_left hsin_pos.ne']

/-- Static 4-dimensional GUP-corrected Schwarzschild metric on `schwExteriorDomain M alpha`:
`ds² = -g(r) dt_s² + g(r)⁻¹ dr² + r² (dθ² + sin² θ dφ²)`. -/
def schwMetric {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ))
      (M := schwExteriorDomain M alpha) :=
  mkOpenFin4Metric (schwExteriorDomain M alpha) (schwBilin M alpha)
    (contDiffAt_schwBilin hM h) (fun _ ↦ isSymm_metricBilinForm _ _ _ _ _)
    (nondegenerate_schwBilin hM h)

/-- Evaluation of `schwMetric hM h` on tangent vectors at `x : schwExteriorDomain M alpha`. -/
@[simp]
theorem schwMetric_apply {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    schwMetric hM h x v w =
      -(gupLapse M alpha (x.1 1) * ((v : Fin 4 → ℝ) 0 * (w : Fin 4 → ℝ) 0)) +
        (gupLapse M alpha (x.1 1))⁻¹ * ((v : Fin 4 → ℝ) 1 * (w : Fin 4 → ℝ) 1) +
        (x.1 1) ^ 2 * ((v : Fin 4 → ℝ) 2 * (w : Fin 4 → ℝ) 2 +
          Real.sin (x.1 2) ^ 2 * ((v : Fin 4 → ℝ) 3 * (w : Fin 4 → ℝ) 3)) :=
  (mkOpenFin4Metric_apply _ _ _ _ _ x v w).trans (schwBilin_apply M alpha x.1 _ _)

/-- Diagonal evaluation of `schwMetric hM h` on a single tangent vector `v`. -/
theorem schwMetric_self {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    schwMetric hM h x v v =
      -(gupLapse M alpha (x.1 1) * (v : Fin 4 → ℝ) 0 ^ 2) +
        (gupLapse M alpha (x.1 1))⁻¹ * (v : Fin 4 → ℝ) 1 ^ 2 +
        (x.1 1) ^ 2 * ((v : Fin 4 → ℝ) 2 ^ 2 + Real.sin (x.1 2) ^ 2 * (v : Fin 4 → ℝ) 3 ^ 2) := by
  rw [schwMetric_apply]; ring

/-- Lorentzian signature `(3, 1)` of `schwMetric hM h` on `schwExteriorDomain M alpha`. -/
theorem isLorentzianMetric_schwMetric {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    TauCeti.Manifold.IsLorentzianMetric 3 (schwMetric hM h) := by
  refine isLorentzianMetric_of_weightedSumSquares (schwMetric hM h) fun x ↦ ?_
  have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
  have hr_pos : 0 < x.1 1 := (outerHorizon_pos hM alpha).trans hx.1
  have hg_pos := gupLapse_pos_of_gt_outerHorizon hM h hx.1
  have hsin_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.1 hx.2.2
  set sg : ℝ := Real.sqrt (gupLapse M alpha (x.1 1))
  have hsg_pos : 0 < sg := Real.sqrt_pos.mpr hg_pos
  have hsg_sq : sg ^ 2 = gupLapse M alpha (x.1 1) := Real.sq_sqrt hg_pos.le
  let L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v ↦ ![sg * v 0, sg⁻¹ * v 1, x.1 1 * v 2, (x.1 1 * Real.sin (x.1 2)) * v 3]
      invFun := fun u ↦ ![sg⁻¹ * u 0, sg * u 1, (x.1 1)⁻¹ * u 2,
        (x.1 1 * Real.sin (x.1 2))⁻¹ * u 3]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ by
        ext i; fin_cases i <;> simp <;> field_simp [hsg_pos.ne', hr_pos.ne', hsin_pos.ne']
      right_inv := fun u ↦ by
        ext i; fin_cases i <;> simp <;> field_simp [hsg_pos.ne', hr_pos.ne', hsin_pos.ne'] }
  refine ⟨L, fun v ↦ ?_⟩
  rw [schwMetric_self, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  change _ = (-1 : ℝ) * (sg * v 0 * (sg * v 0)) + 1 * (sg⁻¹ * v 1 * (sg⁻¹ * v 1)) +
    1 * (x.1 1 * v 2 * (x.1 1 * v 2)) +
    1 * ((x.1 1 * Real.sin (x.1 2)) * v 3 * ((x.1 1 * Real.sin (x.1 2)) * v 3))
  field_simp [hsg_pos.ne', hg_pos.ne']; rw [← hsg_sq]; ring

/-- `∂_{t_s} = ![1, 0, 0, 0]` is everywhere timelike for `schwMetric hM h`. -/
theorem isTimelikeVector_schwDt {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) :
    TauCeti.Manifold.IsTimelikeVector (schwMetric hM h) x ![1, 0, 0, 0] := by
  refine toOpenTan_eq x ![1, 0, 0, 0] ▸ ?_
  rw [TauCeti.Manifold.isTimelikeVector_iff, schwMetric_self, toOpenTan_eq]
  simpa using gupLapse_pos_of_gt_outerHorizon hM h
    ((mem_schwExteriorDomain_iff M alpha x.1).mp x.2).1

/-- `∂_r = ![0, 1, 0, 0]` is everywhere spacelike for `schwMetric hM h`. -/
theorem isSpacelikeVector_schwDr {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) :
    TauCeti.Manifold.IsSpacelikeVector (schwMetric hM h) x ![0, 1, 0, 0] := by
  refine toOpenTan_eq x ![0, 1, 0, 0] ▸ ?_
  rw [TauCeti.Manifold.isSpacelikeVector_iff, schwMetric_self, toOpenTan_eq]
  simpa using inv_pos.mpr
    (gupLapse_pos_of_gt_outerHorizon hM h ((mem_schwExteriorDomain_iff M alpha x.1).mp x.2).1)

/-! ### 4. 4D Painlevé-Gullstrand Metric -/

private def pgBilin (M alpha : ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  metricBilinForm (-(gupLapse M alpha (x 1))) (Real.sqrt (1 - gupLapse M alpha (x 1))) 1
    ((x 1) ^ 2) ((x 1) ^ 2 * Real.sin (x 2) ^ 2)

private theorem pgBilin_apply (M alpha : ℝ) (x v w : Fin 4 → ℝ) :
    pgBilin M alpha x v w =
      -(gupLapse M alpha (x 1) * (v 0 * w 0)) +
        Real.sqrt (1 - gupLapse M alpha (x 1)) * (v 0 * w 1 + v 1 * w 0) +
        v 1 * w 1 + (x 1) ^ 2 * (v 2 * w 2 + Real.sin (x 2) ^ 2 * (v 3 * w 3)) := by
  rw [pgBilin, metricBilinForm_apply]; ring

private theorem contDiffAt_pgBilin {M alpha : ℝ} (hM : 0 < M) (x : pgDomain M alpha) :
    ContDiffAt ℝ ∞ (pgBilin M alpha) x.1 := by
  have hx := (mem_pgDomain_iff M alpha x.1).mp x.2
  have h1mg := one_sub_gupLapse_pos_of_gt hM hx.1 hx.2.1
  have hg_sm := contDiffAt_gupLapse_coord (M := M) (alpha := alpha) hx.1.ne'
  have hq_sm : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ Real.sqrt (1 - gupLapse M alpha (y 1))) x.1 :=
    (Real.contDiffAt_sqrt h1mg.ne').comp x.1 (contDiffAt_const.sub hg_sm)
  exact contDiffAt_metricBilinForm hg_sm.neg hq_sm contDiffAt_const
    (contDiffAt_rSq x.1) (contDiffAt_rSqSinSq x.1)

private theorem nondegenerate_pgBilin {M alpha : ℝ} (hM : 0 < M) (x : pgDomain M alpha) :
    (pgBilin M alpha x.1).toBilinForm.Nondegenerate := by
  have hx := (mem_pgDomain_iff M alpha x.1).mp x.2
  have hq_sq := Real.sq_sqrt (one_sub_gupLapse_pos_of_gt hM hx.1 hx.2.1).le
  have hsin_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  refine nondegenerate_of_isSymm_left (isSymm_metricBilinForm _ _ _ _ _) fun v hv ↦ ?_
  have h0 := hv (Pi.single 0 1); have h1 := hv (Pi.single 1 1)
  have h2 := hv (Pi.single 2 1); have h3 := hv (Pi.single 3 1)
  simp only [pgBilin_apply, Pi.single_apply] at h0 h1 h2 h3; norm_num at h0 h1 h2 h3
  have hv1_eq : v 1 = -(Real.sqrt (1 - gupLapse M alpha (x.1 1)) * v 0) := by linarith
  have hv0 : v 0 = 0 := by rw [hv1_eq] at h0; linear_combination -h0 - v 0 * hq_sq
  have hv1 : v 1 = 0 := by rw [hv1_eq, hv0, mul_zero, neg_zero]
  ext i; fin_cases i <;> simp [hv0, hv1, h2.resolve_left hx.1.ne',
    (h3.resolve_left hx.1.ne').resolve_left hsin_pos.ne']

/-- Painlevé-Gullstrand 4-dimensional metric on `pgDomain M alpha`:
`ds² = -g(r) dt² + 2 sqrt(1 - g(r)) dt dr + dr² + r² (dθ² + sin² θ dφ²)`, smooth and
nondegenerate across both outer and inner horizons. -/
def pgMetric {M alpha : ℝ} (hM : 0 < M) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ))
      (M := pgDomain M alpha) :=
  mkOpenFin4Metric (pgDomain M alpha) (pgBilin M alpha)
    (contDiffAt_pgBilin hM) (fun _ ↦ isSymm_metricBilinForm _ _ _ _ _)
    (nondegenerate_pgBilin hM)

/-- Evaluation of `pgMetric hM` on tangent vectors at `x : pgDomain M alpha`. -/
@[simp]
theorem pgMetric_apply {M alpha : ℝ} (hM : 0 < M) (x : pgDomain M alpha)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    pgMetric hM x v w =
      -(gupLapse M alpha (x.1 1) * ((v : Fin 4 → ℝ) 0 * (w : Fin 4 → ℝ) 0)) +
        Real.sqrt (1 - gupLapse M alpha (x.1 1)) *
          ((v : Fin 4 → ℝ) 0 * (w : Fin 4 → ℝ) 1 + (v : Fin 4 → ℝ) 1 * (w : Fin 4 → ℝ) 0) +
        (v : Fin 4 → ℝ) 1 * (w : Fin 4 → ℝ) 1 +
        (x.1 1) ^ 2 * ((v : Fin 4 → ℝ) 2 * (w : Fin 4 → ℝ) 2 +
          Real.sin (x.1 2) ^ 2 * ((v : Fin 4 → ℝ) 3 * (w : Fin 4 → ℝ) 3)) :=
  (mkOpenFin4Metric_apply _ _ _ _ _ x v w).trans (pgBilin_apply M alpha x.1 _ _)

/-- Diagonal evaluation of `pgMetric hM` on a single tangent vector `v`. -/
theorem pgMetric_self {M alpha : ℝ} (hM : 0 < M) (x : pgDomain M alpha)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    pgMetric hM x v v =
      -(gupLapse M alpha (x.1 1) * (v : Fin 4 → ℝ) 0 ^ 2) +
        2 * Real.sqrt (1 - gupLapse M alpha (x.1 1)) * (v : Fin 4 → ℝ) 0 * (v : Fin 4 → ℝ) 1 +
        (v : Fin 4 → ℝ) 1 ^ 2 +
        (x.1 1) ^ 2 * ((v : Fin 4 → ℝ) 2 ^ 2 + Real.sin (x.1 2) ^ 2 * (v : Fin 4 → ℝ) 3 ^ 2) := by
  rw [pgMetric_apply]; ring

/-- `pgMetric hM` has Lorentzian signature `(3, 1)` everywhere on `pgDomain M alpha`, including
on the event horizons. -/
theorem isLorentzianMetric_pgMetric {M alpha : ℝ} (hM : 0 < M) :
    TauCeti.Manifold.IsLorentzianMetric 3 (pgMetric (M := M) (alpha := alpha) hM) := by
  refine isLorentzianMetric_of_weightedSumSquares (pgMetric hM) fun x ↦ ?_
  have hx := (mem_pgDomain_iff M alpha x.1).mp x.2
  have h1mg := one_sub_gupLapse_pos_of_gt hM hx.1 hx.2.1
  have hsin_pos : 0 < Real.sin (x.1 2) := Real.sin_pos_of_pos_of_lt_pi hx.2.2.1 hx.2.2.2
  set q : ℝ := Real.sqrt (1 - gupLapse M alpha (x.1 1))
  have hq_sq : q ^ 2 = 1 - gupLapse M alpha (x.1 1) := Real.sq_sqrt h1mg.le
  let L : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v ↦ ![v 0, q * v 0 + v 1, x.1 1 * v 2, (x.1 1 * Real.sin (x.1 2)) * v 3]
      invFun := fun u ↦ ![u 0, -q * u 0 + u 1, (x.1 1)⁻¹ * u 2,
        (x.1 1 * Real.sin (x.1 2))⁻¹ * u 3]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> field_simp [hx.1.ne', hsin_pos.ne']
      right_inv := fun u ↦ by ext i; fin_cases i <;> simp <;> field_simp [hx.1.ne', hsin_pos.ne'] }
  refine ⟨L, fun v ↦ ?_⟩
  rw [pgMetric_self, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  change _ = (-1 : ℝ) * (v 0 * v 0) + 1 * ((q * v 0 + v 1) * (q * v 0 + v 1)) +
    1 * (x.1 1 * v 2 * (x.1 1 * v 2)) +
    1 * ((x.1 1 * Real.sin (x.1 2)) * v 3 * ((x.1 1 * Real.sin (x.1 2)) * v 3))
  nlinarith [hq_sq]

/-- Restriction of `pgMetric` to the exterior domain `schwExteriorDomain M alpha`. -/
def pgExteriorMetric {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ))
      (M := schwExteriorDomain M alpha) :=
  mkOpenFin4Metric (schwExteriorDomain M alpha) (pgBilin M alpha)
    (fun x ↦ contDiffAt_pgBilin hM ⟨x.1, schwExteriorDomain_le_pgDomain hM h x.2⟩)
    (fun _ ↦ isSymm_metricBilinForm _ _ _ _ _)
    (fun x ↦ nondegenerate_pgBilin hM ⟨x.1, schwExteriorDomain_le_pgDomain hM h x.2⟩)

/-- Evaluation of `pgExteriorMetric hM h` on tangent vectors at `x`. -/
@[simp]
theorem pgExteriorMetric_apply {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    pgExteriorMetric hM h x v w =
      -(gupLapse M alpha (x.1 1) * ((v : Fin 4 → ℝ) 0 * (w : Fin 4 → ℝ) 0)) +
        Real.sqrt (1 - gupLapse M alpha (x.1 1)) *
          ((v : Fin 4 → ℝ) 0 * (w : Fin 4 → ℝ) 1 + (v : Fin 4 → ℝ) 1 * (w : Fin 4 → ℝ) 0) +
        (v : Fin 4 → ℝ) 1 * (w : Fin 4 → ℝ) 1 +
        (x.1 1) ^ 2 * ((v : Fin 4 → ℝ) 2 * (w : Fin 4 → ℝ) 2 +
          Real.sin (x.1 2) ^ 2 * ((v : Fin 4 → ℝ) 3 * (w : Fin 4 → ℝ) 3)) :=
  (mkOpenFin4Metric_apply _ _ _ _ _ x v w).trans (pgBilin_apply M alpha x.1 _ _)

/-- The open-submanifold inclusion `schwExteriorDomain M alpha → pgDomain M alpha` is a local
isometry from `pgExteriorMetric hM h` to `pgMetric hM`. -/
theorem pgExteriorMetric_isLocalIsometry_inclusion {M alpha : ℝ} (hM : 0 < M)
    (h : alpha ≤ 4 * M ^ 2) :
    (pgExteriorMetric hM h).IsLocalIsometry (pgMetric hM)
      (Opens.inclusion (schwExteriorDomain_le_pgDomain hM h)) where
  contMDiff := contMDiff_inclusion (schwExteriorDomain_le_pgDomain hM h)
  isInvertible_mfderiv x := ⟨ContinuousLinearEquiv.refl ℝ _, by ext v; simp; rfl⟩
  apply_mfderiv x v w := by
    rw [pgMetric_apply, pgExteriorMetric_apply,
      TauCeti.Manifold.mfderiv_inclusion_apply, TauCeti.Manifold.mfderiv_inclusion_apply]

/-- `pgExteriorMetric hM h` is Lorentzian of signature `(3, 1)`. -/
theorem isLorentzianMetric_pgExteriorMetric {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    TauCeti.Manifold.IsLorentzianMetric 3 (pgExteriorMetric hM h) :=
  (isLorentzianMetric_pgMetric hM).of_isLocalIsometry
    (pgExteriorMetric_isLocalIsometry_inclusion hM h)

/-! ### 5. Painlevé-Gullstrand Coordinate Transformation and Pullback Equivalence -/

/-- Painlevé-Gullstrand time shift integral `∫ u in (outerHorizon + 1)..r, √(1 - g(u)) / g(u)`. -/
def pgTimeShift (M alpha r : ℝ) : ℝ :=
  ∫ u in (outerHorizon M alpha + 1)..r,
    Real.sqrt (1 - gupLapse M alpha u) / gupLapse M alpha u

/-- Definitional equation for `pgTimeShift`. -/
theorem pgTimeShift_def (M alpha r : ℝ) : pgTimeShift M alpha r =
    ∫ u in (outerHorizon M alpha + 1)..r,
      Real.sqrt (1 - gupLapse M alpha u) / gupLapse M alpha u := by rfl

private theorem contDiffOn_pgIntegrand {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    ContDiffOn ℝ ∞
      (fun u : ℝ ↦ Real.sqrt (1 - gupLapse M alpha u) / gupLapse M alpha u)
      (Ioi (outerHorizon M alpha)) := fun u hu ↦ by
  have hu_pos : 0 < u := (outerHorizon_pos hM alpha).trans hu
  have hg_pos := gupLapse_pos_of_gt_outerHorizon hM h hu
  have h1mg := one_sub_gupLapse_pos_of_gt hM hu_pos
    ((alpha_div_eight_mul_lt_outerHorizon hM h).trans hu)
  have hg_at : ContDiffAt ℝ ∞ (gupLapse M alpha) u := by
    rw [show gupLapse M alpha = fun x : ℝ ↦ 1 - (2 * M) / x + alpha / (4 * x ^ 2) from
      funext fun x ↦ gupLapse_def M alpha x]
    exact (contDiffAt_const.sub (contDiffAt_const.div contDiffAt_id hu_pos.ne')).add
      (contDiffAt_const.div (contDiffAt_const.mul (contDiffAt_id.pow 2))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu_pos.ne')))
  have hq_at : ContDiffAt ℝ ∞ (fun x : ℝ ↦ Real.sqrt (1 - gupLapse M alpha x)) u :=
    (Real.contDiffAt_sqrt h1mg.ne').comp u (contDiffAt_const.sub hg_at)
  exact (hq_at.div hg_at hg_pos.ne').contDiffWithinAt

/-- Fundamental theorem of calculus for `pgTimeShift` on `Ioi (outerHorizon M alpha)`. -/
theorem hasDerivAt_pgTimeShift {M alpha r : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (hr : r ∈ Ioi (outerHorizon M alpha)) :
    HasDerivAt (pgTimeShift M alpha)
      (Real.sqrt (1 - gupLapse M alpha r) / gupLapse M alpha r) r := by
  have hcont := (contDiffOn_pgIntegrand hM h).continuousOn
  have huIcc : uIcc (outerHorizon M alpha + 1) r ⊆ Ioi (outerHorizon M alpha) := fun u hu ↦
    (mem_uIcc.mp hu).elim (fun h1 ↦ (lt_add_one _).trans_le h1.1)
      fun h1 ↦ (mem_Ioi.mp hr).trans_le h1.1
  exact intervalIntegral.integral_hasDerivAt_right (hcont.mono huIcc).intervalIntegrable
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hcont.continuousAt (isOpen_Ioi.mem_nhds hr))

/-- Smoothness (`C^∞`) of `pgTimeShift M alpha` on `Ioi (outerHorizon M alpha)`. -/
theorem contDiffOn_pgTimeShift {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    ContDiffOn ℝ ∞ (pgTimeShift M alpha) (Ioi (outerHorizon M alpha)) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun r hr ↦ (hasDerivAt_pgTimeShift hM h hr).differentiableAt.differentiableWithinAt,
    (contDiffOn_pgIntegrand hM h).congr fun r hr ↦ (hasDerivAt_pgTimeShift hM h hr).deriv⟩

private theorem contMDiff_pgShiftAux {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (s : ℝ) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) ∞
      (fun x : schwExteriorDomain M alpha ↦
        (⟨![x.1 0 + s * pgTimeShift M alpha (x.1 1), x.1 1, x.1 2, x.1 3], by
          have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
          rw [mem_schwExteriorDomain_iff]; simpa using hx⟩ : schwExteriorDomain M alpha)) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff]; intro x
  have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
  have hts : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ s * pgTimeShift M alpha (y 1)) x.1 :=
    contDiffAt_const.mul (((contDiffOn_pgTimeShift hM h).contDiffAt
      (isOpen_Ioi.mem_nhds hx.1)).comp x.1 (coordProj 1).contDiff.contDiffAt)
  have hpi : ContDiffAt ℝ ∞
      (fun y : Fin 4 → ℝ ↦ ![y 0 + s * pgTimeShift M alpha (y 1), y 1, y 2, y 3]) x.1 := by
    rw [contDiffAt_pi]; intro i; fin_cases i
    · exact ((coordProj 0).contDiff.contDiffAt).add hts
    all_goals exact (coordProj _).contDiff.contDiffAt
  exact hpi.contMDiffAt.comp x (contMDiff_subtype_val x)

/-- Smooth Painlevé-Gullstrand coordinate diffeomorphism on `schwExteriorDomain M alpha`,
mapping `(t_s, r, θ, φ) ↦ (t_s + pgTimeShift M alpha r, r, θ, φ)`. -/
def pgDiffeomorph {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    schwExteriorDomain M alpha ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℝ), 𝓘(ℝ, Fin 4 → ℝ)⟯
      schwExteriorDomain M alpha where
  toFun x := ⟨![x.1 0 + 1 * pgTimeShift M alpha (x.1 1), x.1 1, x.1 2, x.1 3], by
    have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
    rw [mem_schwExteriorDomain_iff]; simpa using hx⟩
  invFun x := ⟨![x.1 0 + (-1) * pgTimeShift M alpha (x.1 1), x.1 1, x.1 2, x.1 3], by
    have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
    rw [mem_schwExteriorDomain_iff]; simpa using hx⟩
  left_inv x := by apply Subtype.ext; ext i; fin_cases i <;> simp
  right_inv x := by apply Subtype.ext; ext i; fin_cases i <;> simp
  contMDiff_toFun := contMDiff_pgShiftAux hM h 1
  contMDiff_invFun := contMDiff_pgShiftAux hM h (-1)

/-- Evaluation of `pgDiffeomorph hM h` in coordinate components. -/
@[simp]
theorem pgDiffeomorph_apply {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) :
    (pgDiffeomorph hM h x : Fin 4 → ℝ) =
      ![x.1 0 + pgTimeShift M alpha (x.1 1), x.1 1, x.1 2, x.1 3] := by
  change ![x.1 0 + 1 * pgTimeShift M alpha (x.1 1), x.1 1, x.1 2, x.1 3] = _
  simp only [one_mul]

/-- Evaluation of `(pgDiffeomorph hM h).symm` in coordinate components. -/
@[simp]
theorem pgDiffeomorph_symm_apply {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) :
    ((pgDiffeomorph hM h).symm x : Fin 4 → ℝ) =
      ![x.1 0 - pgTimeShift M alpha (x.1 1), x.1 1, x.1 2, x.1 3] := by
  change ![x.1 0 + (-1) * pgTimeShift M alpha (x.1 1), x.1 1, x.1 2, x.1 3] = _
  simp only [neg_one_mul, ← sub_eq_add_neg]

/-- Explicit differential of `pgDiffeomorph hM h` at `x : schwExteriorDomain M alpha`. -/
theorem mfderiv_pgDiffeomorph_apply {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    (x : schwExteriorDomain M alpha) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (pgDiffeomorph hM h) x v =
      (![(v : Fin 4 → ℝ) 0 +
          (Real.sqrt (1 - gupLapse M alpha (x.1 1)) / gupLapse M alpha (x.1 1)) *
            (v : Fin 4 → ℝ) 1,
        (v : Fin 4 → ℝ) 1, (v : Fin 4 → ℝ) 2, (v : Fin 4 → ℝ) 3] :
          TangentSpace 𝓘(ℝ, Fin 4 → ℝ) (pgDiffeomorph hM h x)) := by
  have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
  let c : ℝ := Real.sqrt (1 - gupLapse M alpha (x.1 1)) / gupLapse M alpha (x.1 1)
  let A : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun y ↦ ![y 0 + pgTimeShift M alpha (y 1), y 1, y 2, y 3]
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
    ContinuousLinearMap.pi ![coordProj 0 + c • coordProj 1, coordProj 1, coordProj 2, coordProj 3]
  have hts : HasFDerivAt (fun y : Fin 4 → ℝ ↦ pgTimeShift M alpha (y 1)) (c • coordProj 1) x.1 := by
    exact HasDerivAt.comp_hasFDerivAt x.1 (by exact hasDerivAt_pgTimeShift hM h hx.1)
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 1 x.1)
  have hF : HasFDerivAt A L x.1 := by
    rw [hasFDerivAt_pi']; intro i
    rw [show (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp L =
        ![coordProj 0 + c • coordProj 1, coordProj 1, coordProj 2, coordProj 3] i by
      ext u; simp [L]]
    fin_cases i
    · change HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0 + pgTimeShift M alpha (y 1))
        (coordProj 0 + c • coordProj 1) x.1
      exact (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) 0 x.1).add hts
    all_goals exact hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) _ x.1
  have hcomp : Subtype.val ∘ (pgDiffeomorph hM h : schwExteriorDomain M alpha →
      schwExteriorDomain M alpha) = A ∘ Subtype.val := by funext y; simp [A, pgDiffeomorph_apply]
  have hm :
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) (pgDiffeomorph hM h x)
          (mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) (pgDiffeomorph hM h) x v) =
        mfderiv 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 4 → ℝ) A x.1
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v) :=
    TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply hcomp v
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply, hF.hasMFDerivAt.mfderiv] at hm
  rw [hm]; change L (v : Fin 4 → ℝ) = _; ext i; fin_cases i <;> exact rfl

/-- Pullback equivalence: pulling back `pgExteriorMetric hM h` along `pgDiffeomorph hM h`
recovers `schwMetric hM h`. -/
theorem pullbackDiffeomorph_pgExteriorMetric {M alpha : ℝ} (hM : 0 < M)
    (h : alpha ≤ 4 * M ^ 2) :
    (pgExteriorMetric hM h).pullbackDiffeomorph (pgDiffeomorph hM h) = schwMetric hM h := by
  ext x v w
  have hx := (mem_schwExteriorDomain_iff M alpha x.1).mp x.2
  have hg_pos := gupLapse_pos_of_gt_outerHorizon hM h hx.1
  have hq_sq := Real.sq_sqrt (one_sub_gupLapse_pos_of_gt hM
    ((outerHorizon_pos hM alpha).trans hx.1)
    ((alpha_div_eight_mul_lt_outerHorizon hM h).trans hx.1)).le
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.pullbackDiffeomorph_apply,
    pgExteriorMetric_apply, schwMetric_apply,
    mfderiv_pgDiffeomorph_apply hM h x v, mfderiv_pgDiffeomorph_apply hM h x w]
  simp only [pgDiffeomorph_apply, vec4_0, vec4_1, vec4_2, vec4_3]
  set g := gupLapse M alpha (x.1 1); set q := Real.sqrt (1 - g)
  have hdiff : -(g * ((v 0 + q / g * v 1) * (w 0 + q / g * w 1))) +
      q * ((v 0 + q / g * v 1) * w 1 + v 1 * (w 0 + q / g * w 1)) +
      v 1 * w 1 = -(g * (v 0 * w 0)) + g⁻¹ * (v 1 * w 1) := by
    field_simp [hg_pos.ne']; linear_combination (v 1 * w 1) * hq_sq
  linarith [hdiff]

/-- Lorentzian signature `(3, 1)` of the pulled-back Painlevé-Gullstrand exterior metric. -/
theorem isLorentzianMetric_pullbackDiffeomorph_pgExteriorMetric {M alpha : ℝ} (hM : 0 < M)
    (h : alpha ≤ 4 * M ^ 2) :
    TauCeti.Manifold.IsLorentzianMetric 3
      ((pgExteriorMetric hM h).pullbackDiffeomorph (pgDiffeomorph hM h)) :=
  TauCeti.Manifold.isLorentzianMetric_pullbackDiffeomorph
    (isLorentzianMetric_pgExteriorMetric hM h) (pgDiffeomorph hM h)

/-! ### 6. Radial Null Vectors, Light-Cone Tipping, and Self-Gravitating Geometry -/

/-- Outgoing radial null tangent vector `![1, radialOutgoingVel M alpha r, 0, 0]`. -/
def radialOutgoingNullVec (M alpha r : ℝ) : Fin 4 → ℝ := ![1, radialOutgoingVel M alpha r, 0, 0]

/-- Definitional equation for `radialOutgoingNullVec`. -/
theorem radialOutgoingNullVec_def (M alpha r : ℝ) :
    radialOutgoingNullVec M alpha r = ![1, radialOutgoingVel M alpha r, 0, 0] := by rfl

/-- Ingoing radial null tangent vector `![1, radialIngoingVel M alpha r, 0, 0]`. -/
def radialIngoingNullVec (M alpha r : ℝ) : Fin 4 → ℝ := ![1, radialIngoingVel M alpha r, 0, 0]

/-- Definitional equation for `radialIngoingNullVec`. -/
theorem radialIngoingNullVec_def (M alpha r : ℝ) :
    radialIngoingNullVec M alpha r = ![1, radialIngoingVel M alpha r, 0, 0] := by rfl

/-- At the outer horizon, the outgoing radial null vector coincides with `∂_t = ![1, 0, 0, 0]`. -/
theorem radialOutgoingNullVec_outerHorizon {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2) :
    radialOutgoingNullVec M alpha (outerHorizon M alpha) = ![1, 0, 0, 0] := by
  rw [radialOutgoingNullVec_def, radialOutgoingVel_outerHorizon hM h]

private theorem pgMetric_radial_self_open {M alpha : ℝ} (hM : 0 < M) (x : pgDomain M alpha)
    (rdot : ℝ) :
    pgMetric hM x (toOpenTan x ![1, rdot, 0, 0]) (toOpenTan x ![1, rdot, 0, 0]) =
      (rdot - radialOutgoingVel M alpha (x.1 1)) * (rdot - radialIngoingVel M alpha (x.1 1)) := by
  have hx := (mem_pgDomain_iff M alpha x.1).mp x.2
  have hq := Real.sq_sqrt (one_sub_gupLapse_pos_of_gt hM hx.1 hx.2.1).le
  rw [pgMetric_self, toOpenTan_eq, radialOutgoingVel_eq_one_sub_sqrt,
    radialIngoingVel_eq_neg_one_sub_sqrt, vec4_0, vec4_1, vec4_2, vec4_3]
  nlinarith [hq]

/-- Factorization of `pgMetric` on `![1, rdot, 0, 0]`: `(rdot - rdot_+) * (rdot - rdot_-)`. -/
theorem pgMetric_radial_self {M alpha : ℝ} (hM : 0 < M) (x : pgDomain M alpha) (rdot : ℝ) :
    pgMetric hM x ![1, rdot, 0, 0] ![1, rdot, 0, 0] =
      (rdot - radialOutgoingVel M alpha (x.1 1)) * (rdot - radialIngoingVel M alpha (x.1 1)) :=
  (congrArg₂ (pgMetric hM x · ·) (toOpenTan_eq x _) (toOpenTan_eq x _)).symm.trans
    (pgMetric_radial_self_open hM x rdot)

/-- `![1, rdot, 0, 0]` is lightlike for `pgMetric hM` at `x` iff `rdot = radialOutgoingVel` or
`rdot = radialIngoingVel`. -/
theorem isLightlikeVector_pgMetric_radial_iff {M alpha : ℝ} (hM : 0 < M)
    (x : pgDomain M alpha) (rdot : ℝ) :
    TauCeti.Manifold.IsLightlikeVector (pgMetric hM) x ![1, rdot, 0, 0] ↔
      rdot = radialOutgoingVel M alpha (x.1 1) ∨
        rdot = radialIngoingVel M alpha (x.1 1) := by
  refine toOpenTan_eq x ![1, rdot, 0, 0] ▸ ?_
  rw [TauCeti.Manifold.isLightlikeVector_iff, pgMetric_radial_self_open, mul_eq_zero,
    sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, toOpenTan_dt_ne_zero x rdot⟩⟩

/-- `radialOutgoingNullVec` is lightlike for `pgMetric hM` everywhere on `pgDomain M alpha`. -/
theorem isLightlikeVector_pgMetric_radialOutgoing {M alpha : ℝ} (hM : 0 < M)
    (x : pgDomain M alpha) :
    TauCeti.Manifold.IsLightlikeVector (pgMetric hM) x (radialOutgoingNullVec M alpha (x.1 1)) := by
  rw [radialOutgoingNullVec_def]
  exact (isLightlikeVector_pgMetric_radial_iff hM x _).mpr (Or.inl rfl)

/-- `radialIngoingNullVec` is lightlike for `pgMetric hM` everywhere on `pgDomain M alpha`. -/
theorem isLightlikeVector_pgMetric_radialIngoing {M alpha : ℝ} (hM : 0 < M)
    (x : pgDomain M alpha) :
    TauCeti.Manifold.IsLightlikeVector (pgMetric hM) x (radialIngoingNullVec M alpha (x.1 1)) := by
  rw [radialIngoingNullVec_def]
  exact (isLightlikeVector_pgMetric_radial_iff hM x _).mpr (Or.inr rfl)

/-- Outside the outer horizon (`outerHorizon < x.1 1`), `∂_t = ![1, 0, 0, 0]` is timelike. -/
theorem isTimelikeVector_pgMetric_dt {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    {x : pgDomain M alpha} (hx : outerHorizon M alpha < x.1 1) :
    TauCeti.Manifold.IsTimelikeVector (pgMetric hM) x ![1, 0, 0, 0] := by
  refine toOpenTan_eq x ![1, 0, 0, 0] ▸ ?_
  rw [TauCeti.Manifold.isTimelikeVector_iff, pgMetric_self, toOpenTan_eq]
  simpa using gupLapse_pos_of_gt_outerHorizon hM h hx

/-- On the outer horizon (`x.1 1 = outerHorizon`), `∂_t = ![1, 0, 0, 0]` is lightlike. -/
theorem isLightlikeVector_pgMetric_dt_horizon {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    {x : pgDomain M alpha} (hx : x.1 1 = outerHorizon M alpha) :
    TauCeti.Manifold.IsLightlikeVector (pgMetric hM) x ![1, 0, 0, 0] := by
  refine toOpenTan_eq x ![1, 0, 0, 0] ▸ ?_
  rw [TauCeti.Manifold.isLightlikeVector_iff]
  exact ⟨by rw [pgMetric_self, toOpenTan_eq]; simp [hx, gupLapse_outerHorizon hM h],
    toOpenTan_dt_ne_zero x 0⟩

/-- Between the inner and outer horizons, `∂_t = ![1, 0, 0, 0]` tips into a spacelike vector. -/
theorem isSpacelikeVector_pgMetric_dt_interior {M alpha : ℝ} (hM : 0 < M) (h : alpha ≤ 4 * M ^ 2)
    {x : pgDomain M alpha} (hlo : innerHorizon M alpha < x.1 1)
    (hhi : x.1 1 < outerHorizon M alpha) :
    TauCeti.Manifold.IsSpacelikeVector (pgMetric hM) x ![1, 0, 0, 0] := by
  refine toOpenTan_eq x ![1, 0, 0, 0] ▸ ?_
  rw [TauCeti.Manifold.isSpacelikeVector_iff, pgMetric_self, toOpenTan_eq]
  simpa using gupLapse_neg_of_mem_Ioo ((mem_pgDomain_iff M alpha x.1).mp x.2).1.ne' h hlo hhi

/-- Self-gravitating Painlevé-Gullstrand metric at mass `M - omega` is Lorentzian `(3, 1)`. -/
theorem isLorentzianMetric_pgMetric_selfGrav {M omega alpha : ℝ} (hMw : 0 < M - omega) :
    TauCeti.Manifold.IsLorentzianMetric 3 (pgMetric (M := M - omega) (alpha := alpha) hMw) :=
  isLorentzianMetric_pgMetric hMw

/-- Self-gravitating radial null equation at dynamical mass `M - omega`. -/
theorem isLightlikeVector_pgMetric_radial_selfGrav_iff {M omega alpha : ℝ} (hMw : 0 < M - omega)
    (x : pgDomain (M - omega) alpha) (rdot : ℝ) :
    TauCeti.Manifold.IsLightlikeVector (pgMetric hMw) x ![1, rdot, 0, 0] ↔
      rdot = radialOutgoingVel (M - omega) alpha (x.1 1) ∨
        rdot = radialIngoingVel (M - omega) alpha (x.1 1) :=
  isLightlikeVector_pgMetric_radial_iff hMw x rdot

/-- Outgoing radial null vector at mass `M - omega` is lightlike for `pgMetric`. -/
theorem isLightlikeVector_pgMetric_radialOutgoing_selfGrav {M omega alpha : ℝ}
    (hMw : 0 < M - omega) (x : pgDomain (M - omega) alpha) :
    TauCeti.Manifold.IsLightlikeVector (pgMetric hMw) x
      (radialOutgoingNullVec (M - omega) alpha (x.1 1)) :=
  isLightlikeVector_pgMetric_radialOutgoing hMw x

/-- Ingoing radial null vector at mass `M - omega` is lightlike for `pgMetric`. -/
theorem isLightlikeVector_pgMetric_radialIngoing_selfGrav {M omega alpha : ℝ}
    (hMw : 0 < M - omega) (x : pgDomain (M - omega) alpha) :
    TauCeti.Manifold.IsLightlikeVector (pgMetric hMw) x
      (radialIngoingNullVec (M - omega) alpha (x.1 1)) :=
  isLightlikeVector_pgMetric_radialIngoing hMw x

end Papers.arxiv_2407_19268
end
end
