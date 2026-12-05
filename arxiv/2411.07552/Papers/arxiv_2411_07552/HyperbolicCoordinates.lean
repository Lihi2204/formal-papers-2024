module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renata Kallosh, Andrei Linde, "Landscape of
   Modular Cosmology", arXiv:2411.07552 (v1), https://arxiv.org/abs/2411.07552. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Riemannian.HalfSpace
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Scaling

/-!
# Hyperbolic Coordinate Systems for Modular Cosmology

Formalization of Section 3 and Section 4.3 of *Landscape of Modular Cosmology*
(Renata Kallosh and Andrei Linde, `arXiv:2411.07552v1`), developing the cosmological Poincaré
metric, its `GL(2, ℝ)` Riemannian isometries, axion-inflaton coordinates, and Killing-adapted
coordinates on the upper half-plane `ℍ`.

## Main definitions and results

* `Papers.arxiv_2411_07552.cosmoMetric`: the cosmological Poincaré metric
  `(3 * α / 4) * (dx^2 + dy^2) / y^2` on `ℍ` (`cosmoMetric_inner`), with constant Riemannian
  sectional curvature `-(4 / (3 * α))` and Kähler curvature `-2 / n` for `n = 3 * α`.
* `Papers.arxiv_2411_07552.gl2R_riemannianIsometry`,
  `Papers.arxiv_2411_07552.sl2R_riemannianIsometry`,
  `Papers.arxiv_2411_07552.reflectionJ_riemannianIsometry`: Möbius transformations in `GL(2, ℝ)`
  (in particular `SL(2, ℝ)`, `ModularGroup.T`, `ModularGroup.S`, and `UpperHalfPlane.J`) are
  smooth Riemannian isometries of the Poincaré and cosmological metrics, with coordinate actions
  `modularT_smul_coords`, `modularS_smul_coords`, and `reflectionJ_smul_coords`.
* `Papers.arxiv_2411_07552.axionInflatonDiffeo` and `axionInflatonMetric`: the smooth
  diffeomorphism `(θ, φ) ↦ θ + i * exp (√(2 / (3 * α)) * φ)` from `ℝ × ℝ` onto `ℍ`
  and its pullback metric `(1 / 2) * (dφ^2 + (3 * α / 2) * exp (-2 * kappa α * φ) * dθ^2)`.
* `Papers.arxiv_2411_07552.killingStrip`, `killingDiffeo`, and `killingMetric`: the open Killing
  strip `|kappa α * ϑ| < π / 2`, the smooth diffeomorphism
  `(φ̃, ϑ) ↦ i * exp (kappa α * (φ̃ - i * ϑ))` onto `ℍ`, its pullback metric
  `(1 / 2) * (dφ̃^2 + dϑ^2) / cos^2 (kappa α * ϑ)`, coordinate conversion identities,
  horizontal level curves, and independent reflection symmetries under `S` and `J`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2411_07552

open Bundle Manifold Real Set TopologicalSpace UpperHalfPlane
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

section CosmoMetric

/-- The cosmological metric prefactor `3 * α / 4` multiplying the Poincaré metric. -/
def cosmoScale (α : ℝ) : ℝ := 3 * α / 4

theorem cosmoScale_def : cosmoScale = fun α : ℝ ↦ 3 * α / 4 := by rfl

@[simp]
theorem cosmoScale_apply (α : ℝ) : cosmoScale α = 3 * α / 4 := by rfl

/-- Positivity of `cosmoScale α` for `α > 0`. -/
theorem cosmoScale_pos {α : ℝ} (hα : 0 < α) : 0 < cosmoScale α := by
  rw [cosmoScale_apply]
  positivity

/-- The cosmological Poincaré metric `(3 * α / 4) * ds²_ℍ` on the upper half-plane. -/
def cosmoMetric (α : ℝ) (hα : 0 < α) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ (fun z : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
  TauCeti.UpperHalfPlane.poincareRiemannianMetric.rescale
    (fun _ ↦ cosmoScale α) contMDiff_const (fun _ ↦ cosmoScale_pos hα)

theorem cosmoMetric_def (α : ℝ) (hα : 0 < α) :
    cosmoMetric α hα = TauCeti.UpperHalfPlane.poincareRiemannianMetric.rescale
      (fun _ ↦ cosmoScale α) contMDiff_const (fun _ ↦ cosmoScale_pos hα) := by
  rfl

/-- Coordinate formula for the cosmological Poincaré metric on `ℍ`. -/
@[simp]
theorem cosmoMetric_inner (α : ℝ) (hα : 0 < α) (z : ℍ) (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    (cosmoMetric α hα).inner z v w =
      (3 * α / 4) *
        (inner ℝ (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v)
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) z w) / z.im ^ 2) := by
  rw [cosmoMetric_def, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    UpperHalfPlane.poincareRiemannianMetric_inner, cosmoScale_apply]

/-- Cartesian coordinate form `(3 * α / 4) * (dx₁ * dx₂ + dy₁ * dy₂) / y^2` of `cosmoMetric`. -/
theorem cosmoMetric_inner_cartesian (α : ℝ) (hα : 0 < α) (z : ℍ)
    (v w : TangentSpace 𝓘(ℝ, ℂ) z) :
    (cosmoMetric α hα).inner z v w =
      (3 * α / 4) *
        (((tangentSpaceCastModel 𝓘(ℝ, ℂ) z v).re * (tangentSpaceCastModel 𝓘(ℝ, ℂ) z w).re +
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v).im * (tangentSpaceCastModel 𝓘(ℝ, ℂ) z w).im) /
            z.im ^ 2) := by
  rw [cosmoMetric_inner, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring_nf

/-- Kähler curvature `-2 / n` for `n = 3 * α`. -/
def cosmoKahlerCurvature (n : ℕ) : ℝ := -2 / (n : ℝ)

theorem cosmoKahlerCurvature_def : cosmoKahlerCurvature = fun n : ℕ ↦ -2 / (n : ℝ) := by rfl

@[simp]
theorem cosmoKahlerCurvature_apply (n : ℕ) : cosmoKahlerCurvature n = -2 / (n : ℝ) := by rfl

open Bundle.ContMDiffRiemannianMetric in
/-- Rescaling the Poincaré metric by `3 * α / 4` yields constant Riemannian sectional curvature
`-(4 / (3 * α))`. -/
theorem cosmoMetric_hasConstantSectionalCurvature (α : ℝ) (hα : 0 < α) :
    let : RiemannianBundle (fun z : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
      ⟨(cosmoMetric α hα).toRiemannianMetric⟩
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, ℂ) ℍ).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, ℂ))
      (-(4 / (3 * α))) := by
  have hcurv := TauCeti.UpperHalfPlane.hasConstantSectionalCurvature
  have hα0 : α ≠ 0 := hα.ne'
  have hmul : cosmoScale α * (-(4 / (3 * α))) = -1 := by
    rw [cosmoScale_apply]
    field_simp [hα0]
  have hiff := hasConstantSectionalCurvature_leviCivitaConnection_rescale_const_iff
    (M := ℍ) (I := 𝓘(ℝ, ℂ)) TauCeti.UpperHalfPlane.poincareRiemannianMetric
    (cosmoScale_pos hα) (-(4 / (3 * α)))
  rw [cosmoMetric_def]
  exact hiff.mpr (hmul ▸ hcurv)

/-- The supergravity Kähler curvature `-2 / n` equals half the Riemannian sectional curvature
`-(4 / (3 * α))` when `3 * α = n`. -/
theorem cosmoKahlerCurvature_eq_half_sectional {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : 3 * α = n) :
    cosmoKahlerCurvature n = (1 / 2) * (-(4 / (3 * α))) := by
  rw [cosmoKahlerCurvature_apply, hα]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  norm_num

end CosmoMetric

section Isometries

private theorem real_inner_complex_mul (c u v : ℂ) :
    inner ℝ (c * u) (c * v) = Complex.normSq c * inner ℝ u v := by
  simp only [Complex.inner, map_mul, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring

private theorem real_inner_ofReal_add_I_mul (a b c d : ℝ) :
    inner ℝ ((a : ℂ) + Complex.I * b) ((c : ℂ) + Complex.I * d) = a * c + b * d := by
  simp only [Complex.inner, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem real_inner_ofReal_sub_I_mul (a b c d : ℝ) :
    inner ℝ ((a : ℂ) - Complex.I * b) ((c : ℂ) - Complex.I * d) = a * c + b * d := by
  rw [sub_eq_add_neg, sub_eq_add_neg, ← mul_neg, ← mul_neg, ← Complex.ofReal_neg,
    ← Complex.ofReal_neg]
  exact (real_inner_ofReal_add_I_mul a (-b) c (-d)).trans (by ring)

private theorem contMDiff_gl2R_smul (g : GL (Fin 2) ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun τ : ℍ ↦ g • τ) := by
  refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe fun τ ↦ ?_
  let F : ℂ → ℂ := fun z ↦ (UpperHalfPlane.σ g : ℂ →L[ℝ] ℂ)
    (((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1))
  have hden : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
    simpa [UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero g τ
  have hF_num : ContDiffAt ℂ ∞ (fun z : ℂ ↦ (g 0 0 : ℂ) * z + g 0 1) (τ : ℂ) :=
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
  have hF_den : ContDiffAt ℂ ∞ (fun z : ℂ ↦ (g 1 0 : ℂ) * z + g 1 1) (τ : ℂ) :=
    ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
  have hF_div : ContDiffAt ℝ ∞
      (fun z : ℂ ↦ ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1)) (τ : ℂ) :=
    (hF_num.div hF_den hden).restrict_scalars ℝ
  have hF_sig : ContDiffAt ℝ ∞ F (τ : ℂ) :=
    ((UpperHalfPlane.σ g : ℂ →L[ℝ] ℂ).contDiff.contDiffAt).comp (τ : ℂ) hF_div
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (F ∘ UpperHalfPlane.coe) τ :=
    hF_sig.contMDiffAt.comp τ contMDiffAt_extChartAt
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [F, UpperHalfPlane.coe_smul, UpperHalfPlane.num, UpperHalfPlane.denom]

private theorem tangentSpaceCastModel_mfderiv_gl2R_smul (g : GL (Fin 2) ℝ) (τ : ℍ)
    (v : TangentSpace 𝓘(ℝ, ℂ) τ) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (g • τ)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℍ ↦ g • z) τ v) =
      UpperHalfPlane.smulFDeriv g τ (tangentSpaceCastModel 𝓘(ℝ, ℂ) τ v) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℍ ↦ g • z) τ :=
    (contMDiff_gl2R_smul g).mdifferentiable (by simp) τ
  rw [hmd.tangentSpaceCastModel_mfderiv_apply]
  have hloc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) τ (fun z : ℍ ↦ g • z) =ᶠ[nhds (τ : ℂ)]
      fun z : ℂ ↦ ((g • UpperHalfPlane.ofComplex z : ℍ) : ℂ) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have hcoe : ((extChartAt 𝓘(ℝ, ℂ) τ).symm w : ℂ) = w :=
      (extChartAt 𝓘(ℝ, ℂ) τ).right_inv (by simpa using hw)
    have hof : (extChartAt 𝓘(ℝ, ℂ) τ).symm w = UpperHalfPlane.ofComplex w := by
      apply UpperHalfPlane.ext
      rw [hcoe, UpperHalfPlane.ofComplex_apply_of_im_pos hw, UpperHalfPlane.coe_mk]
    have hext : ∀ z : ℍ, (extChartAt 𝓘(ℝ, ℂ) (g • τ)) z = (z : ℂ) := fun z ↦ by simp
    change (extChartAt 𝓘(ℝ, ℂ) (g • τ)) (g • (extChartAt 𝓘(ℝ, ℂ) τ).symm w) =
      ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    rw [hext, hof]
  have hchart : extChartAt 𝓘(ℝ, ℂ) τ τ = (τ : ℂ) := by simp
  rw [hchart, hloc.fderiv_eq, (UpperHalfPlane.hasStrictFDerivAt_smul g τ).hasFDerivAt.fderiv]

private theorem inner_smulFDeriv (g : GL (Fin 2) ℝ) (τ : ℍ) (u w : ℂ) :
    inner ℝ (UpperHalfPlane.smulFDeriv g τ u) (UpperHalfPlane.smulFDeriv g τ w) =
      (g.det.val ^ 2 / Complex.normSq (UpperHalfPlane.denom g τ) ^ 2) * inner ℝ u w := by
  simp only [UpperHalfPlane.smulFDeriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  have hsig : ∀ a b : ℂ,
      inner ℝ ((UpperHalfPlane.σ g : ℂ →L[ℝ] ℂ) a) ((UpperHalfPlane.σ g : ℂ →L[ℝ] ℂ) b) =
        inner ℝ a b := by
    intro a b
    by_cases hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det
    · have h : (UpperHalfPlane.σ g : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := by
        ext z
        simp [UpperHalfPlane.σ, hg]
      rw [h]
      rfl
    · have h : (UpperHalfPlane.σ g : ℂ →L[ℝ] ℂ) = Complex.conjCLE := by
        ext z
        simp [UpperHalfPlane.σ, hg]
      rw [h]
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, Complex.inner,
        Complex.conj_conj]
      rw [← Complex.conj_re (b * starRingEnd ℂ a), map_mul, Complex.conj_conj]
  rw [hsig, mul_comm u _, mul_comm w _, real_inner_complex_mul]
  congr 1
  rw [Complex.normSq_div, map_pow, Complex.normSq_ofReal]
  ring

/-- Every element `g : GL(2, ℝ)` acts on `ℍ` as a smooth Riemannian isometry for the Poincaré
metric (and hence for `cosmoMetric α hα`). -/
def gl2R_riemannianIsometry (g : GL (Fin 2) ℝ) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℍ ℍ where
  toFun τ := g • τ
  invFun τ := g⁻¹ • τ
  left_inv τ := inv_smul_smul g τ
  right_inv τ := smul_inv_smul g τ
  contMDiff_toFun := contMDiff_gl2R_smul g
  contMDiff_invFun := contMDiff_gl2R_smul g⁻¹
  inner_mfderiv' τ v w := by
    change TauCeti.UpperHalfPlane.poincareRiemannianMetric.inner (g • τ)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℍ ↦ g • z) τ v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℍ ↦ g • z) τ w) =
      TauCeti.UpperHalfPlane.poincareRiemannianMetric.inner τ v w
    rw [UpperHalfPlane.poincareRiemannianMetric_inner,
      UpperHalfPlane.poincareRiemannianMetric_inner,
      tangentSpaceCastModel_mfderiv_gl2R_smul, tangentSpaceCastModel_mfderiv_gl2R_smul,
      inner_smulFDeriv, UpperHalfPlane.im_smul_eq_div_normSq]
    have hdet : g.det.val ≠ 0 := g.det.ne_zero
    have hden : Complex.normSq (UpperHalfPlane.denom g τ) ≠ 0 :=
      UpperHalfPlane.normSq_denom_ne_zero g τ.im_ne_zero
    have him : τ.im ≠ 0 := τ.im_ne_zero
    have habs : |g.det.val| ^ 2 = g.det.val ^ 2 := sq_abs g.det.val
    field_simp [hdet, hden, him]
    rw [habs]
    ring

@[simp]
theorem gl2R_riemannianIsometry_apply (g : GL (Fin 2) ℝ) (τ : ℍ) :
    gl2R_riemannianIsometry g τ = g • τ := by
  rfl

@[simp]
theorem gl2R_riemannianIsometry_symm_apply (g : GL (Fin 2) ℝ) (τ : ℍ) :
    (gl2R_riemannianIsometry g).symm τ = g⁻¹ • τ := by
  apply EquivLike.injective (gl2R_riemannianIsometry g)
  rw [TauCeti.RiemannianIsometry.apply_symm_apply, gl2R_riemannianIsometry_apply, smul_inv_smul]

/-- Every element `g : SL(2, ℝ)` acts on `ℍ` as a smooth Riemannian isometry. -/
def sl2R_riemannianIsometry (g : SL(2, ℝ)) :
    TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℍ ℍ :=
  gl2R_riemannianIsometry (Matrix.SpecialLinearGroup.mapGL ℝ g)

@[simp]
theorem sl2R_riemannianIsometry_apply (g : SL(2, ℝ)) (τ : ℍ) :
    sl2R_riemannianIsometry g τ = g • τ :=
  Matrix.SpecialLinearGroup.mapGL_smul g τ

@[simp]
theorem sl2R_riemannianIsometry_symm_apply (g : SL(2, ℝ)) (τ : ℍ) :
    (sl2R_riemannianIsometry g).symm τ = g⁻¹ • τ := by
  rw [sl2R_riemannianIsometry, gl2R_riemannianIsometry_symm_apply, ← map_inv,
    Matrix.SpecialLinearGroup.mapGL_smul]

/-- The anti-holomorphic reflection `J • τ = -conj τ` is a smooth Riemannian isometry of `ℍ`. -/
def reflectionJ_riemannianIsometry :
    TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℍ ℍ :=
  gl2R_riemannianIsometry UpperHalfPlane.J

@[simp]
theorem reflectionJ_riemannianIsometry_apply (τ : ℍ) :
    reflectionJ_riemannianIsometry τ = UpperHalfPlane.J • τ := by
  rfl

@[simp]
theorem reflectionJ_riemannianIsometry_symm_apply (τ : ℍ) :
    reflectionJ_riemannianIsometry.symm τ = UpperHalfPlane.J • τ := by
  have hJ : UpperHalfPlane.J⁻¹ = UpperHalfPlane.J := by
    rw [inv_eq_iff_mul_eq_one, ← sq, UpperHalfPlane.J_sq]
  rw [reflectionJ_riemannianIsometry, gl2R_riemannianIsometry_symm_apply, hJ]

/-- The `SL(2, ℤ)` translation `T : τ ↦ τ + 1` as a Riemannian isometry of `ℍ`. -/
def modularT_riemannianIsometry :
    TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℍ ℍ :=
  sl2R_riemannianIsometry (ModularGroup.T : SL(2, ℝ))

@[simp]
theorem modularT_riemannianIsometry_apply (τ : ℍ) :
    modularT_riemannianIsometry τ = ModularGroup.T • τ := by
  rw [modularT_riemannianIsometry, sl2R_riemannianIsometry_apply]
  rfl

/-- The `SL(2, ℤ)` inversion `S : τ ↦ -1 / τ` as a Riemannian isometry of `ℍ`. -/
def modularS_riemannianIsometry :
    TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℍ ℍ :=
  sl2R_riemannianIsometry (ModularGroup.S : SL(2, ℝ))

@[simp]
theorem modularS_riemannianIsometry_apply (τ : ℍ) :
    modularS_riemannianIsometry τ = ModularGroup.S • τ := by
  rw [modularS_riemannianIsometry, sl2R_riemannianIsometry_apply]
  rfl

/-- Every Riemannian isometry of the Poincaré metric also preserves `cosmoMetric α hα`. -/
theorem cosmoMetric_inner_riemannianIsometry (α : ℝ) (hα : 0 < α)
    (Φ : TauCeti.RiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℍ ℍ) (τ : ℍ)
    (v w : TangentSpace 𝓘(ℝ, ℂ) τ) :
    (cosmoMetric α hα).inner (Φ τ) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ τ v)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ τ w) =
      (cosmoMetric α hα).inner τ v w := by
  have hP := Φ.inner_mfderiv τ v w
  change TauCeti.UpperHalfPlane.poincareRiemannianMetric.inner (Φ τ)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ τ v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ τ w) =
    TauCeti.UpperHalfPlane.poincareRiemannianMetric.inner τ v w at hP
  rw [cosmoMetric_def, Bundle.ContMDiffRiemannianMetric.rescale_inner,
    Bundle.ContMDiffRiemannianMetric.rescale_inner, hP]

/-- Cartesian coordinate action of translation `ModularGroup.T`. -/
theorem modularT_smul_coords (τ : ℍ) :
    (ModularGroup.T • τ).re = τ.re + 1 ∧ (ModularGroup.T • τ).im = τ.im := by
  rw [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, ModularGroup.coe_T_smul]
  simp [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]

/-- Complex and Cartesian coordinate formulas for inversion `ModularGroup.S`. -/
theorem modularS_smul_coords (τ : ℍ) :
    ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) ∧
      (ModularGroup.S • τ).re = -τ.re / (τ.re ^ 2 + τ.im ^ 2) ∧
      (ModularGroup.S • τ).im = τ.im / (τ.re ^ 2 + τ.im ^ 2) := by
  have hcoe : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := ModularGroup.coe_S_smul τ
  refine ⟨hcoe, ?_, ?_⟩
  · rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring
  · rw [← UpperHalfPlane.coe_im, hcoe, Complex.div_im, Complex.neg_re, Complex.neg_im,
      Complex.one_re, Complex.one_im, Complex.normSq_apply, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring

/-- Cartesian coordinate action of reflection `UpperHalfPlane.J`. -/
theorem reflectionJ_smul_coords (τ : ℍ) :
    (UpperHalfPlane.J • τ).re = -τ.re ∧ (UpperHalfPlane.J • τ).im = τ.im :=
  ⟨UpperHalfPlane.J_smul_re τ, UpperHalfPlane.J_smul_im τ⟩

/-- Any potential invariant under `J : τ ↦ -conj τ` is even in `x = Re τ`. -/
theorem potential_reflection_cartesian (V : ℍ → ℝ)
    (hJ : ∀ τ : ℍ, V (UpperHalfPlane.J • τ) = V τ) (x y : ℝ) (hy : 0 < y) :
    V ⟨-x + Complex.I * y, by simp [hy]⟩ = V ⟨x + Complex.I * y, by simp [hy]⟩ := by
  have hpt : UpperHalfPlane.J • (⟨x + Complex.I * y, by simp [hy]⟩ : ℍ) =
      ⟨-x + Complex.I * y, by simp [hy]⟩ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_J_smul]
    apply Complex.ext <;> simp
  rw [← hpt, hJ]

end Isometries

section AxionInflaton

/-- The characteristic exponent `κ(α) = √(2 / (3 * α))` appearing in axion-inflaton and Killing
coordinates. -/
def kappa (α : ℝ) : ℝ := Real.sqrt (2 / (3 * α))

theorem kappa_def : kappa = fun α : ℝ ↦ Real.sqrt (2 / (3 * α)) := by rfl

@[simp]
theorem kappa_apply (α : ℝ) : kappa α = Real.sqrt (2 / (3 * α)) := by rfl

theorem kappa_pos {α : ℝ} (hα : 0 < α) : 0 < kappa α := by
  rw [kappa_apply]
  positivity

theorem kappa_ne_zero {α : ℝ} (hα : 0 < α) : kappa α ≠ 0 :=
  (kappa_pos hα).ne'

theorem kappa_sq {α : ℝ} (hα : 0 < α) : kappa α ^ 2 = 2 / (3 * α) := by
  rw [kappa_apply, Real.sq_sqrt (by positivity)]

theorem inv_kappa (α : ℝ) : (kappa α)⁻¹ = Real.sqrt (3 * α / 2) := by
  rw [kappa_apply, ← Real.sqrt_inv, inv_div]

theorem kappa_two_thirds : kappa (2 / 3) = 1 := by
  rw [kappa_apply]
  norm_num

private noncomputable def axionInflatonFun (α : ℝ) (p : ℝ × ℝ) : ℍ :=
  ⟨(p.1 : ℂ) + Complex.I * Real.exp (kappa α * p.2), by
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    linarith [Real.exp_pos (kappa α * p.2)]⟩

private noncomputable def axionInflatonInvFun (α : ℝ) (τ : ℍ) : ℝ × ℝ :=
  (τ.re, (kappa α)⁻¹ * Real.log τ.im)

private theorem contMDiff_axionInflatonFun (α : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (axionInflatonFun α) := by
  refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe ?_
  rw [contMDiff_iff_contDiff]
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.I * (Real.exp (kappa α * p.2) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_snd).exp))
  exact h1.add h2

private theorem contMDiff_axionInflatonInvFun (α : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (axionInflatonInvFun α) := by
  intro τ
  have hcoe : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ UpperHalfPlane.coe τ := contMDiffAt_extChartAt
  have hre : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z.re) (τ : ℂ) := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ (fun z : ℂ ↦ (kappa α)⁻¹ * Real.log z.im) (τ : ℂ) :=
    contDiffAt_const.mul ((Real.contDiffAt_log.mpr τ.im_ne_zero).comp (τ : ℂ)
      Complex.imCLM.contDiff.contDiffAt)
  exact (hre.prodMk him).contMDiffAt.comp τ hcoe

/-- Smooth diffeomorphism `(θ, φ) ↦ θ + i * exp (κ(α) * φ)` from axion-inflaton coordinates
`ℝ × ℝ` onto the upper half-plane `ℍ`. -/
def axionInflatonDiffeo (α : ℝ) (hα : 0 < α) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℂ)⟯ ℍ where
  toFun := axionInflatonFun α
  invFun := axionInflatonInvFun α
  left_inv p := by
    ext
    · rw [axionInflatonInvFun, axionInflatonFun, ← UpperHalfPlane.coe_re, UpperHalfPlane.coe_mk]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
    · rw [axionInflatonInvFun, axionInflatonFun, ← UpperHalfPlane.coe_im, UpperHalfPlane.coe_mk]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, one_mul, zero_add, Real.log_exp,
        inv_mul_cancel_left₀ (kappa_ne_zero hα)]
  right_inv τ := by
    apply UpperHalfPlane.ext
    simp only [axionInflatonFun, axionInflatonInvFun, UpperHalfPlane.coe_mk]
    rw [mul_inv_cancel_left₀ (kappa_ne_zero hα), Real.exp_log τ.im_pos, mul_comm Complex.I,
      ← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, Complex.re_add_im]
  contMDiff_toFun := contMDiff_axionInflatonFun α
  contMDiff_invFun := contMDiff_axionInflatonInvFun α

theorem axionInflatonDiffeo_coe (α : ℝ) (hα : 0 < α) (p : ℝ × ℝ) :
    ((axionInflatonDiffeo α hα p : ℍ) : ℂ) =
      (p.1 : ℂ) + Complex.I * Real.exp (kappa α * p.2) := by
  rfl

@[simp]
theorem axionInflatonDiffeo_re (α : ℝ) (hα : 0 < α) (p : ℝ × ℝ) :
    (axionInflatonDiffeo α hα p).re = p.1 := by
  rw [← UpperHalfPlane.coe_re, axionInflatonDiffeo_coe]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]

@[simp]
theorem axionInflatonDiffeo_im (α : ℝ) (hα : 0 < α) (p : ℝ × ℝ) :
    (axionInflatonDiffeo α hα p).im = Real.exp (kappa α * p.2) := by
  rw [← UpperHalfPlane.coe_im, axionInflatonDiffeo_coe]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, one_mul, zero_add]

@[simp]
theorem axionInflatonDiffeo_symm_apply (α : ℝ) (hα : 0 < α) (τ : ℍ) :
    (axionInflatonDiffeo α hα).symm τ = (τ.re, (kappa α)⁻¹ * Real.log τ.im) := by
  rfl

/-- The line `y = 1` corresponds to `φ = 0`. -/
theorem axionInflaton_im_eq_one_iff (α : ℝ) (hα : 0 < α) (θ φ : ℝ) :
    (axionInflatonDiffeo α hα (θ, φ)).im = 1 ↔ φ = 0 := by
  rw [axionInflatonDiffeo_im, Real.exp_eq_one_iff, mul_eq_zero,
    eq_false (kappa_ne_zero hα), false_or]

/-- The upper region `y > 1` corresponds to `φ > 0`. -/
theorem axionInflaton_one_lt_im_iff (α : ℝ) (hα : 0 < α) (θ φ : ℝ) :
    1 < (axionInflatonDiffeo α hα (θ, φ)).im ↔ 0 < φ := by
  rw [axionInflatonDiffeo_im, Real.one_lt_exp_iff, mul_pos_iff_of_pos_left (kappa_pos hα)]

/-- The lower region `y < 1` corresponds to `φ < 0`. -/
theorem axionInflaton_im_lt_one_iff (α : ℝ) (hα : 0 < α) (θ φ : ℝ) :
    (axionInflatonDiffeo α hα (θ, φ)).im < 1 ↔ φ < 0 := by
  rw [axionInflatonDiffeo_im, Real.exp_lt_one_iff, mul_neg_iff]
  have hk : 0 < kappa α := kappa_pos hα
  exact ⟨fun h ↦ h.elim (fun ⟨_, hp⟩ ↦ hp) (fun ⟨hk', _⟩ ↦ False.elim (hk.not_gt hk')),
    fun hp ↦ Or.inl ⟨hk, hp⟩⟩

/-- Integer translations `T^n` shift `θ ↦ θ + n` while fixing `φ`. -/
theorem modularT_zpow_smul_axionInflaton (α : ℝ) (hα : 0 < α) (n : ℤ) (θ φ : ℝ) :
    (ModularGroup.T ^ n) • axionInflatonDiffeo α hα (θ, φ) =
      axionInflatonDiffeo α hα (θ + n, φ) := by
  apply UpperHalfPlane.ext
  rw [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  have hT : (((ModularGroup.T ^ n : SL(2, ℤ)) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![1, (n : ℝ); 0, 1] := by
    change ((ModularGroup.T ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom ℝ) = !![1, (n : ℝ); 0, 1]
    rw [ModularGroup.coe_T_zpow]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, hT, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_one,
    one_mul, Complex.ofReal_zero, zero_mul, zero_add, div_one, axionInflatonDiffeo_coe,
    Complex.ofReal_add]
  ring

/-- Reflection `J : τ ↦ -conj τ` negates `θ` while fixing `φ`. -/
theorem reflectionJ_smul_axionInflaton (α : ℝ) (hα : 0 < α) (θ φ : ℝ) :
    UpperHalfPlane.J • axionInflatonDiffeo α hα (θ, φ) =
      axionInflatonDiffeo α hα (-θ, φ) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_J_smul, axionInflatonDiffeo_coe, axionInflatonDiffeo_coe]
  apply Complex.ext
  · simp only [Complex.neg_re, Complex.conj_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
      zero_mul, add_zero, Complex.ofReal_neg]
  · simp only [Complex.neg_im, Complex.conj_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero,
      one_mul, zero_add, Complex.ofReal_neg, neg_neg, neg_zero]

/-- Along the imaginary axis `θ = 0`, inversion `S : τ ↦ -1 / τ` negates `φ`. -/
theorem modularS_smul_axionInflaton_zero (α : ℝ) (hα : 0 < α) (φ : ℝ) :
    ModularGroup.S • axionInflatonDiffeo α hα (0, φ) =
      axionInflatonDiffeo α hα (0, -φ) := by
  apply UpperHalfPlane.ext
  rw [ModularGroup.coe_S_smul, axionInflatonDiffeo_coe, axionInflatonDiffeo_coe]
  simp only [Complex.ofReal_zero, zero_add, mul_neg, Real.exp_neg, Complex.ofReal_inv]
  have hexp : (Real.exp (kappa α * φ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  rw [div_eq_iff (mul_ne_zero Complex.I_ne_zero hexp)]
  calc
    (-1 : ℂ) = Complex.I * Complex.I := by simp [Complex.I_mul_I]
    _ = Complex.I * (Real.exp (kappa α * φ) : ℂ)⁻¹ *
        (Complex.I * Real.exp (kappa α * φ)) := by
      field_simp [hexp]

private theorem tangentSpaceCastModel_mfderiv_axionInflaton (α : ℝ) (hα : 0 < α)
    (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (axionInflatonDiffeo α hα p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (axionInflatonDiffeo α hα) p v) =
      ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v).1 : ℂ) +
        Complex.I * ((kappa α * Real.exp (kappa α * p.2) *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v).2 : ℝ) : ℂ) := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (axionInflatonDiffeo α hα) p :=
    (axionInflatonDiffeo α hα).mdifferentiable (by simp) p
  rw [hmd.tangentSpaceCastModel_mfderiv_apply]
  have hext : ∀ z : ℍ, (extChartAt 𝓘(ℝ, ℂ) (axionInflatonDiffeo α hα p)) z = (z : ℂ) := fun z ↦ by
    simp
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) p (axionInflatonDiffeo α hα) =
      fun q : ℝ × ℝ ↦ (q.1 : ℂ) + Complex.I * (Real.exp (kappa α * q.2) : ℂ) := by
    ext1 q
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id,
      PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq, hext]
    exact axionInflatonDiffeo_coe α hα q
  have hchart : extChartAt 𝓘(ℝ, ℝ × ℝ) p p = p := rfl
  rw [hwr, hchart]
  have hf1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (kappa α * t))
      (Real.exp (kappa α * p.2) * kappa α) p.2 :=
    (Real.hasDerivAt_exp (kappa α * p.2)).comp p.2
      (((hasDerivAt_id p.2).const_mul (kappa α)).congr_deriv (by ring))
  have hf2 : HasFDerivAt (fun q : ℝ × ℝ ↦ Complex.I * (Real.exp (kappa α * q.2) : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp
        ((Real.exp (kappa α * p.2) * kappa α) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p
      (hexp.comp_hasFDerivAt p hasFDerivAt_snd)).const_mul Complex.I
  have hf12 : HasFDerivAt
      (fun q : ℝ × ℝ ↦ (q.1 : ℂ) + Complex.I * (Real.exp (kappa α * q.2) : ℂ))
      ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (Complex.I • (Complex.ofRealCLM.comp
          ((Real.exp (kappa α * p.2) * kappa α) • ContinuousLinearMap.snd ℝ ℝ ℝ)))) p :=
    hf1.add hf2
  rw [hf12.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_apply, Complex.ofRealCLM_apply, smul_eq_mul]
  push_cast
  ring

/-- The cosmological Poincaré metric pulled back along `axionInflatonDiffeo α hα` onto `ℝ × ℝ`. -/
def axionInflatonMetric (α : ℝ) (hα : 0 < α) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (fun p : ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
  (cosmoMetric α hα).pullback (axionInflatonDiffeo α hα)
    (by simpa using (axionInflatonDiffeo α hα).contMDiff)
    (fun p ↦ ((axionInflatonDiffeo α hα).isInvertible_mfderiv (by simp)).injective)

theorem axionInflatonMetric_def (α : ℝ) (hα : 0 < α) :
    axionInflatonMetric α hα =
      (cosmoMetric α hα).pullback (axionInflatonDiffeo α hα)
        (by simpa using (axionInflatonDiffeo α hα).contMDiff)
        (fun p ↦ ((axionInflatonDiffeo α hα).isInvertible_mfderiv (by simp)).injective) := by
  rfl

/-- Pullback of the cosmological Poincaré metric to axion-inflaton coordinates `(θ, φ)`:
`(1 / 2) * (dφ₁ * dφ₂ + (3 * α / 2) * exp (-2 * κ(α) * φ) * dθ₁ * dθ₂)`. -/
@[simp]
theorem axionInflatonMetric_inner (α : ℝ) (hα : 0 < α) (θ φ : ℝ)
    (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ, φ)) :
    (axionInflatonMetric α hα).inner (θ, φ) v₁ v₂ =
      (1 / 2) *
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).2 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).2 +
          (3 * α / 2) * Real.exp (-2 * kappa α * φ) *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).1 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).1) := by
  rw [axionInflatonMetric_def, Bundle.ContMDiffRiemannianMetric.pullback_inner, cosmoMetric_inner,
    tangentSpaceCastModel_mfderiv_axionInflaton, tangentSpaceCastModel_mfderiv_axionInflaton,
    axionInflatonDiffeo_im, real_inner_ofReal_add_I_mul]
  dsimp only
  have hα0 : α ≠ 0 := hα.ne'
  have hexp_ne : Real.exp (kappa α * φ) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_neg : Real.exp (-2 * kappa α * φ) = (Real.exp (kappa α * φ) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    ring
  have hκ : (3 * α / 4) * kappa α ^ 2 = 1 / 2 := by
    rw [kappa_sq hα]
    field_simp [hα0]
    norm_num
  rw [hexp_neg]
  calc
    3 * α / 4 *
        (((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).1 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).1 +
          kappa α * Real.exp (kappa α * φ) *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).2 *
            (kappa α * Real.exp (kappa α * φ) *
              (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).2)) /
          Real.exp (kappa α * φ) ^ 2)
      = (3 * α / 4) * kappa α ^ 2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).2 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).2 +
        (3 * α / 4) * (Real.exp (kappa α * φ) ^ 2)⁻¹ *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).1 *
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).1 := by
        field_simp [hexp_ne]
        ring
    _ = 1 / 2 *
          ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).2 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).2 +
          3 * α / 2 * (Real.exp (kappa α * φ) ^ 2)⁻¹ *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).1 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).1) := by
        rw [hκ]
        ring

/-- Direct pullback inner-product formula for arbitrary regularity and injectivity proofs on
`axionInflatonDiffeo`. -/
theorem pullback_axionInflatonDiffeo_inner (α : ℝ) (hα : 0 < α)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (∞ + 1) (axionInflatonDiffeo α hα))
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (axionInflatonDiffeo α hα) p))
    (θ φ : ℝ) (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ, φ)) :
    ((cosmoMetric α hα).pullback (axionInflatonDiffeo α hα) hf hinj).inner (θ, φ) v₁ v₂ =
      (1 / 2) *
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).2 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).2 +
          (3 * α / 2) * Real.exp (-2 * kappa α * φ) *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁).1 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂).1) := by
  have heq :
      ((cosmoMetric α hα).pullback (axionInflatonDiffeo α hα) hf hinj) =
        axionInflatonMetric α hα := by
    rw [axionInflatonMetric_def]
  rw [heq, axionInflatonMetric_inner]

/-- In axion-inflaton coordinates, the metric is invariant under arbitrary shifts `θ ↦ θ + t`. -/
theorem axionInflatonMetric_shift_invariant (α : ℝ) (hα : 0 < α) (θ t φ : ℝ)
    (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ, φ))
    (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) (θ + t, φ))
    (h₁ : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ + t, φ) w₁ =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₁)
    (h₂ : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ + t, φ) w₂ =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (θ, φ) v₂) :
    (axionInflatonMetric α hα).inner (θ + t, φ) w₁ w₂ =
      (axionInflatonMetric α hα).inner (θ, φ) v₁ v₂ := by
  simp only [axionInflatonMetric_inner, h₁, h₂]

end AxionInflaton

section KillingCoordinates

/-- The open Killing strip `{(φ̃, ϑ) ∈ ℝ × ℝ | |κ(α) * ϑ| < π / 2}`. -/
def killingStrip (α : ℝ) : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨{p : ℝ × ℝ | |kappa α * p.2| < Real.pi / 2},
    isOpen_lt (continuous_const.mul continuous_snd).abs continuous_const⟩

@[simp]
theorem mem_killingStrip_iff (α : ℝ) (p : ℝ × ℝ) :
    p ∈ killingStrip α ↔ |kappa α * p.2| < Real.pi / 2 :=
  Iff.rfl

theorem cos_pos_of_mem_killingStrip {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ killingStrip α) :
    0 < Real.cos (kappa α * p.2) := by
  rw [mem_killingStrip_iff, abs_lt] at hp
  exact Real.cos_pos_of_mem_Ioo hp

theorem neg_mem_killingStrip {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ killingStrip α) :
    (-p.1, -p.2) ∈ killingStrip α := by
  simpa [mem_killingStrip_iff, mul_neg, abs_neg] using hp

theorem neg_fst_mem_killingStrip {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ killingStrip α) :
    (-p.1, p.2) ∈ killingStrip α := by
  simpa [mem_killingStrip_iff] using hp

theorem neg_snd_mem_killingStrip {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ killingStrip α) :
    (p.1, -p.2) ∈ killingStrip α := by
  simpa [mem_killingStrip_iff, mul_neg, abs_neg] using hp

/-- Complex Killing coordinate map `(φ̃, ϑ) ↦ i * exp (κ(α) * (φ̃ - i * ϑ))` into `ℂ`. -/
def killingComplex (α : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.I * Complex.exp (kappa α * (p.1 - Complex.I * p.2))

theorem killingComplex_def (α : ℝ) :
    killingComplex α =
      fun p : ℝ × ℝ ↦ Complex.I * Complex.exp (kappa α * (p.1 - Complex.I * p.2)) := by
  rfl

@[simp]
theorem killingComplex_apply (α : ℝ) (p : ℝ × ℝ) :
    killingComplex α p = Complex.I * Complex.exp (kappa α * (p.1 - Complex.I * p.2)) := by
  rfl

/-- Trigonometric expansion of `killingComplex α (φ̃, ϑ)`. -/
theorem killingComplex_eq (α : ℝ) (φt ϑ : ℝ) :
    killingComplex α (φt, ϑ) =
      (Real.exp (kappa α * φt) : ℂ) *
        (Real.sin (kappa α * ϑ) + Complex.I * Real.cos (kappa α * ϑ)) := by
  rw [killingComplex_apply]
  have harg : (kappa α : ℂ) * ((φt : ℂ) - Complex.I * ϑ) =
      ((kappa α * φt : ℝ) : ℂ) + ((-(kappa α * ϑ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_add_mul_I, ← Complex.ofReal_exp, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- On `killingStrip α`, `killingComplex α p` has strictly positive imaginary part. -/
theorem killingComplex_im_pos {α : ℝ} {p : ℝ × ℝ} (hp : p ∈ killingStrip α) :
    0 < (killingComplex α p).im := by
  rcases p with ⟨φt, ϑ⟩
  rw [killingComplex_eq]
  have hcos : 0 < Real.cos (kappa α * ϑ) := cos_pos_of_mem_killingStrip hp
  have hexp : 0 < Real.exp (kappa α * φt) := Real.exp_pos _
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  linarith [mul_pos hexp hcos]

private noncomputable def killingFun (α : ℝ) (p : ↥(killingStrip α)) : ℍ :=
  ⟨killingComplex α p.1, killingComplex_im_pos p.2⟩

private noncomputable def killingInvFun (α : ℝ) (τ : ℍ) : ↥(killingStrip α) :=
  ⟨((2 * kappa α)⁻¹ * Real.log (Complex.normSq (τ : ℂ)),
      (kappa α)⁻¹ * Real.arctan (τ.re / τ.im)), by
    by_cases hk : kappa α = 0
    · rw [mem_killingStrip_iff, hk, zero_mul, abs_zero]
      positivity
    · rw [mem_killingStrip_iff, mul_inv_cancel_left₀ hk, abs_lt]
      exact Real.arctan_mem_Ioo _⟩

private theorem contMDiff_killingFun (α : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (killingFun α) := by
  refine ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe ?_
  have hKc : ContDiff ℝ ∞ (killingComplex α) := by
    have hlin : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (kappa α : ℂ) * ((p.1 : ℂ) - Complex.I * p.2)) :=
      contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
    exact contDiff_const.mul hlin.cexp
  simpa [Function.comp_def, killingFun] using hKc.contMDiff.comp contMDiff_subtype_val

private theorem contMDiff_killingInvFun (α : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ (killingInvFun α) := by
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff (killingStrip α)
    (killingInvFun α)).mp fun τ ↦ ?_
  have hcoe : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ UpperHalfPlane.coe τ := contMDiffAt_extChartAt
  have hnsq_pos : 0 < Complex.normSq (τ : ℂ) :=
    Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero τ)
  have hnsq_cd : ContDiff ℝ ∞ (fun z : ℂ ↦ Complex.normSq z) := by
    have heq : (fun z : ℂ ↦ Complex.normSq z) = fun z : ℂ ↦ z.re * z.re + z.im * z.im := by
      ext z
      exact Complex.normSq_apply z
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hlog : ContDiffAt ℝ ∞
      (fun z : ℂ ↦ (2 * kappa α)⁻¹ * Real.log (Complex.normSq z)) (τ : ℂ) :=
    contDiffAt_const.mul
      ((Real.contDiffAt_log.mpr hnsq_pos.ne').comp (τ : ℂ) hnsq_cd.contDiffAt)
  have hdiv : ContDiffAt ℝ ∞ (fun z : ℂ ↦ z.re / z.im) (τ : ℂ) :=
    Complex.reCLM.contDiff.contDiffAt.div Complex.imCLM.contDiff.contDiffAt τ.im_ne_zero
  have harctan : ContDiffAt ℝ ∞
      (fun z : ℂ ↦ (kappa α)⁻¹ * Real.arctan (z.re / z.im)) (τ : ℂ) :=
    contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp (τ : ℂ) hdiv)
  exact (hlog.prodMk harctan).contMDiffAt.comp τ hcoe

/-- Smooth diffeomorphism `(φ̃, ϑ) ↦ i * exp (κ(α) * (φ̃ - i * ϑ))` from the Killing strip
`killingStrip α` onto the upper half-plane `ℍ`. -/
def killingDiffeo (α : ℝ) (hα : 0 < α) :
    ↥(killingStrip α) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℂ)⟯ ℍ where
  toFun := killingFun α
  invFun := killingInvFun α
  left_inv p := by
    rcases p with ⟨⟨φt, ϑ⟩, hp⟩
    ext
    · have hk : 2 * kappa α ≠ 0 := mul_ne_zero two_ne_zero (kappa_ne_zero hα)
      have hnsq : Complex.normSq (killingComplex α (φt, ϑ)) = Real.exp (2 * kappa α * φt) := by
        rw [killingComplex_eq, Complex.normSq_mul, Complex.normSq_ofReal]
        have hsc : Complex.normSq (↑(Real.sin (kappa α * ϑ)) +
            Complex.I * ↑(Real.cos (kappa α * ϑ))) = 1 := by
          rw [Complex.normSq_apply]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, Complex.add_im,
            Complex.mul_im, one_mul]
          linarith [Real.sin_sq_add_cos_sq (kappa α * ϑ)]
        rw [hsc, mul_one, ← Real.exp_add]
        congr 1
        ring
      simp only [killingFun, killingInvFun, UpperHalfPlane.coe_mk, hnsq, Real.log_exp,
        inv_mul_cancel_left₀ hk]
    · have hre : (killingFun α ⟨(φt, ϑ), hp⟩).re =
          Real.exp (kappa α * φt) * Real.sin (kappa α * ϑ) := by
        simp only [killingFun, ← UpperHalfPlane.coe_re, killingComplex_eq, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
          Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
      have him : (killingFun α ⟨(φt, ϑ), hp⟩).im =
          Real.exp (kappa α * φt) * Real.cos (kappa α * ϑ) := by
        simp only [killingFun, ← UpperHalfPlane.coe_im, killingComplex_eq, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.I_re,
          Complex.I_im, zero_mul, mul_zero, add_zero, one_mul, zero_add]
      have hdiv : (killingFun α ⟨(φt, ϑ), hp⟩).re / (killingFun α ⟨(φt, ϑ), hp⟩).im =
          Real.tan (kappa α * ϑ) := by
        rw [hre, him, mul_div_mul_left _ _ (Real.exp_pos _).ne', Real.tan_eq_sin_div_cos]
      rw [mem_killingStrip_iff, abs_lt] at hp
      simp only [killingInvFun, hdiv, Real.arctan_tan hp.1 hp.2,
        inv_mul_cancel_left₀ (kappa_ne_zero hα)]
  right_inv τ := by
    apply UpperHalfPlane.ext
    simp only [killingFun, killingInvFun, UpperHalfPlane.coe_mk, killingComplex_eq]
    have hnsq_pos : 0 < Complex.normSq (τ : ℂ) :=
      Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero τ)
    have hκφ : kappa α * ((2 * kappa α)⁻¹ * Real.log (Complex.normSq (τ : ℂ))) =
        (1 / 2) * Real.log (Complex.normSq (τ : ℂ)) := by
      have hk := kappa_ne_zero hα
      field_simp [hk]
    have hexp : Real.exp (kappa α * ((2 * kappa α)⁻¹ * Real.log (Complex.normSq (τ : ℂ)))) =
        Real.sqrt (Complex.normSq (τ : ℂ)) := by
      rw [hκφ]
      refine ((Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).mpr ?_).symm
      rw [← Real.exp_add, show (1 / 2 : ℝ) * Real.log (Complex.normSq (τ : ℂ)) +
          1 / 2 * Real.log (Complex.normSq (τ : ℂ)) = Real.log (Complex.normSq (τ : ℂ)) by ring,
        Real.exp_log hnsq_pos]
    have hκϑ : kappa α * ((kappa α)⁻¹ * Real.arctan (τ.re / τ.im)) =
        Real.arctan (τ.re / τ.im) :=
      mul_inv_cancel_left₀ (kappa_ne_zero hα) _
    have hrad : 1 + (τ.re / τ.im) ^ 2 = Complex.normSq (τ : ℂ) / τ.im ^ 2 := by
      rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      have him : τ.im ≠ 0 := τ.im_ne_zero
      field_simp [him]
      ring
    have hsqrt_rad : Real.sqrt (1 + (τ.re / τ.im) ^ 2) =
        Real.sqrt (Complex.normSq (τ : ℂ)) / τ.im := by
      rw [hrad, Real.sqrt_div hnsq_pos.le, Real.sqrt_sq τ.im_pos.le]
    have hsqrt_ne : Real.sqrt (Complex.normSq (τ : ℂ)) ≠ 0 :=
      (Real.sqrt_pos.mpr hnsq_pos).ne'
    rw [hexp, hκϑ, Real.sin_arctan, Real.cos_arctan, hsqrt_rad]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero, UpperHalfPlane.coe_re]
      field_simp [hsqrt_ne, τ.im_ne_zero]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, one_mul, zero_add,
        UpperHalfPlane.coe_im]
      field_simp [hsqrt_ne, τ.im_ne_zero]
  contMDiff_toFun := contMDiff_killingFun α
  contMDiff_invFun := contMDiff_killingInvFun α

theorem killingDiffeo_coe (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    ((killingDiffeo α hα p : ℍ) : ℂ) = killingComplex α p.1 := by
  rfl

/-- Real part `x = θ = exp (κ(α) * φ̃) * sin (κ(α) * ϑ)` in Killing coordinates. -/
@[simp]
theorem killingDiffeo_re (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (killingDiffeo α hα p).re = Real.exp (kappa α * p.1.1) * Real.sin (kappa α * p.1.2) := by
  rcases p with ⟨⟨φt, ϑ⟩, hp⟩
  rw [← UpperHalfPlane.coe_re, killingDiffeo_coe α hα, killingComplex_eq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]

/-- Imaginary part `y = exp (κ(α) * φ̃) * cos (κ(α) * ϑ)` in Killing coordinates. -/
@[simp]
theorem killingDiffeo_im (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (killingDiffeo α hα p).im = Real.exp (kappa α * p.1.1) * Real.cos (kappa α * p.1.2) := by
  rcases p with ⟨⟨φt, ϑ⟩, hp⟩
  rw [← UpperHalfPlane.coe_im, killingDiffeo_coe α hα, killingComplex_eq]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, add_zero, one_mul, zero_add]

@[simp]
theorem killingDiffeo_symm_coe (α : ℝ) (hα : 0 < α) (τ : ℍ) :
    (((killingDiffeo α hα).symm τ : ↥(killingStrip α)) : ℝ × ℝ) =
      ((2 * kappa α)⁻¹ * Real.log (Complex.normSq (τ : ℂ)),
        (kappa α)⁻¹ * Real.arctan (τ.re / τ.im)) := by
  rfl

/-- Ratio formula `Re τ / Im τ = tan (κ(α) * ϑ)`. -/
theorem killingDiffeo_re_div_im (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (killingDiffeo α hα p).re / (killingDiffeo α hα p).im = Real.tan (kappa α * p.1.2) := by
  rw [killingDiffeo_re, killingDiffeo_im, mul_div_mul_left _ _ (Real.exp_pos _).ne',
    Real.tan_eq_sin_div_cos]

/-- Modulus-squared formula `|τ|^2 = exp (2 * κ(α) * φ̃)`. -/
theorem normSq_killingDiffeo (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    Complex.normSq ((killingDiffeo α hα p : ℍ) : ℂ) = Real.exp (2 * kappa α * p.1.1) := by
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    killingDiffeo_re, killingDiffeo_im]
  have hsc : Real.sin (kappa α * p.1.2) * Real.sin (kappa α * p.1.2) +
      Real.cos (kappa α * p.1.2) * Real.cos (kappa α * p.1.2) = 1 := by
    simpa [sq] using Real.sin_sq_add_cos_sq (kappa α * p.1.2)
  calc
    (Real.exp (kappa α * p.1.1) * Real.sin (kappa α * p.1.2)) *
        (Real.exp (kappa α * p.1.1) * Real.sin (kappa α * p.1.2)) +
      (Real.exp (kappa α * p.1.1) * Real.cos (kappa α * p.1.2)) *
        (Real.exp (kappa α * p.1.1) * Real.cos (kappa α * p.1.2))
      = Real.exp (kappa α * p.1.1) * Real.exp (kappa α * p.1.1) *
          (Real.sin (kappa α * p.1.2) * Real.sin (kappa α * p.1.2) +
            Real.cos (kappa α * p.1.2) * Real.cos (kappa α * p.1.2)) := by ring
    _ = Real.exp (2 * kappa α * p.1.1) := by
        rw [hsc, mul_one, ← Real.exp_add]
        congr 1
        ring

/-- Complex conjugate product formula `τ * conj τ = exp (2 * κ(α) * φ̃)`. -/
theorem killingDiffeo_mul_conj (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    ((killingDiffeo α hα p : ℍ) : ℂ) * star ((killingDiffeo α hα p : ℍ) : ℂ) =
      (Real.exp (2 * kappa α * p.1.1) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, normSq_killingDiffeo]

/-- Conversion from Killing coordinates `(φ̃, ϑ)` to axion-inflaton coordinates `(θ, φ)`. -/
theorem axionInflaton_symm_killingDiffeo (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (axionInflatonDiffeo α hα).symm (killingDiffeo α hα p) =
      (Real.exp (kappa α * p.1.1) * Real.sin (kappa α * p.1.2),
        p.1.1 + (kappa α)⁻¹ * Real.log (Real.cos (kappa α * p.1.2))) := by
  rw [axionInflatonDiffeo_symm_apply, killingDiffeo_re, killingDiffeo_im,
    Real.log_mul (Real.exp_pos _).ne' (cos_pos_of_mem_killingStrip p.2).ne', Real.log_exp,
    mul_add, inv_mul_cancel_left₀ (kappa_ne_zero hα)]

/-- On the axis `ϑ = 0`, the inflaton fields agree: `φ = φ̃`. -/
theorem axionInflaton_snd_killingDiffeo_snd_eq_zero (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) (hϑ : p.1.2 = 0) :
    ((axionInflatonDiffeo α hα).symm (killingDiffeo α hα p)).2 = p.1.1 := by
  rw [axionInflaton_symm_killingDiffeo, hϑ, mul_zero, Real.cos_zero, Real.log_one, mul_zero,
    add_zero]

/-- On `φ̃ = 0`, the axion coordinate is `θ = sin (κ(α) * ϑ)`. -/
theorem killingDiffeo_re_fst_eq_zero (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α))
    (hφ : p.1.1 = 0) :
    (killingDiffeo α hα p).re = Real.sin (kappa α * p.1.2) := by
  simp [hφ]

/-- Characterization of the horizontal line `Im τ = c` in Killing coordinates. -/
theorem killingDiffeo_im_eq_iff (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) {c : ℝ}
    (hc : 0 < c) :
    (killingDiffeo α hα p).im = c ↔
      p.1.1 = (kappa α)⁻¹ * Real.log (c / Real.cos (kappa α * p.1.2)) := by
  have hcos : 0 < Real.cos (kappa α * p.1.2) := cos_pos_of_mem_killingStrip p.2
  rw [killingDiffeo_im]
  constructor
  · intro h
    have hexp : Real.exp (kappa α * p.1.1) = c / Real.cos (kappa α * p.1.2) :=
      (eq_div_iff hcos.ne').mpr h
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp] at hlog
    rw [← hlog, inv_mul_cancel_left₀ (kappa_ne_zero hα)]
  · intro h
    have hmul : kappa α * p.1.1 = Real.log (c / Real.cos (kappa α * p.1.2)) := by
      rw [h, mul_inv_cancel_left₀ (kappa_ne_zero hα)]
    rw [hmul, Real.exp_log (div_pos hc hcos), div_mul_cancel₀ _ hcos.ne']

/-- Minima curve `y = √3 / 2` in Killing coordinates. -/
theorem killingDiffeo_minima_curve_iff (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (killingDiffeo α hα p).im = Real.sqrt 3 / 2 ↔
      p.1.1 = Real.sqrt (3 * α / 2) *
        Real.log (Real.sqrt 3 / (2 * Real.cos (kappa α * p.1.2))) := by
  rw [killingDiffeo_im_eq_iff α hα p (by positivity), inv_kappa, div_div]

/-- Saddle-point curve `y = 1` in Killing coordinates. -/
theorem killingDiffeo_saddle_curve_iff (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (killingDiffeo α hα p).im = 1 ↔
      p.1.1 = (kappa α)⁻¹ * Real.log (1 / Real.cos (kappa α * p.1.2)) :=
  killingDiffeo_im_eq_iff α hα p one_pos

/-- End-of-inflation hypersurface `y = 2` in Killing coordinates. -/
theorem killingDiffeo_endOfInflation_curve_iff (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    (killingDiffeo α hα p).im = 2 ↔
      p.1.1 = (kappa α)⁻¹ * Real.log (2 / Real.cos (kappa α * p.1.2)) :=
  killingDiffeo_im_eq_iff α hα p two_pos

private theorem fderiv_killingComplex (α : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (killingComplex α) p v =
      (kappa α : ℂ) * killingComplex α p * ((v.1 : ℂ) - Complex.I * v.2) := by
  have harg : HasFDerivAt (fun q : ℝ × ℝ ↦ (kappa α : ℂ) * ((q.1 : ℂ) - Complex.I * q.2))
      ((kappa α : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
        Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) p :=
    ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).sub
      ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd).const_mul Complex.I)).const_mul
        (kappa α : ℂ)
  have hexp : HasFDerivAt (fun q : ℝ × ℝ ↦ Complex.exp ((kappa α : ℂ) * ((q.1 : ℂ) -
      Complex.I * q.2)))
      (Complex.exp ((kappa α : ℂ) * ((p.1 : ℂ) - Complex.I * p.2)) •
        ((kappa α : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
          Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) p :=
    (Complex.hasDerivAt_exp _).comp_hasFDerivAt p harg
  have hk : HasFDerivAt (killingComplex α)
      (Complex.I • (Complex.exp ((kappa α : ℂ) * ((p.1 : ℂ) - Complex.I * p.2)) •
        ((kappa α : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
          Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))))) p :=
    hexp.const_mul Complex.I
  rw [hk.fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, smul_eq_mul, killingComplex_apply]
  ring

private theorem tangentSpaceCastModel_mfderiv_killingDiffeo (α : ℝ) (hα : 0 < α)
    (p : ↥(killingStrip α)) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    tangentSpaceCastModel 𝓘(ℝ, ℂ) (killingDiffeo α hα p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (killingDiffeo α hα) p v) =
      (kappa α : ℂ) * killingComplex α p.1 *
        (((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v).1 : ℂ) -
          Complex.I * (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v).2) := by
  have hmd_kd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (killingDiffeo α hα) p :=
    (killingDiffeo α hα).mdifferentiable (by simp) p
  have hmd_coe : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe (killingDiffeo α hα p) :=
    (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := ∞)).mdifferentiableAt (by simp)
  have hcoe_cast : ∀ w : TangentSpace 𝓘(ℝ, ℂ) (killingDiffeo α hα p),
      tangentSpaceCastModel 𝓘(ℝ, ℂ) (UpperHalfPlane.coe (killingDiffeo α hα p))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe (killingDiffeo α hα p) w) =
        tangentSpaceCastModel 𝓘(ℝ, ℂ) (killingDiffeo α hα p) w := by
    intro w
    rw [hmd_coe.tangentSpaceCastModel_mfderiv_apply]
    have hloc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (killingDiffeo α hα p)
        UpperHalfPlane.coe =ᶠ[nhds (UpperHalfPlane.coe (killingDiffeo α hα p))] id := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (killingDiffeo α hα p).im_pos] with z hz
      exact (extChartAt 𝓘(ℝ, ℂ) (killingDiffeo α hα p)).right_inv (by simpa using hz)
    have hchart : extChartAt 𝓘(ℝ, ℂ) (killingDiffeo α hα p) (killingDiffeo α hα p) =
        UpperHalfPlane.coe (killingDiffeo α hα p) := by
      simp
    rw [hchart, hloc.fderiv_eq, fderiv_id]
    rfl
  rw [← hcoe_cast, ← mfderiv_comp_apply p hmd_coe hmd_kd v]
  have hkc_cd : ContDiff ℝ ∞ (killingComplex α) := by
    have hlin : ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ (kappa α : ℂ) * ((q.1 : ℂ) - Complex.I * q.2)) :=
      contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).sub
          (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)))
    exact contDiff_const.mul hlin.cexp
  have hmd_kc : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (killingComplex α) (p : ℝ × ℝ) :=
    hkc_cd.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
  have hmd_val : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (Subtype.val : ↥(killingStrip α) → ℝ × ℝ) p :=
    (contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) p
  change tangentSpaceCastModel 𝓘(ℝ, ℂ) (killingComplex α (p : ℝ × ℝ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ)
        (killingComplex α ∘ (Subtype.val : ↥(killingStrip α) → ℝ × ℝ)) p v) = _
  rw [mfderiv_comp_apply p hmd_kc hmd_val v, TauCeti.Manifold.mfderiv_subtype_val,
    ContinuousLinearEquiv.coe_coe, hmd_kc.tangentSpaceCastModel_mfderiv_apply]
  have hcast_open : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) (p : ℝ × ℝ)
      ((TauCeti.Manifold.tangentSpaceOpenEquiv p) v) =
    tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v :=
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply p v
  have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (p : ℝ × ℝ) (killingComplex α) =
      killingComplex α := rfl
  have hchart : extChartAt 𝓘(ℝ, ℝ × ℝ) (p : ℝ × ℝ) (p : ℝ × ℝ) = (p : ℝ × ℝ) := rfl
  rw [hcast_open, hwr, hchart, fderiv_killingComplex]

/-- The cosmological Poincaré metric pulled back along `killingDiffeo α hα` onto
`killingStrip α`. -/
def killingMetric (α : ℝ) (hα : 0 < α) :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ)
      (fun p : ↥(killingStrip α) ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :=
  (cosmoMetric α hα).pullback (killingDiffeo α hα)
    (by simpa using (killingDiffeo α hα).contMDiff)
    (fun p ↦ ((killingDiffeo α hα).isInvertible_mfderiv (by simp)).injective)

theorem killingMetric_def (α : ℝ) (hα : 0 < α) :
    killingMetric α hα =
      (cosmoMetric α hα).pullback (killingDiffeo α hα)
        (by simpa using (killingDiffeo α hα).contMDiff)
        (fun p ↦ ((killingDiffeo α hα).isInvertible_mfderiv (by simp)).injective) := by
  rfl

/-- Pullback of the cosmological Poincaré metric to Killing coordinates `(φ̃, ϑ)`:
`(1 / 2) * (dφ̃₁ * dφ̃₂ + dϑ₁ * dϑ₂) / cos^2 (κ(α) * ϑ)`. -/
@[simp]
theorem killingMetric_inner (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α))
    (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (killingMetric α hα).inner p v₁ v₂ =
      (1 / 2) *
        (((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₁).1 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₂).1 +
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₁).2 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₂).2) /
          Real.cos (kappa α * p.1.2) ^ 2) := by
  rw [killingMetric_def, Bundle.ContMDiffRiemannianMetric.pullback_inner, cosmoMetric_inner,
    tangentSpaceCastModel_mfderiv_killingDiffeo, tangentSpaceCastModel_mfderiv_killingDiffeo,
    real_inner_complex_mul, real_inner_ofReal_sub_I_mul]
  have hnsq : Complex.normSq ((kappa α : ℂ) * killingComplex α p.1) =
      kappa α ^ 2 * Real.exp (2 * kappa α * p.1.1) := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← killingDiffeo_coe α hα p,
      normSq_killingDiffeo, sq]
  have him : (killingDiffeo α hα p).im ^ 2 =
      Real.exp (2 * kappa α * p.1.1) * Real.cos (kappa α * p.1.2) ^ 2 := by
    rw [killingDiffeo_im, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hnsq, him, kappa_sq hα]
  have hexp_ne : Real.exp (2 * kappa α * p.1.1) ≠ 0 := (Real.exp_pos _).ne'
  have hcos_ne : Real.cos (kappa α * p.1.2) ≠ 0 := (cos_pos_of_mem_killingStrip p.2).ne'
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hexp_ne, hcos_ne, hα0]
  ring

/-- Direct pullback inner-product formula for arbitrary regularity and injectivity proofs on
`killingDiffeo`. -/
theorem pullback_killingDiffeo_inner (α : ℝ) (hα : 0 < α)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (∞ + 1) (killingDiffeo α hα))
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (killingDiffeo α hα) p))
    (p : ↥(killingStrip α)) (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    ((cosmoMetric α hα).pullback (killingDiffeo α hα) hf hinj).inner p v₁ v₂ =
      (1 / 2) *
        (((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₁).1 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₂).1 +
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₁).2 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₂).2) /
          Real.cos (kappa α * p.1.2) ^ 2) := by
  have heq :
      ((cosmoMetric α hα).pullback (killingDiffeo α hα) hf hinj) = killingMetric α hα := by
    rw [killingMetric_def]
  rw [heq, killingMetric_inner]

/-- Killing metric shift-invariance: `killingMetric` is independent of the inflaton coordinate
`φ̃ = p.1.1`. -/
theorem killingMetric_shift_invariant (α : ℝ) (hα : 0 < α) (p q : ↥(killingStrip α))
    (hϑ : p.1.2 = q.1.2)
    (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (w₁ w₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) q)
    (h₁ : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) q w₁ =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₁)
    (h₂ : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) q w₂ =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₂) :
    (killingMetric α hα).inner q w₁ w₂ = (killingMetric α hα).inner p v₁ v₂ := by
  simp only [killingMetric_inner, hϑ, h₁, h₂]

/-- Along `ϑ = 0`, both Killing fields `(φ̃, ϑ)` are canonically normalized. -/
theorem killingMetric_inner_snd_eq_zero (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α))
    (hϑ : p.1.2 = 0) (v₁ v₂ : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    (killingMetric α hα).inner p v₁ v₂ =
      (1 / 2) *
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₁).1 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₂).1 +
          (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₁).2 *
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ) p v₂).2) := by
  simp [hϑ]

/-- Negating both Killing coordinates `(φ̃, ϑ) ↦ (-φ̃, -ϑ)` (i.e. `Φ ↦ -Φ`) equals modular
inversion `S : τ ↦ -1 / τ`. -/
theorem killingDiffeo_neg (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    killingDiffeo α hα ⟨(-p.1.1, -p.1.2), neg_mem_killingStrip p.2⟩ =
      ModularGroup.S • killingDiffeo α hα p := by
  apply UpperHalfPlane.ext
  rw [ModularGroup.coe_S_smul, killingDiffeo_coe α hα, killingDiffeo_coe α hα,
    killingComplex_apply, killingComplex_apply]
  dsimp only
  simp only [Complex.ofReal_neg]
  have harg : (kappa α : ℂ) * (-(p.1.1 : ℂ) - Complex.I * -(p.1.2 : ℂ)) =
      -((kappa α : ℂ) * ((p.1.1 : ℂ) - Complex.I * p.1.2)) := by
    ring
  rw [harg, Complex.exp_neg]
  have hexp : Complex.exp ((kappa α : ℂ) * ((p.1.1 : ℂ) - Complex.I * p.1.2)) ≠ 0 :=
    Complex.exp_ne_zero _
  rw [eq_div_iff (mul_ne_zero Complex.I_ne_zero hexp)]
  calc
    Complex.I * (Complex.exp ((kappa α : ℂ) * ((p.1.1 : ℂ) - Complex.I * p.1.2)))⁻¹ *
        (Complex.I * Complex.exp ((kappa α : ℂ) * ((p.1.1 : ℂ) - Complex.I * p.1.2)))
      = Complex.I * Complex.I := by field_simp [hexp]
    _ = -1 := Complex.I_mul_I

/-- Negating the angular Killing coordinate `ϑ ↦ -ϑ` equals anti-holomorphic reflection
`J : τ ↦ -conj τ`. -/
theorem killingDiffeo_neg_snd (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    killingDiffeo α hα ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩ =
      UpperHalfPlane.J • killingDiffeo α hα p := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_J_smul, killingDiffeo_coe α hα, killingDiffeo_coe α hα]
  rcases p with ⟨⟨φt, ϑ⟩, hp⟩
  dsimp only
  rw [killingComplex_eq, killingComplex_eq]
  simp only [mul_neg, Real.sin_neg, Real.cos_neg, map_mul, Complex.conj_ofReal, map_add,
    Complex.conj_I, neg_mul]
  push_cast
  ring

/-- Negating the Killing inflaton coordinate `φ̃ ↦ -φ̃` equals `(J * S) • τ = 1 / conj τ`. -/
theorem killingDiffeo_neg_fst (α : ℝ) (hα : 0 < α) (p : ↥(killingStrip α)) :
    killingDiffeo α hα ⟨(-p.1.1, p.1.2), neg_fst_mem_killingStrip p.2⟩ =
      (UpperHalfPlane.J * (ModularGroup.S : GL (Fin 2) ℝ)) • killingDiffeo α hα p := by
  have hneg : (⟨(-p.1.1, p.1.2), neg_fst_mem_killingStrip p.2⟩ : ↥(killingStrip α)) =
      ⟨(-p.1.1, -(-p.1.2)), neg_snd_mem_killingStrip (neg_mem_killingStrip p.2)⟩ :=
    Subtype.ext (Prod.ext rfl (neg_neg _).symm)
  rw [hneg, killingDiffeo_neg_snd α hα ⟨(-p.1.1, -p.1.2), neg_mem_killingStrip p.2⟩,
    killingDiffeo_neg α hα p, mul_smul]
  rfl

/-- Any `J`-invariant potential `V : ℍ → ℝ` is symmetric under `ϑ ↦ -ϑ`. -/
theorem potential_killing_neg_snd (α : ℝ) (hα : 0 < α) (V : ℍ → ℝ)
    (hJ : ∀ τ : ℍ, V (UpperHalfPlane.J • τ) = V τ) (p : ↥(killingStrip α)) :
    V (killingDiffeo α hα ⟨(p.1.1, -p.1.2), neg_snd_mem_killingStrip p.2⟩) =
      V (killingDiffeo α hα p) := by
  rw [killingDiffeo_neg_snd, hJ]

/-- Any `S`- and `J`-invariant potential `V : ℍ → ℝ` is separately symmetric under `φ̃ ↦ -φ̃`. -/
theorem potential_killing_neg_fst (α : ℝ) (hα : 0 < α) (V : ℍ → ℝ)
    (hS : ∀ τ : ℍ, V (ModularGroup.S • τ) = V τ)
    (hJ : ∀ τ : ℍ, V (UpperHalfPlane.J • τ) = V τ) (p : ↥(killingStrip α)) :
    V (killingDiffeo α hα ⟨(-p.1.1, p.1.2), neg_fst_mem_killingStrip p.2⟩) =
      V (killingDiffeo α hα p) := by
  rw [killingDiffeo_neg_fst, mul_smul, hJ]
  exact hS (killingDiffeo α hα p)

/-- Any `S`-invariant potential `V : ℍ → ℝ` is symmetric under `(φ̃, ϑ) ↦ (-φ̃, -ϑ)`. -/
theorem potential_killing_neg (α : ℝ) (hα : 0 < α) (V : ℍ → ℝ)
    (hS : ∀ τ : ℍ, V (ModularGroup.S • τ) = V τ) (p : ↥(killingStrip α)) :
    V (killingDiffeo α hα ⟨(-p.1.1, -p.1.2), neg_mem_killingStrip p.2⟩) =
      V (killingDiffeo α hα p) := by
  rw [killingDiffeo_neg, hS]

end KillingCoordinates

end Papers.arxiv_2411_07552
