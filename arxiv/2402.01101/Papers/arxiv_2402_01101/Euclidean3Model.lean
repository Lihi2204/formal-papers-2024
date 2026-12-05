module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyan Wang, Huiting Chang, "Some Hardy
   and Rellich type inequalities for affine connections", arXiv:2402.01101 (v1),
   https://arxiv.org/abs/2402.01101. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2402_01101.WeakBridges

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Measure

/-!
# Three-Dimensional Euclidean Model & Radial Calculus (`arXiv:2402.01101v1`)

Provides shared model infrastructure on `E3 = EuclideanSpace ℝ (Fin 3)` equipped with its
standard flat Riemannian metric, punctured domain `Ω = {x : E3 | 0 < ‖x‖}`, radial calculus
for `gradient`, `Δ`, `affineGrad`, and `affineLaplacian`, polar/coordinate integration identities,
and the scaled radial witness `rho_scale_witness` used across counterexamples and intended-domain
non-vacuity witnesses for `arXiv:2402.01101v1`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff InnerProductSpace Laplacian Manifold Topology

noncomputable section

namespace Papers.arxiv_2402_01101

/-! ### 1. Euclidean 3-space manifold setup and Riemannian volume -/

/-- Three-dimensional Euclidean space used as the canonical intended-domain witness manifold. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

local instance instIsContMDiffRiemannianBundleE3 :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E3) 1 E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

local instance instIsContinuousRiemannianBundleE3 :
    IsContinuousRiemannianBundle E3 (fun x : E3 ↦ TangentSpace 𝓘(ℝ, E3) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E3)) (n := ω)

/-- On `E3` with its standard flat metric, `TauCeti.riemannianVolume` coincides with Lebesgue
measure `volume`. -/
theorem riemannianVolume_e3_eq_volume :
    TauCeti.riemannianVolume 𝓘(ℝ, E3) E3 = (volume : Measure E3) := by
  have hms : (inferInstance : MeasurableSpace E3) = borel E3 := BorelSpace.measurable_eq
  symm
  rw [TauCeti.eq_riemannianVolume_iff]
  intro α
  ext s hs
  rw [Measure.restrict_apply hs, TauCeti.chartRiemannianVolume_apply (I := 𝓘(ℝ, E3)) α hs]
  have hsymm (x y v : E3) :
      (trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) x).symmL ℝ y v = v := by
    rw [TangentBundle.symmL_model_space]
    rfl
  have hhaar := TauCeti.map_addHaar_eq_chartVolumeDensity_inv_smul_volume
    (I := 𝓘(ℝ, E3)) (M := E3) α (ContinuousLinearEquiv.refl ℝ E3) fun v w ↦ by
    rw [hsymm, hsymm]; rfl
  have hdens (y : E3) : TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E3)) α y =
      TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E3)) α α := by
    simp only [TauCeti.chartVolumeDensity_def]
    congr 2; ext i j
    simp only [Riemannian.Tensor.chartGramMatrix_apply,
      Riemannian.Tensor.chartLocalFrame_eq_symmL, hsymm]
    rfl
  rw [show (chartAt E3 α).source = univ by simp,
    show (extChartAt 𝓘(ℝ, E3) α).source = univ by simp,
    inter_univ, show (extChartAt 𝓘(ℝ, E3) α) '' s = s by simp]
  simp_rw [hdens]
  rw [MeasureTheory.setLIntegral_const (μ := @Module.Basis.addHaar _ E3 _ _ _
    (TauCeti.extChartAtMeasurableSpaceE (E := E3))
    (TauCeti.extChartAtBorelSpaceE (E := E3)) (Module.finBasis ℝ E3))]
  have hm := congrArg (fun μ : Measure E3 ↦ μ s) hhaar
  have hmeas : @Measurable E3 E3 (TauCeti.extChartAtMeasurableSpaceE (E := E3))
      inferInstance ⇑(ContinuousLinearEquiv.refl ℝ E3) := fun _ ht ↦ by
    change MeasurableSet[borel E3] _
    rwa [← hms]
  rw [Measure.map_apply hmeas hs] at hm
  change volume s = ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E3)) α α) *
    (@Module.Basis.addHaar _ E3 _ _ _ (TauCeti.extChartAtMeasurableSpaceE (E := E3))
      (TauCeti.extChartAtBorelSpaceE (E := E3)) (Module.finBasis ℝ E3)
      (⇑(ContinuousLinearEquiv.refl ℝ E3) ⁻¹' s))
  rw [hm, smul_apply]
  have hpos := TauCeti.chartVolumeDensity_pos α
    (FiberBundle.mem_baseSet_trivializationAt E3 (TangentSpace 𝓘(ℝ, E3)) α)
  change volume s = ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E3)) α α) *
    (ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E3)) α α)⁻¹ * volume s)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
    ENNReal.ofReal_one, one_mul]

/-! ### 2. Punctured domain `Ω`, norm calculus, and flat/affine operator bridges -/

/-- The punctured Euclidean 3-space `{x : E3 | 0 < ‖x‖}` is open. -/
theorem isOpen_omega3 : IsOpen {x : E3 | 0 < ‖x‖} :=
  isOpen_lt continuous_const continuous_norm

/-- The Euclidean norm `x ↦ ‖x‖` is smooth on the punctured domain `{x : E3 | 0 < ‖x‖}`. -/
theorem contMDiffOn_norm_omega3 :
    ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ) ∞ (fun x : E3 ↦ ‖x‖) {x : E3 | 0 < ‖x‖} := by
  rw [contMDiffOn_iff_contDiffOn]
  exact fun x hx ↦ (contDiffAt_norm ℝ (norm_pos_iff.mp hx)).contDiffWithinAt

/-- Away from the origin, the gradient of the Euclidean norm on `E3` is the unit radial vector
`‖x‖⁻¹ • x`. -/
theorem gradient_norm_e3 {x : E3} (hx : x ≠ 0) :
    gradient (fun y : E3 ↦ ‖y‖) x = ‖x‖⁻¹ • x := by
  refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
  refine (TauCeti.hasFDerivAt_norm_of_ne hx).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]

/-- Away from the origin, the gradient of the Euclidean norm on `E3` has unit length. -/
theorem norm_gradient_norm_e3 {x : E3} (hx : x ≠ 0) :
    ‖gradient (fun y : E3 ↦ ‖y‖) x‖ = 1 := by
  rw [gradient_norm_e3 hx, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Away from the origin, the flat Laplacian of `‖·‖` on `E3` is `2 / ‖x‖`. -/
theorem laplacian_norm_e3 {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 ↦ ‖y‖) x = 2 / ‖x‖ := by
  have h := TauCeti.laplacian_norm_rpow_of_ne (1 : ℝ) hx
  rw [finrank_euclideanSpace_fin] at h
  norm_num only [Real.rpow_one, Real.rpow_neg_one] at h
  rw [h, div_eq_mul_inv]

/-- On `E3`, the Riemannian inner product of manifold gradients coincides with the Euclidean
inner product of `gradient`. -/
theorem inner_mgradient_e3 (f g : E3 → ℝ) (x : E3) :
    inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E3) f x)
        (TauCeti.Manifold.mgradient 𝓘(ℝ, E3) g x) =
      inner ℝ (gradient f x) (gradient g x) := by
  rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace]
  have h1 : NormedSpace.fromTangentSpace x (TauCeti.Manifold.mgradient 𝓘(ℝ, E3) f x) =
      gradient f x := TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl f x
  have h2 : NormedSpace.fromTangentSpace x (TauCeti.Manifold.mgradient 𝓘(ℝ, E3) g x) =
      gradient g x := TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl g x
  rw [h1, h2]

/-- On `E3`, the squared norm of `affineGrad` expands in terms of the flat `gradient`. -/
theorem affineGrad_e3_norm_sq (lam mu : ℝ) (u f : E3 → ℝ) (x : E3) :
    ‖affineGrad 𝓘(ℝ, E3) lam mu u f x‖ ^ 2 =
      Real.exp (2 * (mu - lam) * u x) * ‖gradient f x‖ ^ 2 := by
  rw [norm_sq_affineGrad, TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl]

/-- On `E3`, `affineLaplacian` expands in terms of the flat Laplacian `Δ` and Euclidean inner
product of flat gradients whenever `gradient f` is differentiable at `x`. -/
theorem affineLaplacian_e3_eq (lam mu : ℝ) {u f : E3 → ℝ} {x : E3}
    (hf : DifferentiableAt ℝ (gradient f) x) :
    affineLaplacian 𝓘(ℝ, E3) lam mu u f x =
      Real.exp ((mu - lam) * u x) *
        (Δ f x + (2 * mu + 3 * lam) * inner ℝ (gradient u x) (gradient f x)) := by
  rw [affineLaplacian_def, TauCeti.Manifold.laplaceBeltrami_eq_laplacian_of_eq rfl hf,
    inner_mgradient_e3, finrank_euclideanSpace_fin]
  norm_num

/-- Away from the origin, the gradient of a differentiable radial function `y ↦ F ‖y‖` on `E3`
is `(F' ‖x‖ / ‖x‖) • x`. -/
theorem gradient_radial_e3 {F : ℝ → ℝ} {x : E3} (hx : x ≠ 0)
    (hF : HasDerivAt F (deriv F ‖x‖) ‖x‖) :
    gradient (fun y : E3 ↦ F ‖y‖) x = (deriv F ‖x‖ / ‖x‖) • x := by
  have hnorm : HasGradientAt (fun y : E3 ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (TauCeti.hasFDerivAt_norm_of_ne hx).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  rw [show (fun y : E3 ↦ F ‖y‖) = F ∘ fun y : E3 ↦ ‖y‖ from rfl,
    (hF.comp_hasGradientAt hnorm).gradient, smul_smul, div_eq_mul_inv]

/-- Away from the origin, the Laplacian of a `C²` radial function `y ↦ F ‖y‖` on `E3` is
`F'' ‖x‖ + 2 * F' ‖x‖ / ‖x‖`. -/
theorem laplacian_radial_e3 {F : ℝ → ℝ} {x : E3} (hx : x ≠ 0) (hF : ContDiffAt ℝ 2 F ‖x‖) :
    Δ (fun y : E3 ↦ F ‖y‖) x = deriv (deriv F) ‖x‖ + 2 * deriv F ‖x‖ / ‖x‖ := by
  rw [hF.laplacian_comp_norm hx, finrank_euclideanSpace_fin]
  norm_num

/-! ### 3. Scaled radial witness `rho_scale_witness` -/

/-- For any parameters `lam, mu, c : ℝ`, the constant potential `u ≡ c` and scaled distance
`ρ(x) = exp((lam - mu) * c) * ‖x‖` on `Ω = {x : E3 | 0 < ‖x‖}` satisfy `|∇^D ρ| = 1` and
`Δ^D ρ = (2 / ρ) V^{λ - μ}` both pointwise and distributionally (`≤` and `≥`). -/
theorem rho_scale_witness (lam mu c : ℝ) :
    let u : E3 → ℝ := fun _ ↦ c
    let ρ : E3 → ℝ := fun x ↦ Real.exp ((lam - mu) * c) * ‖x‖
    let Ω : Set E3 := {x : E3 | 0 < ‖x‖}
    ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ u ∧
      ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ) ∞ ρ Ω ∧
      (∀ x, 0 ≤ ρ x) ∧ (∀ x ∈ Ω, 0 < ρ x) ∧
      (∀ x ∈ Ω, ‖affineGrad 𝓘(ℝ, E3) lam mu u ρ x‖ = 1) ∧
      (∀ x ∈ Ω, affineLaplacian 𝓘(ℝ, E3) lam mu u ρ x =
        (2 : ℝ) / ρ x * Real.exp ((lam - mu) * u x)) ∧
      IsWeakAffineLaplacianLe 𝓘(ℝ, E3) lam mu u ρ
        (fun x ↦ (2 : ℝ) / ρ x * Real.exp ((lam - mu) * u x)) Ω ∧
      IsWeakAffineLaplacianGe 𝓘(ℝ, E3) lam mu u ρ
        (fun x ↦ (2 : ℝ) / ρ x * Real.exp ((lam - mu) * u x)) Ω := by
  intro u ρ Ω
  have hΩ : IsOpen Ω := isOpen_omega3
  have hu : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ) ∞ u := contMDiff_const
  have hρ : ContMDiffOn 𝓘(ℝ, E3) 𝓘(ℝ) ∞ ρ Ω := contMDiffOn_const.mul contMDiffOn_norm_omega3
  have hρnn : ∀ x, 0 ≤ ρ x := fun x ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg x)
  have hρpos : ∀ x ∈ Ω, 0 < ρ x := fun x hx ↦ mul_pos (Real.exp_pos _) hx
  have hgrad_norm : ∀ x ∈ Ω, ‖affineGrad 𝓘(ℝ, E3) lam mu u ρ x‖ = 1 := by
    intro x hx
    rw [norm_affineGrad, TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl,
      show ρ = Real.exp ((lam - mu) * c) • fun y : E3 ↦ ‖y‖ from rfl,
      TauCeti.gradient_const_smul (Real.exp ((lam - mu) * c)),
      starRingEnd_apply, star_trivial, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_gradient_norm_e3 (norm_pos_iff.mp hx),
      mul_one, ← Real.exp_add]
    dsimp [u]
    rw [show (mu - lam) * c + (lam - mu) * c = 0 by ring, Real.exp_zero]
  have hlap_eq : ∀ x ∈ Ω, affineLaplacian 𝓘(ℝ, E3) lam mu u ρ x =
      (2 : ℝ) / ρ x * Real.exp ((lam - mu) * u x) := by
    intro x hx
    have hx0 : x ≠ 0 := norm_pos_iff.mp hx
    have hcdNorm : ContDiffAt ℝ 2 (fun y : E3 ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
    have hρdiff : DifferentiableAt ℝ (gradient ρ) x :=
      ((contDiffAt_const.mul hcdNorm).gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hgu : TauCeti.Manifold.mgradient 𝓘(ℝ, E3) u x = 0 := by
      simp [u, TauCeti.Manifold.mgradient_const]
    have hlap_ρ : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E3) ρ x =
        Real.exp ((lam - mu) * c) * (2 / ‖x‖) := by
      rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian_of_eq rfl hρdiff,
        show ρ = Real.exp ((lam - mu) * c) • fun y : E3 ↦ ‖y‖ from rfl,
        InnerProductSpace.laplacian_smul (Real.exp ((lam - mu) * c)) hcdNorm,
        laplacian_norm_e3 hx0, smul_eq_mul]
    rw [affineLaplacian_def, hgu, inner_zero_left, mul_zero, add_zero, hlap_ρ]
    dsimp [u, ρ]
    have hexp : Real.exp ((mu - lam) * c) * Real.exp ((lam - mu) * c) = 1 := by
      rw [← Real.exp_add, show (mu - lam) * c + (lam - mu) * c = 0 by ring, Real.exp_zero]
    calc Real.exp ((mu - lam) * c) * (Real.exp ((lam - mu) * c) * (2 / ‖x‖))
        = 2 / ‖x‖ := by rw [← mul_assoc, hexp, one_mul]
      _ = 2 / (Real.exp ((lam - mu) * c) * ‖x‖) * Real.exp ((lam - mu) * c) := by
          field_simp [(Real.exp_pos _).ne']
  have hfc : ContinuousOn (fun x ↦ (2 : ℝ) / ρ x * Real.exp ((lam - mu) * u x)) Ω :=
    (continuousOn_const.div hρ.continuousOn fun x hx ↦ (hρpos x hx).ne').mul
      (Real.continuous_exp.comp (continuous_const.mul hu.continuous)).continuousOn
  refine ⟨hu, hρ, hρnn, hρpos, hgrad_norm, hlap_eq,
    isWeakAffineLaplacianLe_of_le lam mu hΩ (hu.of_le (by simp)) (hρ.of_le (by simp)) hfc
      fun x hx ↦ (hlap_eq x hx).le,
    isWeakAffineLaplacianGe_of_ge lam mu hΩ (hu.of_le (by simp)) (hρ.of_le (by simp)) hfc
      fun x hx ↦ (hlap_eq x hx).ge⟩

/-! ### 4. Polar and coordinate integration helpers on `E3` -/

/-- Surface area constant of the unit sphere in `E3`, equal to `3 * volume (ball 0 1)`. -/
def e3VolConst : ℝ :=
  3 * (volume : Measure E3).real (Metric.ball (0 : E3) 1)

/-- Definitional expansion of `e3VolConst`. -/
theorem e3VolConst_def :
    e3VolConst = 3 * (volume : Measure E3).real (Metric.ball (0 : E3) 1) := by
  rw [e3VolConst]

/-- The spherical surface area constant `e3VolConst` is strictly positive. -/
theorem e3VolConst_pos : 0 < e3VolConst := by
  rw [e3VolConst_def]
  exact mul_pos (by norm_num) (ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : E3) one_pos).ne' measure_ball_lt_top.ne)

/-- Polar integration formula on `E3` for radial functions vanishing for `r ≥ R`. -/
theorem integral_radial_e3 {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg_zero : ∀ r, R ≤ r → g r = 0) :
    ∫ x : E3, g ‖x‖ ∂volume = e3VolConst * ∫ r in (0 : ℝ)..R, r ^ 2 * g r := by
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := (volume : Measure E3)) g,
    finrank_euclideanSpace_fin]
  simp only [Nat.add_one_sub_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  rw [e3VolConst_def, ← mul_assoc]
  congr 1
  rw [intervalIntegral.integral_of_le hR, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioc]
  congr 1
  ext r
  by_cases hr0 : 0 < r
  · by_cases hrR : r ≤ R
    · simp [hr0, hrR]
    · have hle : R ≤ r := le_of_not_ge hrR
      simp [hr0, hrR, hg_zero r hle]
  · simp [hr0]

/-- Symmetry of coordinate-squared radial integrals on `E3`:
`∫ (x 0)^2 g ‖x‖ = (1/3) ∫ ‖x‖^2 g ‖x‖`. -/
theorem integral_coord0_sq_mul_radial {g : ℝ → ℝ} {R : ℝ}
    (hg_cont : Continuous g) (hg_zero : ∀ r, R ≤ r → g r = 0) :
    ∫ x : E3, (x 0) ^ 2 * g ‖x‖ ∂volume =
      (1 / 3 : ℝ) * ∫ x : E3, ‖x‖ ^ 2 * g ‖x‖ ∂volume := by
  have hint (i : Fin 3) : Integrable (fun x : E3 ↦ (x i) ^ 2 * g ‖x‖) (volume : Measure E3) := by
    refine (((EuclideanSpace.proj i).continuous.pow 2).mul
      (hg_cont.comp continuous_norm)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0 : E3) (max R 0)) fun x hx ↦ ?_)
    have hgt : max R 0 < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    simp only [Pi.mul_apply, Function.comp_apply,
      hg_zero ‖x‖ ((le_max_left R 0).trans_lt hgt).le, mul_zero]
  have heq (i : Fin 3) :
      ∫ x : E3, (x i) ^ 2 * g ‖x‖ ∂volume = ∫ x : E3, (x 0) ^ 2 * g ‖x‖ ∂volume := by
    let L : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) i)
    have hcomp := L.measurePreserving.integral_comp' (f := L.toHomeomorph.toMeasurableEquiv)
      (fun y : E3 ↦ (y i) ^ 2 * g ‖y‖)
    simpa [L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'] using hcomp.symm
  have hsum : ∑ i : Fin 3, ∫ x : E3, (x i) ^ 2 * g ‖x‖ ∂volume =
      ∫ x : E3, ‖x‖ ^ 2 * g ‖x‖ ∂volume := by
    rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h3 : 3 * ∫ x : E3, (x 0) ^ 2 * g ‖x‖ ∂volume = ∫ x : E3, ‖x‖ ^ 2 * g ‖x‖ ∂volume := by
    calc 3 * ∫ x : E3, (x 0) ^ 2 * g ‖x‖ ∂volume
        = ∑ _i : Fin 3, ∫ x : E3, (x 0) ^ 2 * g ‖x‖ ∂volume := by simp
      _ = ∑ i : Fin 3, ∫ x : E3, (x i) ^ 2 * g ‖x‖ ∂volume :=
            Finset.sum_congr rfl fun i _ ↦ (heq i).symm
      _ = ∫ x : E3, ‖x‖ ^ 2 * g ‖x‖ ∂volume := hsum
  linarith

/-- A continuous, nonnegative, compactly supported function on `E3` that is strictly positive at
some point has strictly positive integral. -/
theorem integral_pos_of_continuous_nonneg {f : E3 → ℝ} (hf : Continuous f)
    (hcs : HasCompactSupport f) (hnn : ∀ x, 0 ≤ f x) (hpos : ∃ x, 0 < f x) :
    0 < ∫ x, f x ∂(volume : Measure E3) := by
  rw [integral_pos_iff_support_of_nonneg hnn (hf.integrable_of_hasCompactSupport hcs)]
  obtain ⟨x, hx⟩ := hpos
  exact ((isOpen_lt continuous_const hf).measure_pos volume ⟨x, hx⟩).trans_le
    (measure_mono fun y (hy : 0 < f y) ↦ hy.ne')

end Papers.arxiv_2402_01101

end
