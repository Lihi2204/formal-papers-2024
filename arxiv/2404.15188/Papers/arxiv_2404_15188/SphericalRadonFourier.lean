module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Myroshnychenko, K. Tatarko, V. Yaskin,
   "Answers to questions of Grünbaum and Loewner", arXiv:2404.15188,
   https://arxiv.org/abs/2404.15188, DOI: https://doi.org/10.1016/j.aim.2024.110081. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_15188.SphericalRadonKernel
public import PaperLib.Geometry.Convex.Tomography.SphericalAverage

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PaperLib.MeasureTheory.Integral.SphereSlice
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Koldobsky's Spherical Radon Formula and Self-Adjointness of the Funk Transform

Formalizes two core spherical-tomography identities under standard Lean axioms on
`EuclideanSpace ℝ (Fin n)`:

1. **Koldobsky's spherical Radon / homogeneous Fourier formula**:
   `homogFourier_even_neg_sub_one_eq_pi_mul_funkTransform` proves that for $n \ge 2$ and every
   smooth even function $f$ on $\mathbb{R}^n \setminus \{0\}$ positively homogeneous of degree
   $-n + 1$, $\widehat{f}(\xi) = \pi (F f)(\xi)$ on $\mathbb{S}^{n-1}$.
2. **Self-adjointness of the spherical Funk transform**:
   `funkTransform_selfAdjoint` proves $\int_{\mathbb{S}^{n-1}} (F f)(\xi)\,g(\xi)\,d\sigma(\xi)
   = \int_{\mathbb{S}^{n-1}} f(u)\,(F g)(u)\,d\sigma(u)$ for continuous functions $f, g$ on
   $\mathbb{S}^{n-1}$ ($n \ge 2$).

## Main declarations

- `Papers.«arxiv-2404.15188».homogFourier_even_neg_sub_one_eq_pi_mul_funkTransform`
- `Papers.«arxiv-2404.15188».funkTransform_selfAdjoint`

## Source correspondence

`main.tex`, Section 2 (`Preliminaries`, lines 136–139,
`\eqref{FR}`, eq. (1)) and Section 4 (self-adjointness of the spherical Radon / Funk transform
used in the intersection-body Fourier criterion).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform InnerProductSpace NNReal Pointwise Real
  RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2404_15188

/-! ### Section 1: Sphere-slice averaging and Fourier-side Gaussian limit -/

private lemma integral_toSphere_linearIsometryEquiv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    (e : E₁ ≃ₗᵢ[ℝ] E₂) (g : Metric.sphere (0 : E₂) 1 → ℝ) :
    ∫ u : Metric.sphere (0 : E₁) 1, g (e.unitSphereEquiv u) ∂(volume : Measure E₁).toSphere =
      ∫ v : Metric.sphere (0 : E₂) 1, g v ∂(volume : Measure E₂).toSphere := by
  have hmap : (volume : Measure E₁).toSphere.map e.unitSphereEquiv =
      (volume : Measure E₂).toSphere := by
    rw [show (e.unitSphereEquiv : _ → _) = Subtype.map e (fun x hx ↦ by simpa using hx)
        from funext fun _ ↦ Subtype.ext (by simp),
      e.map_toSphere _, e.measurePreserving.map_eq]
  rw [← hmap]
  have hemb : MeasurableEmbedding e.unitSphereEquiv := by
    rw [show (e.unitSphereEquiv : _ → _) = (e.unitSphereIsometryEquiv.toHomeomorph : _ → _)
        from funext fun _ ↦ Subtype.ext (by simp)]
    exact e.unitSphereIsometryEquiv.toHomeomorph.measurableEmbedding
  exact (hemb.integral_map g).symm

/-- Latitude-slice spherical integral
$H(s) = \int_{\mathbb{S}^m} g(\cos s \cdot \eta, \sin s)\,d\eta$. -/
private def sphereSliceAvg (m : ℕ) (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ) (s : ℝ) : ℝ :=
  ∫ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
    g (MeasureTheory.sphereSlice η s).1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere

private lemma sphereSlice_avg_cont {m : ℕ} {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hg_cont : ContinuousOn g {(0 : EuclideanSpace ℝ (Fin (m + 2)))}ᶜ) :
    Continuous (sphereSliceAvg m g) := by
  have hg_sph_cont :
      Continuous (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦
        g (MeasureTheory.sphereSlice p.1 p.2).1) :=
    (hg_cont.mono (sphere_subset_compl_zero (m + 2))).comp_continuous
      (continuous_subtype_val.comp MeasureTheory.continuous_sphereSlice)
      (fun p ↦ (MeasureTheory.sphereSlice p.1 p.2).2)
  obtain ⟨Mg, hMg_bd⟩ :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1).image_of_continuousOn
      (hg_cont.mono (sphere_subset_compl_zero (m + 2)))).isBounded.subset_closedBall 0
  refine continuous_iff_continuousAt.mpr fun s₀ ↦ continuousAt_of_dominated
    (bound := fun _ ↦ max Mg 0) (Filter.Eventually.of_forall fun s ↦ ?_)
    (Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun η ↦ ?_)
    (integrable_const _) (Filter.Eventually.of_forall fun η ↦ ?_)
  · exact (hg_sph_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · have hmem := hMg_bd ⟨(MeasureTheory.sphereSlice η s).1,
      (MeasureTheory.sphereSlice η s).2, rfl⟩
    exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hmem :
      |g (MeasureTheory.sphereSlice η s).1| ≤ Mg).trans (le_max_left _ _)
  · exact (hg_sph_cont.comp (continuous_const.prodMk continuous_id)).continuousAt

private lemma sphereSlice_avg_zero_eq_funkTransform {m : ℕ}
    (g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ) :
    sphereSliceAvg m g 0 =
      Convex.funkTransform
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ g u.1)
        ⟨EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ), by simp⟩ := by
  let eLast : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    ⟨EuclideanSpace.single (Fin.last (m + 1)) 1, by simp⟩
  let f_lin : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] (ℝ ∙ eLast.1)ᗮ :=
    { toFun := fun v ↦ ⟨(MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm
          (WithLp.toLp 2 (v, 0)),
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
          change ⟪(MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm (WithLp.toLp 2 (v, 0)),
            EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)⟫_ℝ = 0
          rw [EuclideanSpace.inner_single_right]
          simp⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext <| by
        change (MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm
            (WithLp.toLp 2 (v₁ + v₂, 0)) =
          (MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm (WithLp.toLp 2 (v₁, 0)) +
            (MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm (WithLp.toLp 2 (v₂, 0))
        rw [← map_add]; congr 1; apply WithLp.ofLp_injective; ext <;> simp
      map_smul' := fun c v ↦ Subtype.ext <| by
        change (MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm
            (WithLp.toLp 2 (c • v, 0)) =
          c • (MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm (WithLp.toLp 2 (v, 0))
        rw [← map_smul]; congr 1; apply WithLp.ofLp_injective; ext <;> simp }
  have hf_iso : ∀ v, ‖f_lin v‖ = ‖v‖ := fun v ↦ by
    rw [← Submodule.norm_coe]
    change ‖(MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm (WithLp.toLp 2 (v, 0))‖ = ‖v‖
    rw [(MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm.norm_map,
      ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp
  let g_lin : (ℝ ∙ eLast.1)ᗮ → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun w ↦ MeasureTheory.euclideanDropLast (m + 1) w.1
  have hg_left : Function.LeftInverse g_lin f_lin := fun v ↦ by
    change MeasureTheory.euclideanDropLast (m + 1)
      ((MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm (WithLp.toLp 2 (v, 0))) = v
    ext i
    change ((MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm
      (WithLp.toLp 2 (v, 0))) i.castSucc = v i
    rw [MeasureTheory.euclideanSpaceSuccEquiv_symm_apply_castSucc]; rfl
  have hg_right : Function.RightInverse g_lin f_lin := fun w ↦ Subtype.ext <| by
    change (MeasureTheory.euclideanSpaceSuccEquiv (m + 1)).symm
        (WithLp.toLp 2 (MeasureTheory.euclideanDropLast (m + 1) w.1, 0)) = w.1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ by simp) i
    have hw := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
    rw [MeasureTheory.euclideanSpaceSuccEquiv_symm_apply_last]
    simpa [eLast, EuclideanSpace.inner_single_right] using hw.symm
  let eOrth : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] (ℝ ∙ eLast.1)ᗮ :=
    { toLinearEquiv :=
        { toLinearMap := f_lin
          invFun := g_lin
          left_inv := hg_left
          right_inv := hg_right }
      norm_map' := hf_iso }
  have hsph_eq : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      MeasureTheory.sphereSlice η 0 =
        Convex.orthoSphereIncl eLast (eOrth.unitSphereEquiv η) := fun η ↦ by
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [MeasureTheory.sphereSlice_last, eOrth, f_lin]
    · simp [MeasureTheory.sphereSlice_castSucc, eOrth, f_lin]
  rw [Convex.funkTransform_def]
  dsimp only [sphereSliceAvg]
  simp_rw [hsph_eq]
  exact integral_toSphere_linearIsometryEquiv eOrth
    (fun v ↦ g (Convex.orthoSphereIncl eLast v).1)

private lemma integral_Ioi_cos_mul_exp_neg_sq {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ r in Set.Ioi (0 : ℝ), Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) =
      Real.sqrt (Real.pi / 2) * (t⁻¹ * Real.exp (-a ^ 2 / (2 * t ^ 2))) := by
  have hint_whole : Integrable (fun r : ℝ ↦
      Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) := by
    refine (integrable_exp_neg_mul_sq (by positivity : 0 < t ^ 2 / 2)).mono'
      (by fun_prop : Continuous (fun r : ℝ ↦
        Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplit : (∫ r : ℝ, Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) =
      2 * ∫ r in Set.Ioi (0 : ℝ), Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2) := by
    have h0 : (∫ r in Set.Iic (0 : ℝ), Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) =
        ∫ r in Set.Ioi (0 : ℝ), Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2) := by
      have hchg := integral_neg_eq_self (fun r : ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator
          (fun r ↦ Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) r) volume
      have hind_Iic : (fun r : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
            (fun r ↦ Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) (-r)) =ᵐ[volume]
          (Set.Iic (0 : ℝ)).indicator
            (fun r ↦ Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) := by
        have h0_ae : ({(0 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]; exact measure_singleton 0
        filter_upwards [h0_ae] with r (hr0 : r ≠ 0)
        by_cases hr : 0 < r
        · have hnr : ¬ 0 < -r := by linarith
          have hnIic : r ∉ Set.Iic (0 : ℝ) := by simp; linarith
          simp [Set.indicator_of_notMem (show -r ∉ Set.Ioi (0 : ℝ) from hnr),
            Set.indicator_of_notMem hnIic]
        · have hr_neg : r < 0 := lt_of_le_of_ne (not_lt.mp hr) hr0
          have hnr : -r ∈ Set.Ioi (0 : ℝ) := by simp; linarith
          have hIic : r ∈ Set.Iic (0 : ℝ) := by simp; linarith
          simp [Set.indicator_of_mem hnr, Set.indicator_of_mem hIic, neg_mul, Real.cos_neg]
      rw [integral_congr_ae hind_Iic, integral_indicator measurableSet_Iic,
        integral_indicator measurableSet_Ioi] at hchg
      exact hchg
    rw [← integral_add_compl measurableSet_Iic hint_whole, compl_Iic, h0, two_mul]
  have hgauss_1d : (∫ r : ℝ, Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) =
      Real.sqrt (2 * Real.pi) * (t⁻¹ * Real.exp (-a ^ 2 / (2 * t ^ 2))) := by
    have hg := fourierIntegral_gaussian
      (b := ((t ^ 2 / 2 : ℝ) : ℂ)) (by simp only [Complex.ofReal_re]; positivity) (a : ℂ)
    have hre1 : (∫ r : ℝ, Complex.exp (Complex.I * (a : ℂ) * (r : ℂ)) *
        Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2)).re =
        ∫ r : ℝ, Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2) := by
      have hint_c : Integrable (fun r : ℝ ↦
          Complex.exp (Complex.I * (a : ℂ) * (r : ℂ)) *
            Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2)) := by
        refine (integrable_exp_neg_mul_sq (by positivity : 0 < t ^ 2 / 2)).mono'
          (by fun_prop : Continuous (fun r : ℝ ↦
            Complex.exp (Complex.I * (a : ℂ) * (r : ℂ)) *
              Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun r ↦ ?_)
        rw [norm_mul, show Complex.I * (a : ℂ) * (r : ℂ) = ((a * r : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul,
          show -((t ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2 = ((-(t ^ 2 / 2) * r ^ 2 : ℝ) : ℂ) by
            push_cast; ring,
          Complex.norm_exp_ofReal]
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      change Complex.reCLM (Complex.exp (Complex.I * (a : ℂ) * (r : ℂ)) *
        Complex.exp (-((t ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2)) = _
      rw [Complex.reCLM_apply, show Complex.I * (a : ℂ) * (r : ℂ) =
          ((r * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -((t ^ 2 / 2 : ℝ) : ℂ) * (r : ℂ) ^ 2 = ((-(t ^ 2 / 2) * r ^ 2 : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hre2 : ((Real.pi / ((t ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(a : ℂ) ^ 2 / (4 * ((t ^ 2 / 2 : ℝ) : ℂ)))).re =
        Real.sqrt (2 * Real.pi) * (t⁻¹ * Real.exp (-a ^ 2 / (2 * t ^ 2))) := by
      have h1 : (Real.pi / ((t ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
          ((Real.sqrt (2 * Real.pi) * t⁻¹ : ℝ) : ℂ) := by
        have hpos_arg : (0 : ℝ) < 2 * Real.pi / t ^ 2 := by positivity
        rw [show (Real.pi / ((t ^ 2 / 2 : ℝ) : ℂ)) = ((2 * Real.pi / t ^ 2 : ℝ) : ℂ) by
            push_cast; field_simp,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow hpos_arg.le]
        congr 1
        rw [Real.div_rpow (by positivity) (sq_nonneg t), ← Real.rpow_natCast t 2,
          ← Real.rpow_mul ht.le, show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
          div_eq_mul_inv, Real.sqrt_eq_rpow]
      have h2 : Complex.exp (-(a : ℂ) ^ 2 / (4 * ((t ^ 2 / 2 : ℝ) : ℂ))) =
          ((Real.exp (-a ^ 2 / (2 * t ^ 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
    rw [← hre1, hg, hre2]
  have hconst_half : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
    rw [Real.sqrt_div Real.pi_pos.le,
      show 2 * Real.pi = 4 * (Real.pi / 2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
      mul_div_cancel_left₀ _ two_ne_zero,
      Real.sqrt_div Real.pi_pos.le]
  calc ∫ r in Set.Ioi (0 : ℝ), Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)
      = (∫ r : ℝ, Real.cos (r * a) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) / 2 := by
        linarith [hsplit]
    _ = (Real.sqrt (2 * Real.pi) / 2) * (t⁻¹ * Real.exp (-a ^ 2 / (2 * t ^ 2))) := by
        rw [hgauss_1d]; ring
    _ = Real.sqrt (Real.pi / 2) * (t⁻¹ * Real.exp (-a ^ 2 / (2 * t ^ 2))) := by
        rw [hconst_half]

private lemma rhs_eval_poleGaussian {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hg_cont : ContinuousOn g {(0 : EuclideanSpace ℝ (Fin (m + 2)))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-((m + 2 : ℕ) : ℝ) + 1) * g x)
    {t : ℝ} (ht : 0 < t) :
    (∫ x : EuclideanSpace ℝ (Fin (m + 2)),
        angularFourierSchwartz (poleGaussianSchwartz m t) x * (g x : ℂ)).re =
      Real.sqrt (Real.pi / 2) * ∫ s in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) *
          sphereSliceAvg m g s := by
  let d : ℕ := m + 2
  let k : ℝ := (m + 1 : ℕ)
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)
  have hk_pos : 0 < k := by positivity
  have hk_lt : k < (d : ℝ) := by dsimp [k, d]; push_cast; linarith
  have hk_eq : -k = -(d : ℝ) + 1 := by dsimp [k, d]; push_cast; ring
  have hg_hom' : ∀ s : ℝ, 0 < s → ∀ x ≠ 0, g (s • x) = s ^ (-k) * g x := fun s hs x hx ↦ by
    rw [hg_hom s hs x hx, hk_eq]
  have hΦ_cont : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦ g u.1) :=
    (hg_cont.mono (sphere_subset_compl_zero d)).comp_continuous continuous_subtype_val (fun u ↦ u.2)
  have hint_base := integrable_schwartz_mul_homog hk_pos hk_lt hg_cont hg_hom'
    (angularFourierSchwartz (poleGaussianSchwartz m t))
  have hpt_re : ∀ x : EuclideanSpace ℝ (Fin d),
      Complex.reCLM (angularFourierSchwartz (poleGaussianSchwartz m t) x * (g x : ℂ)) =
        Real.cos ⟪x, e⟫_ℝ * Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) * g x := fun x ↦ by
    rw [Complex.reCLM_apply, angularFourierSchwartz_poleGaussianSchwartz ht x,
      show EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ) = e from rfl,
      show -Complex.I * (⟪x, e⟫_ℝ : ℂ) = ((-⟪x, e⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, mul_zero, Real.cos_neg]
  have hre_rhs : (∫ x : EuclideanSpace ℝ (Fin d),
      angularFourierSchwartz (poleGaussianSchwartz m t) x * (g x : ℂ)).re =
      ∫ x : EuclideanSpace ℝ (Fin d),
        Real.cos ⟪x, e⟫_ℝ * Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) * g x := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_base]
    exact integral_congr_ae (Filter.Eventually.of_forall hpt_re)
  have hint_real : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.cos ⟪x, e⟫_ℝ * Real.exp (-(t ^ 2 / 2) * ‖x‖ ^ 2) * g x) :=
    (Complex.reCLM.integrable_comp hint_base).congr (Filter.Eventually.of_forall hpt_re)
  have hNontriv : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [d])
  rw [hre_rhs, TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint_real,
    finrank_euclideanSpace_fin]
  have hray : ∀ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) •
        (Real.cos ⟪r • θ.1, e⟫_ℝ * Real.exp (-(t ^ 2 / 2) * ‖r • θ.1‖ ^ 2) * g (r • θ.1))) =
      g θ.1 * (Real.sqrt (Real.pi / 2) *
        (t⁻¹ * Real.exp (-(⟪θ.1, e⟫_ℝ) ^ 2 / (2 * t ^ 2)))) := fun θ ↦ by
    have hθ_ne : θ.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere θ; simp [h0] at h1
    have hcongr_r : (∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) •
          (Real.cos ⟪r • θ.1, e⟫_ℝ * Real.exp (-(t ^ 2 / 2) * ‖r • θ.1‖ ^ 2) * g (r • θ.1))) =
        g θ.1 * ∫ r in Set.Ioi (0 : ℝ),
          Real.cos (r * ⟪θ.1, e⟫_ℝ) * Real.exp (-(t ^ 2 / 2) * r ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      have hg_r := hg_hom r hr θ.1 hθ_ne
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        have : 1 ≤ d := by dsimp [d]; omega
        rw [Nat.cast_sub this, Nat.cast_one]
      have hpow1 : r ^ (d - 1) * r ^ (-(d : ℝ) + 1) = 1 := by
        rw [← Real.rpow_natCast r (d - 1), hd1, ← Real.rpow_add hr,
          show (d : ℝ) - 1 + (-(d : ℝ) + 1) = 0 by ring, Real.rpow_zero]
      rw [smul_eq_mul, real_inner_smul_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg hr.le, hg_r]
      calc r ^ (d - 1) * (Real.cos (r * ⟪θ.1, e⟫_ℝ) *
            Real.exp (-(t ^ 2 / 2) * r ^ 2) * (r ^ (-(d : ℝ) + 1) * g θ.1))
          = g θ.1 * ((r ^ (d - 1) * r ^ (-(d : ℝ) + 1)) *
              (Real.cos (r * ⟪θ.1, e⟫_ℝ) * Real.exp (-(t ^ 2 / 2) * r ^ 2))) := by ring
        _ = g θ.1 * (Real.cos (r * ⟪θ.1, e⟫_ℝ) * Real.exp (-(t ^ 2 / 2) * r ^ 2)) := by
            rw [hpow1, one_mul]
    rw [hcongr_r, integral_Ioi_cos_mul_exp_neg_sq ht ⟪θ.1, e⟫_ℝ]
  simp_rw [hray]
  have hsph_cont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      g θ.1 * (Real.sqrt (Real.pi / 2) *
        (t⁻¹ * Real.exp (-(⟪θ.1, e⟫_ℝ) ^ 2 / (2 * t ^ 2))))) := by
    refine hΦ_cont.mul (continuous_const.mul (continuous_const.mul ?_))
    exact Real.continuous_exp.comp
      (((continuous_subtype_val.inner continuous_const).pow 2).neg.div_const _)
  rw [MeasureTheory.integral_toSphere_fin_succ_of_continuous m hsph_cont,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hinner_slice : ∀ η : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      ⟪(MeasureTheory.sphereSlice η s).1, e⟫_ℝ = Real.sin s := fun η ↦ by
    change ⟪(MeasureTheory.sphereSlice η s).1,
      EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ)⟫_ℝ = Real.sin s
    rw [EuclideanSpace.inner_single_right]
    simp [MeasureTheory.sphereSlice_last]
  simp_rw [hinner_slice, smul_eq_mul, integral_mul_const]
  dsimp only [sphereSliceAvg]
  ring

private lemma tendsto_rhs_outer (m : ℕ) {H : ℝ → ℝ} (hH_cont : Continuous H)
    {a b : ℝ} (hab : a ≤ b) (ha : -Real.pi / 2 ≤ a) (hb : b ≤ Real.pi / 2)
    (hsin_ge : ∀ s ∈ Set.Icc a b, (1 / 2 : ℝ) ≤ (Real.sin s) ^ 2) :
    Tendsto (fun t : ℝ ↦
        ∫ s in a..b, Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := -Real.pi / 2)
    (b := Real.pi / 2)).exists_bound_of_continuousOn hH_cont.continuousOn
  have hMH_nn : 0 ≤ MH := (norm_nonneg (H 0)).trans
    (hMH 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hlim_exp : Tendsto (fun t : ℝ ↦
      (b - a) * MH * (t⁻¹ * Real.exp (-(4 * t ^ 2)⁻¹))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have ht_inv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[>] (0 : ℝ)) atTop := tendsto_inv_nhdsGT_zero
    have hlim_u : Tendsto (fun u : ℝ ↦ u * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_const_nhds.pos_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4) tendsto_id)
      have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-(1 / 4 : ℝ) * u)) atTop (𝓝 0) := by
        simpa [mul_zero] using (h0.const_mul 4).congr fun u ↦ by
          dsimp
          rw [pow_one, show -(1 / 4 * u) = -(1 / 4 : ℝ) * u by ring]
          ring_nf
      have h2 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-(1 / 4 : ℝ) * u ^ 2)) atTop (𝓝 0) :=
        h1.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity)
        (by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
          exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le)
    have hcomp := (hlim_u.comp ht_inv).const_mul ((b - a) * MH)
    simpa [mul_zero, div_eq_mul_inv, inv_pow, mul_comm (4 : ℝ)⁻¹] using hcomp
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_) hlim_exp
  calc ‖∫ s in a..b,
          Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s‖
      ≤ ∫ s in a..b,
          ‖Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ _ in a..b, MH * (t⁻¹ * Real.exp (-(4 * t ^ 2)⁻¹)) := by
        refine intervalIntegral.integral_mono_on hab
          ((Continuous.norm (by fun_prop : Continuous fun s ↦
            Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) *
              H s)).intervalIntegrable _ _)
          intervalIntegrable_const fun s hs ↦ ?_
        have hcos : |Real.cos s ^ m| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one s)
        have hsin : (1 / 2 : ℝ) ≤ (Real.sin s) ^ 2 := hsin_ge s hs
        have hexp_bd : Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2)) ≤
            Real.exp (-(4 * t ^ 2)⁻¹) := by
          refine Real.exp_le_exp.mpr ?_
          rw [neg_div, neg_le_neg_iff, inv_eq_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos ht]
        have hHs : |H s| ≤ MH := by
          simpa [Real.norm_eq_abs] using hMH s ⟨ha.trans hs.1, hs.2.trans hb⟩
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (mul_pos (inv_pos.mpr ht) (Real.exp_pos _))]
        calc |Real.cos s ^ m| * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * |H s|
            ≤ 1 * (t⁻¹ * Real.exp (-(4 * t ^ 2)⁻¹)) * MH :=
              mul_le_mul (mul_le_mul hcos
                  (mul_le_mul_of_nonneg_left hexp_bd (inv_pos.mpr ht).le)
                (by positivity) zero_le_one) hHs (abs_nonneg _) (by positivity)
          _ = MH * (t⁻¹ * Real.exp (-(4 * t ^ 2)⁻¹)) := by ring
    _ = (b - a) * MH * (t⁻¹ * Real.exp (-(4 * t ^ 2)⁻¹)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma tendsto_rhs_inner (m : ℕ) {H : ℝ → ℝ} (hH_cont : Continuous H) :
    Tendsto (fun t : ℝ ↦
        ∫ s in (-Real.pi / 4)..(Real.pi / 4),
          Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (2 * Real.pi) * H 0)) := by
  let b_lim : ℝ := Real.sin (Real.pi / 4)
  have hb_pos : 0 < b_lim := by
    rw [show b_lim = Real.sqrt 2 / 2 by exact Real.sin_pi_div_four]; positivity
  let K_mid : ℝ → ℝ := fun w ↦ Real.sqrt (1 - w ^ 2) ^ m / Real.sqrt (1 - w ^ 2) *
    H (Real.arcsin w)
  have hK_contOn : ∀ {t : ℝ}, 0 < t →
      ContinuousOn (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2) * K_mid (t * u))
        (Set.Icc (-b_lim / t) (b_lim / t)) := fun {t} ht ↦ by
    refine (Continuous.continuousOn (by fun_prop)).mul ?_
    refine (ContinuousOn.div ?_ ?_ fun u hu ↦ ?_).mul ?_
    · exact (((continuous_const.sub
        ((continuous_const.mul continuous_id).pow 2)).sqrt).pow m).continuousOn
    · exact ((continuous_const.sub
        ((continuous_const.mul continuous_id).pow 2)).sqrt).continuousOn
    · rw [Set.mem_Icc] at hu
      have htu_ge : -b_lim ≤ t * u := by
        have h1 := mul_le_mul_of_nonneg_left hu.1 ht.le
        rwa [mul_div_cancel₀ _ ht.ne'] at h1
      have htu_le : t * u ≤ b_lim := by
        have h1 := mul_le_mul_of_nonneg_left hu.2 ht.le
        rwa [mul_div_cancel₀ _ ht.ne'] at h1
      have htu_sq : (t * u) ^ 2 ≤ b_lim ^ 2 := by nlinarith
      have hb2 : b_lim ^ 2 = 1 / 2 := by
        rw [show b_lim = Real.sqrt 2 / 2 by exact Real.sin_pi_div_four,
          div_pow, Real.sq_sqrt zero_le_two]; norm_num
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
    · exact hH_cont.continuousOn.comp
        (Real.continuous_arcsin.comp (continuous_const.mul continuous_id)).continuousOn
        fun _ _ ↦ Set.mem_univ _
  have hchg_t : ∀ {t : ℝ}, 0 < t →
      (∫ s in (-Real.pi / 4)..(Real.pi / 4),
        Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s) =
      ∫ u in (-b_lim / t)..(b_lim / t), Real.exp (-u ^ 2 / 2) * K_mid (t * u) := fun {t} ht ↦ by
    let φ : ℝ → ℝ := fun s ↦ t⁻¹ * Real.sin s
    have hderiv : ∀ s ∈ Set.uIcc (-Real.pi / 4) (Real.pi / 4),
        HasDerivAt φ (t⁻¹ * Real.cos s) s := fun s _ ↦ (Real.hasDerivAt_sin s).const_mul t⁻¹
    have hcont_deriv : ContinuousOn (fun s ↦ t⁻¹ * Real.cos s)
        (Set.uIcc (-Real.pi / 4) (Real.pi / 4)) := by fun_prop
    have himg : φ '' Set.uIcc (-Real.pi / 4) (Real.pi / 4) ⊆
        Set.Icc (-b_lim / t) (b_lim / t) := by
      rintro _ ⟨s, hs, rfl⟩
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hs
      have hsin_le : Real.sin s ≤ b_lim :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hs.1])
          (by linarith [Real.pi_pos]) hs.2
      have hsin_ge : -b_lim ≤ Real.sin s := by
        have h1 : Real.sin (-(Real.pi / 4)) ≤ Real.sin s :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos, hs.2]) (by linarith [hs.1])
        rw [Real.sin_neg] at h1; exact h1
      rw [Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · dsimp [φ]; rw [div_eq_mul_inv, mul_comm (-b_lim) _]
        exact mul_le_mul_of_nonneg_left hsin_ge (inv_pos.mpr ht).le
      · dsimp [φ]; rw [div_eq_mul_inv, mul_comm b_lim _]
        exact mul_le_mul_of_nonneg_left hsin_le (inv_pos.mpr ht).le
    have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_deriv
      ((hK_contOn ht).mono himg)
    have hφ_neg : φ (-Real.pi / 4) = -b_lim / t := by
      dsimp [φ, b_lim]; rw [neg_div, Real.sin_neg]; ring
    have hφ_pos : φ (Real.pi / 4) = b_lim / t := by dsimp [φ, b_lim]; ring
    rw [hφ_neg, hφ_pos] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hs
    have hcos_pos : 0 < Real.cos s :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hs.1], by linarith [Real.pi_pos, hs.2]⟩
    have htsin : t * φ s = Real.sin s := by dsimp [φ]; rw [mul_inv_cancel_left₀ ht.ne']
    have hsqrt_cos : Real.sqrt (1 - (Real.sin s) ^ 2) = Real.cos s := by
      rw [← Real.cos_sq' s, Real.sqrt_sq hcos_pos.le]
    have harcsin : Real.arcsin (Real.sin s) = s :=
      Real.arcsin_sin (by linarith [Real.pi_pos, hs.1]) (by linarith [Real.pi_pos, hs.2])
    have hpow_simp : Real.cos s ^ m / Real.cos s * Real.cos s = Real.cos s ^ m :=
      div_mul_cancel₀ _ hcos_pos.ne'
    have hexp_eq : -(φ s) ^ 2 / 2 = -(Real.sin s) ^ 2 / (2 * t ^ 2) := by dsimp [φ]; ring
    dsimp only [Function.comp_apply, K_mid]
    rw [htsin, hsqrt_cos, harcsin, hexp_eq]
    calc Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s
        = Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2)) * (t⁻¹ * (Real.cos s ^ m * H s)) := by ring
      _ = Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2)) *
            (t⁻¹ * ((Real.cos s ^ m / Real.cos s * Real.cos s) * H s)) := by rw [hpow_simp]
      _ = Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2)) *
            (Real.cos s ^ m / Real.cos s * H s) * (t⁻¹ * Real.cos s) := by ring
  obtain ⟨MH, hMH⟩ := (isCompact_Icc (a := -Real.pi / 2)
    (b := Real.pi / 2)).exists_bound_of_continuousOn hH_cont.continuousOn
  have hMH_nn : 0 ≤ MH := (norm_nonneg (H 0)).trans
    (hMH 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hK_bd : ∀ w ∈ Set.Icc (-b_lim) b_lim, |K_mid w| ≤ Real.sqrt 2 * MH := by
    intro w hw
    have hw_sq : w ^ 2 ≤ b_lim ^ 2 := by nlinarith [hw.1, hw.2]
    have h1w : 1 / 2 ≤ 1 - w ^ 2 := by
      have hb2 : b_lim ^ 2 = 1 / 2 := by
        rw [show b_lim = Real.sqrt 2 / 2 by exact Real.sin_pi_div_four,
          div_pow, Real.sq_sqrt zero_le_two]; norm_num
      linarith
    have h1w_le1 : 1 - w ^ 2 ≤ 1 := by nlinarith [sq_nonneg w]
    have hsqrt_ge : 1 / Real.sqrt 2 ≤ Real.sqrt (1 - w ^ 2) := by
      rw [show 1 / Real.sqrt 2 = Real.sqrt (1 / 2) by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]]
      exact Real.sqrt_le_sqrt h1w
    have hsqrt_le1 : Real.sqrt (1 - w ^ 2) ≤ 1 := by simpa using Real.sqrt_le_sqrt h1w_le1
    have hcos_ratio : |Real.sqrt (1 - w ^ 2) ^ m / Real.sqrt (1 - w ^ 2)| ≤ Real.sqrt 2 := by
      have hpos : 0 < Real.sqrt (1 - w ^ 2) := Real.sqrt_pos.mpr (by linarith)
      rw [abs_of_pos (div_pos (pow_pos hpos m) hpos)]
      calc Real.sqrt (1 - w ^ 2) ^ m / Real.sqrt (1 - w ^ 2)
          ≤ 1 / Real.sqrt (1 - w ^ 2) :=
            div_le_div_of_nonneg_right (pow_le_one₀ hpos.le hsqrt_le1) hpos.le
        _ ≤ 1 / (1 / Real.sqrt 2) := one_div_le_one_div_of_le (by positivity) hsqrt_ge
        _ = Real.sqrt 2 := one_div_one_div _
    have harcsin_mem : Real.arcsin w ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) :=
      ⟨by linarith [Real.neg_pi_div_two_le_arcsin w], Real.arcsin_le_pi_div_two w⟩
    have hHw : |H (Real.arcsin w)| ≤ MH := by simpa [Real.norm_eq_abs] using hMH _ harcsin_mem
    dsimp only [K_mid]
    rw [abs_mul]
    exact mul_le_mul hcos_ratio hHw (abs_nonneg _) (Real.sqrt_nonneg 2)
  have hdom_int : Integrable (fun u : ℝ ↦ Real.sqrt 2 * MH * Real.exp (-u ^ 2 / 2)) := by
    have h := (integrable_exp_neg_mul_sq (by positivity : 0 < (1 / 2 : ℝ))).const_mul
      (Real.sqrt 2 * MH)
    refine h.congr (Filter.Eventually.of_forall fun u ↦ ?_)
    ring_nf
  have hK_cont_zero : ContinuousAt K_mid 0 := by
    have h1 : ContinuousAt (fun w : ℝ ↦ Real.sqrt (1 - w ^ 2)) 0 :=
      ((continuous_const.sub (continuous_pow 2)).sqrt).continuousAt
    refine ContinuousAt.mul (ContinuousAt.div (h1.pow m) h1 (by simp))
      (hH_cont.continuousAt.comp Real.continuous_arcsin.continuousAt)
  have hK_zero : K_mid 0 = H 0 := by simp [K_mid]
  have h_dct : Tendsto (fun t : ℝ ↦ ∫ u : ℝ,
      Set.indicator (Set.Ioc (-b_lim / t) (b_lim / t))
        (fun u ↦ Real.exp (-u ^ 2 / 2) * K_mid (t * u)) u) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : ℝ, Real.exp (-u ^ 2 / 2) * H 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ Real.sqrt 2 * MH * Real.exp (-u ^ 2 / 2)) ?_ ?_ hdom_int ?_
    · refine eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ ?_
      have hint_Ioc : IntegrableOn (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2) * K_mid (t * u))
          (Set.Ioc (-b_lim / t) (b_lim / t)) :=
        ((hK_contOn ht).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      exact (hint_Ioc.integrable_indicator measurableSet_Ioc).aestronglyMeasurable
    · refine eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
          Filter.Eventually.of_forall fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioc (-b_lim / t) (b_lim / t)
      · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have htu_mem : t * u ∈ Set.Icc (-b_lim) b_lim :=
          ⟨by linarith [(div_lt_iff₀' ht).mp hu.1], by linarith [(le_div_iff₀' ht).mp hu.2]⟩
        calc Real.exp (-u ^ 2 / 2) * |K_mid (t * u)|
            ≤ Real.exp (-u ^ 2 / 2) * (Real.sqrt 2 * MH) :=
              mul_le_mul_of_nonneg_left (hK_bd (t * u) htu_mem) (Real.exp_pos _).le
          _ = Real.sqrt 2 * MH * Real.exp (-u ^ 2 / 2) := by ring
      · rw [Set.indicator_of_notMem hu, norm_zero]
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hMH_nn) (Real.exp_pos _).le
    · refine Filter.Eventually.of_forall fun u ↦ ?_
      have h_tu : Tendsto (fun t : ℝ ↦ t * u) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        (continuousWithinAt_id.mul continuousWithinAt_const).tendsto.trans (by simp)
      have h_K : Tendsto (fun t : ℝ ↦ Real.exp (-u ^ 2 / 2) * K_mid (t * u))
          (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-u ^ 2 / 2) * H 0)) :=
        (tendsto_const_nhds.mul (hK_cont_zero.tendsto.comp h_tu)).trans (by rw [hK_zero])
      have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), u ∈ Set.Ioc (-b_lim / t) (b_lim / t) := by
        have ht_top : Tendsto (fun t : ℝ ↦ b_lim / t) (𝓝[>] (0 : ℝ)) atTop :=
          tendsto_const_nhds.pos_mul_atTop hb_pos tendsto_inv_nhdsGT_zero
        have ht_bot : Tendsto (fun t : ℝ ↦ -b_lim / t) (𝓝[>] (0 : ℝ)) atBot := by
          simpa [neg_div] using tendsto_neg_atBot_iff.mpr ht_top
        filter_upwards [ht_bot.eventually_lt_atBot u, ht_top.eventually_gt_atTop u] with t h1 h2
        exact ⟨h1, h2.le⟩
      refine h_K.congr' ?_
      filter_upwards [hev_mem] with t ht_mem
      rw [Set.indicator_of_mem ht_mem]
  have h_int_eq : (∫ u : ℝ, Real.exp (-u ^ 2 / 2) * H 0) = Real.sqrt (2 * Real.pi) * H 0 := by
    rw [integral_mul_const]
    have hg := integral_gaussian (1 / 2 : ℝ)
    rw [show (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) = fun x ↦ Real.exp (-x ^ 2 / 2) by
        ext x; ring_nf,
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring] at hg
    rw [hg]
  rw [h_int_eq] at h_dct
  refine h_dct.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  have hle_b : -b_lim / t ≤ b_lim / t :=
    div_le_div_of_nonneg_right (neg_le_self hb_pos.le) ht.le
  rw [hchg_t ht, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hle_b]

private lemma tendsto_rhs_poleGaussian {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 2)) → ℝ}
    (hg_cont : ContinuousOn g {(0 : EuclideanSpace ℝ (Fin (m + 2)))}ᶜ)
    (hg_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ (-((m + 2 : ℕ) : ℝ) + 1) * g x) :
    Tendsto (fun t : ℝ ↦
        (∫ x : EuclideanSpace ℝ (Fin (m + 2)),
          angularFourierSchwartz (poleGaussianSchwartz m t) x * (g x : ℂ)).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * Convex.funkTransform
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ g u.1)
        ⟨EuclideanSpace.single (Fin.last (m + 1)) (1 : ℝ), by simp⟩)) := by
  let H : ℝ → ℝ := sphereSliceAvg m g
  have hH_cont : Continuous H := sphereSlice_avg_cont hg_cont
  have houter1 : Tendsto (fun t : ℝ ↦
      ∫ s in (-Real.pi / 2)..(-Real.pi / 4),
        Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_rhs_outer m hH_cont (by linarith [Real.pi_pos]) le_rfl
      (by linarith [Real.pi_pos]) fun s hs ↦ ?_
    have hs_neg : Real.sin s ≤ -Real.sin (Real.pi / 4) := by
      have h1 : Real.sin s ≤ Real.sin (-(Real.pi / 4)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hs.1])
          (by linarith [Real.pi_pos]) (by linarith [hs.2])
      rwa [Real.sin_neg] at h1
    have hs_le : Real.sin s ≤ -(Real.sqrt 2 / 2) := by linarith [Real.sin_pi_div_four]
    have hnonpos1 : Real.sin s + Real.sqrt 2 / 2 ≤ 0 := by linarith
    have hnonpos2 : Real.sin s - Real.sqrt 2 / 2 ≤ 0 := by linarith [Real.sqrt_nonneg 2]
    have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.sin s) ^ 2 := by nlinarith
    calc (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
      _ ≤ (Real.sin s) ^ 2 := hsq
  have houter2 : Tendsto (fun t : ℝ ↦
      ∫ s in (Real.pi / 4)..(Real.pi / 2),
        Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_rhs_outer m hH_cont (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) le_rfl fun s hs ↦ ?_
    have hs_pos : Real.sin (Real.pi / 4) ≤ Real.sin s :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, hs.1]) hs.2 hs.1
    have hs_ge : Real.sqrt 2 / 2 ≤ Real.sin s := by linarith [Real.sin_pi_div_four]
    have hpos1 : 0 ≤ Real.sin s + Real.sqrt 2 / 2 := by linarith [Real.sqrt_nonneg 2]
    have hpos2 : 0 ≤ Real.sin s - Real.sqrt 2 / 2 := by linarith
    have hsq : (Real.sqrt 2 / 2) ^ 2 ≤ (Real.sin s) ^ 2 := by nlinarith
    calc (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt zero_le_two]; norm_num
      _ ≤ (Real.sin s) ^ 2 := hsq
  have hinner := tendsto_rhs_inner m hH_cont
  have hsplit_all : Tendsto (fun t : ℝ ↦
      ∫ s in (-Real.pi / 2)..(Real.pi / 2),
        Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (2 * Real.pi) * H 0)) := by
    have htot := (houter1.add hinner).add houter2
    simp only [zero_add, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (_ : 0 < t)
    have hc : Continuous (fun s ↦
        Real.cos s ^ m * (t⁻¹ * Real.exp (-(Real.sin s) ^ 2 / (2 * t ^ 2))) * H s) := by
      fun_prop
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hconst_prod : Real.sqrt (Real.pi / 2) * (Real.sqrt (2 * Real.pi) * H 0) =
      Real.pi * H 0 := by
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
      show Real.pi / 2 * (2 * Real.pi) = Real.pi ^ 2 by ring,
      Real.sqrt_sq Real.pi_pos.le]
  have hfin := hsplit_all.const_mul (Real.sqrt (Real.pi / 2))
  rw [hconst_prod] at hfin
  change Tendsto _ (𝓝[>] 0) (𝓝 (Real.pi * sphereSliceAvg m g 0)) at hfin
  rw [sphereSlice_avg_zero_eq_funkTransform g] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  exact (rhs_eval_poleGaussian hg_cont hg_hom ht).symm

/-! ### Section 2: Koldobsky's spherical Radon / homogeneous Fourier formula -/

/-- **Koldobsky's spherical Radon / homogeneous Fourier formula**:
for $n \ge 2$ and every smooth even function $f$ on $\mathbb{R}^n \setminus \{0\}$ positively
homogeneous of degree $-n + 1$,
$\widehat{f}(\xi) = \pi \int_{\mathbb{S}^{n-1} \cap \xi^\perp} f(x)\,dx = \pi (F f)(\xi)$
for all unit vectors $\xi \in \mathbb{S}^{n-1}$. -/
theorem homogFourier_even_neg_sub_one_eq_pi_mul_funkTransform {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_smooth : ContDiffOn ℝ (⊤ : ℕ∞) f {(0 : EuclideanSpace ℝ (Fin n))}ᶜ)
    (hf_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, f (t • x) = t ^ (-(n : ℝ) + 1) * f x)
    (hf_even : ∀ x, f (-x) = f x)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    homogFourier f ξ.1 = Real.pi *
      Convex.funkTransform
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f u.1) ξ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  let eLast : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 :=
    ⟨EuclideanSpace.single (Fin.last (m + 1)) 1, by simp⟩
  obtain ⟨T, hTe⟩ := Convex.exists_linearIsometryEquiv_apply_eq
    (u := (eLast : EuclideanSpace ℝ (Fin (m + 2)))) (v := ξ.1)
    (by rw [norm_eq_of_mem_sphere eLast, norm_eq_of_mem_sphere ξ])
  have hfT_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ f (T x))
      {(0 : EuclideanSpace ℝ (Fin (m + 2)))}ᶜ :=
    hf_smooth.comp T.contDiff.contDiffOn fun x hx ↦ by
      simp only [Set.mem_compl_singleton_iff] at hx ⊢
      exact fun h0 ↦ hx (T.injective (by simpa using h0))
  have hfT_hom : ∀ t : ℝ, 0 < t → ∀ x ≠ (0 : EuclideanSpace ℝ (Fin (m + 2))),
      f (T (t • x)) = t ^ (-((m + 2 : ℕ) : ℝ) + 1) * f (T x) := fun t ht x hx ↦ by
    rw [T.map_smul]
    exact hf_hom t ht (T x) fun h0 ↦ hx (T.injective (by simpa using h0))
  have hfT_even : ∀ x, f (T (-x)) = f (T x) := fun x ↦ by rw [map_neg, hf_even]
  have hF_rot : homogFourier (fun x ↦ f (T x)) eLast.1 = homogFourier f ξ.1 := by
    have hα : -((m + 2 : ℕ) : ℝ) < -((m + 2 : ℕ) : ℝ) + 1 := by linarith
    rw [homogFourier_comp_linearIsometryEquiv hα hf_smooth hf_hom T eLast.1, hTe]
  have hR_rot : Convex.funkTransform
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ f (T u.1)) eLast =
      Convex.funkTransform
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ f u.1) ξ := by
    have h := Convex.funkTransform_comp_linearIsometryEquiv T
      (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ f u.1) eLast
    have hTe' : T.unitSphereEquiv eLast = ξ := Subtype.ext (by simpa using hTe)
    rw [hTe'] at h
    refine Eq.trans ?_ h
    simp [Convex.funkTransform_def, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  rw [← hF_rot, ← hR_rot]
  have hLHS_lim := tendsto_poleGaussianSchwartz_homogFourier hfT_smooth hfT_hom
  have hRHS_lim := tendsto_rhs_poleGaussian hfT_smooth.continuousOn hfT_hom
  have hRHS_lim' : Tendsto (fun t : ℝ ↦
      (∫ y : EuclideanSpace ℝ (Fin (m + 2)),
        poleGaussianSchwartz m t y * (homogFourier (fun x ↦ f (T x)) y : ℂ)).re)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.pi * Convex.funkTransform
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ f (T u.1)) eLast)) := by
    refine hRHS_lim.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t _
    exact (pairing_poleGaussianSchwartz_eq hfT_smooth hfT_hom hfT_even t).symm
  exact tendsto_nhds_unique hLHS_lim hRHS_lim'

/-! ### Section 3: Self-adjointness of the spherical Funk transform -/

private lemma isMulRightInvariant_orthogonalGroupMeasure (k : ℕ) :
    (TauCeti.orthogonalGroupMeasure k).IsMulRightInvariant := ⟨fun h ↦ by
  set μ := TauCeti.orthogonalGroupMeasure k
  set ν := μ.map (· * h)
  have : ν.IsMulLeftInvariant := ⟨fun g ↦ by
    dsimp only [ν]
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      show (g * ·) ∘ (· * h) = (· * h) ∘ (g * ·) by ext x; simp [mul_assoc],
      ← Measure.map_map (by fun_prop) (by fun_prop), map_mul_left_eq_self]⟩
  have hsmul := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hEq : μ Set.univ = (Measure.haarScalarFactor ν μ : ℝ≥0∞) * μ Set.univ := by
    have h1 := congrArg (fun m : Measure _ ↦ m Set.univ) hsmul
    rw [Measure.map_apply (by fun_prop : Measurable (· * h)) .univ, preimage_univ, smul_apply,
      ENNReal.smul_def, smul_eq_mul] at h1
    exact h1
  have hfac : Measure.haarScalarFactor ν μ = 1 := ENNReal.coe_eq_one.mp <|
    (ENNReal.mul_left_inj (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
      (measure_ne_top μ Set.univ)).mp (by rw [one_mul]; exact hEq.symm)
  rw [hsmul, hfac, one_smul]⟩

private def lastUnitPole (m : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩

private def embedCastSuccOrth (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] (ℝ ∙ (lastUnitPole m : EuclideanSpace ℝ (Fin (m + 1))))ᗮ where
  toFun v := ⟨(EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm (Fin.snoc (fun i ↦ v i) 0),
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
      change ⟪_, EuclideanSpace.single (Fin.last m) (1 : ℝ)⟫_ℝ = 0
      rw [EuclideanSpace.inner_single_right]
      simp [EuclideanSpace.equiv]⟩
  invFun w := (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i ↦ (w : EuclideanSpace ℝ (Fin (m + 1)))
    i.castSucc)
  map_add' _ _ := Subtype.ext <| by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [EuclideanSpace.equiv]
  map_smul' _ _ := Subtype.ext <| by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [EuclideanSpace.equiv]
  left_inv _ := by ext i; simp [EuclideanSpace.equiv]
  right_inv w := Subtype.ext <| by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ by simp [EuclideanSpace.equiv]) i
    have h := Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
    simpa [lastUnitPole, EuclideanSpace.inner_single_right, EuclideanSpace.equiv] using h.symm
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Submodule.norm_coe,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [EuclideanSpace.equiv]

private def embedCastSuccSphere (m : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
  Convex.orthoSphereIncl (lastUnitPole m) ((embedCastSuccOrth m).unitSphereEquiv v)

private lemma continuous_embedCastSuccSphere (m : ℕ) : Continuous (embedCastSuccSphere m) :=
  (Convex.continuous_orthoSphereIncl (lastUnitPole m)).comp
    (embedCastSuccOrth m).isometry_unitSphereEquiv.continuous

private lemma continuous_orthoAction (k : ℕ) :
    Continuous (fun p : Matrix.orthogonalGroup (Fin k) ℝ ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦
      (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1).unitSphereEquiv p.2) := by
  refine Continuous.subtype_mk (((PiLp.continuous_toLp 2 _).comp
    ((continuous_subtype_val.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_snd)))).congr fun p ↦ ?_) _
  change WithLp.toLp 2 ((p.1 : Matrix (Fin k) (Fin k) ℝ).mulVec (WithLp.ofLp p.2.1)) = _
  simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
    Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]

private lemma funkTransform_orthogonalGroupLastColumn (m : ℕ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ)
    (O : Matrix.orthogonalGroup (Fin (m + 1)) ℝ) :
    Convex.funkTransform f (TauCeti.orthogonalGroupLastColumn m O) =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        f ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv
          (embedCastSuccSphere m v))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere := by
  rw [show TauCeti.orthogonalGroupLastColumn m O =
        (Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv (lastUnitPole m) from
      Subtype.ext (by simp [lastUnitPole]),
    ← Convex.funkTransform_comp_linearIsometryEquiv
      (Matrix.UnitaryGroup.toLinearIsometryEquiv O) f (lastUnitPole m),
    Convex.funkTransform_def]
  exact (integral_toSphere_linearIsometryEquiv (embedCastSuccOrth m) _).symm

private lemma exists_orthogonalGroup_swap_of_inner_zero {k : ℕ}
    {u e : EuclideanSpace ℝ (Fin k)} (hu : ‖u‖ = 1) (he : ‖e‖ = 1) (hue : ⟪u, e⟫_ℝ = 0) :
    ∃ R : Matrix.orthogonalGroup (Fin k) ℝ,
      Matrix.UnitaryGroup.toLinearIsometryEquiv R u = e ∧
        Matrix.UnitaryGroup.toLinearIsometryEquiv R e = u := by
  let w : EuclideanSpace ℝ (Fin k) := u - e
  have heu : ⟪e, u⟫_ℝ = 0 := by rw [real_inner_comm, hue]
  have hww : ⟪w, w⟫_ℝ = 2 := by
    dsimp [w]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, hu, he, hue, heu]
    norm_num
  have huw : ⟪u, w⟫_ℝ = 1 := by
    dsimp [w]
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, hue]
    norm_num
  have hew : ⟪e, w⟫_ℝ = -1 := by
    dsimp [w]
    rw [inner_sub_right, real_inner_self_eq_norm_sq, he, heu]
    norm_num
  have hinv : ∀ x : EuclideanSpace ℝ (Fin k),
      (x - ⟪x, w⟫_ℝ • w) - ⟪x - ⟪x, w⟫_ℝ • w, w⟫_ℝ • w = x := fun x ↦ by
    have hin : ⟪x - ⟪x, w⟫_ℝ • w, w⟫_ℝ = -⟪x, w⟫_ℝ := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hww]
      ring
    rw [hin, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin k), ‖x - ⟪x, w⟫_ℝ • w‖ = ‖x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sub_sq_real, inner_smul_right,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq w, hww]
    ring
  let T : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun x ↦ x - ⟪x, w⟫_ℝ • w
      invFun := fun x ↦ x - ⟪x, w⟫_ℝ • w
      map_add' := fun x y ↦ by rw [inner_add_left, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real, smul_sub, mul_smul]
      left_inv := hinv
      right_inv := hinv
      norm_map' := hnorm }
  obtain ⟨R, hR⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective (ι := Fin k) (𝕜 := ℝ) T
  refine ⟨R, ?_, ?_⟩
  · rw [hR]; change u - ⟪u, w⟫_ℝ • w = e; rw [huw, one_smul]; dsimp [w]; abel
  · rw [hR]; change e - ⟪e, w⟫_ℝ • w = u; rw [hew, neg_one_smul, sub_neg_eq_add]; dsimp [w]; abel

/-- **Self-adjointness of the spherical Funk transform**: for $n \ge 2$ and continuous functions
$f, g : \mathbb{S}^{n-1} \to \mathbb{R}$,
$\int_{\mathbb{S}^{n-1}} (F f)(\xi)\,g(\xi)\,d\sigma(\xi) =
\int_{\mathbb{S}^{n-1}} f(u)\,(F g)(u)\,d\sigma(u)$. -/
theorem funkTransform_selfAdjoint {n : ℕ} (hn : 2 ≤ n)
    {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.funkTransform f ξ * g ξ
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f u * Convex.funkTransform g u
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have hvol_ne : (TauCeti.orthogonalGroupMeasure m).real Set.univ ≠ 0 :=
    TauCeti.orthogonalGroupVolume_def m ▸ (TauCeti.orthogonalGroupVolume_pos m).ne'
  refine mul_left_cancel₀ hvol_ne ?_
  let μ := TauCeti.orthogonalGroupMeasure (m + 1)
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere
  let σm := (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere
  have hlift : ∀ (a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 → ℝ),
      Continuous a → Continuous b →
      (TauCeti.orthogonalGroupMeasure m).real Set.univ *
        (∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
          Convex.funkTransform a ξ * b ξ ∂σ) =
      ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ∫ O : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
          a ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv
              (embedCastSuccSphere m v)) *
            b ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv
              (lastUnitPole m)) ∂μ ∂σm := fun a b ha hb ↦ by
    have hmap : ∫ O : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        Convex.funkTransform a (TauCeti.orthogonalGroupLastColumn m O) *
          b (TauCeti.orthogonalGroupLastColumn m O) ∂μ =
        (TauCeti.orthogonalGroupMeasure m).real Set.univ *
          ∫ ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
            Convex.funkTransform a ξ * b ξ ∂σ := by
      have hint := MeasureTheory.integral_map (μ := μ)
        (TauCeti.continuous_orthogonalGroupLastColumn m).measurable.aemeasurable
        ((Convex.continuous_funkTransform ha).mul hb).aestronglyMeasurable
      rw [TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure m,
        integral_smul_measure] at hint
      exact hint.symm
    rw [← hmap]
    have hrew : ∀ O : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
        Convex.funkTransform a (TauCeti.orthogonalGroupLastColumn m O) *
          b (TauCeti.orthogonalGroupLastColumn m O) =
        ∫ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          a ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv
              (embedCastSuccSphere m v)) *
            b ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv
              (lastUnitPole m)) ∂σm := fun O ↦ by
      rw [funkTransform_orthogonalGroupLastColumn m a O, ← integral_mul_const]
      congr 1; ext v; congr 1
      exact congrArg b (Subtype.ext (by simp [lastUnitPole]))
    simp_rw [hrew]
    have hcont_prod : Continuous (Function.uncurry fun
        (O : Matrix.orthogonalGroup (Fin (m + 1)) ℝ)
        (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) ↦
        a ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv
            (embedCastSuccSphere m v)) *
          b ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv
            (lastUnitPole m))) :=
      (ha.comp ((continuous_orthoAction (m + 1)).comp
        (continuous_fst.prodMk ((continuous_embedCastSuccSphere m).comp continuous_snd)))).mul
        (hb.comp ((continuous_orthoAction (m + 1)).comp
          (continuous_fst.prodMk continuous_const)))
    exact integral_integral_swap
      (hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  rw [hlift f g hf hg,
    show (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        f u * Convex.funkTransform g u ∂σ) =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
        Convex.funkTransform g u * f u ∂σ by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ mul_comm _ _),
    hlift g f hg hf]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have hu : ‖(embedCastSuccSphere m v : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
    norm_eq_of_mem_sphere (embedCastSuccSphere m v)
  have he : ‖(lastUnitPole m : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 :=
    norm_eq_of_mem_sphere (lastUnitPole m)
  have hue : ⟪(embedCastSuccSphere m v : EuclideanSpace ℝ (Fin (m + 1))),
      (lastUnitPole m : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = 0 :=
    Convex.inner_orthoSphereIncl_eq_zero (lastUnitPole m) _
  obtain ⟨R, hRu, hRe⟩ := exists_orthogonalGroup_swap_of_inner_zero hu he hue
  have hright : μ.IsMulRightInvariant := isMulRightInvariant_orthogonalGroupMeasure (m + 1)
  have hchg := integral_mul_right_eq_self (μ := μ)
    (fun O : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
      f ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv (embedCastSuccSphere m v)) *
        g ((Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv (lastUnitPole m))) R
  rw [← hchg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun O ↦ ?_)
  have h1 : (Matrix.UnitaryGroup.toLinearIsometryEquiv (O * R)).unitSphereEquiv
      (embedCastSuccSphere m v) =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv (lastUnitPole m) :=
    Subtype.ext <| by
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hRu]
  have h2 : (Matrix.UnitaryGroup.toLinearIsometryEquiv (O * R)).unitSphereEquiv
      (lastUnitPole m) =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv O).unitSphereEquiv
        (embedCastSuccSphere m v) :=
    Subtype.ext <| by
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hRe]
  dsimp only
  rw [h1, h2, mul_comm]

end Papers.arxiv_2404_15188

end
