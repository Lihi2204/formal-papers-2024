module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Esser, Claire Launay, Laurent
   Loosveldt, Béatrice Vedel, "Weighted tensorized fractional Brownian textures",
   arXiv:2406.03313v2, https://arxiv.org/abs/2406.03313v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2406_03313.Defs

import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Spectral Fourier Reality and Hermitian Gaussian Integral for WTFBF

Fourier-transform reality (symmetric box-cutoff imaginary-part vanishing and $L^2$
Bochner–Plancherel reality) and the canonical Hermitian spectral Gaussian stochastic integral for
weighted tensorized fractional Brownian fields (WTFBF) from `WTFBT_Gretsi.tex`
(`arXiv:2406.03313`).

## Main declarations

* Symmetric box-cutoff imaginary-part vanishing (`kernel_fourier_integrand_im_eq`,
  `kernel_fourier_integrand_im_odd`, `integrableOn_box_kernel`,
  `integrableOn_box_kernel_fourier_im`, `integral_box_kernel_fourier_im_eq_zero`) and
  $L^2(\mathbb{R}^2; \mathbb{C}) \simeqₗᵢ[ℂ] L^2(\mathbb{R}^2; \mathbb{C})$ Euclidean bridge
  (`prodEquivEuclideanSpace`, `lpProdToEuclidean`), yielding Bochner–Plancherel reality for
  Hermitian kernels (`bochnerPlancherelEquiv_im_ae_zero_of_hermitian`,
  `bochnerPlancherelEquiv_kernel_im_ae_zero`).
* Real Hilbert inner product structure on `L²(ℝ²; ℂ)` (`re_inner_Lp_eq_integral`,
  `im_inner_Lp_eq_zero_of_hermitian`, `isCovarianceKernel_re_inner`), exact Gaussian
  characteristic-function constant `gaussianCharFunConst_eq_half` ($1/2$), the predicate
  `IsHermitianSpectralGaussianIntegral` (isometry, almost-everywhere linearity, finite-dimensional
  characteristic function, unitary invariance in law), and its unconditional canonical path-space
  realization `canonicalSpectralIntegral` under `canonicalSpectralLaw` on `SpectralSampleSpace`.

## Source correspondence

* `WTFBT_Gretsi.tex`:
  * Section 2: `kernel_fourier_integrand_im_eq`, `integral_box_kernel_fourier_im_eq_zero`,
    `bochnerPlancherelEquiv_kernel_im_ae_zero`.
  * Section 3 & Section 4 foundations: `IsHermitianSpectralGaussianIntegral`,
    `gaussianCharFunConst_eq_half`, `canonicalSpectralLaw`, `canonicalSpectralIntegral`,
    `isHermitianSpectralGaussianIntegral_canonical`.

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex Set Filter
open scoped ENNReal NNReal InnerProductSpace FourierTransform Topology

namespace Papers.arxiv_2406_03313

/-! ### 1. Fourier transform reality (box cutoff and Bochner–Plancherel) -/

section FourierReality

/-- Exact trigonometric expansion of the imaginary part of the Fourier-transform numerator
`exp(-i(t_1 ξ_1 + t_2 ξ_2)) (exp(i x_1 ξ_1) - 1) (exp(i x_2 ξ_2) - 1)`. -/
theorem kernel_fourier_integrand_im_eq (t x ξ : ℝ × ℝ) :
    (Complex.exp (-Complex.I * (t.1 * ξ.1 + t.2 * ξ.2)) *
        (Complex.exp (Complex.I * x.1 * ξ.1) - 1) *
        (Complex.exp (Complex.I * x.2 * ξ.2) - 1)).im =
      Real.sin ((x.1 - t.1) * ξ.1 + (x.2 - t.2) * ξ.2) -
        Real.sin (-t.1 * ξ.1 + (x.2 - t.2) * ξ.2) -
        Real.sin ((x.1 - t.1) * ξ.1 - t.2 * ξ.2) +
        Real.sin (-t.1 * ξ.1 - t.2 * ξ.2) := by
  have hmul_sub : ∀ a b c : ℂ, a * (b - 1) * (c - 1) = a * b * c - a * c - a * b + a :=
    fun a b c ↦ by ring
  have hpow : Complex.exp (-Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ))) *
        (Complex.exp (Complex.I * (x.1 : ℂ) * (ξ.1 : ℂ)) - 1) *
        (Complex.exp (Complex.I * (x.2 : ℂ) * (ξ.2 : ℂ)) - 1) =
      Complex.exp (((((x.1 - t.1) * ξ.1 + (x.2 - t.2) * ξ.2 : ℝ) : ℂ)) * Complex.I) -
        Complex.exp ((((-t.1 * ξ.1 + (x.2 - t.2) * ξ.2 : ℝ) : ℂ)) * Complex.I) -
        Complex.exp (((((x.1 - t.1) * ξ.1 - t.2 * ξ.2 : ℝ) : ℂ)) * Complex.I) +
        Complex.exp ((((-t.1 * ξ.1 - t.2 * ξ.2 : ℝ) : ℂ)) * Complex.I) := by
    rw [hmul_sub]
    have e1 : Complex.exp (-Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ))) *
          Complex.exp (Complex.I * (x.1 : ℂ) * (ξ.1 : ℂ)) *
          Complex.exp (Complex.I * (x.2 : ℂ) * (ξ.2 : ℂ)) =
        Complex.exp (((((x.1 - t.1) * ξ.1 + (x.2 - t.2) * ξ.2 : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (-Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ))) *
          Complex.exp (Complex.I * (x.2 : ℂ) * (ξ.2 : ℂ)) =
        Complex.exp ((((-t.1 * ξ.1 + (x.2 - t.2) * ξ.2 : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e3 : Complex.exp (-Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ))) *
          Complex.exp (Complex.I * (x.1 : ℂ) * (ξ.1 : ℂ)) =
        Complex.exp (((((x.1 - t.1) * ξ.1 - t.2 * ξ.2 : ℝ) : ℂ)) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e4 : Complex.exp (-Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ))) =
        Complex.exp ((((-t.1 * ξ.1 - t.2 * ξ.2 : ℝ) : ℂ)) * Complex.I) := by
      congr 1; push_cast; ring
    rw [e1, e2, e3, e4]
  rw [hpow]
  simp only [Complex.add_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im]

/-- Oddness of the imaginary part of the Fourier-transform numerator under `ξ ↦ -ξ`. -/
theorem kernel_fourier_integrand_im_odd (t x ξ : ℝ × ℝ) :
    (Complex.exp (-Complex.I * (t.1 * (-ξ).1 + t.2 * (-ξ).2)) *
        (Complex.exp (Complex.I * x.1 * (-ξ).1) - 1) *
        (Complex.exp (Complex.I * x.2 * (-ξ).2) - 1)).im =
      -(Complex.exp (-Complex.I * (t.1 * ξ.1 + t.2 * ξ.2)) *
          (Complex.exp (Complex.I * x.1 * ξ.1) - 1) *
          (Complex.exp (Complex.I * x.2 * ξ.2) - 1)).im := by
  rw [kernel_fourier_integrand_im_eq, kernel_fourier_integrand_im_eq]
  simp only [Prod.fst_neg, Prod.snd_neg]
  have h1 : (x.1 - t.1) * -ξ.1 + (x.2 - t.2) * -ξ.2 = -((x.1 - t.1) * ξ.1 + (x.2 - t.2) * ξ.2) :=
    by ring
  have h2 : -t.1 * -ξ.1 + (x.2 - t.2) * -ξ.2 = -(-t.1 * ξ.1 + (x.2 - t.2) * ξ.2) := by ring
  have h3 : (x.1 - t.1) * -ξ.1 - t.2 * -ξ.2 = -((x.1 - t.1) * ξ.1 - t.2 * ξ.2) := by ring
  have h4 : -t.1 * -ξ.1 - t.2 * -ξ.2 = -(-t.1 * ξ.1 - t.2 * ξ.2) := by ring
  rw [h1, h2, h3, h4, Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_neg]
  ring

/-- Local `L¹` integrability of `kernel α H x` on every symmetric coordinate box `[-R, R]²`. -/
theorem integrableOn_box_kernel {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x : ℝ × ℝ) (R : ℝ) :
    IntegrableOn (kernel α H x) (Icc (-R) R ×ˢ Icc (-R) R) := by
  have hmem := (memLp_kernel_two hα hH x).restrict (Icc (-R) R ×ˢ Icc (-R) R)
  have _ : IsFiniteMeasure (volume.restrict (Icc (-R) R ×ˢ Icc (-R) R)) :=
    ⟨by simpa using (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩
  exact hmem.integrable one_le_two

/-- Local `L¹` integrability on `[-R, R]²` of the imaginary part of `exp(-i⟨t, ξ⟩) kernel α H x ξ`.
-/
theorem integrableOn_box_kernel_fourier_im {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (t x : ℝ × ℝ) (R : ℝ) :
    IntegrableOn (fun ξ : ℝ × ℝ ↦
      (Complex.exp (-Complex.I * (t.1 * ξ.1 + t.2 * ξ.2)) * kernel α H x ξ).im)
      (Icc (-R) R ×ˢ Icc (-R) R) := by
  have hker : Integrable (kernel α H x) (volume.restrict (Icc (-R) R ×ˢ Icc (-R) R)) :=
    integrableOn_box_kernel hα hH x R
  have hker_m : Measurable (kernel α H x) := by
    have heq : kernel α H x = fun ξ : ℝ × ℝ ↦
        ((Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1)) /
          (phi α H ξ : ℂ) := by
      ext ξ
      exact kernel_apply α H x ξ
    rw [heq]
    have hnum : Continuous fun ξ : ℝ × ℝ ↦
        (Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1) := by
      fun_prop
    have hphi : Measurable (phi α H) := by
      have hphi_eq : phi α H = fun ξ : ℝ × ℝ ↦
          min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
            max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2) := by
        ext ξ
        exact phi_apply α H ξ
      rw [hphi_eq]
      have h1 : Measurable (fun ξ : ℝ × ℝ ↦ |ξ.1|) :=
        continuous_abs.measurable.comp continuous_fst.measurable
      have h2 : Measurable (fun ξ : ℝ × ℝ ↦ |ξ.2|) :=
        continuous_abs.measurable.comp continuous_snd.measurable
      exact ((h1.min h2).pow_const _).mul ((h1.max h2).pow_const _)
    exact hnum.measurable.div (Complex.continuous_ofReal.measurable.comp hphi)
  have hmeas : AEStronglyMeasurable (fun ξ : ℝ × ℝ ↦
      (Complex.exp (-Complex.I * (t.1 * ξ.1 + t.2 * ξ.2)) * kernel α H x ξ).im)
      (volume.restrict (Icc (-R) R ×ˢ Icc (-R) R)) := by
    have h1 : Continuous fun ξ : ℝ × ℝ ↦ Complex.exp (-Complex.I * (t.1 * ξ.1 + t.2 * ξ.2)) := by
      fun_prop
    exact (Complex.continuous_im.measurable.comp (h1.measurable.mul hker_m)).aestronglyMeasurable
  refine hker.mono hmeas (ae_of_all _ fun ξ ↦ ?_)
  have harg : -Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ)) =
      ((-(t.1 * ξ.1 + t.2 * ξ.2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnorm_exp : ‖Complex.exp (-Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ)))‖ =
      1 := by
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  calc
    ‖(Complex.exp (-Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ))) *
        kernel α H x ξ).im‖
      ≤ ‖Complex.exp (-Complex.I * ((t.1 : ℂ) * (ξ.1 : ℂ) + (t.2 : ℂ) * (ξ.2 : ℂ))) *
          kernel α H x ξ‖ := Complex.abs_im_le_norm _
    _ = ‖kernel α H x ξ‖ := by rw [norm_mul, hnorm_exp, one_mul]

/-- Symmetric-cutoff Fourier imaginary part vanishing for `kernel α H x` on `[-R, R]²`. -/
theorem integral_box_kernel_fourier_im_eq_zero {α H : ℝ} (_hα : α ∈ Icc 0 1) (_hH : H ∈ Ioo 0 1)
    (t x : ℝ × ℝ) (R : ℝ) :
    ∫ ξ in Icc (-R) R ×ˢ Icc (-R) R,
      (Complex.exp (-Complex.I * (t.1 * ξ.1 + t.2 * ξ.2)) * kernel α H x ξ).im = 0 := by
  let f : ℝ × ℝ → ℝ := fun ξ ↦
    (Complex.exp (-Complex.I * (t.1 * ξ.1 + t.2 * ξ.2)) * kernel α H x ξ).im
  have hf_odd : ∀ ξ : ℝ × ℝ, f (-ξ) = -f ξ := fun ξ ↦ by
    dsimp only [f]
    rw [kernel_apply, kernel_apply, phi_neg, ← mul_div_assoc, ← mul_div_assoc]
    have hdiv : ∀ (z : ℂ) (r : ℝ), (z / (r : ℂ)).im = z.im / r := fun z r ↦ by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
    rw [hdiv, hdiv, ← mul_assoc, ← mul_assoc, kernel_fourier_integrand_im_odd, neg_div]
  have hmp : MeasurePreserving (MeasurableEquiv.neg (ℝ × ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have hpre : (MeasurableEquiv.neg (ℝ × ℝ)) ⁻¹' (Icc (-R) R ×ˢ Icc (-R) R) =
      Icc (-R) R ×ˢ Icc (-R) R := by
    ext ⟨u, v⟩
    simp only [mem_preimage, MeasurableEquiv.neg_apply, Prod.fst_neg, Prod.snd_neg,
      mem_prod, mem_Icc]
    constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hchange := (hmp.setIntegral_preimage_emb (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding
    f (Icc (-R) R ×ˢ Icc (-R) R)).symm
  rw [hpre] at hchange
  have hneg : ∫ ξ in Icc (-R) R ×ˢ Icc (-R) R, f ξ =
      -∫ ξ in Icc (-R) R ×ˢ Icc (-R) R, f ξ := by
    calc
      ∫ ξ in Icc (-R) R ×ˢ Icc (-R) R, f ξ
        = ∫ ξ in Icc (-R) R ×ˢ Icc (-R) R, f (-ξ) := hchange
      _ = ∫ ξ in Icc (-R) R ×ˢ Icc (-R) R, -f ξ :=
          setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ξ _ ↦ hf_odd ξ
      _ = -∫ ξ in Icc (-R) R ×ˢ Icc (-R) R, f ξ := integral_neg _
  linarith

/-- Canonical continuous linear equivalence `ℝ × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
def prodEquivEuclideanSpace : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun ξ := WithLp.toLp 2 ![ξ.1, ξ.2]
  invFun v := (v 0, v 1)
  left_inv ξ := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' ξ η := by
    ext i
    fin_cases i <;> simp
  map_smul' c ξ := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  continuous_invFun :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)

/-- Evaluation formula for `prodEquivEuclideanSpace`. -/
@[simp, grind =]
theorem prodEquivEuclideanSpace_apply (ξ : ℝ × ℝ) :
    prodEquivEuclideanSpace ξ = WithLp.toLp 2 ![ξ.1, ξ.2] := rfl

/-- Inverse evaluation formula for `prodEquivEuclideanSpace`. -/
@[simp, grind =]
theorem prodEquivEuclideanSpace_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    prodEquivEuclideanSpace.symm v = (v 0, v 1) := rfl

/-- `prodEquivEuclideanSpace` is measure-preserving between Lebesgue measures on `ℝ × ℝ` and
`EuclideanSpace ℝ (Fin 2)`. -/
theorem measurePreserving_prodEquivEuclideanSpace :
    MeasurePreserving prodEquivEuclideanSpace volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow.symm) volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have heq : (prodEquivEuclideanSpace : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘ (MeasurableEquiv.finTwoArrow.symm) := by
    ext ξ i
    fin_cases i <;> rfl
  rw [heq]
  exact h2.comp h1

/-- `prodEquivEuclideanSpace.symm` is measure-preserving. -/
theorem measurePreserving_prodEquivEuclideanSpace_symm :
    MeasurePreserving prodEquivEuclideanSpace.symm volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) → ℝ × ℝ) volume volume :=
    volume_preserving_finTwoArrow ℝ
  have heq : (prodEquivEuclideanSpace.symm : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      MeasurableEquiv.finTwoArrow ∘ (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm := by
    ext v <;> rfl
  rw [heq]
  exact h2.comp h1

/-- Unitary `ℂ`-linear isometry equivalence `L²(ℝ × ℝ; ℂ) ≃ₗᵢ[ℂ] L²(EuclideanSpace ℝ (Fin 2); ℂ)`
induced by `prodEquivEuclideanSpace`. -/
def lpProdToEuclidean :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) where
  toFun f := ((Lp.memLp f).comp_measurePreserving
    measurePreserving_prodEquivEuclideanSpace_symm).toLp (f ∘ prodEquivEuclideanSpace.symm)
  invFun g := ((Lp.memLp g).comp_measurePreserving
    measurePreserving_prodEquivEuclideanSpace).toLp (g ∘ prodEquivEuclideanSpace)
  left_inv f := by
    apply Lp.ext_iff.mpr
    have h1 := ((Lp.memLp (((Lp.memLp f).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace_symm).toLp
      (f ∘ prodEquivEuclideanSpace.symm))).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace).coeFn_toLp
    have h2 := measurePreserving_prodEquivEuclideanSpace.quasiMeasurePreserving.ae_eq_comp
      (((Lp.memLp f).comp_measurePreserving
        measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp)
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    dsimp only [Function.comp_apply] at hξ1 hξ2
    rw [hξ1, hξ2]
    simp
  right_inv g := by
    apply Lp.ext_iff.mpr
    have h1 := ((Lp.memLp (((Lp.memLp g).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace).toLp
      (g ∘ prodEquivEuclideanSpace))).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp
    have h2 := measurePreserving_prodEquivEuclideanSpace_symm.quasiMeasurePreserving.ae_eq_comp
      (((Lp.memLp g).comp_measurePreserving
        measurePreserving_prodEquivEuclideanSpace).coeFn_toLp)
    filter_upwards [h1, h2] with v hv1 hv2
    dsimp only [Function.comp_apply] at hv1 hv2
    rw [hv1, hv2, prodEquivEuclideanSpace.apply_symm_apply]
  map_add' f₁ f₂ := by
    apply Lp.ext_iff.mpr
    have hq := measurePreserving_prodEquivEuclideanSpace_symm.quasiMeasurePreserving
    have h1 := ((Lp.memLp (f₁ + f₂)).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp
    have h2 := Lp.coeFn_add
      (((Lp.memLp f₁).comp_measurePreserving
        measurePreserving_prodEquivEuclideanSpace_symm).toLp
        (f₁ ∘ prodEquivEuclideanSpace.symm))
      (((Lp.memLp f₂).comp_measurePreserving
        measurePreserving_prodEquivEuclideanSpace_symm).toLp
        (f₂ ∘ prodEquivEuclideanSpace.symm))
    have h3 := ((Lp.memLp f₁).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp
    have h4 := ((Lp.memLp f₂).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp
    have ha := hq.ae_eq_comp (Lp.coeFn_add f₁ f₂)
    filter_upwards [h1, h2, h3, h4, ha] with v hv1 hv2 hv3 hv4 hva
    dsimp only [Function.comp_apply, Pi.add_apply] at hv1 hv2 hv3 hv4 hva ⊢
    rw [hv1, hv2, hv3, hv4, hva]
  map_smul' c f := by
    apply Lp.ext_iff.mpr
    have hq := measurePreserving_prodEquivEuclideanSpace_symm.quasiMeasurePreserving
    have h1 := ((Lp.memLp (c • f)).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp
    have h2 := Lp.coeFn_smul c
      (((Lp.memLp f).comp_measurePreserving
        measurePreserving_prodEquivEuclideanSpace_symm).toLp
        (f ∘ prodEquivEuclideanSpace.symm))
    have h3 := ((Lp.memLp f).comp_measurePreserving
      measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp
    have hs := hq.ae_eq_comp (Lp.coeFn_smul c f)
    filter_upwards [h1, h2, h3, hs] with v hv1 hv2 hv3 hvs
    dsimp only [RingHom.id_apply, Function.comp_apply, Pi.smul_apply] at hv1 hv2 hv3 hvs ⊢
    rw [hv1, hv2, hv3, hvs]
  norm_map' f := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk]
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae (((Lp.memLp f).comp_measurePreserving
        measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp),
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable f)
        measurePreserving_prodEquivEuclideanSpace_symm]

/-- Almost-everywhere evaluation formula for `lpProdToEuclidean`. -/
theorem coeFn_lpProdToEuclidean (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (⇑(lpProdToEuclidean f) : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      fun v ↦ f (prodEquivEuclideanSpace.symm v) :=
  ((Lp.memLp f).comp_measurePreserving measurePreserving_prodEquivEuclideanSpace_symm).coeFn_toLp

private lemma memLp_conj {E : Type*} [MeasurableSpace E] {μ : Measure E} (g : Lp ℂ 2 μ) :
    MemLp (fun x ↦ starRingEnd ℂ (g x)) 2 μ :=
  (Lp.memLp g).congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable g)) (ae_of_all _ fun x ↦ by simp)

private noncomputable def conjLp {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (g : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_conj g).toLp (fun x ↦ starRingEnd ℂ (g x))

private lemma coeFn_conjLp {E : Type*} [MeasurableSpace E] {μ : Measure E} (g : Lp ℂ 2 μ) :
    (⇑(conjLp μ g) : E → ℂ) =ᵐ[μ] fun x ↦ starRingEnd ℂ (g x) :=
  (memLp_conj g).coeFn_toLp

private lemma continuous_conjLp {E : Type*} [MeasurableSpace E] (μ : Measure E) :
    Continuous (conjLp μ) := by
  refine continuous_iff_continuousAt.mpr fun g ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε, hε, fun {h} hh ↦ ?_⟩
  have hnorm : ‖conjLp μ h - conjLp μ g‖ = ‖h - g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have hdiff1 : (⇑(conjLp μ h - conjLp μ g) : E → ℂ) =ᵐ[μ]
        fun x ↦ starRingEnd ℂ (h x - g x) := by
      filter_upwards [Lp.coeFn_sub (conjLp μ h) (conjLp μ g), coeFn_conjLp h,
        coeFn_conjLp g] with x hx1 hx2 hx3
      simp only [Pi.sub_apply] at hx1 ⊢
      rw [hx1, hx2, hx3, map_sub]
    have hdiff2 : (⇑(h - g) : E → ℂ) =ᵐ[μ] fun x ↦ h x - g x := Lp.coeFn_sub h g
    rw [eLpNorm_congr_ae hdiff1, eLpNorm_congr_ae hdiff2]
    exact eLpNorm_congr_norm_ae
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable h).sub (Lp.aestronglyMeasurable g)))
      ((Lp.aestronglyMeasurable h).sub (Lp.aestronglyMeasurable g))
      (ae_of_all _ fun x ↦ by
        rw [Complex.norm_conj])
  simpa [dist_eq_norm, hnorm] using hh

private lemma coeFn_dilate_neg_one {d : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (⇑(Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ (-1) (by norm_num) g) :
        EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ g (-x) := by
  have h1 := Lp.coeFn_dilateLinearIsometryEquiv (E := EuclideanSpace ℝ (Fin d)) (H := ℂ) (-1)
    (by norm_num) g
  filter_upwards [h1] with x hx
  simpa using hx

private lemma bochnerPlancherelEquiv_conjLp {d : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.bochnerPlancherelEquivEuclideanSpace ℂ d (conjLp volume g) =
      Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ (-1) (by norm_num)
        (conjLp volume (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d g)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let P : Lp ℂ 2 (volume : Measure E) → Prop := fun f ↦
    Lp.bochnerPlancherelEquivEuclideanSpace ℂ d (conjLp volume f) =
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
        (conjLp volume (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d f))
  refine DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g ?_ ?_
  · exact isClosed_eq
      ((Lp.bochnerPlancherelEquivEuclideanSpace ℂ d).continuous.comp (continuous_conjLp volume))
      (((Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).continuous.comp
        (continuous_conjLp volume)).comp
          (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d).continuous)
  · intro φ
    have hφ_int : Integrable (φ : E → ℂ) := φ.integrable
    have hφ₂ : MemLp (φ : E → ℂ) 2 := φ.memLp 2 volume
    let ψ : E → ℂ := fun x ↦ starRingEnd ℂ (φ x)
    have hψ_int : Integrable ψ :=
      ⟨Complex.continuous_conj.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable, by
        simpa [ψ, HasFiniteIntegral] using hφ_int.hasFiniteIntegral⟩
    have hψ₂ : MemLp ψ 2 :=
      hφ₂.congr_norm (Complex.continuous_conj.comp_aestronglyMeasurable hφ₂.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by simp [ψ])
    have hconj_eq : conjLp volume ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ) = hψ₂.toLp ψ := by
      apply Lp.ext_iff.mpr
      have hcoe : (⇑((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ) : E → ℂ) =ᵐ[volume] φ :=
        φ.coeFn_toLp 2 volume
      filter_upwards [coeFn_conjLp ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ), hcoe,
        hψ₂.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
    have hφ_eq : (SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ = hφ₂.toLp (φ : E → ℂ) :=
      Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
    have hqmp : QuasiMeasurePreserving (fun x : E ↦ -x) volume volume :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving
    apply Lp.ext_iff.mpr
    have hL := hψ_int.coeFn_bochnerPlancherelEquiv_toLp hψ₂
    have hR1 := coeFn_dilate_neg_one (conjLp volume (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
      ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ)))
    have hR2 := hqmp.ae_eq_comp (coeFn_conjLp (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
      ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ)))
    have hR3 := hqmp.ae_eq_comp (hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ₂)
    rw [hconj_eq]
    filter_upwards [hL, hR1, hR2, hR3] with ξ hLξ hR1ξ hR2ξ hR3ξ
    simp only [Function.comp_apply] at hR2ξ hR3ξ
    rw [hLξ, hR1ξ, hR2ξ, hφ_eq, hR3ξ]
    rw [bochnerFourier_def, bochnerFourier_def, Complex.real_smul, Complex.real_smul, map_mul,
      Complex.conj_ofReal, ← integral_conj]
    congr 1
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ψ]
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← Complex.exp_conj, map_mul, map_neg,
      Complex.conj_ofReal, Complex.conj_I, inner_neg_right]
    congr 2
    push_cast
    ring

private lemma bochnerPlancherelEquiv_dilate_neg_one {d : ℕ}
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
        (Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ (-1) (by norm_num) g) =
      Lp.dilateLinearIsometryEquiv (EuclideanSpace ℝ (Fin d)) ℂ (-1) (by norm_num)
        (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d g) := by
  let E := EuclideanSpace ℝ (Fin d)
  let P : Lp ℂ 2 (volume : Measure E) → Prop := fun f ↦
    Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
        (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) f) =
      Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
        (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d f)
  refine DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) g ?_ ?_
  · exact isClosed_eq
      ((Lp.bochnerPlancherelEquivEuclideanSpace ℂ d).continuous.comp
        (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).continuous)
      ((Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).continuous.comp
        (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d).continuous)
  · intro φ
    have hφ_int : Integrable (φ : E → ℂ) := φ.integrable
    have hφ₂ : MemLp (φ : E → ℂ) 2 := φ.memLp 2 volume
    have hmp_neg : MeasurePreserving (MeasurableEquiv.neg E) volume volume :=
      Measure.measurePreserving_neg volume
    let ψ : E → ℂ := fun x ↦ φ (-x)
    have hψ_int : Integrable ψ :=
      (hmp_neg.integrable_comp_emb (MeasurableEquiv.neg E).measurableEmbedding).mpr hφ_int
    have hψ₂ : MemLp ψ 2 := hφ₂.comp_measurePreserving hmp_neg
    have hdil_eq : Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)
        ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ) = hψ₂.toLp ψ := by
      apply Lp.ext_iff.mpr
      have h1 := coeFn_dilate_neg_one ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ)
      have hcoe : (⇑((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ) : E → ℂ) =ᵐ[volume] φ :=
        φ.coeFn_toLp 2 volume
      have h2 := hmp_neg.quasiMeasurePreserving.ae_eq_comp hcoe
      filter_upwards [h1, h2, hψ₂.coeFn_toLp] with x hx1 hx2 hx3
      simp only [Function.comp_apply, MeasurableEquiv.neg_apply] at hx2
      rw [hx1, hx2, hx3]
    have hφ_eq : (SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ = hφ₂.toLp (φ : E → ℂ) :=
      Lp.ext_iff.mpr ((φ.coeFn_toLp 2 volume).trans hφ₂.coeFn_toLp.symm)
    apply Lp.ext_iff.mpr
    have hL := hψ_int.coeFn_bochnerPlancherelEquiv_toLp hψ₂
    have hR1 := coeFn_dilate_neg_one (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d
      ((SchwartzMap.toLpCLM ℝ ℂ 2 volume) φ))
    have hR2 := hmp_neg.quasiMeasurePreserving.ae_eq_comp
      (hφ_int.coeFn_bochnerPlancherelEquiv_toLp hφ₂)
    rw [hdil_eq]
    filter_upwards [hL, hR1, hR2] with ξ hLξ hR1ξ hR2ξ
    simp only [Function.comp_apply, MeasurableEquiv.neg_apply] at hR2ξ
    rw [hLξ, hR1ξ, hφ_eq, hR2ξ, bochnerFourier_def, bochnerFourier_def]
    congr 1
    have hchg := hmp_neg.integral_comp' (g := fun x : E ↦
      Complex.exp (-(⟪x, -ξ⟫_ℝ : ℂ) * Complex.I) • (φ : E → ℂ) x)
    rw [← hchg]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ψ]
    rw [MeasurableEquiv.neg_apply, inner_neg_left, inner_neg_right, neg_neg]

/-- **Bochner–Plancherel reality for Hermitian $L^2$ functions**: if
`g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))` satisfies
`g (-x) =ᵐ[volume] starRingEnd ℂ (g x)`, then its Bochner–Plancherel transform is almost
everywhere real-valued (`im = 0`). -/
theorem bochnerPlancherelEquiv_im_ae_zero_of_hermitian {d : ℕ}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hg : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), g (-x) = starRingEnd ℂ (g x)) :
    ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d g ξ).im = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hdil_conj : Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num) g = conjLp volume g := by
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_dilate_neg_one g, coeFn_conjLp g, hg] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
  have h1 := bochnerPlancherelEquiv_dilate_neg_one g
  rw [hdil_conj, bochnerPlancherelEquiv_conjLp] at h1
  have h2 := (Lp.dilateLinearIsometryEquiv E ℂ (-1) (by norm_num)).injective h1
  filter_upwards [coeFn_conjLp (Lp.bochnerPlancherelEquivEuclideanSpace ℂ d g),
    Lp.ext_iff.mp h2] with ξ hξ1 hξ2
  exact Complex.conj_eq_iff_im.mp (hξ1.symm.trans hξ2)

/-- **Bochner–Plancherel reality of the WTFBF kernel**: for every $\alpha \in [0, 1]$,
$H \in (0, 1)$, and $x \in \mathbb{R}^2$, the $L^2$ Bochner–Plancherel transform of
`lpProdToEuclidean (kernelLp hα hH x)` is almost everywhere real-valued. -/
theorem bochnerPlancherelEquiv_kernel_im_ae_zero {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1)
    (x : ℝ × ℝ) :
    ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))),
      (Lp.bochnerPlancherelEquivEuclideanSpace ℂ 2 (lpProdToEuclidean (kernelLp hα hH x)) t).im =
        0 := by
  refine bochnerPlancherelEquiv_im_ae_zero_of_hermitian ?_
  have hmp_neg : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      volume volume := Measure.measurePreserving_neg volume
  have h1 := coeFn_lpProdToEuclidean (kernelLp hα hH x)
  have h2 := hmp_neg.quasiMeasurePreserving.ae_eq_comp (coeFn_lpProdToEuclidean (kernelLp hα hH x))
  have h3 := (measurePreserving_prodEquivEuclideanSpace_symm.quasiMeasurePreserving).ae_eq_comp
    (coeFn_kernelLp hα hH x)
  have h4 := (measurePreserving_prodEquivEuclideanSpace_symm.comp
    hmp_neg).quasiMeasurePreserving.ae_eq_comp (coeFn_kernelLp hα hH x)
  filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
  simp only [Function.comp_apply, map_neg] at hv2 hv3 hv4 ⊢
  rw [hv1, hv2, hv3, hv4, kernel_neg]

end FourierReality

/-! ### 2. Real Hilbert covariance and canonical Hermitian spectral Gaussian integral -/

section SpectralGaussianIntegral

/-- Pointwise integral representation of the real inner product `(inner ℂ f g).re` on
`Lp ℂ 2 (volume : Measure (ℝ × ℝ))`. -/
theorem re_inner_Lp_eq_integral (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (inner ℂ f g).re = ∫ ξ : ℝ × ℝ, (inner ℂ (f ξ) (g ξ)).re := by
  rw [L2.inner_def, ← RCLike.re_eq_complex_re,
    ← integral_re (f := fun ξ : ℝ × ℝ ↦ inner ℂ (f ξ) (g ξ)) (L2.integrable_inner f g)]

/-- Diagonal identity `(inner ℂ f f).re = ‖f‖ ^ 2` in `Lp ℂ 2 (volume : Measure (ℝ × ℝ))`. -/
theorem re_inner_Lp_self (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    (inner ℂ f f).re = ‖f‖ ^ 2 :=
  (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f).symm

/-- For Hermitian `f, g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))`, the complex $L^2$ inner product
`inner ℂ f g` has imaginary part `0`. -/
theorem im_inner_Lp_eq_zero_of_hermitian {f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))}
    (hf : ∀ᵐ ξ ∂(volume : Measure (ℝ × ℝ)), f (-ξ) = starRingEnd ℂ (f ξ))
    (hg : ∀ᵐ ξ ∂(volume : Measure (ℝ × ℝ)), g (-ξ) = starRingEnd ℂ (g ξ)) :
    (inner ℂ f g).im = 0 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg (ℝ × ℝ)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have hchg : inner ℂ f g = ∫ ξ : ℝ × ℝ, inner ℂ (f (-ξ)) (g (-ξ)) := by
    rw [L2.inner_def]
    exact (hmp.integral_comp' (g := fun ξ : ℝ × ℝ ↦ inner ℂ (f ξ) (g ξ))).symm
  have hconj : inner ℂ f g = starRingEnd ℂ (inner ℂ f g) := by
    conv_lhs => rw [hchg]
    rw [L2.inner_def, ← integral_conj]
    refine integral_congr_ae ?_
    filter_upwards [hf, hg] with ξ hξf hξg
    rw [hξf, hξg, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_conj]
  exact Complex.conj_eq_iff_im.mp hconj.symm

/-- The real inner product `(f, g) ↦ (inner ℂ f g).re` on `Lp ℂ 2 (volume : Measure (ℝ × ℝ))`
is a positive-semidefinite covariance kernel. -/
theorem isCovarianceKernel_re_inner :
    ProbabilityTheory.IsCovarianceKernel
      (fun f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ (inner ℂ f g).re) := by
  let _ : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
    InnerProductSpace.complexToReal
  exact ProbabilityTheory.isCovarianceKernel_inner id

/-- Exact Gaussian characteristic-function constant `1 / 2 = (1 / (2π)) ∫_0^{2π} cos² θ dθ`. -/
theorem gaussianCharFunConst_eq_half :
    (1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = 1 / 2 := by
  rw [integral_cos_sq]
  simp only [Real.sin_two_pi, Real.sin_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-- A **Hermitian spectral Gaussian stochastic integral** is a measurable centered real-valued
Gaussian process `I : L²(ℝ²; ℂ) → Ω → ℝ` on `(Ω, P)` whose covariance is the real $L^2$ inner
product `(f, g) ↦ (inner ℂ f g).re`. -/
structure IsHermitianSpectralGaussianIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- `I` is a Gaussian stochastic process indexed by `L²(ℝ²; ℂ)`. -/
  isGaussianProcess : ProbabilityTheory.IsGaussianProcess I P
  /-- Every coordinate `I f` is measurable. -/
  measurable : ∀ f, Measurable (I f)
  /-- Every coordinate `I f` is centered. -/
  integral_eq_zero : ∀ f, ∫ ω, I f ω ∂P = 0
  /-- The covariance of `I f` and `I g` equals `Re ⟪f, g⟫_ℂ`. -/
  covariance_eq : ∀ f g, ProbabilityTheory.covariance (I f) (I g) P = (inner ℂ f g).re

/-- Definitional unfolding of `IsHermitianSpectralGaussianIntegral`. -/
theorem isHermitianSpectralGaussianIntegral_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (P : Measure Ω) :
    IsHermitianSpectralGaussianIntegral I P ↔
      ProbabilityTheory.IsGaussianProcess I P ∧
        (∀ f, Measurable (I f)) ∧
        (∀ f, ∫ ω, I f ω ∂P = 0) ∧
        (∀ f g, ProbabilityTheory.covariance (I f) (I g) P = (inner ℂ f g).re) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Equivalence characterization of `IsHermitianSpectralGaussianIntegral`. -/
@[simp, grind =]
theorem isHermitianSpectralGaussianIntegral_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (P : Measure Ω) :
    IsHermitianSpectralGaussianIntegral I P ↔
      ProbabilityTheory.IsGaussianProcess I P ∧
        (∀ f, Measurable (I f)) ∧
        (∀ f, ∫ ω, I f ω ∂P = 0) ∧
        (∀ f g, ProbabilityTheory.covariance (I f) (I g) P = (inner ℂ f g).re) :=
  isHermitianSpectralGaussianIntegral_def I P

namespace IsHermitianSpectralGaussianIntegral

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {I : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ} {P : Measure Ω}

/-- Underlying probability-measure property. -/
theorem isProbabilityMeasure (hI : IsHermitianSpectralGaussianIntegral I P) :
    IsProbabilityMeasure P :=
  ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure hI.isGaussianProcess

/-- Each coordinate `I f` has a Gaussian distribution. -/
theorem hasGaussianLaw (hI : IsHermitianSpectralGaussianIntegral I P)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ProbabilityTheory.HasGaussianLaw (I f) P :=
  hI.isGaussianProcess.hasGaussianLaw_eval f

/-- Each coordinate `I f` is integrable. -/
theorem integrable (hI : IsHermitianSpectralGaussianIntegral I P)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    Integrable (I f) P :=
  have _ := hI.isProbabilityMeasure
  (hI.hasGaussianLaw f).memLp_two.integrable one_le_two

/-- Each coordinate `I f` lies in `L²(P)`. -/
theorem memLp_two (hI : IsHermitianSpectralGaussianIntegral I P)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    MemLp (I f) 2 P :=
  (hI.hasGaussianLaw f).memLp_two

/-- Variance of `I f` equals `‖f‖ ^ 2`. -/
theorem variance_eq (hI : IsHermitianSpectralGaussianIntegral I P)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ProbabilityTheory.variance (I f) P = ‖f‖ ^ 2 := by
  rw [← ProbabilityTheory.covariance_self (hI.measurable f).aemeasurable, hI.covariance_eq,
    re_inner_Lp_self]

/-- **Spectral isometry**: `∫ ω, (I f ω) ^ 2 ∂P = ‖f‖ ^ 2`. -/
theorem integral_sq (hI : IsHermitianSpectralGaussianIntegral I P)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ∫ ω, (I f ω) ^ 2 ∂P = ‖f‖ ^ 2 := by
  rw [← ProbabilityTheory.variance_of_integral_eq_zero (hI.measurable f).aemeasurable
    (hI.integral_eq_zero f), hI.variance_eq]

/-- Almost-everywhere vanishing at `0`: `I 0 =ᵐ[P] 0`. -/
theorem ae_zero (hI : IsHermitianSpectralGaussianIntegral I P) :
    I 0 =ᵐ[P] 0 := by
  have _ := hI.isProbabilityMeasure
  have hvar : ProbabilityTheory.variance (I 0) P = 0 := by
    rw [hI.variance_eq, norm_zero, zero_pow two_ne_zero]
  have h := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero (hI.memLp_two 0) hvar
  filter_upwards [h] with ω hω
  rw [hω, hI.integral_eq_zero 0]
  rfl

/-- Almost-everywhere additivity: `I (f + g) =ᵐ[P] I f + I g`. -/
theorem ae_add (hI : IsHermitianSpectralGaussianIntegral I P)
    (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    I (f + g) =ᵐ[P] I f + I g := by
  have _ := hI.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ I (f + g) ω - (I f ω + I g ω)
  have hZ_mem : MemLp Z 2 P := (hI.memLp_two (f + g)).sub ((hI.memLp_two f).add (hI.memLp_two g))
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    have hsub : ∫ ω, (I (f + g) ω - (I f ω + I g ω)) ∂P =
        (∫ ω, I (f + g) ω ∂P) - ∫ ω, (I f ω + I g ω) ∂P :=
      integral_sub (hI.integrable (f + g)) ((hI.integrable f).add (hI.integrable g))
    have hadd : ∫ ω, (I f ω + I g ω) ∂P = (∫ ω, I f ω ∂P) + ∫ ω, I g ω ∂P :=
      integral_add (hI.integrable f) (hI.integrable g)
    change ∫ ω, (I (f + g) ω - (I f ω + I g ω)) ∂P = 0
    rw [hsub, hadd, hI.integral_eq_zero, hI.integral_eq_zero, hI.integral_eq_zero]
    ring
  have hcov1 : ProbabilityTheory.covariance (I (f + g)) (I f + I g) P =
      (inner ℂ (f + g) f).re + (inner ℂ (f + g) g).re := by
    rw [ProbabilityTheory.covariance_add_right (hI.memLp_two (f + g))
      (hI.memLp_two f) (hI.memLp_two g), hI.covariance_eq, hI.covariance_eq]
  have hsym : (inner ℂ g f).re = (inner ℂ f g).re := by
    rw [← inner_conj_symm f g, Complex.conj_re]
  have hZ_var : ProbabilityTheory.variance Z P = 0 := by
    change ProbabilityTheory.variance (I (f + g) - (I f + I g)) P = 0
    rw [ProbabilityTheory.variance_sub (hI.memLp_two (f + g))
        ((hI.memLp_two f).add (hI.memLp_two g)),
      ProbabilityTheory.variance_add (hI.memLp_two f) (hI.memLp_two g),
      hI.variance_eq, hI.variance_eq, hI.variance_eq, hcov1, hI.covariance_eq,
      ← re_inner_Lp_self (f + g), ← re_inner_Lp_self f, ← re_inner_Lp_self g]
    simp only [inner_add_left, inner_add_right, Complex.add_re, hsym]
    ring
  have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hZ_mem hZ_var
  filter_upwards [hae] with ω hω
  dsimp only [Z] at hω
  rw [hZ_mean] at hω
  simp only [Pi.add_apply]
  linarith

/-- Almost-everywhere real homogeneity: `I (c • f) =ᵐ[P] c • I f`. -/
theorem ae_smul (hI : IsHermitianSpectralGaussianIntegral I P) (c : ℝ)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    I (c • f) =ᵐ[P] c • I f := by
  have _ := hI.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ I (c • f) ω - c * I f ω
  have hZ_mem : MemLp Z 2 P := (hI.memLp_two (c • f)).sub ((hI.memLp_two f).const_mul c)
  have hZ_mean : ∫ ω, Z ω ∂P = 0 := by
    change ∫ ω, (I (c • f) ω - c * I f ω) ∂P = 0
    rw [integral_sub (hI.integrable (c • f)) ((hI.integrable f).const_mul c),
      integral_const_mul, hI.integral_eq_zero, hI.integral_eq_zero]
    ring
  have hc_inner_left : ∀ g : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (inner ℂ (c • f) g).re = c * (inner ℂ f g).re := fun g ↦ by
    have hsm : c • f = (c : ℂ) • f := rfl
    rw [hsm, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have hc_inner_right : ∀ g : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (inner ℂ g (c • f)).re = c * (inner ℂ g f).re := fun g ↦ by
    have hsm : c • f = (c : ℂ) • f := rfl
    rw [hsm, inner_smul_right, Complex.re_ofReal_mul]
  have hZ_var : ProbabilityTheory.variance Z P = 0 := by
    change ProbabilityTheory.variance (I (c • f) - fun ω ↦ c * I f ω) P = 0
    rw [ProbabilityTheory.variance_sub (hI.memLp_two (c • f)) ((hI.memLp_two f).const_mul c),
      ProbabilityTheory.variance_const_mul c (I f) P, hI.variance_eq, hI.variance_eq,
      ProbabilityTheory.covariance_const_mul_right c, hI.covariance_eq,
      ← re_inner_Lp_self (c • f), ← re_inner_Lp_self f,
      hc_inner_left (c • f), hc_inner_right f, hc_inner_left f]
    ring
  have hae := ProbabilityTheory.ae_eq_integral_of_variance_eq_zero hZ_mem hZ_var
  filter_upwards [hae] with ω hω
  dsimp only [Z] at hω
  rw [hZ_mean] at hω
  simp only [Pi.smul_apply, smul_eq_mul]
  linarith

/-- Almost-everywhere negation: `I (-f) =ᵐ[P] -I f`. -/
theorem ae_neg (hI : IsHermitianSpectralGaussianIntegral I P)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    I (-f) =ᵐ[P] -I f := by
  have h := hI.ae_smul (-1) f
  simpa using h

/-- Almost-everywhere subtraction: `I (f - g) =ᵐ[P] I f - I g`. -/
theorem ae_sub (hI : IsHermitianSpectralGaussianIntegral I P)
    (f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    I (f - g) =ᵐ[P] I f - I g := by
  rw [sub_eq_add_neg]
  filter_upwards [hI.ae_add f (-g), hI.ae_neg g] with ω hω1 hω2
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hω1 hω2 ⊢
  rw [hω1, hω2, sub_eq_add_neg]

/-- Almost-everywhere finite linearity over `Finset`:
`I (∑ i ∈ s, F i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, I (F i) ω`. -/
theorem ae_finset_sum (hI : IsHermitianSpectralGaussianIntegral I P)
    {ι : Type*} (s : Finset ι) (F : ι → Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    I (∑ i ∈ s, F i) =ᵐ[P] fun ω ↦ ∑ i ∈ s, I (F i) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [hI.ae_zero] with ω hω
    simpa using hω
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [hI.ae_add (F a) (∑ i ∈ s, F i), ih] with ω hω1 hω2
    rw [hω1, Pi.add_apply, hω2, Finset.sum_insert ha]

private lemma norm_sq_Lp_eq_integral (g : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ‖g‖ ^ 2 = ∫ ξ : ℝ × ℝ, ‖g ξ‖ ^ 2 := by
  rw [← re_inner_Lp_self g, re_inner_Lp_eq_integral]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (g ξ)

/-- Integral formula for the squared $L^2$ norm of a real linear combination in `L²(ℝ²; ℂ)`. -/
theorem norm_sq_sum_smul_Lp_eq_integral {n : ℕ}
    (f : Fin n → Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (t : Fin n → ℝ) :
    ‖∑ j : Fin n, t j • f j‖ ^ 2 =
      ∫ ξ : ℝ × ℝ, ‖∑ j : Fin n, (t j : ℂ) * f j ξ‖ ^ 2 := by
  rw [norm_sq_Lp_eq_integral]
  have hae : (⇑(∑ j : Fin n, t j • f j) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ ∑ j : Fin n, (t j : ℂ) * f j ξ := by
    induction n with
    | zero =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with ξ hξ
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hξ ⊢
      rw [hξ]
      simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have ih' := ih (fun j ↦ f j.castSucc) (fun j ↦ t j.castSucc)
      have ha := Lp.coeFn_add (∑ j : Fin m, t j.castSucc • f j.castSucc)
        (t (Fin.last m) • f (Fin.last m))
      have hs := Lp.coeFn_smul (t (Fin.last m)) (f (Fin.last m))
      filter_upwards [ih', ha, hs] with ξ hξ1 hξ2 hξ3
      simp only [Pi.add_apply, Pi.smul_apply] at hξ2 hξ3
      rw [hξ2, hξ1, hξ3, Fin.sum_univ_castSucc, Complex.real_smul]
  refine integral_congr_ae ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ]

/-- **Finite-dimensional Gaussian characteristic function** of `I`: for any `f : Fin n → L²(ℝ²; ℂ)`
and `t : Fin n → ℝ`,
`E[exp(i ∑ j, t_j I(f_j))] = exp(-1/2 * ‖∑ j, t_j f_j‖²)`. -/
theorem integral_exp_sum_mul (hI : IsHermitianSpectralGaussianIntegral I P) {n : ℕ}
    (f : Fin n → Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (t : Fin n → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ j : Fin n, t j * I (f j) ω : ℝ) : ℂ)) ∂P =
      Complex.exp (-(1 / 2 : ℂ) * ((‖∑ j : Fin n, t j • f j‖ ^ 2 : ℝ) : ℂ)) := by
  have _ := hI.isProbabilityMeasure
  let g : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := ∑ j : Fin n, t j • f j
  have hlin : (fun ω ↦ ∑ j : Fin n, t j * I (f j) ω) =ᵐ[P] I g := by
    have hsum := hI.ae_finset_sum Finset.univ (fun j ↦ t j • f j)
    have hsm : ∀ j : Fin n, I (t j • f j) =ᵐ[P] fun ω ↦ t j * I (f j) ω :=
      fun j ↦ hI.ae_smul (t j) (f j)
    have hall : ∀ᵐ ω ∂P, ∀ j : Fin n, I (t j • f j) ω = t j * I (f j) ω :=
      ae_all_iff.mpr hsm
    filter_upwards [hsum, hall] with ω hω1 hω2
    rw [hω1]
    exact Finset.sum_congr rfl fun j _ ↦ (hω2 j).symm
  have hint_eq : (∫ ω, Complex.exp (Complex.I * ((∑ j : Fin n, t j * I (f j) ω : ℝ) : ℂ)) ∂P) =
      ∫ ω, Complex.exp (Complex.I * (I g ω : ℂ)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hlin] with ω hω
    rw [hω]
  have hcf : (∫ ω, Complex.exp (Complex.I * (I g ω : ℂ)) ∂P) =
      charFun (P.map (I g)) 1 := by
    rw [charFun_apply_real,
      integral_map (hI.measurable g).aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp [mul_comm]
  have hlaw : P.map (I g) = ProbabilityTheory.gaussianReal (∫ ω, I g ω ∂P)
      (ProbabilityTheory.variance (I g) P).toNNReal :=
    (hI.hasGaussianLaw g).map_eq_gaussianReal
  rw [hint_eq, hcf, hlaw, hI.integral_eq_zero g, hI.variance_eq g,
    ProbabilityTheory.charFun_gaussianReal]
  have hnn : (‖g‖ ^ 2).toNNReal = ‖g‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    one_pow, mul_one, hnn]
  dsimp only [g]
  congr 1
  ring

/-- Spectral integral form of the finite-dimensional characteristic function of `I`. -/
theorem integral_exp_sum_mul_eq_integral (hI : IsHermitianSpectralGaussianIntegral I P) {n : ℕ}
    (f : Fin n → Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (t : Fin n → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ j : Fin n, t j * I (f j) ω : ℝ) : ℂ)) ∂P =
      Complex.exp (-(1 / 2 : ℂ) *
        ((∫ ξ : ℝ × ℝ, ‖∑ j : Fin n, (t j : ℂ) * f j ξ‖ ^ 2 : ℝ) : ℂ)) := by
  rw [hI.integral_exp_sum_mul f t, norm_sq_sum_smul_Lp_eq_integral]

/-- **Real-linear isometry invariance in law**: if `U : L²(ℝ²; ℂ) →ₗᵢ[ℝ] L²(ℝ²; ℂ)` is a
real-linear isometry, then `(k, ω) ↦ I (U (F k)) ω` has the same path-space law as
`(k, ω) ↦ I (F k) ω`. -/
theorem map_comp_linearIsometry_real (hI : IsHermitianSpectralGaussianIntegral I P) {T : Type*}
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (F : T → Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    P.map (fun ω k ↦ I (U (F k)) ω) = P.map (fun ω k ↦ I (F k) ω) := by
  let K : T → T → ℝ := fun s t ↦ (inner ℂ (F s) (F t)).re
  have hcov_U : ∀ s t, ProbabilityTheory.covariance (fun ω ↦ I (U (F s)) ω)
      (fun ω ↦ I (U (F t)) ω) P = K s t := fun s t ↦ by
    rw [hI.covariance_eq]
    dsimp only [K]
    let _ : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :=
      InnerProductSpace.complexToReal
    have hre : ∀ u v : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
        (inner ℂ u v).re = InnerProductSpace.complexToReal.inner u v := fun _ _ ↦ rfl
    rw [hre, hre, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add U, U.norm_map, U.norm_map, U.norm_map]
  have hgp_U : ProbabilityTheory.IsGaussianProcess (fun k ω ↦ I (U (F k)) ω) P :=
    hI.isGaussianProcess.comp_right (U ∘ F)
  have hgp_F : ProbabilityTheory.IsGaussianProcess (fun k ω ↦ I (F k) ω) P :=
    hI.isGaussianProcess.comp_right F
  obtain ⟨hK₁, hlaw₁⟩ := ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    (X := fun k ω ↦ I (U (F k)) ω) (fun k ↦ hI.measurable (U (F k)))
    hgp_U (m := 0) (fun k ↦ hI.integral_eq_zero (U (F k))) hcov_U
  obtain ⟨hK₂, hlaw₂⟩ := ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    (X := fun k ω ↦ I (F k) ω) (fun k ↦ hI.measurable (F k))
    hgp_F (m := 0) (fun k ↦ hI.integral_eq_zero (F k))
    (fun s t ↦ hI.covariance_eq (F s) (F t))
  exact hlaw₁.trans hlaw₂.symm

/-- **Unitary (`ℂ`-linear isometry) invariance in law**: if `U : L²(ℝ²; ℂ) →ₗᵢ[ℂ] L²(ℝ²; ℂ)` is a
complex-linear isometry, then `(k, ω) ↦ I (U (F k)) ω` has the same path-space law as
`(k, ω) ↦ I (F k) ω`. -/
theorem map_comp_linearIsometry (hI : IsHermitianSpectralGaussianIntegral I P) {T : Type*}
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (F : T → Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    P.map (fun ω k ↦ I (U (F k)) ω) = P.map (fun ω k ↦ I (F k) ω) := by
  let U_real : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
    { toLinearMap := U.toLinearMap.restrictScalars ℝ
      norm_map' := U.norm_map }
  exact hI.map_comp_linearIsometry_real U_real F

end IsHermitianSpectralGaussianIntegral

/-! ### Canonical path-space realization -/

/-- Canonical sample space for the spectral Gaussian stochastic integral: functions
`L²(ℝ²; ℂ) → ℝ`. -/
abbrev SpectralSampleSpace : Type := Lp ℂ 2 (volume : Measure (ℝ × ℝ)) → ℝ

/-- Canonical centered Gaussian measure on `SpectralSampleSpace` with covariance
`(f, g) ↦ Re ⟪f, g⟫_ℂ`. -/
def canonicalSpectralLaw : Measure SpectralSampleSpace :=
  ProbabilityTheory.gaussianProcessLaw 0
    (fun f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ (inner ℂ f g).re)
    isCovarianceKernel_re_inner

/-- Definitional unfolding of `canonicalSpectralLaw`. -/
theorem canonicalSpectralLaw_def :
    canonicalSpectralLaw =
      ProbabilityTheory.gaussianProcessLaw 0
        (fun f g : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ↦ (inner ℂ f g).re)
        isCovarianceKernel_re_inner :=
  rfl

/-- Canonical spectral Gaussian stochastic integral evaluated by coordinate projection. -/
def canonicalSpectralIntegral (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (ω : SpectralSampleSpace) : ℝ :=
  ω f

/-- Definitional unfolding of `canonicalSpectralIntegral`. -/
theorem canonicalSpectralIntegral_def :
    canonicalSpectralIntegral = fun f (ω : SpectralSampleSpace) ↦ ω f := rfl

/-- Evaluation formula for `canonicalSpectralIntegral`. -/
@[simp, grind =]
theorem canonicalSpectralIntegral_apply (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (ω : SpectralSampleSpace) : canonicalSpectralIntegral f ω = ω f := rfl

/-- **Unconditional existence of a Hermitian spectral Gaussian stochastic integral**: the canonical
coordinate evaluation `canonicalSpectralIntegral` under `canonicalSpectralLaw` on
`SpectralSampleSpace` satisfies `IsHermitianSpectralGaussianIntegral` under standard Lean axioms.
-/
theorem isHermitianSpectralGaussianIntegral_canonical :
    IsHermitianSpectralGaussianIntegral canonicalSpectralIntegral canonicalSpectralLaw where
  isGaussianProcess := ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw _ _ _
  measurable f := measurable_pi_apply f
  integral_eq_zero f := ProbabilityTheory.integral_eval_gaussianProcessLaw _ _ _ f
  covariance_eq f g := ProbabilityTheory.covariance_eval_gaussianProcessLaw _ _ _ f g

end SpectralGaussianIntegral

end Papers.arxiv_2406_03313
