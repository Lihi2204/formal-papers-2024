module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineSobolev
public import Papers.arxiv_2407_06806.SecondOrder

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Antipersistence, Fubini Hyperuniformity, and Product Kernels

Formalization of Remark 1 (`\label{rem:anipers}`, `main.tex` lines 224–235) and the
$d$-dimensional product-kernel hyperuniformity remark (`main.tex` lines 302–307) for
`arXiv:2407.06806`:

1. **One-dimensional `W^{1,1}(ℝ)` antipersistence and hyperuniformity**: if `f =ᵐ g'` for
   `g ∈ W^{1,1}(ℝ)`, then `f ∈ L^1(ℝ)` with `∫ f = 0`, the shot-noise drift vanishes
   (`shotNoiseDriftReal ν f = 0`), the moving average `idMovingAverageReal ν f t` is centered,
   and by Fubini's theorem the self-convolution `t ↦ ∫ x, f (-x) * f (t - x)` is integrable
   with total integral `(∫ f) ^ 2`, yielding hyperuniformity of the covariance.
2. **Multidimensional Fubini hyperuniformity**: integrability and total integral `(∫ f) ^ 2` of
   the self-convolution on `ℝ^d`, and `IsHyperuniformCovariance` for `idMovingAverage d ν f`
   whenever `IsAntipersistentKernel f`.
3. **Product kernels `f(x) = ∏ j, f_j(x_j)` for `1 ≤ d`**: `L^1`, `L^2`, and product-integral
   factorization on `EuclideanSpace ℝ (Fin d)`, deducing `IsAntipersistentKernel`, centeredness,
   and `IsHyperuniformCovariance` when each `f_j` is a.e. the weak derivative of
   `g_j ∈ W^{1,1}(ℝ)`.

## Main declarations

* `integral_eq_zero_of_ae_eq_gradient`, `shotNoiseDriftReal_eq_zero_of_ae_eq_gradient`,
  `integral_idMovingAverageReal_eq_zero_of_ae_eq_gradient`.
* `integrable_and_integral_self_conv_real`, `hyperuniform_covariance_idMovingAverageReal`,
  `hyperuniform_covariance_idMovingAverageReal_of_ae_eq_gradient`.
* `integrable_and_integral_self_conv`, `isHyperuniformCovariance_idMovingAverage`,
  `isHyperuniformCovariance_covariance_idMovingAverage`.
* `integrable_prod_euclideanSpace`, `integral_prod_euclideanSpace`,
  `memLp_two_prod_euclideanSpace`, `isAntipersistentKernel_prod_of_ae_eq_gradient`,
  `integral_idMovingAverage_prod_eq_zero_of_ae_eq_gradient`,
  `isHyperuniformCovariance_idMovingAverage_prod_of_ae_eq_gradient`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2407_06806

/-! ### Self-convolution Fubini identity on translation-invariant groups -/

section SelfConvGen

private lemma integrable_and_integral_self_conv_gen {E : Type*} [AddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] [MeasurableSub₂ E]
    {μE : Measure E} [SigmaFinite μE] [μE.IsAddLeftInvariant] [μE.IsNegInvariant]
    {f : E → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f μE) :
    Integrable (fun t : E ↦ ∫ x : E, f (-x) * f (t - x) ∂μE) μE ∧
      ∫ t : E, (∫ x : E, f (-x) * f (t - x) ∂μE) ∂μE = (∫ x : E, f x ∂μE) ^ 2 := by
  let F : E × E → ℝ := fun p ↦ f (-p.1) * f (p.2 - p.1)
  have hF_meas : Measurable F :=
    (hf_meas.comp measurable_fst.neg).mul (hf_meas.comp (measurable_snd.sub measurable_fst))
  have hsub_mp (x : E) : MeasurePreserving (fun t : E ↦ t - x) μE μE := by
    simpa only [sub_eq_add_neg, add_comm] using measurePreserving_add_left μE (-x)
  have hsub_emb (x : E) : MeasurableEmbedding (fun t : E ↦ t - x) :=
    (MeasurableEquiv.subRight x).measurableEmbedding
  have hneg_emb : MeasurableEmbedding (fun x : E ↦ -x) :=
    (MeasurableEquiv.neg E).measurableEmbedding
  have hfx (x : E) : Integrable (fun t : E ↦ f (t - x)) μE :=
    (hsub_mp x).integrable_comp_of_integrable hf1
  have hF_int : Integrable F (μE.prod μE) := by
    rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x ↦ (hfx x).const_mul (f (-x)), ?_⟩
    have hnorm_eq : (fun x : E ↦ ∫ t : E, ‖f (-x) * f (t - x)‖ ∂μE) =
        fun x : E ↦ |f (-x)| * ∫ u : E, ‖f u‖ ∂μE := funext fun x ↦ by
      simp_rw [norm_mul, Real.norm_eq_abs, integral_const_mul,
        (hsub_mp x).integral_comp (hsub_emb x) (fun u : E ↦ |f u|)]
    rw [hnorm_eq]
    exact ((Measure.measurePreserving_neg μE).integrable_comp_of_integrable hf1.norm).mul_const _
  refine ⟨hF_int.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hF_int]
  have hinner (x : E) :
      ∫ t : E, f (-x) * f (t - x) ∂μE = f (-x) * ∫ u : E, f u ∂μE := by
    rw [integral_const_mul, (hsub_mp x).integral_comp (hsub_emb x) f]
  simp_rw [hinner, integral_mul_const,
    (Measure.measurePreserving_neg μE).integral_comp hneg_emb f, sq]

end SelfConvGen

/-! ### 1D Remark 1 (`\label{rem:anipers}`, `main.tex` lines 224–235) -/

section Remark1Real

/-- If `f : ℝ → ℝ` agrees almost everywhere with the weak gradient of `g ∈ W^{1,1}(ℝ)`, then
`f ∈ L^1(ℝ)` and `∫_ℝ f(x) dx = 0`. -/
theorem integral_eq_zero_of_ae_eq_gradient
    {g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1} {f : ℝ → ℝ}
    (hf : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ)) :
    Integrable f volume ∧ ∫ x : ℝ, f x = 0 :=
  ⟨(TauCeti.W1p.integrable_gradient_w11 g).congr hf.symm,
    (integral_congr_ae hf).trans (TauCeti.W1p.integral_gradient_eq_zero g)⟩

/-- For `f =ᵐ g'` with `g ∈ W^{1,1}(ℝ)`, the 1D shot-noise drift vanishes:
`shotNoiseDriftReal ν f = 0`. -/
theorem shotNoiseDriftReal_eq_zero_of_ae_eq_gradient (ν : Measure ℝ)
    {g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1} {f : ℝ → ℝ}
    (hf : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ)) :
    shotNoiseDriftReal ν f = 0 := by
  rw [shotNoiseDriftReal_def, (integral_eq_zero_of_ae_eq_gradient hf).2, zero_mul]

/-- For `f =ᵐ g'` with `g ∈ W^{1,1}(ℝ)`, the 1D moving average `idMovingAverageReal ν f t` is
centered (`𝔼[X(t)] = 0`) without centering `ν`. -/
theorem integral_idMovingAverageReal_eq_zero_of_ae_eq_gradient
    {ν : Measure ℝ} [SigmaFinite ν] {g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ))
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    ∫ θ, idMovingAverageReal ν f t θ ∂(levyControlMeasureReal ν).poissonLaw = 0 :=
  have ⟨hf1, hf0⟩ := integral_eq_zero_of_ae_eq_gradient hf
  integral_idMovingAverageReal_of_integral_f_eq_zero hf_meas hf1 hν1 hf0 t

/-- **1D Fubini self-convolution identity**: for `f ∈ L^1(ℝ)`, the self-convolution
`t ↦ ∫_ℝ f(-x) f(t - x) dx` is integrable on `ℝ` with total integral `(∫_ℝ f(x) dx)^2`. -/
theorem integrable_and_integral_self_conv_real {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf1 : Integrable f volume) :
    Integrable (fun t : ℝ ↦ ∫ x : ℝ, f (-x) * f (t - x)) volume ∧
      ∫ t : ℝ, (∫ x : ℝ, f (-x) * f (t - x)) = (∫ x : ℝ, f x) ^ 2 :=
  integrable_and_integral_self_conv_gen hf_meas hf1

/-- **1D Fubini hyperuniformity** (`\label{rem:anipers}` item 2): for an antipersistent kernel
`f ∈ L^1(ℝ) ∩ L^2(ℝ)` (`∫ f = 0`) and `ν` with finite first and second absolute moments, the
covariance `C(t) = 𝔼[X(0) X(t)]` is integrable on `ℝ` with `∫_ℝ C(t) dt = 0`. -/
theorem hyperuniform_covariance_idMovingAverageReal {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hf0 : ∫ x : ℝ, f x = 0) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) :
    Integrable (fun t : ℝ ↦
      ∫ θ, idMovingAverageReal ν f 0 θ * idMovingAverageReal ν f t θ
        ∂(levyControlMeasureReal ν).poissonLaw) volume ∧
      ∫ t : ℝ, (∫ θ, idMovingAverageReal ν f 0 θ * idMovingAverageReal ν f t θ
        ∂(levyControlMeasureReal ν).poissonLaw) = 0 := by
  have hcov : (fun t : ℝ ↦ ∫ θ, idMovingAverageReal ν f 0 θ * idMovingAverageReal ν f t θ
      ∂(levyControlMeasureReal ν).poissonLaw) =
      fun t : ℝ ↦ (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : ℝ, f (-x) * f (t - x) :=
    funext fun t ↦ integral_mul_idMovingAverageReal_of_integral_f_eq_zero
      hf_meas hf1 hf2 hν1 hν2 hf0 t
  have hconv := integrable_and_integral_self_conv_real hf_meas hf1
  rw [hcov]
  refine ⟨hconv.1.const_mul _, ?_⟩
  rw [integral_const_mul, hconv.2, hf0]
  ring

/-- **1D Fubini hyperuniformity for weak-derivative kernels**: corollary of
`hyperuniform_covariance_idMovingAverageReal` when `f =ᵐ g'` for `g ∈ W^{1,1}(ℝ)`. -/
theorem hyperuniform_covariance_idMovingAverageReal_of_ae_eq_gradient
    {ν : Measure ℝ} [SigmaFinite ν] {g : TauCeti.W1p (volume : Measure ℝ) ⊤ 1} {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf : f =ᵐ[volume] (TauCeti.W1p.gradient g : ℝ → ℝ))
    (hf2 : MemLp f 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) :
    Integrable (fun t : ℝ ↦
      ∫ θ, idMovingAverageReal ν f 0 θ * idMovingAverageReal ν f t θ
        ∂(levyControlMeasureReal ν).poissonLaw) volume ∧
      ∫ t : ℝ, (∫ θ, idMovingAverageReal ν f 0 θ * idMovingAverageReal ν f t θ
        ∂(levyControlMeasureReal ν).poissonLaw) = 0 :=
  have ⟨hf1, hf0⟩ := integral_eq_zero_of_ae_eq_gradient hf
  hyperuniform_covariance_idMovingAverageReal hf_meas hf1 hf2 hf0 hν1 hν2

end Remark1Real

/-! ### Multi-dimensional Fubini hyperuniformity on `ℝ^d` -/

section Remark1Euclidean

/-- **`d`-dimensional Fubini self-convolution identity**: for `f ∈ L^1(ℝ^d)`, the
self-convolution `t ↦ ∫_{ℝ^d} f(-x) f(t - x) dx` is integrable on `ℝ^d` with total integral
`(∫_{ℝ^d} f(x) dx)^2`. -/
theorem integrable_and_integral_self_conv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hf1 : Integrable f volume) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      ∫ x : EuclideanSpace ℝ (Fin d), f (-x) * f (t - x)) volume ∧
      ∫ t : EuclideanSpace ℝ (Fin d),
        (∫ x : EuclideanSpace ℝ (Fin d), f (-x) * f (t - x)) =
        (∫ x : EuclideanSpace ℝ (Fin d), f x) ^ 2 :=
  integrable_and_integral_self_conv_gen hf_meas hf1

/-- **`d`-dimensional Fubini hyperuniformity** (product expectation form): for an antipersistent
kernel `f ∈ L^2(ℝ^d)` and `ν` with finite first and second absolute moments, the covariance
function `t ↦ 𝔼[X(0) X(t)]` satisfies `IsHyperuniformCovariance`. -/
theorem isHyperuniformCovariance_idMovingAverage {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hant : IsAntipersistentKernel f) (hf2 : MemLp f 2 volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) :
    IsHyperuniformCovariance (fun t ↦
      ∫ θ, idMovingAverage d ν f 0 θ * idMovingAverage d ν f t θ
        ∂(levyControlMeasure d ν).poissonLaw) := by
  obtain ⟨hf1, hf0⟩ := isAntipersistentKernel_iff.mp hant
  have hcov : (fun t ↦ ∫ θ, idMovingAverage d ν f 0 θ * idMovingAverage d ν f t θ
      ∂(levyControlMeasure d ν).poissonLaw) =
      fun t ↦ (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : EuclideanSpace ℝ (Fin d), f (-x) * f (t - x) :=
    funext fun t ↦ integral_mul_idMovingAverage_of_integral_f_eq_zero
      hf_meas hf1 hf2 hν1 hν2 hf0 t
  have hconv := integrable_and_integral_self_conv hf_meas hf1
  rw [isHyperuniformCovariance_iff, hcov]
  refine ⟨hconv.1.const_mul _, ?_⟩
  rw [integral_const_mul, hconv.2, hf0]
  ring

/-- **`d`-dimensional Fubini hyperuniformity** (`cov` form): for an antipersistent kernel
`f ∈ L^2(ℝ^d)` and `ν` with finite first and second absolute moments,
`t ↦ cov[X(0), X(t)]` satisfies `IsHyperuniformCovariance`. -/
theorem isHyperuniformCovariance_covariance_idMovingAverage {d : ℕ} {ν : Measure ℝ}
    [SigmaFinite ν] {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hant : IsAntipersistentKernel f) (hf2 : MemLp f 2 volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) :
    IsHyperuniformCovariance (fun t ↦
      cov[idMovingAverage d ν f 0, idMovingAverage d ν f t;
        (levyControlMeasure d ν).poissonLaw]) := by
  obtain ⟨hf1, hf0⟩ := isAntipersistentKernel_iff.mp hant
  have hcov : (fun t ↦
      cov[idMovingAverage d ν f 0, idMovingAverage d ν f t;
        (levyControlMeasure d ν).poissonLaw]) =
      fun t ↦ (∫ y : ℝ, y ^ 2 ∂ν) * ∫ x : EuclideanSpace ℝ (Fin d), f (-x) * f (t - x) :=
    funext fun t ↦ covariance_idMovingAverage hf_meas hf1 hf2 hν1 hν2 t
  have hconv := integrable_and_integral_self_conv hf_meas hf1
  rw [isHyperuniformCovariance_iff, hcov]
  refine ⟨hconv.1.const_mul _, ?_⟩
  rw [integral_const_mul, hconv.2, hf0]
  ring

end Remark1Euclidean

/-! ### Product kernels `f(x) = ∏ j, f_j(x_j)` for `1 ≤ d` (`main.tex` lines 302–307) -/

section ProductKernels

private lemma measurable_prod_euclideanSpace {d : ℕ} {h : Fin d → ℝ → ℝ}
    (hm : ∀ j, Measurable (h j)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j, h j (x j)) :=
  Finset.measurable_prod Finset.univ fun j _ ↦
    (hm j).comp (EuclideanSpace.proj j).continuous.measurable

/-- A finite product `x ↦ ∏ j, h_j(x_j)` of `L^1(ℝ)` functions is integrable on
`EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_prod_euclideanSpace {d : ℕ} {h : Fin d → ℝ → ℝ}
    (hh : ∀ j, Integrable (h j) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j, h j (x j)) volume := by
  have hpi : Integrable (fun y : Fin d → ℝ ↦ ∏ j, h j (y j)) volume :=
    Integrable.fintype_prod hh
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).integrable_comp_of_integrable hpi

/-- Factorization of the `d`-dimensional Lebesgue integral of a product kernel on
`EuclideanSpace ℝ (Fin d)`: `∫_{ℝ^d} (∏ j, h_j(x_j)) dx = ∏ j, ∫_ℝ h_j(u) du`. -/
theorem integral_prod_euclideanSpace {d : ℕ} (h : Fin d → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin d), (∏ j, h j (x j)) = ∏ j, ∫ u : ℝ, h j u := by
  have hcomp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
    (Fin d)).integral_comp' (fun y : Fin d → ℝ ↦ ∏ j, h j (y j))
  exact hcomp.trans (MeasureTheory.integral_fintype_prod_volume_eq_prod h)

/-- A finite product `x ↦ ∏ j, h_j(x_j)` of measurable `L^2(ℝ)` functions lies in
`L^2(EuclideanSpace ℝ (Fin d))`. -/
theorem memLp_two_prod_euclideanSpace {d : ℕ} {h : Fin d → ℝ → ℝ}
    (hm : ∀ j, Measurable (h j)) (h2 : ∀ j, MemLp (h j) 2 volume) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j, h j (x j)) 2 volume := by
  have hsq : ∀ j, Integrable (fun u : ℝ ↦ h j u ^ 2) volume := fun j ↦
    (memLp_two_iff_integrable_sq (hm j).aestronglyMeasurable).mp (h2 j)
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∏ j, h j (x j)) ^ 2) volume := by
    simpa only [Finset.prod_pow] using integrable_prod_euclideanSpace hsq
  exact (memLp_two_iff_integrable_sq
    (measurable_prod_euclideanSpace hm).aestronglyMeasurable).mpr hint_sq

/-- If `1 ≤ d` and each `f_j` agrees a.e. with the weak gradient of `g_j ∈ W^{1,1}(ℝ)`, then
the product kernel `x ↦ ∏ j, f_j(x_j)` is antipersistent on `ℝ^d` (`main.tex` lines 302–307). -/
theorem isAntipersistentKernel_prod_of_ae_eq_gradient {d : ℕ} (hd : 1 ≤ d)
    {g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1} {f : Fin d → ℝ → ℝ}
    (hf : ∀ j, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ)) :
    IsAntipersistentKernel (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j, f j (x j)) := by
  have h1 : ∀ j, Integrable (f j) volume := fun j ↦
    (integral_eq_zero_of_ae_eq_gradient (hf j)).1
  have h0 : ∀ j, ∫ u : ℝ, f j u = 0 := fun j ↦
    (integral_eq_zero_of_ae_eq_gradient (hf j)).2
  refine isAntipersistentKernel_iff.mpr ⟨integrable_prod_euclideanSpace h1, ?_⟩
  rw [integral_prod_euclideanSpace]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (h0 ⟨0, hd⟩)

/-- If `1 ≤ d` and each `f_j =ᵐ g_j'` with `g_j ∈ W^{1,1}(ℝ)`, then the product-kernel moving
average `idMovingAverage d ν (fun x ↦ ∏ j, f_j(x_j)) t` is centered (`𝔼[X(t)] = 0`). -/
theorem integral_idMovingAverage_prod_eq_zero_of_ae_eq_gradient {d : ℕ} (hd : 1 ≤ d)
    {ν : Measure ℝ} [SigmaFinite ν] {g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1}
    {f : Fin d → ℝ → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hfg : ∀ j, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ))
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ θ, idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) t θ
      ∂(levyControlMeasure d ν).poissonLaw = 0 := by
  obtain ⟨hf1, hf0⟩ :=
    isAntipersistentKernel_iff.mp (isAntipersistentKernel_prod_of_ae_eq_gradient hd hfg)
  exact integral_idMovingAverage_of_integral_f_eq_zero
    (measurable_prod_euclideanSpace hf_meas) hf1 hν1 hf0 t

/-- **Product-kernel hyperuniformity for `1 ≤ d`** (`main.tex` lines 302–307): if `1 ≤ d`,
`f_j =ᵐ g_j'` with `g_j ∈ W^{1,1}(ℝ)`, and `f_j ∈ L^2(ℝ)` for all `j`, then the covariance
function of `idMovingAverage d ν (fun x ↦ ∏ j, f_j(x_j))` satisfies
`IsHyperuniformCovariance`. -/
theorem isHyperuniformCovariance_idMovingAverage_prod_of_ae_eq_gradient {d : ℕ} (hd : 1 ≤ d)
    {ν : Measure ℝ} [SigmaFinite ν] {g : Fin d → TauCeti.W1p (volume : Measure ℝ) ⊤ 1}
    {f : Fin d → ℝ → ℝ} (hf_meas : ∀ j, Measurable (f j))
    (hfg : ∀ j, f j =ᵐ[volume] (TauCeti.W1p.gradient (g j) : ℝ → ℝ))
    (hf2 : ∀ j, MemLp (f j) 2 volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) :
    IsHyperuniformCovariance (fun t ↦
      ∫ θ, idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) 0 θ *
        idMovingAverage d ν (fun x ↦ ∏ j, f j (x j)) t θ
        ∂(levyControlMeasure d ν).poissonLaw) :=
  isHyperuniformCovariance_idMovingAverage (measurable_prod_euclideanSpace hf_meas)
    (isAntipersistentKernel_prod_of_ae_eq_gradient hd hfg)
    (memLp_two_prod_euclideanSpace hf_meas hf2) hν1 hν2

end ProductKernels

end Papers.arxiv_2407_06806
