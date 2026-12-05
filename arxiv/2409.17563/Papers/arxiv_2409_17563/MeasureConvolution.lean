module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Translation-based
   completeness on compact intervals", arXiv:2409.17563, https://arxiv.org/abs/2409.17563v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

import PaperLib.Analysis.Fourier.IdempotentMeasure.ComplexRadon
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.RegularSubmodule
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Complex Measure Convolution, Mean-Periodicity, and Compact-Interval Duality

This module formalizes convolution of complex-valued functions on `ℝ` with complex Borel measures,
mean-periodic continuous functions, the non-mean-periodicity of nonzero continuous integrable
functions via Fourier-Laplace analytic continuation and Weierstrass approximation, and the Riesz
representation and pushforward measure bridges on compact real intervals `Set.Icc α β`.

## Main declarations

* `TranslateCompleteness.complexMeasureConv`: pointwise convolution `(f * μ)(x) = ∫ f(x - t) dμ(t)`
  of `f : ℝ → ℂ` with `μ : ComplexMeasure ℝ`.
* `TranslateCompleteness.IsMeanPeriodic`: predicate expressing that `f : C(ℝ, ℂ)` admits a nonzero
  compactly supported complex Borel measure `μ` with `f * μ = 0`.
* `TranslateCompleteness.eq_zero_of_complexMeasureConv_eq_zero`: if `f : ℝ → ℂ` is continuous,
  integrable, and nonzero, and `μ : ComplexMeasure ℝ` has compactly supported variation with
  `f * μ = 0`, then `μ = 0`.
* `TranslateCompleteness.not_isMeanPeriodic_of_integrable`: every nonzero integrable continuous
  function `f : C(ℝ, ℂ)` is not mean-periodic.
* `TranslateCompleteness.topologicalClosure_eq_top_iff_forall_complexMeasure`: density of a
  `ℂ`-submodule `W ≤ C(Set.Icc α β, ℂ)` characterized by the vanishing of every complex Borel
  measure on `Set.Icc α β` annihilating `W`.
* `TranslateCompleteness.pushforwardIccMeasure`: pushforward of a complex Borel measure on
  `Set.Icc α β` along `Subtype.val : Set.Icc α β → ℝ`, together with its compact-support,
  injectivity, and integration identities.

## Source correspondence

* `main.tex`:
  * Section 1, lines 83–88 (convolution with compactly supported complex Borel measures and
    mean-periodic functions): `TranslateCompleteness.complexMeasureConv`,
    `TranslateCompleteness.IsMeanPeriodic`.
  * Section 2, `\label{lma:conv_el}` (lines 162–166):
    `TranslateCompleteness.eq_zero_of_complexMeasureConv_eq_zero`,
    `TranslateCompleteness.not_isMeanPeriodic_of_integrable`.
  * Section 2, lines 182–185 and 220–225 (Riesz representation duality on `C(I)` and compact
    interval measure pushforward):
    `TranslateCompleteness.topologicalClosure_eq_top_iff_forall_complexMeasure`,
    `TranslateCompleteness.pushforwardIccMeasure`,
    `TranslateCompleteness.isCompact_support_variation_pushforwardIccMeasure`,
    `TranslateCompleteness.pushforwardIccMeasure_eq_zero_iff`,
    `TranslateCompleteness.integral_pushforwardIccMeasure`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped CompactlySupported FourierTransform Polynomial RealInnerProductSpace

namespace TranslateCompleteness

/-! ### Complex measure convolution and mean-periodic functions -/

/-- Pointwise convolution `(f * μ)(x) = ∫ t, f (x - t) dμ(t)` of a function `f : ℝ → ℂ` with a
complex Borel measure `μ` on `ℝ`. -/
noncomputable def complexMeasureConv (f : ℝ → ℂ) (μ : MeasureTheory.ComplexMeasure ℝ)
    (x : ℝ) : ℂ :=
  ∫ᵛ t, f (x - t) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]

/-- Definitional formula for `complexMeasureConv`. -/
theorem complexMeasureConv_def (f : ℝ → ℂ) (μ : MeasureTheory.ComplexMeasure ℝ) :
    complexMeasureConv f μ = fun x ↦ ∫ᵛ t, f (x - t) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rfl

@[simp, grind =]
theorem complexMeasureConv_apply (f : ℝ → ℂ) (μ : MeasureTheory.ComplexMeasure ℝ) (x : ℝ) :
    complexMeasureConv f μ x = ∫ᵛ t, f (x - t) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rfl

@[simp, grind =]
theorem complexMeasureConv_zero_right (f : ℝ → ℂ) :
    complexMeasureConv f 0 = 0 := by
  ext x
  simp

@[simp, grind =]
theorem complexMeasureConv_zero_left (μ : MeasureTheory.ComplexMeasure ℝ) :
    complexMeasureConv 0 μ = 0 := by
  ext x
  simp

/-- A continuous function `f : C(ℝ, ℂ)` is mean-periodic if there exists a nonzero complex Borel
measure `μ` on `ℝ` with compactly supported variation whose convolution `f * μ` vanishes
identically on `ℝ`. -/
def IsMeanPeriodic (f : C(ℝ, ℂ)) : Prop :=
  ∃ μ : MeasureTheory.ComplexMeasure ℝ,
    IsCompact (MeasureTheory.Measure.support μ.variation) ∧
      μ ≠ 0 ∧ ∀ x : ℝ, complexMeasureConv f μ x = 0

/-- Definitional characterization of `IsMeanPeriodic`. -/
theorem isMeanPeriodic_def (f : C(ℝ, ℂ)) :
    IsMeanPeriodic f =
      (∃ μ : MeasureTheory.ComplexMeasure ℝ,
        IsCompact (MeasureTheory.Measure.support μ.variation) ∧
          μ ≠ 0 ∧ ∀ x : ℝ, complexMeasureConv f μ x = 0) := by
  rfl

@[simp, grind =]
theorem isMeanPeriodic_iff (f : C(ℝ, ℂ)) :
    IsMeanPeriodic f ↔
      ∃ μ : MeasureTheory.ComplexMeasure ℝ,
        IsCompact (MeasureTheory.Measure.support μ.variation) ∧
          μ ≠ 0 ∧ ∀ x : ℝ, complexMeasureConv f μ x = 0 := by
  rfl

/-! ### Vanishing of compactly supported complex measures under integrable convolution -/

private lemma integral_complexMeasure_eq_variation {X : Type*} [MeasurableSpace X]
    (μ : ComplexMeasure X) (g : X → ℂ) :
    ∫ᵛ t, g t ∂[ContinuousLinearMap.mul ℝ ℂ; μ] =
      ∫ t, g t * VectorMeasure.scalarRNDeriv μ μ.variation t ∂μ.variation := by
  conv_lhs =>
    rw [← VectorMeasure.withDensityᵥ_scalarRNDeriv μ μ.variation
      Measure.AbsolutelyContinuous.rfl]
  exact VectorMeasure.integral_mul_withDensityᵥ (VectorMeasure.integrable_scalarRNDeriv μ _)

private lemma exists_pos_ae_mem_Icc_of_isCompact_support (μ : ComplexMeasure ℝ)
    (hμ_supp : IsCompact (Measure.support μ.variation)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᵐ t ∂μ.variation, t ∈ Set.Icc (-R) R := by
  obtain ⟨C, hC⟩ := hμ_supp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), ?_⟩
  have hsub : Measure.support μ.variation ⊆ Set.Icc (-max C 1) (max C 1) := by
    intro t ht
    have hball : t ∈ Metric.closedBall (0 : ℝ) (max C 1) :=
      Metric.closedBall_subset_closedBall (le_max_left C 1) (hC ht)
    rwa [Real.closedBall_eq_Icc, zero_sub, zero_add] at hball
  exact Filter.Eventually.mono (Measure.support_mem_ae (μ := μ.variation)) fun _ ht ↦ hsub ht

private noncomputable def laplaceMoment (μ : ComplexMeasure ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (t : ℂ) ^ k * Complex.exp (z * (t : ℂ)) *
    VectorMeasure.scalarRNDeriv μ μ.variation t ∂μ.variation

private lemma fourier_mul_laplaceMoment_zero_eq_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) {μ : ComplexMeasure ℝ}
    (hconv : ∀ x : ℝ, complexMeasureConv f μ x = 0) (ξ : ℝ) :
    𝓕 f ξ * laplaceMoment μ 0 (-2 * ↑Real.pi * Complex.I * ↑ξ) = 0 := by
  set ρ : Measure ℝ := μ.variation
  set u : ℝ → ℂ := VectorMeasure.scalarRNDeriv μ ρ
  set c : ℂ := -2 * ↑Real.pi * Complex.I * ↑ξ
  have hc_norm : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ))‖ = 1 := fun x ↦ by
    have hcx : c * (x : ℂ) = ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [hcx, Complex.norm_exp_ofReal_mul_I]
  let Φ : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (c * (x : ℂ)) * f (x - t) * u t
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (volume.prod ρ) := by
    have h1 : Continuous (fun p : ℝ × ℝ ↦ Complex.exp (c * (p.1 : ℂ)) * f (p.1 - p.2)) :=
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
        (hf_cont.comp (continuous_fst.sub continuous_snd))
    have h2 : Measurable (fun p : ℝ × ℝ ↦ u p.2) :=
      (VectorMeasure.measurable_scalarRNDeriv μ ρ).comp measurable_snd
    exact (h1.measurable.mul h2).aestronglyMeasurable
  have hΦ_int : Integrable (Function.uncurry Φ) (volume.prod ρ) := by
    rw [integrable_prod_iff' hΦ_meas]
    refine ⟨ae_of_all ρ fun t ↦ ?_, ?_⟩
    · have hexp_f : Integrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) * f (x - t)) volume :=
        (hf_int.comp_sub_right t).bdd_mul
          (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ (hc_norm x).le)
      exact hexp_f.mul_const (u t)
    · change Integrable (fun t : ℝ ↦ ∫ x : ℝ, ‖Φ x t‖) ρ
      have hnorm_eq : (fun t : ℝ ↦ ∫ x : ℝ, ‖Φ x t‖) =
          fun t : ℝ ↦ (∫ y : ℝ, ‖f y‖) * ‖u t‖ := by
        ext t
        have hpt : (fun x : ℝ ↦ ‖Φ x t‖) = fun x : ℝ ↦ ‖f (x - t)‖ * ‖u t‖ := by
          ext x
          dsimp [Φ]
          rw [norm_mul, norm_mul, hc_norm x, one_mul]
        rw [hpt, integral_mul_const, integral_sub_right_eq_self (fun y : ℝ ↦ ‖f y‖) t]
      rw [hnorm_eq]
      exact (VectorMeasure.integrable_scalarRNDeriv μ ρ).norm.const_mul _
  have hswap : (∫ x : ℝ, (∫ t : ℝ, Φ x t ∂ρ)) = ∫ t : ℝ, (∫ x : ℝ, Φ x t) ∂ρ :=
    MeasureTheory.integral_integral_swap hΦ_int
  have hlhs : (∫ x : ℝ, (∫ t : ℝ, Φ x t ∂ρ)) = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.zero_apply]
    have hpull : (∫ t : ℝ, Φ x t ∂ρ) =
        Complex.exp (c * (x : ℂ)) * ∫ t : ℝ, f (x - t) * u t ∂ρ := by
      simp_rw [Φ, mul_assoc]
      exact integral_const_mul _ _
    rw [hpull, ← integral_complexMeasure_eq_variation μ (fun t ↦ f (x - t)),
      ← complexMeasureConv_apply, hconv x, mul_zero]
  have hrhs : (∫ t : ℝ, (∫ x : ℝ, Φ x t) ∂ρ) =
      𝓕 f ξ * laplaceMoment μ 0 c := by
    have hinner : ∀ t : ℝ, (∫ x : ℝ, Φ x t) =
        𝓕 f ξ * (Complex.exp (c * (t : ℂ)) * u t) := fun t ↦ by
      have hsplit : (fun x : ℝ ↦ Φ x t) =
          fun x : ℝ ↦ (Complex.exp (c * ((x - t : ℝ) : ℂ)) * f (x - t)) *
            (Complex.exp (c * (t : ℂ)) * u t) := by
        ext x
        have hexp : Complex.exp (c * (x : ℂ)) =
            Complex.exp (c * ((x - t : ℝ) : ℂ)) * Complex.exp (c * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        dsimp [Φ]
        rw [hexp]
        ring
      have hfour : (∫ y : ℝ, Complex.exp (c * (y : ℂ)) * f y) = 𝓕 f ξ := by
        rw [Real.fourier_real_eq_integral_exp_smul]
        congr 1
        ext y
        rw [smul_eq_mul]
        congr 2
        dsimp [c]
        push_cast
        ring
      rw [hsplit, integral_mul_const,
        integral_sub_right_eq_self (fun y : ℝ ↦ Complex.exp (c * (y : ℂ)) * f y) t, hfour]
    simp_rw [hinner]
    rw [integral_const_mul]
    congr 1
    simp only [laplaceMoment, pow_zero, one_mul]
    rfl
  rw [← hrhs, ← hswap, hlhs]

private lemma integrable_laplaceIntegrand (μ : ComplexMeasure ℝ) {R : ℝ} (hR : 0 < R)
    (hae : ∀ᵐ t ∂μ.variation, t ∈ Set.Icc (-R) R) (k : ℕ) (z : ℂ) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (z * (t : ℂ)) *
      VectorMeasure.scalarRNDeriv μ μ.variation t) μ.variation := by
  set ρ := μ.variation
  set u := VectorMeasure.scalarRNDeriv μ ρ
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (z * (t : ℂ)) * u t) ρ :=
    (((Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).measurable.mul
      (VectorMeasure.measurable_scalarRNDeriv μ ρ)).aestronglyMeasurable
  refine (integrable_const (R ^ k * Real.exp (‖z‖ * R))).mono' hmeas ?_
  filter_upwards [hae, VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with t ht hu1
  have htabs : |t| ≤ R := abs_le.mpr ht
  have hre : (z * (t : ℂ)).re ≤ ‖z‖ * R :=
    (Complex.re_le_norm (z * (t : ℂ))).trans <| by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left htabs (norm_nonneg z)
  calc ‖(t : ℂ) ^ k * Complex.exp (z * (t : ℂ)) * u t‖
      = |t| ^ k * Real.exp (z * (t : ℂ)).re * ‖u t‖ := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    _ ≤ R ^ k * Real.exp (‖z‖ * R) * 1 := by
        rw [hu1]
        gcongr
    _ = R ^ k * Real.exp (‖z‖ * R) := mul_one _

private lemma hasDerivAt_laplaceMoment (μ : ComplexMeasure ℝ) {R : ℝ} (hR : 0 < R)
    (hae : ∀ᵐ t ∂μ.variation, t ∈ Set.Icc (-R) R) (k : ℕ) (z₀ : ℂ) :
    HasDerivAt (laplaceMoment μ k) (laplaceMoment μ (k + 1) z₀) z₀ := by
  set ρ := μ.variation
  set u := VectorMeasure.scalarRNDeriv μ ρ
  let F : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ k * Complex.exp (z * (t : ℂ)) * u t
  let F' : ℂ → ℝ → ℂ := fun z t ↦ (t : ℂ) ^ (k + 1) * Complex.exp (z * (t : ℂ)) * u t
  let B : ℝ := R ^ (k + 1) * Real.exp ((‖z₀‖ + 1) * R)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.ball z₀ 1)
    (F := F) (F' := F') (bound := fun _ : ℝ ↦ B)
    (Metric.ball_mem_nhds z₀ zero_lt_one) ?_ ?_ ?_ ?_ (integrable_const B) ?_).2
  · exact Eventually.of_forall fun z ↦
      (((Complex.continuous_ofReal.pow k).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).measurable.mul
        (VectorMeasure.measurable_scalarRNDeriv μ ρ)).aestronglyMeasurable
  · exact integrable_laplaceIntegrand μ hR hae k z₀
  · exact (((Complex.continuous_ofReal.pow (k + 1)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).measurable.mul
      (VectorMeasure.measurable_scalarRNDeriv μ ρ)).aestronglyMeasurable
  · filter_upwards [hae, VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with t ht hu1
    intro z hz
    have htabs : |t| ≤ R := abs_le.mpr ht
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hdist : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
      linarith [norm_sub_norm_le z z₀]
    have hre : (z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * R :=
      (Complex.re_le_norm (z * (t : ℂ))).trans <| by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_right hz_norm (abs_nonneg t)).trans
          (mul_le_mul_of_nonneg_left htabs (by positivity))
    calc ‖F' z t‖
        = |t| ^ (k + 1) * Real.exp (z * (t : ℂ)).re * ‖u t‖ := by
          dsimp [F']
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      _ ≤ R ^ (k + 1) * Real.exp ((‖z₀‖ + 1) * R) * 1 := by
          rw [hu1]
          gcongr
      _ = B := mul_one _
  · refine ae_of_all ρ fun t z _ ↦ ?_
    have hd := (((hasDerivAt_id z).mul_const (t : ℂ)).cexp.const_mul
      ((t : ℂ) ^ k)).mul_const (u t)
    refine hd.congr_deriv ?_
    dsimp [F']
    rw [pow_succ]
    ring

private lemma laplaceMoment_zero_eq_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf_ne : f ≠ 0) {μ : ComplexMeasure ℝ} {R : ℝ} (hR : 0 < R)
    (hae : ∀ᵐ t ∂μ.variation, t ∈ Set.Icc (-R) R)
    (hconv : ∀ x : ℝ, complexMeasureConv f μ x = 0) :
    ∀ z : ℂ, laplaceMoment μ 0 z = 0 := by
  have hF_ne : 𝓕 f ≠ 0 := fun hF0 ↦ hf_ne (hf_cont.eq_zero_of_fourier_eq_zero hf_int hF0)
  obtain ⟨ξ₀, hξ₀⟩ := Function.ne_iff.mp hF_ne
  have hF_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf_int
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.isOpen_iff.mp (isOpen_ne.preimage hF_cont) ξ₀ hξ₀
  set c₀ : ℂ := -2 * ↑Real.pi * Complex.I
  have hc₀_ne : c₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  set z₀ : ℂ := c₀ * ↑ξ₀
  let ξSeq : ℕ → ℝ := fun n ↦ ξ₀ + ((n : ℝ) + 1)⁻¹
  let zSeq : ℕ → ℂ := fun n ↦ c₀ * ↑(ξSeq n)
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 ξ₀) := by
    simpa [ξSeq] using (tendsto_const_nhds (x := ξ₀)).add hinv_tendsto
  have hz_tendsto : Tendsto zSeq atTop (𝓝 z₀) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto ξ₀).comp hξ_tendsto)
  have hz_ne : ∀ n : ℕ, zSeq n ≠ z₀ := fun n h_eq ↦ by
    have hξ_eq : (ξSeq n : ℂ) = (ξ₀ : ℂ) := mul_left_cancel₀ hc₀_ne h_eq
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hreal_eq : ξSeq n = ξ₀ := Complex.ofReal_injective hξ_eq
    linarith [show ξSeq n = ξ₀ + ((n : ℝ) + 1)⁻¹ from rfl]
  have hz_nhds : Tendsto zSeq atTop (𝓝[≠] z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz_tendsto, Eventually.of_forall hz_ne⟩
  have hev_zero : ∀ᶠ (n : ℕ) in atTop, laplaceMoment μ 0 (zSeq n) = 0 := by
    have hev_lt : ∀ᶠ (n : ℕ) in atTop, ((n : ℝ) + 1)⁻¹ < δ :=
      hinv_tendsto.eventually (gt_mem_nhds hδ_pos)
    filter_upwards [hev_lt] with n hn
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hmem : ξSeq n ∈ Metric.ball ξ₀ δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hsub : ξSeq n - ξ₀ = ((n : ℝ) + 1)⁻¹ := by ring
      rw [hsub, abs_of_pos hpos]
      exact hn
    have hF_nz : 𝓕 f (ξSeq n) ≠ 0 := hδ hmem
    have hprod := fourier_mul_laplaceMoment_zero_eq_zero hf_cont hf_int hconv (ξSeq n)
    exact (mul_eq_zero.mp hprod).resolve_left hF_nz
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, laplaceMoment μ 0 z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hnU, hn0⟩ := ((hz_nhds.eventually hU).and hev_zero).exists
    exact ⟨zSeq n, hnU, hn0⟩
  have hdiff : Differentiable ℂ (laplaceMoment μ 0) :=
    fun z ↦ (hasDerivAt_laplaceMoment μ hR hae 0 z).differentiableAt
  have hana : AnalyticOnNhd ℂ (laplaceMoment μ 0) Set.univ :=
    hdiff.differentiableOn.analyticOnNhd isOpen_univ
  intro z
  exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z₀) hfreq (Set.mem_univ z)

private lemma integral_pow_eq_zero_of_laplaceMoment_zero (μ : ComplexMeasure ℝ) {R : ℝ}
    (hR : 0 < R) (hae : ∀ᵐ t ∂μ.variation, t ∈ Set.Icc (-R) R)
    (h0 : ∀ z : ℂ, laplaceMoment μ 0 z = 0) :
    ∀ k : ℕ, ∫ t : ℝ, (t : ℂ) ^ k *
      VectorMeasure.scalarRNDeriv μ μ.variation t ∂μ.variation = 0 := by
  have hall : ∀ k : ℕ, ∀ z : ℂ, laplaceMoment μ k z = 0 := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro z
      have h1 := hasDerivAt_laplaceMoment μ hR hae k z
      have h2 : HasDerivAt (laplaceMoment μ k) 0 z := by
        rw [funext ih]
        exact hasDerivAt_const z (0 : ℂ)
      exact h1.unique h2
  intro k
  have hk0 := hall k 0
  simp only [laplaceMoment, zero_mul, Complex.exp_zero, mul_one] at hk0
  exact hk0

private lemma integrable_and_integral_polynomial_eq_zero (μ : ComplexMeasure ℝ) {R : ℝ}
    (hR : 0 < R) (hae : ∀ᵐ t ∂μ.variation, t ∈ Set.Icc (-R) R)
    (hmom : ∀ k : ℕ, ∫ t : ℝ, (t : ℂ) ^ k *
      VectorMeasure.scalarRNDeriv μ μ.variation t ∂μ.variation = 0)
    (p : ℝ[X]) :
    Integrable (fun t : ℝ ↦ Complex.ofReal (Polynomial.eval t p) *
      VectorMeasure.scalarRNDeriv μ μ.variation t) μ.variation ∧
      ∫ t : ℝ, Complex.ofReal (Polynomial.eval t p) *
        VectorMeasure.scalarRNDeriv μ μ.variation t ∂μ.variation = 0 := by
  set ρ := μ.variation
  set u := VectorMeasure.scalarRNDeriv μ ρ
  refine Polynomial.induction_on' p ?_ ?_
  · intro p₁ p₂ ⟨hp₁_int, hp₁_zero⟩ ⟨hp₂_int, hp₂_zero⟩
    have hfun : (fun t : ℝ ↦ Complex.ofReal (Polynomial.eval t (p₁ + p₂)) * u t) =
        fun t : ℝ ↦ Complex.ofReal (Polynomial.eval t p₁) * u t +
          Complex.ofReal (Polynomial.eval t p₂) * u t := by
      ext t
      rw [Polynomial.eval_add, Complex.ofReal_add, add_mul]
    rw [hfun]
    exact ⟨hp₁_int.add hp₂_int, by rw [integral_add hp₁_int hp₂_int, hp₁_zero, hp₂_zero, add_zero]⟩
  · intro n a
    have hpow := integrable_laplaceIntegrand μ hR hae n 0
    simp only [zero_mul, Complex.exp_zero, mul_one] at hpow
    have hfun : (fun t : ℝ ↦ Complex.ofReal (Polynomial.eval t (Polynomial.monomial n a)) * u t) =
        fun t : ℝ ↦ (a : ℂ) * ((t : ℂ) ^ n * u t) := by
      ext t
      rw [Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
    rw [hfun]
    exact ⟨hpow.const_mul (a : ℂ), by rw [integral_const_mul, hmom n, mul_zero]⟩

/-- If a nonzero continuous integrable function `f : ℝ → ℂ` has identically vanishing convolution
with a complex Borel measure `μ` on `ℝ` whose variation has compact support, then `μ = 0`. -/
theorem eq_zero_of_complexMeasureConv_eq_zero {f : ℝ → ℂ} (hf_cont : Continuous f)
    (hf_int : MeasureTheory.Integrable f MeasureTheory.volume) (hf_ne : f ≠ 0)
    {μ : MeasureTheory.ComplexMeasure ℝ}
    (hμ_supp : IsCompact (MeasureTheory.Measure.support μ.variation))
    (hconv : ∀ x : ℝ, complexMeasureConv f μ x = 0) :
    μ = 0 := by
  obtain ⟨R, hR, hae⟩ := exists_pos_ae_mem_Icc_of_isCompact_support μ hμ_supp
  have h0 := laplaceMoment_zero_eq_zero hf_cont hf_int hf_ne hR hae hconv
  have hmom := integral_pow_eq_zero_of_laplaceMoment_zero μ hR hae h0
  set ρ := μ.variation
  set u := VectorMeasure.scalarRNDeriv μ ρ
  refine VectorMeasure.eq_zero_of_integral_eq_zero_on_compactlySupported μ fun g ↦ ?_
  rw [integral_complexMeasure_eq_variation]
  suffices hnorm0 : ‖∫ t : ℝ, (g t : ℂ) * u t ∂ρ‖ ≤ 0 by
    exact norm_le_zero_iff.mp hnorm0
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  set M : ℝ := ρ.real Set.univ + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R g g.continuous.continuousOn
    (ε / M) (div_pos hε hM_pos)
  obtain ⟨hp_int, hp_zero⟩ := integrable_and_integral_polynomial_eq_zero μ hR hae hmom p
  obtain ⟨Cg, hCg⟩ := g.hasCompactSupport.exists_bound_of_continuous g.continuous
  have hg_int : Integrable (fun t : ℝ ↦ (g t : ℂ) * u t) ρ :=
    (VectorMeasure.integrable_scalarRNDeriv μ ρ).bdd_mul
      (Complex.continuous_ofReal.comp g.continuous).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Complex.norm_real]; exact hCg t)
  have hdiff : (∫ t : ℝ, (g t : ℂ) * u t ∂ρ) =
      ∫ t : ℝ, ((g t : ℂ) - Complex.ofReal (Polynomial.eval t p)) * u t ∂ρ := by
    simp_rw [sub_mul]
    rw [integral_sub hg_int hp_int, hp_zero, sub_zero]
  rw [hdiff]
  calc ‖∫ t : ℝ, ((g t : ℂ) - Complex.ofReal (Polynomial.eval t p)) * u t ∂ρ‖
      ≤ ∫ t : ℝ, ‖((g t : ℂ) - Complex.ofReal (Polynomial.eval t p)) * u t‖ ∂ρ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, (ε / M) ∂ρ := by
        refine integral_mono_ae ?_ (integrable_const (ε / M)) ?_
        · simp_rw [sub_mul]
          exact (hg_int.sub hp_int).norm
        · filter_upwards [hae, VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ] with t ht hu1
          rw [norm_mul, hu1, mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_sub_comm]
          exact (hp t ht).le
    _ = ρ.real Set.univ * (ε / M) := by rw [integral_const, smul_eq_mul]
    _ ≤ M * (ε / M) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_pos hε hM_pos).le
        dsimp [M]; linarith
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- Every nonzero continuous integrable function `f : C(ℝ, ℂ)` is not mean-periodic. -/
theorem not_isMeanPeriodic_of_integrable (f : C(ℝ, ℂ))
    (hf_int : MeasureTheory.Integrable f MeasureTheory.volume) (hf_ne : (f : ℝ → ℂ) ≠ 0) :
    ¬ IsMeanPeriodic f := by
  rintro ⟨μ, hμ_supp, hμ_ne, hconv⟩
  exact hμ_ne (eq_zero_of_complexMeasureConv_eq_zero f.continuous hf_int hf_ne hμ_supp hconv)

/-! ### Complex Riesz representation duality and pushforward from a compact interval -/

/-- Density of a `ℂ`-submodule `W` of `C(Set.Icc α β, ℂ)` is equivalent to the vanishing of every
complex Borel measure on `Set.Icc α β` that annihilates `W`. -/
theorem topologicalClosure_eq_top_iff_forall_complexMeasure {α β : ℝ}
    (W : Submodule ℂ C(Set.Icc α β, ℂ)) :
    W.topologicalClosure = ⊤ ↔
      ∀ μ : MeasureTheory.ComplexMeasure (Set.Icc α β),
        (∀ g ∈ W, ∫ᵛ t, g t ∂[ContinuousLinearMap.mul ℝ ℂ; μ] = 0) → μ = 0 := by
  constructor
  · intro hW μ hμ
    let Λ : StrongDual ℂ C(Set.Icc α β, ℂ) := VectorMeasure.integralContinuousMap μ
    have hclosed : IsClosed {f : C(Set.Icc α β, ℂ) | Λ f = 0} :=
      isClosed_eq Λ.continuous continuous_const
    have hsub : (W : Set C(Set.Icc α β, ℂ)) ⊆ {f : C(Set.Icc α β, ℂ) | Λ f = 0} := by
      intro g hg
      rw [mem_ofPred_eq, VectorMeasure.integralContinuousMap_apply]
      exact hμ g hg
    have hcl : (W.topologicalClosure : Set C(Set.Icc α β, ℂ)) ⊆
        {f : C(Set.Icc α β, ℂ) | Λ f = 0} := by
      rw [Submodule.topologicalClosure_coe]
      exact closure_minimal hsub hclosed
    refine VectorMeasure.eq_zero_of_integral_eq_zero_on_continuousMap μ fun f ↦ ?_
    have hf_mem : f ∈ W.topologicalClosure := by
      rw [hW]
      exact Submodule.mem_top
    simpa [Λ, VectorMeasure.integralContinuousMap_apply] using hcl hf_mem
  · intro h
    by_contra hne
    have hex : ∃ f₀ : C(Set.Icc α β, ℂ), f₀ ∉ W.topologicalClosure := by
      by_contra hall
      push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨f₀, hf₀⟩ := hex
    set q₀ : C(Set.Icc α β, ℂ) ⧸ W := Submodule.Quotient.mk f₀
    have hq₀_norm_ne : ‖q₀‖ ≠ 0 := by
      intro h0
      have hmem : f₀ ∈ closure (W.toAddSubgroup : Set C(Set.Icc α β, ℂ)) :=
        (QuotientAddGroup.norm_mk_eq_zero_iff_mem_closure (S := W.toAddSubgroup)).mp h0
      rw [Submodule.coe_toAddSubgroup, ← Submodule.topologicalClosure_coe] at hmem
      exact hf₀ hmem
    obtain ⟨φ, -, hφ_apply⟩ := exists_dual_vector ℂ q₀ hq₀_norm_ne
    let Λ : StrongDual ℂ C(Set.Icc α β, ℂ) :=
      (φ.toLinearMap.comp W.mkQ).mkContinuous ‖φ‖ fun f ↦ by
        dsimp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.mkQ_apply]
        exact (φ.le_opNorm (Submodule.Quotient.mk f)).trans
          (mul_le_mul_of_nonneg_left (Submodule.Quotient.norm_mk_le W f) (norm_nonneg φ))
    set ν := (MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv (X := Set.Icc α β)).symm Λ
    have hν_zero_on_W : ∀ g ∈ W,
        ∫ᵛ t, g t ∂[ContinuousLinearMap.mul ℝ ℂ;
          (ν : ComplexMeasure (Set.Icc α β))] = 0 := by
      intro g hg
      rw [← MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv_apply,
        (MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv
          (X := Set.Icc α β)).apply_symm_apply]
      have hqg : (Submodule.Quotient.mk g : C(Set.Icc α β, ℂ) ⧸ W) = 0 :=
        (Submodule.Quotient.mk_eq_zero W).mpr hg
      simp [Λ, hqg]
    have hcoe_zero : (ν : ComplexMeasure (Set.Icc α β)) = 0 := h _ hν_zero_on_W
    have hν_eq_zero : ν = 0 := Subtype.ext hcoe_zero
    have hΛ_zero : Λ = 0 := by
      have := congrArg
        (MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv (X := Set.Icc α β)) hν_eq_zero
      rwa [(MeasureTheory.ComplexRadon.toDualLinearIsometryEquiv
        (X := Set.Icc α β)).apply_symm_apply, LinearIsometryEquiv.map_zero] at this
    have hΛ_f₀ : Λ f₀ = (‖q₀‖ : ℂ) := by
      simpa [Λ, q₀] using hφ_apply
    have hnorm_zero : (‖q₀‖ : ℂ) = 0 := by
      rw [← hΛ_f₀, hΛ_zero, zero_apply]
    exact hq₀_norm_ne (Complex.ofReal_eq_zero.mp hnorm_zero)

/-- Pushforward of a complex Borel measure on the compact interval `Set.Icc α β` to `ℝ` along
`Subtype.val : Set.Icc α β → ℝ`. -/
noncomputable def pushforwardIccMeasure {α β : ℝ}
    (μ : MeasureTheory.ComplexMeasure (Set.Icc α β)) : MeasureTheory.ComplexMeasure ℝ :=
  μ.map Subtype.val

/-- Definitional formula for `pushforwardIccMeasure`. -/
theorem pushforwardIccMeasure_def {α β : ℝ}
    (μ : MeasureTheory.ComplexMeasure (Set.Icc α β)) :
    pushforwardIccMeasure μ = μ.map Subtype.val := by
  rfl

/-- The variation of `pushforwardIccMeasure μ` is the pushforward of `μ.variation` along
`Subtype.val`. -/
theorem variation_pushforwardIccMeasure {α β : ℝ}
    (μ : MeasureTheory.ComplexMeasure (Set.Icc α β)) :
    (pushforwardIccMeasure μ).variation = μ.variation.map Subtype.val :=
  (isClosed_Icc (a := α) (b := β)).isClosedEmbedding_subtypeVal.measurableEmbedding.variation_map

/-- The variation of `pushforwardIccMeasure μ` assigns measure zero to the complement of
`Set.Icc α β`. -/
theorem variation_pushforwardIccMeasure_compl {α β : ℝ}
    (μ : MeasureTheory.ComplexMeasure (Set.Icc α β)) :
    (pushforwardIccMeasure μ).variation (Set.Icc α β)ᶜ = 0 := by
  rw [variation_pushforwardIccMeasure,
    Measure.map_apply measurable_subtype_coe isClosed_Icc.measurableSet.compl]
  have hpre : (Subtype.val : Set.Icc α β → ℝ) ⁻¹' (Set.Icc α β)ᶜ = ∅ := by
    ext x
    simp
  rw [hpre, measure_empty]

/-- The topological support of `(pushforwardIccMeasure μ).variation` is compact. -/
theorem isCompact_support_variation_pushforwardIccMeasure {α β : ℝ}
    (μ : MeasureTheory.ComplexMeasure (Set.Icc α β)) :
    IsCompact (MeasureTheory.Measure.support (pushforwardIccMeasure μ).variation) := by
  have hsub : Measure.support (pushforwardIccMeasure μ).variation ⊆ Set.Icc α β :=
    Measure.support_subset_of_isClosed isClosed_Icc
      (ae_iff.mpr (variation_pushforwardIccMeasure_compl μ))
  exact IsCompact.of_isClosed_subset isCompact_Icc Measure.isClosed_support hsub

@[simp, grind =]
theorem pushforwardIccMeasure_eq_zero_iff {α β : ℝ}
    (μ : MeasureTheory.ComplexMeasure (Set.Icc α β)) :
    pushforwardIccMeasure μ = 0 ↔ μ = 0 := by
  constructor
  · intro h
    ext s hs
    have hemb := (isClosed_Icc (a := α) (b := β)).isClosedEmbedding_subtypeVal.measurableEmbedding
    have hs_img : MeasurableSet ((Subtype.val : Set.Icc α β → ℝ) '' s) :=
      hemb.measurableSet_image.mpr hs
    have hmap := VectorMeasure.map_apply (v := μ) measurable_subtype_coe hs_img
    rw [← pushforwardIccMeasure_def, h, zero_apply,
      Set.preimage_image_eq s Subtype.val_injective] at hmap
    exact hmap.symm
  · rintro rfl
    exact VectorMeasure.map_zero Subtype.val

@[simp, grind =]
theorem integral_pushforwardIccMeasure {α β : ℝ}
    (μ : MeasureTheory.ComplexMeasure (Set.Icc α β)) (h : ℝ → ℂ) :
    ∫ᵛ t, h t ∂[ContinuousLinearMap.mul ℝ ℂ; pushforwardIccMeasure μ] =
      ∫ᵛ t, h t.1 ∂[ContinuousLinearMap.mul ℝ ℂ; μ] :=
  (isClosed_Icc (a := α) (b := β)).isClosedEmbedding_subtypeVal.integral_map_vectorMeasure

/-- Convolution of `f : ℝ → ℂ` against `pushforwardIccMeasure μ` integrates `t ↦ f (x - t.1)`
against `μ` on `Set.Icc α β`. -/
theorem complexMeasureConv_pushforwardIccMeasure {α β : ℝ} (f : ℝ → ℂ)
    (μ : MeasureTheory.ComplexMeasure (Set.Icc α β)) (x : ℝ) :
    complexMeasureConv f (pushforwardIccMeasure μ) x =
      ∫ᵛ t, f (x - t.1) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [complexMeasureConv_apply, integral_pushforwardIccMeasure]

end TranslateCompleteness
