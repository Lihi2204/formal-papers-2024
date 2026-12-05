module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v1), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2408_17387.KrigingKernel

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Conditional Gaussian Characteristic Functions and One-Step Conditioning

This module defines the conditional Gaussian characteristic function property
`HasCondGaussianCharFun` for continuous-path processes valued in `C(T, ℝ)`, proves the base case
from prior independence, establishes one-step Gaussian conditioning and conditional integration
formulas for noisy observations at adapted design points, and extracts Banach-space conditional
mean and covariance identities on `C(T, ℝ)` and `C(T × T, ℝ)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_17387

open MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped ENNReal NNReal Real Topology ProbabilityTheory

section PrivateHelpers

private lemma sum_insert_lin {T : Type*} [DecidableEq T] (I : Finset T) (ξ : I → ℝ)
    (a : T) (η : ℝ) (g : T → ℝ) :
    ∑ u : ↥(insert a I),
        ((if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) + (if u.1 = a then η else 0)) * g u.1 =
      η * g a + ∑ t : I, ξ t * g t.1 := by
  have h1 : ∑ u : ↥(insert a I), (if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) * g u.1 =
      ∑ t : I, ξ t * g t.1 := by
    rw [Finset.sum_coe_sort (insert a I) (fun x ↦ (if h : x ∈ I then ξ ⟨x, h⟩ else 0) * g x),
      ← Finset.sum_subset (Finset.subset_insert a I)]
    · rw [← Finset.sum_coe_sort I]; exact Finset.sum_congr rfl fun t _ ↦ by simp [t.2]
    · intro x _ hx; simp [hx]
  have h2 : ∑ u : ↥(insert a I), (if u.1 = a then η else 0) * g u.1 = η * g a := by
    rw [Finset.sum_coe_sort (insert a I) (fun x ↦ (if x = a then η else 0) * g x)]; simp
  simp_rw [add_mul, Finset.sum_add_distrib, h1, h2, add_comm]

private lemma sum_insert_quad {T : Type*} [DecidableEq T] (I : Finset T) (ξ : I → ℝ)
    (a : T) (η : ℝ) {k : T × T → ℝ} (hksym : ∀ s t, k (s, t) = k (t, s)) :
    ∑ u : ↥(insert a I), ∑ v : ↥(insert a I),
        ((if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) + (if u.1 = a then η else 0)) *
        ((if h : v.1 ∈ I then ξ ⟨v.1, h⟩ else 0) + (if v.1 = a then η else 0)) * k (u.1, v.1) =
      η ^ 2 * k (a, a) + 2 * η * (∑ t : I, ξ t * k (t.1, a)) +
        ∑ s : I, ∑ t : I, ξ s * ξ t * k (s.1, t.1) := by
  let w : ↥(insert a I) → ℝ :=
    fun u ↦ (if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) + (if u.1 = a then η else 0)
  have hinner : ∀ u : ↥(insert a I), ∑ v : ↥(insert a I), w u * w v * k (u.1, v.1) =
      w u * (η * k (u.1, a) + ∑ t : I, ξ t * k (u.1, t.1)) := fun u ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_insert_lin I ξ a η (fun y ↦ k (u.1, y))]
  change ∑ u : ↥(insert a I), ∑ v : ↥(insert a I), w u * w v * k (u.1, v.1) = _
  simp_rw [hinner]; rw [sum_insert_lin I ξ a η (fun x ↦ η * k (x, a) + ∑ t : I, ξ t * k (x, t.1))]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : η * ∑ t : I, ξ t * k (a, t.1) = η * ∑ t : I, ξ t * k (t.1, a) := by
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [hksym a t.1]
  have h2 : ∑ s : I, ξ s * (η * k (s.1, a)) = η * ∑ t : I, ξ t * k (t.1, a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ s : I, ξ s * ∑ t : I, ξ t * k (s.1, t.1) =
      ∑ s : I, ∑ t : I, ξ s * ξ t * k (s.1, t.1) := Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, h2, h3]; ring

private lemma norm_cexp_I_mul_real (r : ℝ) : ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

private lemma norm_cexp_gauss_le_one (a b : ℝ) (hb : 0 ≤ b) :
    ‖Complex.exp (Complex.I * (a : ℂ) - ((b / 2 : ℝ) : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_sub, Real.exp_le_one_iff]; linarith

private lemma integrable_of_norm_le_one {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {g : Ω → E} (hg : Measurable g) (hb : ∀ ω, ‖g ω‖ ≤ 1) :
    Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)

private lemma integrable_cexp_I_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (g ω : ℂ))) μ :=
  integrable_of_norm_le_one (Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp hg))) (fun ω ↦ by rw [norm_cexp_I_mul_real])

private lemma integral_cexp_gaussianReal_zero (σ η : ℝ) :
    ∫ y, Complex.exp (Complex.I * ↑(η * y)) ∂(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
      Complex.exp (-↑((η ^ 2 * σ ^ 2 : ℝ) / 2 : ℝ)) := by
  have hc := charFun_gaussianReal (μ := 0) (v := ⟨σ ^ 2, sq_nonneg σ⟩) η
  rw [charFun_apply_real] at hc
  rw [show (fun y : ℝ ↦ Complex.exp (Complex.I * ↑(η * y))) =
        fun y : ℝ ↦ Complex.exp (↑η * ↑y * Complex.I) by ext y; congr 1; push_cast; ring, hc]
  congr 1
  change ↑η * ↑(0 : ℝ) * Complex.I - ↑(σ ^ 2) * ↑η ^ 2 / 2 = -↑(((η ^ 2 * σ ^ 2 : ℝ) / 2 : ℝ))
  push_cast; ring

private lemma integral_cexp_stdGaussian (r : ℝ) :
    ∫ z, Complex.exp (Complex.I * ↑(r * z)) ∂(gaussianReal 0 1) =
      Complex.exp (-↑((r ^ 2 : ℝ) / 2 : ℝ)) := by
  have h1 : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := Subtype.ext (by norm_num)
  rw [h1]; simpa using integral_cexp_gaussianReal_zero 1 r

private lemma integral_sq_stdGaussian : ∫ z : ℝ, z ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv; simpa [id_eq, integral_id_gaussianReal] using hv

private lemma exists_simple_approx_tendsto {Ω T : Type*} {m : MeasurableSpace Ω}
    [MetricSpace T] [CompactSpace T] [Nonempty T] [MeasurableSpace T] [BorelSpace T]
    {X : Ω → T} (hX : Measurable[m] X) :
    ∃ (F : ℕ → Finset T) (Xr : ℕ → Ω → T), (∀ r, Measurable[m] (Xr r)) ∧
      (∀ r ω, Xr r ω ∈ F r) ∧ (∀ ω, Tendsto (fun r ↦ Xr r ω) atTop (𝓝 (X ω))) := by
  let : MeasurableSpace Ω := m
  let S : ℕ → SimpleFunc Ω T :=
    fun r ↦ SimpleFunc.approxOn X hX Set.univ (Classical.arbitrary T) trivial r
  exact ⟨fun r ↦ (S r).range, fun r ω ↦ S r ω, fun r ↦ (S r).measurable,
    fun r ω ↦ (S r).mem_range_self ω, fun ω ↦ SimpleFunc.tendsto_approxOn hX trivial (by simp)⟩

private lemma variance_linComb_eq_sum_cov {Ω T : Type*} {mΩ : MeasurableSpace Ω}
    [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {P : Measure Ω} {f : Ω → C(T, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    (I : Finset T) (ξ : I → ℝ) :
    ∫ ω, (∑ s : I, ξ s * (f ω s.1 - ∫ ω', f ω' s.1 ∂P)) ^ 2 ∂P =
      ∑ s : I, ∑ t : I, ξ s * ξ t * hf.covarianceContinuousMap (s.1, t.1) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hint : ∀ s t : I, Integrable (fun ω ↦ (ξ s * (f ω s.1 - ∫ ω', f ω' s.1 ∂P)) *
      (ξ t * (f ω t.1 - ∫ ω', f ω' t.1 ∂P))) P := fun s t ↦
    (((hf.hasGaussianLaw_eval s.1).memLp_two.sub (memLp_const _)).const_mul _).integrable_mul
      (((hf.hasGaussianLaw_eval t.1).memLp_two.sub (memLp_const _)).const_mul _)
  simp_rw [sq, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦ hint s t]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum _ fun t _ ↦ hint s t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [IsGaussianProcess.covarianceContinuousMap_apply, covariance, ← integral_const_mul]
  congr 1; ext ω; ring

private lemma measurable_cexp_eval_add_sum {Ω T : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [MeasurableSpace T] [BorelSpace T] {g : Ω → C(T, ℝ)} (hg : Measurable[m] g)
    {X : Ω → T} (hX : Measurable[m] X) (I : Finset T) (ξ : I → ℝ) (η : ℝ) :
    Measurable[m] (fun ω ↦ Complex.exp (Complex.I * ↑(η * g ω (X ω) + ∑ t : I, ξ t * g ω t.1))) :=
  Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.measurable_ofReal.comp
    ((measurable_const.mul (continuous_eval.measurable.comp (hg.prodMk hX))).add
      (Finset.measurable_sum _ fun t _ ↦
        measurable_const.mul ((ContinuousMap.measurable_eval t.1).comp hg)))))

private lemma measurable_gaussExp {Ω T : Type*} {m : MeasurableSpace Ω}
    [TopologicalSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    [MeasurableSpace T] [BorelSpace T] {μ : Ω → C(T, ℝ)} (hμ : Measurable[m] μ)
    {k : Ω → C(T × T, ℝ)} (hk : Measurable[m] k) {X : Ω → T} (hX : Measurable[m] X)
    (I : Finset T) (ξ : I → ℝ) (η σSq : ℝ) :
    Measurable[m] (fun ω ↦ Complex.exp (
      Complex.I * ↑(η * μ ω (X ω) + ∑ t : I, ξ t * μ ω t.1) -
      ↑(((η ^ 2 * (k ω (X ω, X ω) + σSq) + 2 * η * (∑ t : I, ξ t * k ω (t.1, X ω)) +
        ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)) : ℝ) / 2 : ℝ))) :=
  Complex.continuous_exp.measurable.comp
    ((measurable_const.mul (Complex.measurable_ofReal.comp
      ((measurable_const.mul (continuous_eval.measurable.comp (hμ.prodMk hX))).add
        (Finset.measurable_sum _ fun t _ ↦
          measurable_const.mul ((ContinuousMap.measurable_eval t.1).comp hμ))))).sub
      (Complex.measurable_ofReal.comp ((((measurable_const.mul ((continuous_eval.measurable.comp
          (hk.prodMk (hX.prodMk hX))).add measurable_const)).add (measurable_const.mul
        (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (continuous_eval.measurable.comp
          (hk.prodMk (measurable_const.prodMk hX)))))).add (Finset.measurable_sum _ fun s _ ↦
        Finset.measurable_sum _ fun t _ ↦ measurable_const.mul
          ((ContinuousMap.measurable_eval (s.1, t.1)).comp hk))).div_const 2)))

private lemma setIntegral_preimage_eq_of_integral_cexp_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {V : Ω → ℝ} (hV : Measurable V) {g₁ g₂ : Ω → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hb₁ : ∀ ω, 0 ≤ g₁ ω ∧ g₁ ω ≤ 2) (hb₂ : ∀ ω, 0 ≤ g₂ ω ∧ g₂ ω ≤ 2)
    (hchar : ∀ ζ : ℝ, ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * (g₁ ω : ℂ) ∂μ =
      ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * (g₂ ω : ℂ) ∂μ)
    {B : Set ℝ} (hB : MeasurableSet B) : ∫ ω in V ⁻¹' B, g₁ ω ∂μ = ∫ ω in V ⁻¹' B, g₂ ω ∂μ := by
  have hfin : ∀ g : Ω → ℝ, (∀ ω, 0 ≤ g ω ∧ g ω ≤ 2) →
      IsFiniteMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (g ω))) := fun g hb ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hb ω).2) (by
      rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have := hfin g₁ hb₁; have := hfin g₂ hb₂
  have hcalc : ∀ g : Ω → ℝ, Measurable g → (∀ ω, 0 ≤ g ω ∧ g ω ≤ 2) → ∀ ζ : ℝ,
      charFun ((μ.withDensity (fun ω ↦ ENNReal.ofReal (g ω))).map V) ζ =
        ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * (g ω : ℂ) ∂μ := fun g hg hb ζ ↦ by
    rw [charFun_apply_real, integral_map hV.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (f := fun ω ↦ ENNReal.ofReal (g ω))
        (ENNReal.measurable_ofReal.comp hg)
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext ω; rw [ENNReal.toReal_ofReal (hb ω).1, Complex.real_smul]; push_cast; ring_nf
  have hν : (μ.withDensity (fun ω ↦ ENNReal.ofReal (g₁ ω))).map V =
      (μ.withDensity (fun ω ↦ ENNReal.ofReal (g₂ ω))).map V :=
    Measure.ext_of_charFun (funext fun ζ ↦ by rw [hcalc g₁ hg₁ hb₁, hcalc g₂ hg₂ hb₂, hchar])
  have hmi : ∀ g : Ω → ℝ, Measurable g → (∀ ω, 0 ≤ g ω ∧ g ω ≤ 2) →
      ENNReal.ofReal (∫ ω in V ⁻¹' B, g ω ∂μ) =
        ((μ.withDensity (fun ω ↦ ENNReal.ofReal (g ω))).map V) B := fun g hg hb ↦ by
    rw [Measure.map_apply hV hB, withDensity_apply _ (hV hB),
      ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound hg.aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2)).integrableOn
        (Filter.Eventually.of_forall fun ω ↦ (hb ω).1)]
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (hV hB) fun ω _ ↦ (hb₁ ω).1)
    (setIntegral_nonneg (hV hB) fun ω _ ↦ (hb₂ ω).1)).mp
    ((hmi g₁ hg₁ hb₁).trans ((congrArg (fun m ↦ m B) hν).trans (hmi g₂ hg₂ hb₂).symm))

private lemma setIntegral_preimage_eq_of_integral_cexp_eq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {V : Ω → ℝ} (hV : Measurable V) {Z₁ Z₂ : Ω → ℂ} (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hb₁ : ∀ ω, ‖Z₁ ω‖ ≤ 1) (hb₂ : ∀ ω, ‖Z₂ ω‖ ≤ 1)
    (hchar : ∀ ζ : ℝ, ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * Z₁ ω ∂μ =
      ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * Z₂ ω ∂μ)
    {B : Set ℝ} (hB : MeasurableSet B) : ∫ ω in V ⁻¹' B, Z₁ ω ∂μ = ∫ ω in V ⁻¹' B, Z₂ ω ∂μ := by
  have hint_p : ∀ Z : Ω → ℂ, Measurable Z → (∀ ω, ‖Z ω‖ ≤ 1) → ∀ ζ : ℝ,
      Integrable (fun ω ↦ Complex.exp (Complex.I * ↑(ζ * V ω)) * Z ω) μ := fun Z hZ hb ζ ↦
    integrable_of_norm_le_one ((Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp (measurable_const.mul hV)))).mul hZ)
      (fun ω ↦ by rw [norm_mul, norm_cexp_I_mul_real, one_mul]; exact hb ω)
  have hconj : ∀ ζ : ℝ, ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * starRingEnd ℂ (Z₁ ω) ∂μ =
      ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * starRingEnd ℂ (Z₂ ω) ∂μ := fun ζ ↦ by
    have hrew : ∀ Z : Ω → ℂ, (fun ω ↦ Complex.exp (Complex.I * ↑(ζ * V ω)) * starRingEnd ℂ (Z ω)) =
        fun ω ↦ starRingEnd ℂ (Complex.exp (Complex.I * ↑((-ζ) * V ω)) * Z ω) := fun Z ↦ by
      ext ω; rw [map_mul, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal]
    rw [hrew Z₁, hrew Z₂, integral_conj, integral_conj, hchar (-ζ)]
  have hproj : ∀ (L : ℂ →L[ℝ] ℝ) (c s : ℂ) (_ : ∀ z, |L z| ≤ ‖z‖)
      (_ : ∀ z : ℂ, (L z : ℂ) = (z + s * starRingEnd ℂ z) * c),
      L (∫ ω in V ⁻¹' B, Z₁ ω ∂μ) = L (∫ ω in V ⁻¹' B, Z₂ ω ∂μ) := fun L c s hLb hLid ↦ by
    have hpart : ∀ Z : Ω → ℂ, Measurable Z → (∀ ω, ‖Z ω‖ ≤ 1) → ∀ ζ : ℝ,
        ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * ((L (Z ω) + 1 : ℝ) : ℂ) ∂μ =
          ((∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * Z ω ∂μ) +
            s * (∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) * starRingEnd ℂ (Z ω) ∂μ)) * c +
          ∫ ω, Complex.exp (Complex.I * ↑(ζ * V ω)) ∂μ := fun Z hZ hb ζ ↦ by
      have h1 := hint_p Z hZ hb ζ
      have h2 := hint_p (fun ω ↦ starRingEnd ℂ (Z ω)) (Complex.continuous_conj.measurable.comp hZ)
        (fun ω ↦ by rw [Complex.norm_conj]; exact hb ω) ζ
      have h12 : Integrable (fun a ↦ (Complex.exp (Complex.I * ↑(ζ * V a)) * Z a +
          s * (Complex.exp (Complex.I * ↑(ζ * V a)) * starRingEnd ℂ (Z a))) * c) μ :=
        (h1.add (h2.const_mul s)).mul_const c
      rw [← integral_const_mul, ← integral_add h1 (h2.const_mul s), ← integral_mul_const,
        ← integral_add h12 (integrable_cexp_I_mul (g := fun ω ↦ ζ * V ω) (measurable_const.mul hV))]
      congr 1; ext ω; push_cast; rw [hLid (Z ω)]; ring
    have heq := setIntegral_preimage_eq_of_integral_cexp_nonneg hV
      (g₁ := fun ω ↦ L (Z₁ ω) + 1) (g₂ := fun ω ↦ L (Z₂ ω) + 1)
      ((L.continuous.measurable.comp hZ₁).add measurable_const)
      ((L.continuous.measurable.comp hZ₂).add measurable_const)
      (fun ω ↦ by have := abs_le.mp (le_trans (hLb _) (hb₁ ω)); constructor <;> linarith)
      (fun ω ↦ by have := abs_le.mp (le_trans (hLb _) (hb₂ ω)); constructor <;> linarith)
      (fun ζ ↦ by rw [hpart Z₁ hZ₁ hb₁, hpart Z₂ hZ₂ hb₂, hchar, hconj]) hB
    have hadd : ∀ Z : Ω → ℂ, Measurable Z → (∀ ω, ‖Z ω‖ ≤ 1) →
        ∫ ω in V ⁻¹' B, (L (Z ω) + 1) ∂μ = L (∫ ω in V ⁻¹' B, Z ω ∂μ) + μ.real (V ⁻¹' B) :=
      fun Z hZ hb ↦ by
        have hZi := (integrable_of_norm_le_one (μ := μ) hZ hb).integrableOn (s := V ⁻¹' B)
        rw [integral_add (L.integrable_comp hZi) (integrableOn_const (C := (1 : ℝ))),
          L.integral_comp_comm hZi]; simp [Measure.real]
    rw [hadd Z₁ hZ₁ hb₁, hadd Z₂ hZ₂ hb₂] at heq; linarith
  exact Complex.ext
    (hproj Complex.reCLM (1 / 2) 1 Complex.abs_re_le_norm fun z ↦ by
      change (z.re : ℂ) = _; rw [one_mul, Complex.add_conj]; push_cast; ring)
    (hproj Complex.imCLM (1 / (2 * Complex.I)) (-1) Complex.abs_im_le_norm fun z ↦ by
      change (z.im : ℂ) = _; rw [neg_one_mul, ← sub_eq_add_neg, Complex.sub_conj]
      field_simp [Complex.I_ne_zero]; push_cast; ring)

private lemma setIntegral_comp_eq_stdGaussian_of_charFun
    {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {ι : Ω → α} (hι : Measurable ι)
    {Z : Ω → ℝ} (hZ : Measurable Z) {M Q : α → ℝ}
    (hM : Measurable M) (hQ : Measurable Q) (hQ_nn : ∀ a, 0 ≤ Q a)
    (hcf : ∀ (A : Set α), MeasurableSet A → ∀ r : ℝ,
      ∫ ω in ι ⁻¹' A, Complex.exp (Complex.I * ↑(r * Z ω)) ∂P =
      ∫ ω in ι ⁻¹' A, Complex.exp (Complex.I * ↑(r * M (ι ω)) -
        ↑((r ^ 2 * Q (ι ω) : ℝ) / 2 : ℝ)) ∂P)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : α × ℝ → E} (hF : StronglyMeasurable F) (hint : Integrable (fun ω ↦ F (ι ω, Z ω)) P) :
    Integrable (fun ω ↦ ∫ z, F (ι ω, M (ι ω) + Real.sqrt (Q (ι ω)) * z) ∂(gaussianReal 0 1)) P ∧
      ∀ A : Set α, MeasurableSet A →
        ∫ ω in ι ⁻¹' A, ∫ z, F (ι ω, M (ι ω) + Real.sqrt (Q (ι ω)) * z) ∂(gaussianReal 0 1) ∂P =
          ∫ ω in ι ⁻¹' A, F (ι ω, Z ω) ∂P := by
  let φ₁ : Ω → α × ℝ := fun ω ↦ (ι ω, Z ω)
  let Ψ : Ω × ℝ → ℝ := fun p ↦ M (ι p.1) + Real.sqrt (Q (ι p.1)) * p.2
  let φ₂ : Ω × ℝ → α × ℝ := fun p ↦ (ι p.1, Ψ p)
  have hΨ : Measurable Ψ := ((hM.comp hι).comp measurable_fst).add
    ((Real.continuous_sqrt.measurable.comp ((hQ.comp hι).comp measurable_fst)).mul measurable_snd)
  have hφ₁ : Measurable φ₁ := hι.prodMk hZ
  have hφ₂ : Measurable φ₂ := (hι.comp measurable_fst).prodMk hΨ
  have hM_eq : P.map φ₁ = (P.prod (gaussianReal 0 1)).map φ₂ := by
    let C := Set.image2 (· ×ˢ ·) {A : Set α | MeasurableSet A} {B : Set ℝ | MeasurableSet B}
    refine Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ Set.univ) generateFrom_prod.symm
      (IsPiSystem.prod (fun _ hA _ hA' _ ↦ Set.mem_ofPred.mpr
          ((Set.mem_ofPred.mp hA).inter (Set.mem_ofPred.mp hA')))
        (fun _ hB _ hB' _ ↦ Set.mem_ofPred.mpr
          ((Set.mem_ofPred.mp hB).inter (Set.mem_ofPred.mp hB'))))
      (Set.iUnion_const Set.univ) (fun _ ↦ Set.mem_image2.mpr ⟨Set.univ,
        Set.mem_ofPred.mpr MeasurableSet.univ, Set.univ, Set.mem_ofPred.mpr MeasurableSet.univ,
        Set.univ_prod_univ⟩) (fun _ ↦ by rw [Measure.map_apply hφ₁ MeasurableSet.univ]; simp) ?_
    rintro _ ⟨A, hA, B, hB, rfl⟩
    have hlaw : (P.restrict (ι ⁻¹' A)).map Z =
        ((P.restrict (ι ⁻¹' A)).prod (gaussianReal 0 1)).map Ψ := by
      refine Measure.ext_of_charFun (funext fun r ↦ ?_)
      rw [charFun_apply_real, charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop),
        integral_map hΨ.aemeasurable (by fun_prop),
        show ∫ ω in ι ⁻¹' A, Complex.exp (↑r * ↑(Z ω) * Complex.I) ∂P =
            ∫ ω in ι ⁻¹' A, Complex.exp (Complex.I * ↑(r * M (ι ω)) -
              ↑((r ^ 2 * Q (ι ω) : ℝ) / 2 : ℝ)) ∂P by
          rw [show (fun ω ↦ Complex.exp (↑r * ↑(Z ω) * Complex.I)) =
                fun ω ↦ Complex.exp (Complex.I * ↑(r * Z ω)) by ext ω; congr 1; push_cast; ring]
          exact hcf A hA r,
        integral_prod _ (by
          rw [show (fun p : Ω × ℝ ↦ Complex.exp (↑r * ↑(Ψ p) * Complex.I)) =
                fun p ↦ Complex.exp (Complex.I * ↑(r * Ψ p)) by ext p; congr 1; push_cast; ring]
          exact integrable_cexp_I_mul (g := fun p ↦ r * Ψ p) (measurable_const.mul hΨ))]
      congr 1; ext ω
      simp_rw [show ∀ z : ℝ, Complex.exp (↑r * ↑(Ψ (ω, z)) * Complex.I) =
          Complex.exp (Complex.I * ↑(r * M (ι ω))) *
            Complex.exp (Complex.I * ↑((r * Real.sqrt (Q (ι ω))) * z)) from fun z ↦ by
        rw [← Complex.exp_add]; congr 1; simp only [Ψ]; push_cast; ring,
        integral_const_mul, integral_cexp_stdGaussian, ← Complex.exp_add]
      congr 1; rw [mul_pow, Real.sq_sqrt (hQ_nn (ι ω))]; push_cast; ring
    rw [Measure.map_apply hφ₁ (hA.prod hB), Measure.map_apply hφ₂ (hA.prod hB),
      show P (φ₁ ⁻¹' (A ×ˢ B)) = ((P.restrict (ι ⁻¹' A)).map Z) B by
        rw [Measure.map_apply hZ hB, Measure.restrict_apply (hZ hB), Set.inter_comm]; rfl,
      show (P.prod (gaussianReal 0 1)) (φ₂ ⁻¹' (A ×ˢ B)) =
          (((P.restrict (ι ⁻¹' A)).prod (gaussianReal 0 1)).map Ψ) B by
        rw [Measure.map_apply hΨ hB, show (P.restrict (ι ⁻¹' A)).prod (gaussianReal 0 1) =
              (P.prod (gaussianReal 0 1)).restrict ((ι ⁻¹' A) ×ˢ Set.univ) by
            rw [← Measure.prod_restrict, Measure.restrict_univ],
          Measure.restrict_apply (hΨ hB), Set.inter_comm]
        exact congrArg (P.prod (gaussianReal 0 1)) (by ext ⟨ω, z⟩; simp [φ₂, Ψ]), hlaw]
  have hF_prod : Integrable (fun p : Ω × ℝ ↦ F (φ₂ p)) (P.prod (gaussianReal 0 1)) := by
    have h1 := (integrable_map_measure hF.aestronglyMeasurable hφ₁.aemeasurable).mpr hint
    rw [hM_eq] at h1; exact (integrable_map_measure hF.aestronglyMeasurable hφ₂.aemeasurable).mp h1
  refine ⟨hF_prod.integral_prod_left, fun A hA ↦ ?_⟩
  let FA : α × ℝ → E := (A ×ˢ Set.univ).indicator F
  have hFA_sm : StronglyMeasurable FA := hF.indicator (hA.prod MeasurableSet.univ)
  have hFA_prod : Integrable (fun p : Ω × ℝ ↦ FA (φ₂ p)) (P.prod (gaussianReal 0 1)) := by
    rw [show (fun p : Ω × ℝ ↦ FA (φ₂ p)) = ((ι ⁻¹' A) ×ˢ Set.univ).indicator (fun p ↦ F (φ₂ p)) by
      ext ⟨ω, z⟩; by_cases hω : ι ω ∈ A <;> simp [FA, φ₂, hω]]
    exact hF_prod.indicator ((hι hA).prod MeasurableSet.univ)
  rw [show ∫ ω in ι ⁻¹' A, ∫ z, F (ι ω, M (ι ω) + Real.sqrt (Q (ι ω)) * z) ∂(gaussianReal 0 1) ∂P =
        ∫ p, FA p ∂((P.prod (gaussianReal 0 1)).map φ₂) by
      rw [integral_map hφ₂.aemeasurable hFA_sm.aestronglyMeasurable, integral_prod _ hFA_prod,
        ← integral_indicator (hι hA)]
      congr 1; ext ω; by_cases hω : ι ω ∈ A <;> simp [FA, φ₂, Ψ, hω],
    ← hM_eq, integral_map hφ₁.aemeasurable hFA_sm.aestronglyMeasurable,
    ← integral_indicator (hι hA)]
  congr 1; ext ω; by_cases hω : ι ω ∈ A <;> simp [FA, φ₁, hω]

private lemma condExp_comp_eq_integral_stdGaussian_of_charFun
    {Ω E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {Z : Ω → ℝ} (hZ : Measurable[mΩ] Z) {M Q : Ω → ℝ}
    (hM : Measurable[m] M) (hQ : Measurable[m] Q) (hQ_nn : ∀ ω, 0 ≤ Q ω)
    (hcf : ∀ r : ℝ, P[fun ω ↦ Complex.exp (Complex.I * ↑(r * Z ω)) | m] =ᵐ[P]
      fun ω ↦ Complex.exp (Complex.I * ↑(r * M ω) - ↑((r ^ 2 * Q ω : ℝ) / 2 : ℝ)))
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Ω × ℝ → E} (hF : @StronglyMeasurable (Ω × ℝ) E _ (m.prod inferInstance) F)
    (hint : Integrable (fun ω ↦ F (ω, Z ω)) P) :
    P[fun ω ↦ F (ω, Z ω) | m] =ᵐ[P]
      fun ω ↦ ∫ z, F (ω, M ω + Real.sqrt (Q ω) * z) ∂(gaussianReal 0 1) := by
  have hcore := @setIntegral_comp_eq_stdGaussian_of_charFun Ω Ω E mΩ m P _ id
    (measurable_id.mono hm le_rfl) Z hZ M Q hM hQ hQ_nn (fun A hA r ↦ by
      change ∫ ω in A, Complex.exp (Complex.I * ↑(r * Z ω)) ∂P = _
      rw [← setIntegral_condExp hm
        (integrable_cexp_I_mul (g := fun ω ↦ r * Z ω) (measurable_const.mul hZ)) hA]
      exact setIntegral_congr_ae (hm A hA) ((hcf r).mono fun _ h _ ↦ h)) _ _ F hF hint
  have hG_sm : StronglyMeasurable[m]
      (fun ω ↦ ∫ z, F (ω, M ω + Real.sqrt (Q ω) * z) ∂(gaussianReal 0 1)) := by
    let : MeasurableSpace Ω := m
    exact (hF.comp_measurable (measurable_fst.prodMk ((hM.comp measurable_fst).add
      ((Real.continuous_sqrt.measurable.comp (hQ.comp measurable_fst)).mul
        measurable_snd)))).integral_prod_right'
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm hint (fun _ _ _ ↦ hcore.1.integrableOn)
    (fun A hA _ ↦ hcore.2 A hA) hG_sm.aestronglyMeasurable).symm

end PrivateHelpers

/-! ### Conditional Gaussian Characteristic Functions and One-Step Conditioning -/

section CondGaussianCharFun

/-- A continuous-path process $f : \Omega \to C(T, \mathbb{R})$ has conditional Gaussian
characteristic function with parameters $(\mu, k)$ given a sub-$\sigma$-algebra $m$ if every
finite-dimensional linear combination $\sum_{t \in I} \xi_t f(t)$ satisfies the Gaussian
conditional characteristic function identity. -/
def HasCondGaussianCharFun {Ω T : Type*} [TopologicalSpace T]
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) (m : MeasurableSpace Ω)
    (f : Ω → C(T, ℝ)) (μ : Ω → C(T, ℝ)) (k : Ω → C(T × T, ℝ)) : Prop :=
  ∀ (I : Finset T) (ξ : I → ℝ),
    P[fun ω ↦ Complex.exp (Complex.I * ↑(∑ t : I, ξ t * f ω t.1)) | m] =ᵐ[P]
      fun ω ↦ Complex.exp (Complex.I * ↑(∑ t : I, ξ t * μ ω t.1) -
        ↑(((∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)) : ℝ) / 2 : ℝ))

section BaseCase

variable {Ω T : Type*} [MetricSpace T] [CompactSpace T]
  {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Base case: if $f : \Omega \to C(T, \mathbb{R})$ is a continuous-path Gaussian process
independent of an initial $\sigma$-algebra $\mathcal{F}_0$, then $f$ has conditional Gaussian
characteristic function given $\mathcal{F}_0$ with its prior mean and covariance maps. -/
theorem hasCondGaussianCharFun_of_indep (hℱ₀ : ℱ₀ ≤ mΩ)
    {f : Ω → C(T, ℝ)} (hf_meas : Measurable[mΩ] f)
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    (hindep : Indep (MeasurableSpace.comap f inferInstance) ℱ₀ P) :
    HasCondGaussianCharFun P ℱ₀ f (fun _ ↦ hf.meanContinuousMap)
      (fun _ ↦ hf.covarianceContinuousMap) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  intro I ξ; set Z : Ω → ℝ := fun ω ↦ ∑ t : I, ξ t * f ω t.1
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ t : I, ξ t * v t
      map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hZ_gauss : HasGaussianLaw Z P := (hf.hasGaussianLaw I).map L
  have hF_meas : Measurable[MeasurableSpace.comap f inferInstance]
      (fun ω ↦ Complex.exp (Complex.I * ↑(Z ω))) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum (Finset.univ : Finset I) fun t _ ↦ continuous_const.mul
        (continuous_eval_const t.1))))).measurable.comp (comap_measurable f)
  refine (condExp_indep_eq hf_meas.comap_le hℱ₀ hF_meas.stronglyMeasurable hindep).trans
    (Filter.Eventually.of_forall fun _ ↦ ?_); dsimp only
  rw [show ∫ ω, Complex.exp (Complex.I * ↑(Z ω)) ∂P = charFun (P.map Z) 1 by
        rw [charFun_apply_real, integral_map hZ_gauss.aemeasurable (by fun_prop)]
        congr 1; ext ω; simp [mul_comm],
    hZ_gauss.map_eq_gaussianReal, charFun_gaussianReal]
  have hmean : P[Z] = ∑ t : I, ξ t * hf.meanContinuousMap t.1 := by
    simp only [Z, IsGaussianProcess.meanContinuousMap_apply]
    rw [integral_finsetSum _ fun t _ ↦ (hf.hasGaussianLaw_eval t.1).integrable.const_mul _]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
  have hvar : Var[Z; P] =
      ∑ s : I, ∑ t : I, ξ s * ξ t * hf.covarianceContinuousMap (s.1, t.1) := by
    rw [variance_eq_integral hZ_gauss.aemeasurable, ← variance_linComb_eq_sum_cov hf I ξ]
    congr 1; ext ω; congr 1
    rw [hmean]; simp only [Z, IsGaussianProcess.meanContinuousMap_apply, ← Finset.sum_sub_distrib,
      mul_sub]
  rw [hmean, hvar, Real.coe_toNNReal _ (hvar ▸ variance_nonneg Z P)]
  congr 1; simp only [Complex.ofReal_one, one_mul, one_pow, mul_one]; push_cast; ring

end BaseCase

section ObsStep

variable {Ω T : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
  [MeasurableSpace T] [BorelSpace T] {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
  {f : Ω → C(T, ℝ)} (hf_meas : Measurable[mΩ] f)
  {μ : Ω → C(T, ℝ)} (hμ : Measurable[m] μ)
  {k : Ω → C(T × T, ℝ)} (hk : Measurable[m] k) (hk_psd : ∀ ω, IsSymmetricPSD (k ω))
  (hcf : HasCondGaussianCharFun P m f μ k) {X : Ω → T} (hX : Measurable[m] X)
  {e : Ω → ℝ} (he_meas : Measurable[mΩ] e) {σ : ℝ}
  (he_law : HasLaw e (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
  (hindep : Indep (MeasurableSpace.comap e inferInstance)
    (MeasurableSpace.comap f inferInstance ⊔ m) P)

include hm hf_meas hμ hk hk_psd hcf hX he_meas he_law hindep

/-- Joint conditional characteristic function of an observation $V(\omega) = f(\omega)(X(\omega)) +
e(\omega)$ and finite-dimensional evaluations $f|_I$ given $m$, where $X$ is $m$-measurable and
$e \sim \mathcal{N}(0, \sigma^2)$ is independent of $\sigma(f) \vee m$. -/
theorem condExp_cexp_obs_joint (I : Finset T) (ξ : I → ℝ) (η : ℝ) :
    P[fun ω ↦ Complex.exp (Complex.I * ↑(η * (f ω (X ω) + e ω) + ∑ t : I, ξ t * f ω t.1)) | m]
      =ᵐ[P]
    fun ω ↦ Complex.exp (
      Complex.I * ↑(η * μ ω (X ω) + ∑ t : I, ξ t * μ ω t.1) -
      ↑(((η ^ 2 * (k ω (X ω, X ω) + σ ^ 2) + 2 * η * (∑ t : I, ξ t * k ω (t.1, X ω)) +
         ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)) : ℝ) / 2 : ℝ)) := by
  classical
  let LHS : Ω → ℂ := fun ω ↦
    Complex.exp (Complex.I * ↑(η * (f ω (X ω) + e ω) + ∑ t : I, ξ t * f ω t.1))
  let RHS : Ω → ℂ := fun ω ↦ Complex.exp (
    Complex.I * ↑(η * μ ω (X ω) + ∑ t : I, ξ t * μ ω t.1) -
    ↑(((η ^ 2 * (k ω (X ω, X ω) + σ ^ 2) + 2 * η * (∑ t : I, ξ t * k ω (t.1, X ω)) +
       ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)) : ℝ) / 2 : ℝ))
  have hQ_nn : ∀ (ω : Ω) (x : T), 0 ≤ η ^ 2 * k ω (x, x) + 2 * η * (∑ t : I, ξ t * k ω (t.1, x)) +
      ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1) := fun ω x ↦ by
    rw [← sum_insert_quad I ξ x η (hk_psd ω).symm]; exact (hk_psd ω).quad_nonneg (insert x I) _
  have hRHS_m : Measurable[m] RHS := measurable_gaussExp hμ hk hX I ξ η (σ ^ 2)
  have hLHS_int : Integrable LHS P := integrable_cexp_I_mul
    ((measurable_const.mul ((continuous_eval.measurable.comp
      (hf_meas.prodMk (hX.mono hm le_rfl))).add he_meas)).add
      (Finset.measurable_sum (Finset.univ : Finset I) fun t _ ↦
        measurable_const.mul ((ContinuousMap.measurable_eval t.1).comp hf_meas)))
  have hRHS_int : Integrable RHS P := integrable_of_norm_le_one (hRHS_m.mono hm le_rfl)
    (fun ω ↦ norm_cexp_gauss_le_one _ _ (by nlinarith [hQ_nn ω (X ω), sq_nonneg η, sq_nonneg σ]))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hLHS_int (fun _ _ _ ↦ hRHS_int.integrableOn)
    (fun A hA _ ↦ ?_) hRHS_m.stronglyMeasurable.aestronglyMeasurable).symm
  let Z : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ↑(η * f ω (X ω) + ∑ t : I, ξ t * f ω t.1))
  have hZ_m : Measurable[MeasurableSpace.comap f inferInstance ⊔ m] Z :=
    measurable_cexp_eval_add_sum
      ((comap_measurable f).mono
        (le_sup_left : _ ≤ MeasurableSpace.comap f inferInstance ⊔ m) le_rfl)
      (hX.mono (le_sup_right : m ≤ MeasurableSpace.comap f inferInstance ⊔ m) le_rfl) I ξ η
  have hZ_Ω : Measurable[mΩ] Z := hZ_m.mono (sup_le hf_meas.comap_le hm) le_rfl
  have hprod := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
    (sup_le hf_meas.comap_le hm) hZ_m he_meas hindep
    ((le_sup_right : m ≤ MeasurableSpace.comap f inferInstance ⊔ m) A hA)
  have hfactor : ∫ ω in A, LHS ω ∂P =
      (∫ ω in A, Z ω ∂P) * Complex.exp (-↑((η ^ 2 * σ ^ 2 : ℝ) / 2 : ℝ)) := by
    let φ : ℂ × ℝ → ℂ := fun p ↦ p.1 * Complex.exp (Complex.I * ↑(η * p.2))
    have hφ_c : Continuous φ := continuous_fst.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd))))
    have hcomp : φ ∘ (fun ω ↦ (Z ω, e ω)) = LHS := by
      ext ω; simp only [Function.comp_apply, φ, LHS, Z, ← Complex.exp_add]; congr 1; push_cast; ring
    have hφ_int : Integrable φ (((P.restrict A).map Z).prod (P.map e)) := by
      rw [← hprod, integrable_map_measure hφ_c.aestronglyMeasurable
        (hZ_Ω.prodMk he_meas).aemeasurable, hcomp]; exact hLHS_int.integrableOn
    rw [← hcomp]; simp only [Function.comp_apply]
    rw [← integral_map (hZ_Ω.prodMk he_meas).aemeasurable hφ_c.aestronglyMeasurable,
      hprod, integral_prod _ hφ_int]
    simp_rw [φ, integral_const_mul, he_law.map_eq, integral_cexp_gaussianReal_zero,
      integral_mul_const]
    rw [show (∫ a : ℂ, a ∂((P.restrict A).map Z)) = ∫ ω in A, Z ω ∂P from
      integral_map hZ_Ω.aemeasurable continuous_id.aestronglyMeasurable]
  let RHS₀ : Ω → ℂ := fun ω ↦ Complex.exp (
    Complex.I * ↑(η * μ ω (X ω) + ∑ t : I, ξ t * μ ω t.1) -
    ↑(((η ^ 2 * (k ω (X ω, X ω) + 0) + 2 * η * (∑ t : I, ξ t * k ω (t.1, X ω)) +
       ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)) : ℝ) / 2 : ℝ))
  have hZ_eq : ∫ ω in A, Z ω ∂P = ∫ ω in A, RHS₀ ω ∂P := by
    obtain ⟨F, Xr, hXr_m, hXr_mem, hXr_lim⟩ := exists_simple_approx_tendsto hX
    let Lr : ℕ → Ω → ℂ := fun r ω ↦
      Complex.exp (Complex.I * ↑(η * f ω (Xr r ω) + ∑ t : I, ξ t * f ω t.1))
    let Rr : ℕ → Ω → ℂ := fun r ω ↦ Complex.exp (
      Complex.I * ↑(η * μ ω (Xr r ω) + ∑ t : I, ξ t * μ ω t.1) -
      ↑(((η ^ 2 * (k ω (Xr r ω, Xr r ω) + 0) + 2 * η * (∑ t : I, ξ t * k ω (t.1, Xr r ω)) +
         ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)) : ℝ) / 2 : ℝ))
    have hLr_m : ∀ r, Measurable (Lr r) := fun r ↦
      measurable_cexp_eval_add_sum hf_meas ((hXr_m r).mono hm le_rfl) I ξ η
    have hRr_m : ∀ r, Measurable[m] (Rr r) := fun r ↦ measurable_gaussExp hμ hk (hXr_m r) I ξ η 0
    have hstep : ∀ r : ℕ, ∫ ω in A, Lr r ω ∂P = ∫ ω in A, Rr r ω ∂P := fun r ↦ by
      have hA_eq : A = ⋃ a ∈ F r, (A ∩ Xr r ⁻¹' {a}) := by
        ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun hω ↦ ⟨Xr r ω, hXr_mem r ω, hω, rfl⟩, fun ⟨_, _, hω, _⟩ ↦ hω⟩
      have hdisj : Set.PairwiseDisjoint (F r : Set T) (fun a ↦ A ∩ Xr r ⁻¹' {a}) :=
        fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ h (h1.symm.trans h2)
      have hp_m : ∀ a ∈ F r, MeasurableSet[m] (A ∩ Xr r ⁻¹' {a}) := fun a _ ↦
        hA.inter (hXr_m r (measurableSet_singleton a))
      have hpΩ : ∀ a ∈ F r, MeasurableSet (A ∩ Xr r ⁻¹' {a}) := fun a ha ↦ hm _ (hp_m a ha)
      rw [hA_eq,
        integral_biUnion_finset (F r) hpΩ hdisj (fun _ _ ↦ (integrable_of_norm_le_one
          (hLr_m r) fun ω ↦ by rw [norm_cexp_I_mul_real]).integrableOn),
        integral_biUnion_finset (F r) hpΩ hdisj (fun _ _ ↦ (integrable_of_norm_le_one
          ((hRr_m r).mono hm le_rfl) fun ω ↦
            norm_cexp_gauss_le_one _ _ (by simpa using hQ_nn ω (Xr r ω))).integrableOn)]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      let ξ' : ↥(insert a I) → ℝ :=
        fun u ↦ (if h : u.1 ∈ I then ξ ⟨u.1, h⟩ else 0) + (if u.1 = a then η else 0)
      have hint_a : Integrable (fun ω ↦ Complex.exp (Complex.I * ↑(∑ u : ↥(insert a I),
          ξ' u * f ω u.1))) P := integrable_cexp_I_mul (Finset.measurable_sum _ fun u _ ↦
        measurable_const.mul ((ContinuousMap.measurable_eval u.1).comp hf_meas))
      have hLr_eq : ∫ ω in A ∩ Xr r ⁻¹' {a}, Lr r ω ∂P =
          ∫ ω in A ∩ Xr r ⁻¹' {a},
            Complex.exp (Complex.I * ↑(∑ u : ↥(insert a I), ξ' u * f ω u.1)) ∂P :=
        setIntegral_congr_fun (hpΩ a ha) fun ω ⟨_, hωa⟩ ↦ by
          dsimp only [Lr, ξ']
          rw [show Xr r ω = a from hωa, sum_insert_lin]
      have hRr_eq : ∫ ω in A ∩ Xr r ⁻¹' {a}, Rr r ω ∂P =
          ∫ ω in A ∩ Xr r ⁻¹' {a}, Complex.exp (
            Complex.I * ↑(∑ u : ↥(insert a I), ξ' u * μ ω u.1) -
            ↑(((∑ u : ↥(insert a I), ∑ v : ↥(insert a I),
              ξ' u * ξ' v * k ω (u.1, v.1)) : ℝ) / 2 : ℝ)) ∂P :=
        setIntegral_congr_fun (hpΩ a ha) fun ω ⟨_, hωa⟩ ↦ by
          dsimp only [Rr, ξ']
          rw [show Xr r ω = a from hωa, add_zero, sum_insert_lin,
            sum_insert_quad I ξ a η (hk_psd ω).symm]
      rw [hLr_eq, hRr_eq, ← setIntegral_condExp hm hint_a (hp_m a ha)]
      exact setIntegral_congr_ae (hpΩ a ha) ((hcf (insert a I) ξ').mono fun _ h _ ↦ h)
    have hL_tend := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ ↦ (1 : ℝ))
      (fun r ↦ (hLr_m r).aestronglyMeasurable) (integrable_const 1)
      (fun _ ↦ Filter.Eventually.of_forall fun ω ↦ by rw [norm_cexp_I_mul_real])
      (Filter.Eventually.of_forall fun ω ↦ ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_const.mul (f ω).continuous).add
          continuous_const)))).tendsto (X ω)).comp (hXr_lim ω))
    have hR_tend := tendsto_integral_of_dominated_convergence (μ := P.restrict A) (fun _ ↦ (1 : ℝ))
      (fun r ↦ ((hRr_m r).mono hm le_rfl).aestronglyMeasurable) (integrable_const 1)
      (fun r ↦ Filter.Eventually.of_forall fun ω ↦
        norm_cexp_gauss_le_one _ _ (by simpa using hQ_nn ω (Xr r ω)))
      (Filter.Eventually.of_forall fun ω ↦ ((Complex.continuous_exp.comp ((continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_const.mul (μ ω).continuous).add
          continuous_const))).sub (Complex.continuous_ofReal.comp ((((continuous_const.mul
            (((k ω).continuous.comp (continuous_id.prodMk continuous_id)).add continuous_const)).add
            (continuous_const.mul (continuous_finsetSum (Finset.univ : Finset I) fun _ _ ↦
              continuous_const.mul ((k ω).continuous.comp
                (continuous_const.prodMk continuous_id))))).add
            continuous_const).div_const 2)))).tendsto (X ω)).comp (hXr_lim ω))
    simp_rw [hstep] at hL_tend; exact tendsto_nhds_unique hL_tend hR_tend
  rw [hfactor, hZ_eq, ← integral_mul_const]
  congr 1; ext ω; simp only [RHS₀, RHS, ← Complex.exp_add]; congr 1; push_cast; ring

/-- Conditional Gaussian integration formula for a noisy observation
$V(\omega) = f(\omega)(X(\omega)) + e(\omega)$ given $m$. -/
theorem condExp_comp_obs_eq_integral_stdGaussian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Ω × ℝ → E} (hF : @StronglyMeasurable (Ω × ℝ) E _ (m.prod inferInstance) F)
    (hint : Integrable (fun ω ↦ F (ω, f ω (X ω) + e ω)) P) :
    P[fun ω ↦ F (ω, f ω (X ω) + e ω) | m] =ᵐ[P]
      fun ω ↦ ∫ z, F (ω, μ ω (X ω) + Real.sqrt (k ω (X ω, X ω) + σ ^ 2) * z)
        ∂(gaussianReal 0 1) :=
  condExp_comp_eq_integral_stdGaussian_of_charFun hm
    ((continuous_eval.measurable.comp (hf_meas.prodMk (hX.mono hm le_rfl))).add he_meas)
    (continuous_eval.measurable.comp (hμ.prodMk hX))
    ((continuous_eval.measurable.comp (hk.prodMk (hX.prodMk hX))).add measurable_const)
    (fun ω ↦ add_nonneg ((hk_psd ω).diag_nonneg (X ω)) (sq_nonneg σ))
    (fun r ↦ by
      simpa using condExp_cexp_obs_joint hm hf_meas hμ hk hk_psd hcf hX he_meas he_law hindep
        ∅ (fun _ ↦ 0) r) hF hint

/-- Tail-probability specialization of `condExp_comp_obs_eq_integral_stdGaussian` for an affine
threshold in the innovation $V - \mu(X)$. -/
theorem condExp_indicator_gt_obs_eq_gaussianReal
    {a b δ : Ω → ℝ} (ha : Measurable[m] a) (hb : Measurable[m] b) (hδ : Measurable[m] δ) :
    P[Set.indicator
        {ω | δ ω < a ω + b ω * ((f ω (X ω) + e ω) - μ ω (X ω))} (fun _ ↦ (1 : ℝ)) | m] =ᵐ[P]
      fun ω ↦ (gaussianReal 0 1).real
        {z : ℝ | δ ω < a ω + b ω * Real.sqrt (k ω (X ω, X ω) + σ ^ 2) * z} := by
  let S : Set (Ω × ℝ) := {p | δ p.1 < a p.1 + b p.1 * (p.2 - μ p.1 (X p.1))}
  let F : Ω × ℝ → ℝ := S.indicator (fun _ ↦ 1)
  have hF_sm : @StronglyMeasurable (Ω × ℝ) ℝ _ (m.prod inferInstance) F := by
    let : MeasurableSpace Ω := m
    exact stronglyMeasurable_const.indicator (measurableSet_lt (hδ.comp measurable_fst)
      ((ha.comp measurable_fst).add ((hb.comp measurable_fst).mul (measurable_snd.sub
        ((continuous_eval.measurable.comp (hμ.prodMk hX)).comp measurable_fst)))))
  have hint : Integrable (fun ω ↦ F (ω, f ω (X ω) + e ω)) P := integrable_of_norm_le_one
    (hF_sm.measurable.comp (@Measurable.prodMk Ω mΩ Ω ℝ m inferInstance id _
      (measurable_id.mono hm le_rfl)
      ((continuous_eval.measurable.comp (hf_meas.prodMk (hX.mono hm le_rfl))).add he_meas)))
    (fun ω ↦ by by_cases hω : (ω, f ω (X ω) + e ω) ∈ S <;> simp [F, hω])
  have hmain := condExp_comp_obs_eq_integral_stdGaussian hm hf_meas hμ hk hk_psd hcf hX he_meas
    he_law hindep hF_sm hint
  rw [show (fun ω ↦ F (ω, f ω (X ω) + e ω)) =
      Set.indicator {ω | δ ω < a ω + b ω * ((f ω (X ω) + e ω) - μ ω (X ω))} (fun _ ↦ (1 : ℝ)) by
    ext ω; by_cases hω : δ ω < a ω + b ω * ((f ω (X ω) + e ω) - μ ω (X ω)) <;> simp [F, S, hω]]
    at hmain
  refine hmain.trans (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
  let Bω : Set ℝ := {z : ℝ | δ ω < a ω + b ω * Real.sqrt (k ω (X ω, X ω) + σ ^ 2) * z}
  have hBω : MeasurableSet Bω :=
    measurableSet_lt measurable_const (measurable_const.add (measurable_const.mul measurable_id))
  rw [show (fun z : ℝ ↦ F (ω, μ ω (X ω) + Real.sqrt (k ω (X ω, X ω) + σ ^ 2) * z)) =
        Bω.indicator 1 by ext z; simp only [F, S, Bω, Set.indicator_apply, Set.mem_ofPred_eq,
          Pi.one_apply, add_sub_cancel_left, mul_assoc],
    integral_indicator_one hBω]

/-- One-step conditioning theorem: after observing $V(\omega) = f(\omega)(X(\omega)) + e(\omega)$
at an $m$-measurable design $X$ with independent noise $e \sim \mathcal{N}(0, \sigma^2)$, $f$ has
conditional Gaussian characteristic function given $m \vee \sigma(V)$ with the rank-1 kriging
parameters `krigingMeanStep` and `krigingCovStep`. -/
theorem hasCondGaussianCharFun_step :
    HasCondGaussianCharFun P (m ⊔ MeasurableSpace.comap (fun ω ↦ f ω (X ω) + e ω) inferInstance)
      f (fun ω ↦ krigingMeanStep (μ ω) (k ω) (σ ^ 2) (X ω) (f ω (X ω) + e ω))
      (fun ω ↦ krigingCovStep (k ω) (σ ^ 2) (X ω)) := by
  let V : Ω → ℝ := fun ω ↦ f ω (X ω) + e ω
  have hV_m : Measurable[mΩ] V :=
    (continuous_eval.measurable.comp (hf_meas.prodMk (hX.mono hm le_rfl))).add he_meas
  have hm' : m ⊔ MeasurableSpace.comap V inferInstance ≤ mΩ := sup_le hm hV_m.comap_le
  let μ' : Ω → C(T, ℝ) := fun ω ↦ krigingMeanStep (μ ω) (k ω) (σ ^ 2) (X ω) (V ω)
  let k' : Ω → C(T × T, ℝ) := fun ω ↦ krigingCovStep (k ω) (σ ^ 2) (X ω)
  have hμ_mV : Measurable[m ⊔ MeasurableSpace.comap V inferInstance] μ :=
    hμ.mono (le_sup_left : m ≤ m ⊔ MeasurableSpace.comap V inferInstance) le_rfl
  have hk_mV : Measurable[m ⊔ MeasurableSpace.comap V inferInstance] k :=
    hk.mono (le_sup_left : m ≤ m ⊔ MeasurableSpace.comap V inferInstance) le_rfl
  have hX_mV : Measurable[m ⊔ MeasurableSpace.comap V inferInstance] X :=
    hX.mono (le_sup_left : m ≤ m ⊔ MeasurableSpace.comap V inferInstance) le_rfl
  have hV_mV : Measurable[m ⊔ MeasurableSpace.comap V inferInstance] V :=
    (comap_measurable V).mono
      (le_sup_right : _ ≤ m ⊔ MeasurableSpace.comap V inferInstance) le_rfl
  have hμ'_m : Measurable[m ⊔ MeasurableSpace.comap V inferInstance] μ' :=
    (measurable_krigingMeanStep (σ ^ 2)).comp (hμ_mV.prodMk (hk_mV.prodMk (hX_mV.prodMk hV_mV)))
  have hk'_m : Measurable[m ⊔ MeasurableSpace.comap V inferInstance] k' :=
    (measurable_krigingCovStep (σ ^ 2)).comp (hk_mV.prodMk hX_mV)
  have hk'_psd : ∀ ω, IsSymmetricPSD (k' ω) := fun ω ↦ (hk_psd ω).krigingCovStep (sq_nonneg σ) (X ω)
  intro I ξ
  let Z₁ : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ↑(∑ t : I, ξ t * f ω t.1))
  let Z₂ : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I * ↑(∑ t : I, ξ t * μ' ω t.1) -
    ↑(((∑ s : I, ∑ t : I, ξ s * ξ t * k' ω (s.1, t.1)) : ℝ) / 2 : ℝ))
  have hZ₁_m : Measurable[mΩ] Z₁ := by
    simpa [Z₁] using measurable_cexp_eval_add_sum hf_meas (hX.mono hm le_rfl) I ξ 0
  have hZ₂_m : Measurable[m ⊔ MeasurableSpace.comap V inferInstance] Z₂ := by
    simpa [Z₂] using measurable_gaussExp hμ'_m hk'_m hX_mV I ξ 0 0
  have hZ₁_b : ∀ ω, ‖Z₁ ω‖ ≤ 1 := fun ω ↦ by rw [norm_cexp_I_mul_real]
  have hZ₂_b : ∀ ω, ‖Z₂ ω‖ ≤ 1 := fun ω ↦ norm_cexp_gauss_le_one _ _ ((hk'_psd ω).quad_nonneg I ξ)
  have hZ₁_int := integrable_of_norm_le_one (μ := P) hZ₁_m hZ₁_b
  have hZ₂_int := integrable_of_norm_le_one (μ := P) (hZ₂_m.mono hm' le_rfl) hZ₂_b
  have hbasic : ∀ (A : Set Ω) (B : Set ℝ), MeasurableSet[m] A → MeasurableSet B →
      ∫ ω in A ∩ V ⁻¹' B, Z₁ ω ∂P = ∫ ω in A ∩ V ⁻¹' B, Z₂ ω ∂P := fun A B hA hB ↦ by
    have hchar : ∀ ζ : ℝ, ∫ ω in A, Complex.exp (Complex.I * ↑(ζ * V ω)) * Z₁ ω ∂P =
        ∫ ω in A, Complex.exp (Complex.I * ↑(ζ * V ω)) * Z₂ ω ∂P := fun ζ ↦ by
      have hLHS : ∫ ω in A, Complex.exp (Complex.I * ↑(ζ * V ω)) * Z₁ ω ∂P =
          ∫ ω in A, Complex.exp (Complex.I * ↑(ζ * μ ω (X ω) + ∑ t : I, ξ t * μ ω t.1) -
            ↑(((ζ ^ 2 * (k ω (X ω, X ω) + σ ^ 2) + 2 * ζ * (∑ t : I, ξ t * k ω (t.1, X ω)) +
               ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)) : ℝ) / 2 : ℝ)) ∂P := by
        have hint_ζ : Integrable (fun ω ↦
            Complex.exp (Complex.I * ↑(ζ * V ω + ∑ t : I, ξ t * f ω t.1))) P :=
          integrable_cexp_I_mul (g := fun ω ↦ ζ * V ω + ∑ t : I, ξ t * f ω t.1)
            ((measurable_const.mul hV_m).add
              (Finset.measurable_sum (Finset.univ : Finset I) fun t _ ↦
                measurable_const.mul ((ContinuousMap.measurable_eval t.1).comp hf_meas)))
        rw [show (fun ω ↦ Complex.exp (Complex.I * ↑(ζ * V ω)) * Z₁ ω) =
              fun ω ↦ Complex.exp (Complex.I * ↑(ζ * V ω + ∑ t : I, ξ t * f ω t.1)) by
            ext ω; simp only [Z₁, ← Complex.exp_add]; congr 1; push_cast; ring,
          ← setIntegral_condExp hm hint_ζ hA]
        exact setIntegral_congr_ae (hm A hA) ((condExp_cexp_obs_joint hm hf_meas hμ hk hk_psd hcf
          hX he_meas he_law hindep I ξ ζ).mono fun _ h _ ↦ h)
      let F : Ω × ℝ → ℂ := fun p ↦ Complex.exp (Complex.I * ↑(ζ * p.2)) *
        Complex.exp (Complex.I * ↑(∑ t : I, ξ t *
          krigingMeanStep (μ p.1) (k p.1) (σ ^ 2) (X p.1) p.2 t.1) -
          ↑(((∑ s : I, ∑ t : I, ξ s * ξ t * k' p.1 (s.1, t.1)) : ℝ) / 2 : ℝ))
      have hF_sm : @StronglyMeasurable (Ω × ℝ) ℂ _ (m.prod inferInstance) F := by
        let : MeasurableSpace Ω := m
        have hμ_s : Measurable (fun p : Ω × ℝ ↦
            krigingMeanStep (μ p.1) (k p.1) (σ ^ 2) (X p.1) p.2) :=
          (measurable_krigingMeanStep (σ ^ 2)).comp ((hμ.comp measurable_fst).prodMk
            ((hk.comp measurable_fst).prodMk ((hX.comp measurable_fst).prodMk measurable_snd)))
        have hk'_p : Measurable (fun p : Ω × ℝ ↦ k' p.1) :=
          ((measurable_krigingCovStep (σ ^ 2)).comp (hk.prodMk hX)).comp measurable_fst
        have hg2 : Measurable (fun p : Ω × ℝ ↦ Complex.exp (Complex.I * ↑(∑ t : I, ξ t *
            krigingMeanStep (μ p.1) (k p.1) (σ ^ 2) (X p.1) p.2 t.1) -
            ↑(((∑ s : I, ∑ t : I, ξ s * ξ t * k' p.1 (s.1, t.1)) : ℝ) / 2 : ℝ))) := by
          simpa using measurable_gaussExp hμ_s hk'_p (hX.comp measurable_fst) I ξ 0 0
        exact ((Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp (measurable_const.mul measurable_snd)))).mul
          hg2).stronglyMeasurable
      have hF_int : Integrable (fun ω ↦ F (ω, V ω)) P := integrable_of_norm_le_one
        (hF_sm.measurable.comp (@Measurable.prodMk Ω mΩ Ω ℝ m inferInstance id V
          (measurable_id.mono hm le_rfl) hV_m))
        (fun ω ↦ by
          change ‖Complex.exp (Complex.I * ↑(ζ * V ω)) * Z₂ ω‖ ≤ 1
          rw [norm_mul, norm_cexp_I_mul_real, one_mul]; exact hZ₂_b ω)
      have hRHS : ∫ ω in A, Complex.exp (Complex.I * ↑(ζ * V ω)) * Z₂ ω ∂P =
          ∫ ω in A, ∫ z, F (ω, μ ω (X ω) + Real.sqrt (k ω (X ω, X ω) + σ ^ 2) * z)
            ∂(gaussianReal 0 1) ∂P := by
        change ∫ ω in A, F (ω, V ω) ∂P = _; rw [← setIntegral_condExp hm hF_int hA]
        exact setIntegral_congr_ae (hm A hA) ((condExp_comp_obs_eq_integral_stdGaussian hm hf_meas
          hμ hk hk_psd hcf hX he_meas he_law hindep hF_sm hF_int).mono fun _ h _ ↦ h)
      rw [hLHS, hRHS]; refine setIntegral_congr_fun (hm A hA) fun ω _ ↦ ?_
      set sV : ℝ := k ω (X ω, X ω) + σ ^ 2
      have hsV_nn : 0 ≤ sV := add_nonneg ((hk_psd ω).diag_nonneg (X ω)) (sq_nonneg σ)
      set cω : ℝ := ∑ t : I, ξ t * k ω (t.1, X ω)
      set αω : ℝ := ∑ t : I, ξ t * krigingWeight (k ω) (σ ^ 2) (X ω) t.1
      set Qω : ℝ := ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)
      set Q'ω : ℝ := ∑ s : I, ∑ t : I, ξ s * ξ t * k' ω (s.1, t.1)
      have hα_mul : αω * sV = cω := by
        rcases eq_or_lt_of_le hsV_nn with hs0 | hs_pos
        · have hk0 : k ω (X ω, X ω) = 0 := by linarith [(hk_psd ω).diag_nonneg (X ω), sq_nonneg σ]
          rw [← hs0, mul_zero]; exact (Finset.sum_eq_zero fun t _ ↦ by
            rw [(hk_psd ω).eq_zero_of_diag_eq_zero hk0 t.1, mul_zero]).symm
        · simp only [αω, cω, krigingWeight_apply, Finset.sum_mul]; dsimp only [sV] at hs_pos ⊢
          exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hs_pos.ne']
      have hQ'_eq : Q'ω = Qω - αω * cω := by
        simp only [Q'ω, Qω, k', krigingCovStep_apply]
        simp_rw [show ∀ s t : I,
            ξ s * ξ t * (k ω (s.1, t.1) - krigingWeight (k ω) (σ ^ 2) (X ω) s.1 * k ω (X ω, t.1)) =
              ξ s * ξ t * k ω (s.1, t.1) - (ξ s * krigingWeight (k ω) (σ ^ 2) (X ω) s.1) *
                (ξ t * k ω (t.1, X ω)) from fun s t ↦ by rw [(hk_psd ω).symm (X ω) t.1]; ring,
          Finset.sum_sub_distrib, ← Finset.sum_mul_sum]; rfl
      have hF_split : ∀ z : ℝ, F (ω, μ ω (X ω) + Real.sqrt sV * z) =
          Complex.exp (Complex.I * ↑(ζ * μ ω (X ω) + ∑ t : I, ξ t * μ ω t.1) -
              ↑((Q'ω : ℝ) / 2 : ℝ)) *
            Complex.exp (Complex.I * ↑(((ζ + αω) * Real.sqrt sV) * z)) := fun z ↦ by
        simp only [F, ← Complex.exp_add]; congr 1
        rw [show ∑ t : I, ξ t * krigingMeanStep (μ ω) (k ω) (σ ^ 2) (X ω)
              (μ ω (X ω) + Real.sqrt sV * z) t.1 =
              (∑ t : I, ξ t * μ ω t.1) + αω * (Real.sqrt sV * z) by
            simp only [krigingMeanStep_apply, add_sub_cancel_left, mul_add, Finset.sum_add_distrib,
              αω, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
        dsimp only [Q'ω]; push_cast; ring
      simp_rw [hF_split, integral_const_mul, integral_cexp_stdGaussian, ← Complex.exp_add]; congr 1
      have hqid : ((ζ + αω) * Real.sqrt sV) ^ 2 + Q'ω = ζ ^ 2 * sV + 2 * ζ * cω + Qω := by
        rw [mul_pow, Real.sq_sqrt hsV_nn, hQ'_eq]
        have : (ζ + αω) ^ 2 * sV = ζ ^ 2 * sV + 2 * ζ * (αω * sV) + αω * (αω * sV) := by ring
        rw [this, hα_mul]; ring
      have hqidC : (↑(((ζ + αω) * Real.sqrt sV) ^ 2 / 2 : ℝ) : ℂ) + ↑(Q'ω / 2 : ℝ) =
          ↑((ζ ^ 2 * sV + 2 * ζ * cω + Qω) / 2 : ℝ) := by
        exact_mod_cast (by linarith [hqid] :
          ((ζ + αω) * Real.sqrt sV) ^ 2 / 2 + Q'ω / 2 = (ζ ^ 2 * sV + 2 * ζ * cω + Qω) / 2)
      dsimp only [sV, cω, Qω] at hqidC; linear_combination hqidC
    simpa only [Measure.restrict_restrict (hV_m hB), Set.inter_comm] using
      setIntegral_preimage_eq_of_integral_cexp_eq (μ := P.restrict A) hV_m hZ₁_m
        (hZ₂_m.mono hm' le_rfl) hZ₁_b hZ₂_b hchar hB
  have hS_eq : ∀ S : Set Ω, MeasurableSet[m ⊔ MeasurableSpace.comap V inferInstance] S →
      ∫ ω in S, Z₁ ω ∂P = ∫ ω in S, Z₂ ω ∂P := by
    let p : Set (Set Ω) :=
      {S : Set Ω | ∃ A B, MeasurableSet[m] A ∧ MeasurableSet B ∧ S = A ∩ V ⁻¹' B}
    have hgen : m ⊔ MeasurableSpace.comap V inferInstance = MeasurableSpace.generateFrom p :=
      le_antisymm
        (sup_le (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
            ⟨A, Set.univ, hA, MeasurableSet.univ, by simp⟩) (by
            rintro _ ⟨B, hB, rfl⟩
            exact MeasurableSpace.measurableSet_generateFrom
              ⟨Set.univ, B, @MeasurableSet.univ Ω m, hB, by simp⟩))
        (MeasurableSpace.generateFrom_le (by
          rintro _ ⟨A, B, hA, hB, rfl⟩
          exact @MeasurableSet.inter Ω (m ⊔ MeasurableSpace.comap V inferInstance) _ _
            ((le_sup_left : m ≤ m ⊔ MeasurableSpace.comap V inferInstance) A hA)
            ((le_sup_right : _ ≤ m ⊔ MeasurableSpace.comap V inferInstance) _ ⟨B, hB, rfl⟩)))
    have hpi : IsPiSystem p := by
      rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
      exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, @MeasurableSet.inter Ω m _ _ hA₁ hA₂, hB₁.inter hB₂,
        by ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto⟩
    have huniv : ∫ ω, Z₁ ω ∂P = ∫ ω, Z₂ ω ∂P := by
      simpa using hbasic Set.univ Set.univ (@MeasurableSet.univ Ω m) MeasurableSet.univ
    intro S hS
    induction S, hS using MeasurableSpace.induction_on_inter hgen hpi with
    | empty => simp
    | basic S hSp => rcases hSp with ⟨A, B, hA, hB, rfl⟩; exact hbasic A B hA hB
    | compl S hSm ih =>
      have h1 := integral_add_compl (hm' S hSm) hZ₁_int; rw [ih, huniv] at h1
      exact add_left_cancel (h1.trans (integral_add_compl (hm' S hSm) hZ₂_int).symm)
    | iUnion f_seq hdisj hfm ih =>
      rw [integral_iUnion (fun n ↦ hm' _ (hfm n)) hdisj hZ₁_int.integrableOn,
        integral_iUnion (fun n ↦ hm' _ (hfm n)) hdisj hZ₂_int.integrableOn]
      congr 1; ext n; exact ih n
  exact (ae_eq_condExp_of_forall_setIntegral_eq hm' hZ₁_int (fun _ _ _ ↦ hZ₂_int.integrableOn)
    (fun S hS _ ↦ (hS_eq S hS).symm) hZ₂_m.stronglyMeasurable.aestronglyMeasurable).symm

end ObsStep

section BanachExtraction

variable {Ω T : Type*} [MetricSpace T]
  {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private lemma condExp_linComb_moments_of_hasCondGaussianCharFun
    (hm : m ≤ mΩ) {f : Ω → C(T, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {μ : Ω → C(T, ℝ)} (hμ : Measurable[m] μ)
    {k : Ω → C(T × T, ℝ)} (hk : Measurable[m] k) (hk_psd : ∀ ω, IsSymmetricPSD (k ω))
    (hcf : HasCondGaussianCharFun P m f μ k) (I : Finset T) (ξ : I → ℝ) :
    P[fun ω ↦ ∑ t : I, ξ t * f ω t.1 | m] =ᵐ[P] (fun ω ↦ ∑ t : I, ξ t * μ ω t.1) ∧
      P[fun ω ↦ (∑ t : I, ξ t * f ω t.1) ^ 2 | m] =ᵐ[P]
        fun ω ↦ (∑ t : I, ξ t * μ ω t.1) ^ 2 +
          ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let Z : Ω → ℝ := fun ω ↦ ∑ t : I, ξ t * f ω t.1
  let M : Ω → ℝ := fun ω ↦ ∑ t : I, ξ t * μ ω t.1
  let Q : Ω → ℝ := fun ω ↦ ∑ s : I, ∑ t : I, ξ s * ξ t * k ω (s.1, t.1)
  have hZ_L2 : MemLp Z 2 P :=
    memLp_finsetSum _ fun t _ ↦ (hf.hasGaussianLaw_eval t.1).memLp_two.const_mul (ξ t)
  have hZ_ae : AEMeasurable Z P := hZ_L2.aestronglyMeasurable.aemeasurable
  let Z' : Ω → ℝ := hZ_ae.mk Z; have hZ'_eq : Z =ᵐ[P] Z' := hZ_ae.ae_eq_mk
  have hM_m : Measurable[m] M := Finset.measurable_sum _ fun t _ ↦
    measurable_const.mul ((ContinuousMap.measurable_eval t.1).comp hμ)
  have hQ_m : Measurable[m] Q := Finset.measurable_sum _ fun s _ ↦ Finset.measurable_sum _ fun t _ ↦
    measurable_const.mul ((ContinuousMap.measurable_eval (s.1, t.1)).comp hk)
  have hcf_Z' : ∀ r : ℝ, P[fun ω ↦ Complex.exp (Complex.I * ↑(r * Z' ω)) | m] =ᵐ[P]
      fun ω ↦ Complex.exp (Complex.I * ↑(r * M ω) - ↑((r ^ 2 * Q ω : ℝ) / 2 : ℝ)) := fun r ↦ by
    refine (condExp_congr_ae (hZ'_eq.symm.mono fun ω hω ↦ by
      rw [hω]; congr 3; simp only [Z, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring))
      |>.trans ((hcf I (fun t ↦ r * ξ t)).trans (Filter.Eventually.of_forall fun ω ↦ ?_))
    dsimp only; congr 1
    rw [show ∑ t : I, (r * ξ t) * μ ω t.1 = r * M ω by
          simp only [M, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ s : I, ∑ t : I, (r * ξ s) * (r * ξ t) * k ω (s.1, t.1) = r ^ 2 * Q ω by
          simp only [Q, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  refine ⟨(condExp_congr_ae hZ'_eq).trans ((condExp_comp_eq_integral_stdGaussian_of_charFun hm
      hZ_ae.measurable_mk hM_m hQ_m (fun ω ↦ (hk_psd ω).quad_nonneg I ξ) hcf_Z'
      (@measurable_snd Ω ℝ m inferInstance).stronglyMeasurable
      ((hZ_L2.integrable one_le_two).congr hZ'_eq)).trans (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only; rw [integral_add (integrable_const _) (hid.const_mul _), integral_const_mul,
      integral_id_gaussianReal]; simp [M])), ?_⟩
  refine (condExp_congr_ae (hZ'_eq.mono fun _ h ↦ by dsimp only [Z] at h ⊢; rw [h])).trans
    ((condExp_comp_eq_integral_stdGaussian_of_charFun hm hZ_ae.measurable_mk hM_m hQ_m
      (fun ω ↦ (hk_psd ω).quad_nonneg I ξ) hcf_Z'
      ((@measurable_snd Ω ℝ m inferInstance).pow_const 2).stronglyMeasurable
      (hZ_L2.integrable_sq.congr (hZ'_eq.mono fun _ h ↦ by dsimp only [Z] at h ⊢; rw [h]))).trans
      (Filter.Eventually.of_forall fun ω ↦ ?_)); dsimp only
  simp_rw [show ∀ z : ℝ, (M ω + Real.sqrt (Q ω) * z) ^ 2 =
      (M ω ^ 2 + 2 * M ω * Real.sqrt (Q ω) * z) + Q ω * z ^ 2 from fun z ↦ by
    have : Real.sqrt (Q ω) ^ 2 = Q ω := Real.sq_sqrt ((hk_psd ω).quad_nonneg I ξ); nlinarith]
  have hint1 : Integrable (fun z : ℝ ↦ M ω ^ 2 + 2 * M ω * Real.sqrt (Q ω) * z)
      (gaussianReal 0 1) := (integrable_const _).add (hid.const_mul _)
  rw [integral_add hint1 (hsq.const_mul _), integral_add (integrable_const _) (hid.const_mul _),
    integral_const_mul, integral_const_mul, integral_id_gaussianReal, integral_sq_stdGaussian]
  simp [M, Q]

variable [CompactSpace T]

/-- Extracting the $C(T, \mathbb{R})$-valued conditional expectation $P[f \mid m]$ from a
conditional Gaussian characteristic function. -/
theorem condExp_eq_of_hasCondGaussianCharFun (hm : m ≤ mΩ)
    {f : Ω → C(T, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {μ : Ω → C(T, ℝ)} (hμ : Measurable[m] μ)
    {k : Ω → C(T × T, ℝ)} (hk : Measurable[m] k) (hk_psd : ∀ ω, IsSymmetricPSD (k ω))
    (hcf : HasCondGaussianCharFun P m f μ k) : μ =ᵐ[P] P[f | m] := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hD_count.to_subtype
  have hpt : ∀ t : D, (fun ω ↦ μ ω t.1) =ᵐ[P] (fun ω ↦ P[f | m] ω t.1) := fun t ↦ by
    have h1 := (condExp_linComb_moments_of_hasCondGaussianCharFun hm hf hμ hk hk_psd hcf
      {t.1} (fun _ ↦ 1)).1
    simp_rw [show ∀ g : C(T, ℝ), ∑ u : ({t.1} : Finset T), (1 : ℝ) * g u.1 = g t.1 from fun g ↦ by
      rw [Finset.sum_coe_sort ({t.1} : Finset T) (fun x ↦ (1 : ℝ) * g x)]; simp] at h1
    exact h1.symm.trans (ContinuousLinearMap.comp_condExp_comm (m := m) hf.integrable_continuousMap
      (ContinuousMap.evalCLM ℝ t.1)).symm
  filter_upwards [ae_all_iff.mpr hpt] with ω hω; ext t
  exact congrFun (Continuous.ext_on hD_dense (μ ω).continuous (P[f | m] ω).continuous
    (fun s hs ↦ hω ⟨s, hs⟩)) t

/-- Extracting the $C(T \times T, \mathbb{R})$-valued conditional second-moment kernel from a
conditional Gaussian characteristic function. -/
theorem condExp_prodMul_eq_of_hasCondGaussianCharFun (hm : m ≤ mΩ)
    {f : Ω → C(T, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {μ : Ω → C(T, ℝ)} (hμ : Measurable[m] μ)
    {k : Ω → C(T × T, ℝ)} (hk : Measurable[m] k) (hk_psd : ∀ ω, IsSymmetricPSD (k ω))
    (hcf : HasCondGaussianCharFun P m f μ k) :
    k =ᵐ[P] fun ω ↦ P[fun ω' ↦ (f ω').prodMul (f ω') | m] ω - (μ ω).prodMul (μ ω) := by
  classical
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable (D ×ˢ D : Set (T × T)) := (hD_count.prod hD_count).to_subtype
  have hsingle : ∀ t : T, P[fun ω ↦ f ω t ^ 2 | m] =ᵐ[P] fun ω ↦ μ ω t ^ 2 + k ω (t, t) :=
    fun t ↦ by
      have h2 := (condExp_linComb_moments_of_hasCondGaussianCharFun hm hf hμ hk hk_psd hcf
        {t} (fun _ ↦ 1)).2
      simp_rw [show ∀ g : C(T, ℝ), ∑ u : ({t} : Finset T), (1 : ℝ) * g u.1 = g t from fun g ↦ by
          rw [Finset.sum_coe_sort ({t} : Finset T) (fun x ↦ (1 : ℝ) * g x)]; simp,
        show ∀ ω, ∑ u : ({t} : Finset T), ∑ v : ({t} : Finset T), (1 : ℝ) * 1 * k ω (u.1, v.1) =
            k ω (t, t) from fun ω ↦ by
          rw [Finset.sum_coe_sort ({t} : Finset T)
            (fun x ↦ ∑ v : ({t} : Finset T), (1 : ℝ) * 1 * k ω (x, v.1)), Finset.sum_singleton,
            Finset.sum_coe_sort ({t} : Finset T) (fun y ↦ (1 : ℝ) * 1 * k ω (t, y))]; simp] at h2
      exact h2
  have hpair : ∀ s t : T,
      P[fun ω ↦ f ω s * f ω t | m] =ᵐ[P] fun ω ↦ k ω (s, t) + μ ω s * μ ω t := fun s t ↦ by
    by_cases hst : s = t
    · subst hst; simp_rw [← sq]; filter_upwards [hsingle s] with ω hω; linarith
    · have hst2 := (condExp_linComb_moments_of_hasCondGaussianCharFun hm hf hμ hk hk_psd hcf
        {s, t} (fun _ ↦ 1)).2
      have hI : (Finset.univ : Finset ↥({s, t} : Finset T)) = {⟨s, by simp⟩, ⟨t, by simp⟩} := by
        ext ⟨u, hu⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff]; simpa using hu
      have hne : (⟨s, by simp⟩ : ↥({s, t} : Finset T)) ≠ ⟨t, by simp⟩ :=
        fun h ↦ hst (congrArg Subtype.val h)
      simp_rw [show ∀ g : C(T, ℝ), ∑ u : ↥({s, t} : Finset T), (1 : ℝ) * g u.1 = g s + g t from
          fun g ↦ by simp [hI, Finset.sum_pair hne],
        show ∀ ω, ∑ u : ↥({s, t} : Finset T), ∑ v : ↥({s, t} : Finset T),
            (1 : ℝ) * 1 * k ω (u.1, v.1) = k ω (s, s) + 2 * k ω (s, t) + k ω (t, t) from fun ω ↦ by
          simp only [hI, Finset.sum_pair hne, one_mul, (hk_psd ω).symm t s]; ring] at hst2
      have hfs := (hf.hasGaussianLaw_eval s).memLp_two.integrable_sq
      have hft := (hf.hasGaussianLaw_eval t).memLp_two.integrable_sq
      have hfst : Integrable (fun ω ↦ f ω s * f ω t) P :=
        (hf.hasGaussianLaw_eval s).memLp_two.integrable_mul (hf.hasGaussianLaw_eval t).memLp_two
      have hlinE : P[fun ω ↦ (f ω s + f ω t) ^ 2 | m] =ᵐ[P] fun ω ↦ P[fun ω ↦ f ω s ^ 2 | m] ω +
          2 * P[fun ω ↦ f ω s * f ω t | m] ω + P[fun ω ↦ f ω t ^ 2 | m] ω := by
        rw [show (fun ω ↦ (f ω s + f ω t) ^ 2) =
            ((fun ω ↦ f ω s ^ 2) + (2 : ℝ) • (fun ω ↦ f ω s * f ω t)) + fun ω ↦ f ω t ^ 2 by
          ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
        refine (condExp_add (hfs.add (hfst.smul (2 : ℝ))) hft m).trans ?_
        filter_upwards [condExp_add hfs (hfst.smul (2 : ℝ)) m,
          condExp_smul (2 : ℝ) (fun ω ↦ f ω s * f ω t) m] with ω h1 h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢; rw [h1, h2]
      filter_upwards [hst2, hsingle s, hsingle t, hlinE] with ω h1 h2 h3 h4; linarith
  have hpt : ∀ p : ↥(D ×ˢ D : Set (T × T)), (fun ω ↦ k ω p.1) =ᵐ[P]
      fun ω ↦ (P[fun ω' ↦ (f ω').prodMul (f ω') | m] ω - (μ ω).prodMul (μ ω)) p.1 := fun p ↦ by
    have h1 := ContinuousLinearMap.comp_condExp_comm (m := m) hf.integrable_prod_continuousMap
      (ContinuousMap.evalCLM ℝ p.1)
    rw [show (ContinuousMap.evalCLM ℝ p.1) ∘ (fun ω' ↦ (f ω').prodMul (f ω')) =
      fun ω' ↦ f ω' p.1.1 * f ω' p.1.2 by ext ω'; simp] at h1
    filter_upwards [h1, hpair p.1.1 p.1.2] with ω hω1 hω2
    simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, ContinuousMap.prodMul_apply,
      ContinuousMap.sub_apply] at hω1 ⊢; rw [hω1, hω2]; ring
  filter_upwards [ae_all_iff.mpr hpt] with ω hω; ext p
  exact congrFun (Continuous.ext_on (hD_dense.prod hD_dense) (k ω).continuous
    (P[fun ω' ↦ (f ω').prodMul (f ω') | m] ω - (μ ω).prodMul (μ ω)).continuous
    (fun q hq ↦ hω ⟨q, hq⟩)) p

end BanachExtraction

end CondGaussianCharFun

end Papers.arxiv_2408_17387
