module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.FirstPassage
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Papers.arxiv_2408_08240.GaussianInequalities.BorellConcentration
import Papers.arxiv_2408_08240.GaussianInequalities.SudakovDudley
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.FoldedNormal.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Slepian's Comparison Inequality and Dębicki–Tomanek Moment Bounds

This module formalizes Theorems 6 and 7 (`\label{estimative_RfBm}`) from the Appendix of
`arXiv:2408.08240`:

1. **Slepian's inequality**: Gaussian integration-by-parts interpolation (`slepian_finset`) and
   dyadic monotone approximation to continuous-path Gaussian processes on `[0, T]` (`slepian_Icc`).
2. **Dębicki–Tomanek moment bounds (`\label{estimative_RfBm}`)**: integrability of all nonnegative
   powers `(processRunningMax X T) ^ γ` via Borell–TIS sub-Gaussian tails
   (`integrable_processRunningMax_rpow`), exact running-maximum moments of time-changed Brownian
   motion via the reflection law, and comparison bounds for subadditive (`≥`, part (a)) and
   superadditive (`≤`, part (b)) stationary increment variance functions.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2408_08240

/-! ### 1. Slepian's Inequality -/

section Slepian

private lemma smoothTransition_deriv_bdd :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ x : ℝ, 0 ≤ deriv Real.smoothTransition x ∧
        |deriv Real.smoothTransition x| ≤ M₁ ∧
        |deriv (deriv Real.smoothTransition) x| ≤ M₂ := by
  have hcd2 : ContDiff ℝ 2 Real.smoothTransition := Real.smoothTransition.contDiff
  have hcont1 : Continuous (deriv Real.smoothTransition) :=
    (hcd2.deriv' (n := 1)).continuous
  have hcont2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    ((hcd2.deriv' (n := 1)).deriv' (n := 0)).continuous
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hcont1.abs.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hcont2.abs.continuousOn
  have hzero1 {x : ℝ} (hx : x < 0 ∨ 1 < x) :
      deriv Real.smoothTransition x = 0 ∧ deriv (deriv Real.smoothTransition) x = 0 := by
    rcases hx with hx0 | hx1
    · have hev1 : deriv Real.smoothTransition =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hx0] with y hy
        have hloc : Real.smoothTransition =ᶠ[𝓝 y] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz ↦
            Real.smoothTransition.zero_of_nonpos hz.le
        exact ((hasDerivAt_const y 0).congr_of_eventuallyEq hloc).deriv
      exact ⟨hev1.eq_of_nhds, ((hasDerivAt_const x 0).congr_of_eventuallyEq hev1).deriv⟩
    · have hev1 : deriv Real.smoothTransition =ᶠ[𝓝 x] 0 := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        have hloc : Real.smoothTransition =ᶠ[𝓝 y] 1 :=
          Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz ↦
            Real.smoothTransition.one_of_one_le hz.le
        exact ((hasDerivAt_const y 1).congr_of_eventuallyEq hloc).deriv
      exact ⟨hev1.eq_of_nhds, ((hasDerivAt_const x 0).congr_of_eventuallyEq hev1).deriv⟩
  refine ⟨max M₁ 0, max M₂ 0, le_max_right _ _, le_max_right _ _, fun x ↦ ?_⟩
  have hderiv_nn : 0 ≤ deriv Real.smoothTransition x := by
    have hs := ((hcd2.differentiable (by norm_num)).differentiableAt (x := x)).hasDerivAt
    exact ge_of_tendsto hs.tendsto_slope_zero_right
      (eventually_nhdsWithin_of_forall fun t ht ↦ smul_nonneg (inv_nonneg.mpr ht.out.le)
        (sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith [ht.out]))))
  refine ⟨hderiv_nn, ?_, ?_⟩
  · by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hM₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      simp [(hzero1 hx).1]
  · by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hM₂ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      simp [(hzero1 hx).2]

private lemma slepian_ibp_pi {S : Type*} [Fintype S] [DecidableEq S]
    (φ : ℝ → ℝ) (hφ_cd : ContDiff ℝ 2 φ) {M₁ M₂ : ℝ}
    (hφ_01 : ∀ u, 0 ≤ φ u ∧ φ u ≤ 1)
    (hφ_b1 : ∀ u, |deriv φ u| ≤ M₁) (hφ_b2 : ∀ u, |deriv (deriv φ) u| ≤ M₂)
    (v : S → ℝ) (c : ℝ) (A C : Matrix S S ℝ) (hAsa : IsSelfAdjoint A) (hAA : A * A = C) :
    let μ₀ : Measure (S → ℝ) := Measure.pi (fun _ : S ↦ gaussianReal 0 1)
    let W : (S → ℝ) → S → ℝ := fun g s ↦ v s + c * ∑ k : S, A s k * g k
    let G₁ : S → (S → ℝ) → ℝ := fun s z ↦ -(∏ r ∈ Finset.univ.erase s, φ (z r)) * deriv φ (z s)
    let H₂ : S → S → (S → ℝ) → ℝ := fun s t z ↦
      if s = t then -(∏ r ∈ Finset.univ.erase s, φ (z r)) * deriv (deriv φ) (z s)
      else -(∏ r ∈ (Finset.univ.erase s).erase t, φ (z r)) * deriv φ (z t) * deriv φ (z s)
    ∑ s : S, ∫ g : S → ℝ, G₁ s (W g) * (∑ k : S, A s k * g k) ∂μ₀ =
      c * ∑ s : S, ∑ t : S, C s t * ∫ g : S → ℝ, H₂ s t (W g) ∂μ₀ := by
  intro μ₀ W G₁ H₂
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (hφ_b1 0)
  have hM₂ : 0 ≤ M₂ := (abs_nonneg _).trans (hφ_b2 0)
  have hprod_01 (T : Finset S) (z : S → ℝ) : 0 ≤ ∏ r ∈ T, φ (z r) ∧ ∏ r ∈ T, φ (z r) ≤ 1 :=
    ⟨Finset.prod_nonneg fun r _ ↦ (hφ_01 (z r)).1,
      Finset.prod_le_one₀ (fun r _ ↦ (hφ_01 (z r)).1) fun r _ ↦ (hφ_01 (z r)).2⟩
  have hG₁_bdd (s : S) (z : S → ℝ) : |G₁ s z| ≤ M₁ := by
    dsimp only [G₁]
    rw [abs_mul, abs_neg, abs_of_nonneg (hprod_01 _ _).1]
    exact (mul_le_mul (hprod_01 _ _).2 (hφ_b1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hH₂_bdd (s t : S) (z : S → ℝ) : |H₂ s t z| ≤ max M₂ (M₁ ^ 2) := by
    dsimp only [H₂]
    split_ifs
    · rw [abs_mul, abs_neg, abs_of_nonneg (hprod_01 _ _).1]
      exact ((mul_le_mul (hprod_01 _ _).2 (hφ_b2 _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)).trans (le_max_left _ _)
    · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (hprod_01 _ _).1]
      calc (∏ r ∈ (Finset.univ.erase s).erase t, φ (z r)) * |deriv φ (z t)| * |deriv φ (z s)|
          ≤ 1 * M₁ * M₁ := mul_le_mul (mul_le_mul (hprod_01 _ _).2 (hφ_b1 _) (abs_nonneg _)
            zero_le_one) (hφ_b1 _) (abs_nonneg _) (by positivity)
        _ = M₁ ^ 2 := by ring
        _ ≤ max M₂ (M₁ ^ 2) := le_max_right _ _
  have hφ_d1 : Differentiable ℝ φ := hφ_cd.differentiable (by norm_num)
  have hφ_cd1 : ContDiff ℝ 1 (deriv φ) := hφ_cd.deriv' (n := 1)
  have hφ_d2 : Differentiable ℝ (deriv φ) := hφ_cd1.differentiable (by norm_num)
  have hφ_cd2 : Continuous (deriv (deriv φ)) := (hφ_cd1.deriv' (n := 0)).continuous
  have hW_cont (s : S) : Continuous (fun g : S → ℝ ↦ W g s) := by fun_prop
  have hG₁_cont (s : S) : Continuous (fun g : S → ℝ ↦ G₁ s (W g)) := by
    have _ := hφ_d1.continuous
    have _ := hφ_cd1.continuous
    dsimp only [G₁]
    fun_prop
  have hH₂_cont (s t : S) : Continuous (fun g : S → ℝ ↦ H₂ s t (W g)) := by
    have _ := hφ_d1.continuous
    have _ := hφ_cd1.continuous
    dsimp only [H₂]; split_ifs <;> fun_prop
  have hg_int (k : S) : Integrable (fun g : S → ℝ ↦ g k) μ₀ := by
    have hmp := measurePreserving_eval (fun _ : S ↦ gaussianReal 0 1) k
    simpa [Function.comp_def] using hmp.integrable_comp_of_integrable
      (IsGaussian.integrable_id (μ := gaussianReal 0 1))
  have hpiece_int (s k : S) : Integrable (fun g : S → ℝ ↦ G₁ s (W g) * g k) μ₀ :=
    ((hg_int k).norm.const_mul M₁).mono'
      (((hG₁_cont s).mul (continuous_apply k)).aestronglyMeasurable)
      (.of_forall fun g ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hG₁_bdd s _) (abs_nonneg _))
  have hH₂_int (s t : S) : Integrable (fun g : S → ℝ ↦ H₂ s t (W g)) μ₀ :=
    Integrable.of_bound (hH₂_cont s t).aestronglyMeasurable (max M₂ (M₁ ^ 2))
      (.of_forall fun g ↦ by rw [Real.norm_eq_abs]; exact hH₂_bdd s t _)
  have hderiv (s k : S) (g : S → ℝ) (u : ℝ) :
      HasDerivAt (fun x : ℝ ↦ G₁ s (W (Function.update g k x)))
        (∑ t : S, H₂ s t (W (Function.update g k u)) * (c * A t k)) u := by
    have hW_hd (t : S) : HasDerivAt (fun x : ℝ ↦ W (Function.update g k x) t) (c * A t k) u := by
      have hupd (x : ℝ) : W (Function.update g k x) t =
          v t + c * (A t k * x + ∑ j ∈ Finset.univ.erase k, A t j * g j) := by
        dsimp only [W]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
        congr 2; congr 1
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp_rw [hupd]
      exact ((((hasDerivAt_id u).const_mul (A t k)).add_const _).const_mul c).const_add (v t)
        |>.congr_deriv (by ring)
    have hd_prod := HasDerivAt.finsetProd (u := Finset.univ.erase s)
      (f := fun r x ↦ φ (W (Function.update g k x) r))
      fun r _ ↦ (hφ_d1 (W (Function.update g k u) r)).hasDerivAt.comp u (hW_hd r)
    have hd_dφ := (hφ_d2 (W (Function.update g k u) s)).hasDerivAt.comp u (hW_hd s)
    have hfun_eq : (fun x : ℝ ↦ G₁ s (W (Function.update g k x))) =
        (-∏ r ∈ Finset.univ.erase s, fun x ↦ φ (W (Function.update g k x) r)) *
          (deriv φ ∘ fun x ↦ W (Function.update g k x) s) := by
      ext x; simp [G₁]
    rw [hfun_eq]
    refine (hd_prod.neg.mul hd_dφ).congr_deriv ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    simp only [H₂, ite_eq_left rfl]
    have hsum_eq : ∑ t ∈ Finset.univ.erase s,
        H₂ s t (W (Function.update g k u)) * (c * A t k) =
        -(∑ i ∈ Finset.univ.erase s,
          (∏ j ∈ (Finset.univ.erase s).erase i, φ (W (Function.update g k u) j)) •
            (deriv φ (W (Function.update g k u) i) * (c * A i k))) *
          deriv φ (W (Function.update g k u) s) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      simp only [H₂, ite_eq_right (Finset.ne_of_mem_erase ht).symm, smul_eq_mul]
      ring
    rw [hsum_eq]
    simp only [Finset.prod_apply, Pi.neg_apply, Function.comp_apply]
    ring
  have hibp_coord (s k : S) :
      ∫ g : S → ℝ, G₁ s (W g) * g k ∂μ₀ =
        ∑ t : S, (c * A t k) * ∫ g : S → ℝ, H₂ s t (W g) ∂μ₀ := by
    rw [← TauCeti.integral_integral_update_pi (fun _ : S ↦ gaussianReal 0 1) k (hpiece_int s k)]
    have hslice (g : S → ℝ) :
        ∫ x : ℝ, G₁ s (W (Function.update g k x)) * x ∂gaussianReal 0 1 =
          ∑ t : S, (c * A t k) * ∫ x : ℝ, H₂ s t (W (Function.update g k x)) ∂gaussianReal 0 1 := by
      let F : ℝ → ℝ := fun x ↦ G₁ s (W (Function.update g k x))
      have hupd_cont : Continuous (fun x : ℝ ↦ Function.update g k x) := by fun_prop
      have hF_diff : Differentiable ℝ F := fun x ↦ (hderiv s k g x).differentiableAt
      have hF_mul : Integrable (fun x ↦ x * F x) (gaussianReal 0 1) := by
        refine ((integrable_abs_rpow_gaussianReal 1 (by norm_num : (0 : ℝ) ≤ 1)).const_mul M₁).mono'
          ((continuous_id.mul ((hG₁_cont s).comp hupd_cont)).aestronglyMeasurable)
          (.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, Real.rpow_one, mul_comm M₁]
        exact mul_le_mul_of_nonneg_left (hG₁_bdd s _) (abs_nonneg x)
      have hF_deriv_int : Integrable (deriv F) (gaussianReal 0 1) := by
        have hsum_int :
            Integrable (fun x ↦ ∑ t : S, H₂ s t (W (Function.update g k x)) * (c * A t k))
              (gaussianReal 0 1) :=
          integrable_finsetSum Finset.univ fun t _ ↦
            Integrable.of_bound
              (((hH₂_cont s t).comp hupd_cont).mul_const (c * A t k)).aestronglyMeasurable
              (max M₂ (M₁ ^ 2) * |c * A t k|) (.of_forall fun x ↦ by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right (hH₂_bdd s t _) (abs_nonneg _))
        exact hsum_int.congr (.of_forall fun x ↦ ((hderiv s k g x).deriv).symm)
      have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal F hF_diff hF_mul
        hF_deriv_int
      have hcomm : ∫ x : ℝ, F x * x ∂gaussianReal 0 1 = ∫ x : ℝ, x * F x ∂gaussianReal 0 1 :=
        integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
      rw [hcomm, hibp]
      have hsum_eq :
          ∫ x : ℝ, deriv F x ∂gaussianReal 0 1 =
            ∫ x : ℝ, ∑ t : S, H₂ s t (W (Function.update g k x)) * (c * A t k)
              ∂gaussianReal 0 1 :=
        integral_congr_ae (.of_forall fun x ↦ (hderiv s k g x).deriv)
      have hsum_split :
          ∫ x : ℝ, ∑ t : S, H₂ s t (W (Function.update g k x)) * (c * A t k)
              ∂gaussianReal 0 1 =
            ∑ t : S, ∫ x : ℝ, H₂ s t (W (Function.update g k x)) * (c * A t k)
              ∂gaussianReal 0 1 :=
        integral_finsetSum Finset.univ fun t _ ↦
          Integrable.of_bound
            (((hH₂_cont s t).comp hupd_cont).mul_const (c * A t k)).aestronglyMeasurable
            (max M₂ (M₁ ^ 2) * |c * A t k|) (.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hH₂_bdd s t _) (abs_nonneg _))
      rw [hsum_eq, hsum_split]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [integral_mul_const, mul_comm]
    have hupd_eq (g : S → ℝ) :
        (fun x : ℝ ↦ G₁ s (W (Function.update g k x)) * Function.update g k x k) =
          fun x : ℝ ↦ G₁ s (W (Function.update g k x)) * x :=
      funext fun x ↦ by rw [Function.update_self]
    simp_rw [hupd_eq]
    have h1 : (fun g ↦ ∫ x, G₁ s (W (Function.update g k x)) * x ∂gaussianReal 0 1) =
        fun g ↦ ∑ t : S, (c * A t k) * ∫ x, H₂ s t (W (Function.update g k x)) ∂gaussianReal 0 1 :=
      funext hslice
    have hcomp_int (t : S) :
        Integrable (fun p : (S → ℝ) × ℝ ↦ H₂ s t (W (Function.update p.1 k p.2)))
          (μ₀.prod (gaussianReal 0 1)) :=
      (TauCeti.measurePreserving_update_prod_pi (fun _ : S ↦ gaussianReal 0 1)
        k).integrable_comp_of_integrable (hH₂_int s t)
    rw [h1, integral_finsetSum Finset.univ fun t _ ↦ (hcomp_int t).integral_prod_left.const_mul _]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_const_mul, TauCeti.integral_integral_update_pi (fun _ : S ↦ gaussianReal 0 1) k
      (hH₂_int s t)]
  calc ∑ s : S, ∫ g : S → ℝ, G₁ s (W g) * (∑ k : S, A s k * g k) ∂μ₀
      = ∑ s : S, ∑ k : S, A s k * ∫ g : S → ℝ, G₁ s (W g) * g k ∂μ₀ := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have heq (g : S → ℝ) : G₁ s (W g) * (∑ k : S, A s k * g k) =
            ∑ k : S, A s k * (G₁ s (W g) * g k) := by rw [Finset.mul_sum]; congr; ext k; ring
        simp_rw [heq, integral_finsetSum Finset.univ fun k _ ↦ (hpiece_int s k).const_mul (A s k),
          integral_const_mul]
    _ = ∑ s : S, ∑ k : S, A s k * ∑ t : S, (c * A t k) * ∫ g : S → ℝ, H₂ s t (W g) ∂μ₀ := by
        simp_rw [hibp_coord]
    _ = c * ∑ s : S, ∑ t : S, C s t * ∫ g : S → ℝ, H₂ s t (W g) ∂μ₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hAt : ∀ k, A t k = A k t := fun k ↦ by
          simpa using congrFun (congrFun hAsa k) t
        have hAAst : ∑ k : S, A s k * A t k = C s t := by
          rw [← hAA, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [hAt k]
        rw [← hAAst, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma slepian_lim_tail {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Finset ι} (hF : F.Nonempty) (W : ι → Ω → ℝ)
    (hW : ∀ i ∈ F, AEMeasurable (W i) P) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ ω,
      (1 - ∏ s : F, (1 - Real.smoothTransition (((n : ℝ) + 1) * (W s.1 ω - lam)))) ∂P)
      atTop (𝓝 (P.real {ω | lam < F.sup' hF (fun i ↦ W i ω)})) := by
  have hsup_meas : AEMeasurable (fun ω ↦ F.sup' hF (fun i ↦ W i ω)) P :=
    aemeasurable_sup' hF hW
  let g_lim : Ω → ℝ := hsup_meas.mk _
  have hae_eq : (fun ω ↦ F.sup' hF (fun i ↦ W i ω)) =ᵐ[P] g_lim := hsup_meas.ae_eq_mk
  have hm_set : MeasurableSet {ω | lam < g_lim ω} :=
    measurableSet_lt measurable_const hsup_meas.measurable_mk
  have hmeas_eq : P.real {ω | lam < F.sup' hF (fun i ↦ W i ω)} = P.real {ω | lam < g_lim ω} :=
    measureReal_congr (hae_eq.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω])
  have hpt : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      1 - ∏ s : F, (1 - Real.smoothTransition (((n : ℝ) + 1) * (W s.1 ω - lam))))
      atTop (𝓝 ({ω' | lam < g_lim ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)) := by
    filter_upwards [hae_eq] with ω hω
    by_cases hlt : lam < g_lim ω
    · rw [Set.indicator_of_mem hlt]
      have hlt' : lam < F.sup' hF (fun i ↦ W i ω) := hω ▸ hlt
      obtain ⟨i₀, hi₀, hlt_i⟩ := (Finset.lt_sup'_iff hF).mp hlt'
      obtain ⟨N, hN⟩ := exists_nat_gt ((W i₀ ω - lam)⁻¹)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hpos : 0 < W i₀ ω - lam := sub_pos.mpr hlt_i
      have hge : 1 ≤ ((n : ℝ) + 1) * (W i₀ ω - lam) := calc
        (1 : ℝ) = (W i₀ ω - lam)⁻¹ * (W i₀ ω - lam) := (inv_mul_cancel₀ hpos.ne').symm
        _ ≤ ((n : ℝ) + 1) * (W i₀ ω - lam) :=
            mul_le_mul_of_nonneg_right (by linarith [hN, show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
              hpos.le
      have hzero : 1 - Real.smoothTransition (((n : ℝ) + 1) * (W i₀ ω - lam)) = 0 := by
        rw [Real.smoothTransition.one_of_one_le hge, sub_self]
      rw [Finset.prod_eq_zero (Finset.mem_univ ⟨i₀, hi₀⟩) hzero, sub_zero]
    · rw [Set.indicator_of_notMem hlt]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have hle (s : F) : ((n : ℝ) + 1) * (W s.1 ω - lam) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (sub_nonpos.mpr ((Finset.le_sup' (fun i ↦ W i ω) s.2).trans (hω ▸ not_lt.mp hlt)))
      have hprod : ∏ s : F, (1 - Real.smoothTransition (((n : ℝ) + 1) * (W s.1 ω - lam))) = 1 :=
        Finset.prod_eq_one fun s _ ↦ by
          rw [Real.smoothTransition.zero_of_nonpos (hle s), sub_zero]
      rw [hprod, sub_self]
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ by
      refine (AEMeasurable.const_sub ?_ 1).aestronglyMeasurable
      exact Finset.aemeasurable_fun_prod _ fun s _ ↦ AEMeasurable.const_sub
        (((Real.smoothTransition.contDiff (n := 0)).continuous.measurable).comp_aemeasurable
          (((hW s.1 s.2).sub_const _).const_mul _)) 1)
    (integrable_const 1)
    (fun n ↦ .of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_le]
      have hp0 : 0 ≤ ∏ s : F, (1 - Real.smoothTransition (((n : ℝ) + 1) * (W s.1 ω - lam))) :=
        Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr (Real.smoothTransition.le_one _)
      have hp1 : ∏ s : F, (1 - Real.smoothTransition (((n : ℝ) + 1) * (W s.1 ω - lam))) ≤ 1 :=
        Finset.prod_le_one₀ (fun s _ ↦ sub_nonneg.mpr (Real.smoothTransition.le_one _))
          fun s _ ↦ sub_le_self _ (Real.smoothTransition.nonneg _)
      exact ⟨by linarith, by linarith⟩)
    hpt
  have hind : ∫ a, {ω' | lam < g_lim ω'}.indicator (fun _ ↦ (1 : ℝ)) a ∂P =
      P.real {ω | lam < g_lim ω} := by
    have hind1 := integral_indicator_one (μ := P) hm_set
    change ∫ a, {ω' | lam < g_lim ω'}.indicator (1 : Ω → ℝ) a ∂P = _ at hind1
    exact hind1
  rw [hind, ← hmeas_eq] at hdct
  exact hdct

private lemma slepian_tendsto_dyadic_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (W · ω) (Icc (0 : ℝ≥0) T)) (lam : ℝ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n)
      (fun t ↦ W t ω)}) atTop (𝓝 (P.real {ω | lam < processRunningMax W T ω})) := by
  have hunion_eq :
      P {ω | lam < processRunningMax W T ω} =
        P (⋃ n : ℕ,
          {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ W t ω)}) := by
    refine measure_congr ?_
    filter_upwards [hcont] with ω hω
    have htend := tendsto_sup'_dyadicGrid_processRunningMax hω
    have hle (n : ℕ) : (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ W t ω) ≤
        processRunningMax W T ω := by
      have hK : IsCompact ((fun t ↦ W t ω) '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hω
      exact Finset.sup'_le (dyadicGrid_nonempty T n) _ fun t ht ↦
        le_csSup hK.bddAbove ⟨t, dyadicGrid_subset_Icc n ht, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun hlt ↦ (htend.eventually (Ioi_mem_nhds hlt)).exists,
      fun ⟨n, hn⟩ ↦ lt_of_lt_of_le hn (hle n)⟩
  have hm : Monotone (fun n ↦
      {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ W t ω)}) :=
    fun m n hmn ω hω ↦ by
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      exact lt_of_lt_of_le hω (Finset.sup'_mono _ (dyadicGrid_mono hmn) _)
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp
    (tendsto_measure_iUnion_atTop (μ := P) hm)
  simpa only [Function.comp_def, ← hunion_eq, ← Measure.real_def] using ht

/-- **Slepian inequality on finite index sets**: if `X` and `Y` are centered Gaussian
families indexed by `F` with equal marginal variances and `E[(X_i - X_j)^2] ≤ E[(Y_i - Y_j)^2]`,
then `P₁ {lam < sup_{i ∈ F} X_i} ≤ P₂ {lam < sup_{i ∈ F} Y_i}` for all `lam : ℝ`. -/
theorem slepian_finset {ι Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ι → Ω₁ → ℝ} {Y : ι → Ω₂ → ℝ}
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    {F : Finset ι} (hF : F.Nonempty)
    (hEX : ∀ i ∈ F, ∫ ω, X i ω ∂P₁ = 0) (hEY : ∀ i ∈ F, ∫ ω, Y i ω ∂P₂ = 0)
    (hdiag : ∀ i ∈ F, ∫ ω, (X i ω) ^ 2 ∂P₁ = ∫ ω, (Y i ω) ^ 2 ∂P₂)
    (hinc : ∀ i ∈ F, ∀ j ∈ F,
      ∫ ω, (X i ω - X j ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y i ω - Y j ω) ^ 2 ∂P₂)
    (lam : ℝ) :
    P₁.real {ω | lam < F.sup' hF (fun i ↦ X i ω)} ≤
      P₂.real {ω | lam < F.sup' hF (fun i ↦ Y i ω)} := by
  classical
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  let ZX : F → Ω₁ → ℝ := fun i ω ↦ X i.1 ω
  let ZY : F → Ω₂ → ℝ := fun i ω ↦ Y i.1 ω
  obtain ⟨hCX, hlawX⟩ := hasLaw_toLp_multivariateGaussian_zero_fintype (hX.hasGaussianLaw F)
    fun i ↦ hEX i.1 i.2
  obtain ⟨hCY, hlawY⟩ := hasLaw_toLp_multivariateGaussian_zero_fintype (hY.hasGaussianLaw F)
    fun i ↦ hEY i.1 i.2
  let CX := Matrix.of fun i j : F ↦ cov[ZX i, ZX j; P₁]
  let CY := Matrix.of fun i j : F ↦ cov[ZY i, ZY j; P₂]
  let AX := CFC.sqrt CX
  let AY := CFC.sqrt CY
  have hCX_diag (s : F) : CX s s = CY s s := by
    simp only [CX, CY, Matrix.of_apply, covariance_self (hX.hasGaussianLaw_eval s.1).aemeasurable,
      covariance_self (hY.hasGaussianLaw_eval s.1).aemeasurable, ZX, ZY]
    rw [variance_eq_integral (hX.hasGaussianLaw_eval s.1).aemeasurable,
      variance_eq_integral (hY.hasGaussianLaw_eval s.1).aemeasurable]
    simp [hEX s.1 s.2, hEY s.1 s.2, hdiag s.1 s.2]
  have hCY_le_CX (s t : F) : CY s t ≤ CX s t := by
    have hsubX : ∫ ω, (X s.1 ω - X t.1 ω) ^ 2 ∂P₁ = CX s s - 2 * CX s t + CX t t := by
      have hX2 (k : F) : MemLp (X k.1) 2 P₁ := (hX.hasGaussianLaw_eval k.1).memLp_two
      have hsq (k : F) : Integrable (fun ω ↦ X k.1 ω ^ 2) P₁ := (hX2 k).integrable_sq
      have hmul : Integrable (fun ω ↦ 2 * (X s.1 ω * X t.1 ω)) P₁ :=
        ((hX2 s).integrable_mul (hX2 t)).const_mul 2
      have h1 : (fun ω ↦ (X s.1 ω - X t.1 ω) ^ 2) =
          fun ω ↦ (X s.1 ω ^ 2 - 2 * (X s.1 ω * X t.1 ω)) + X t.1 ω ^ 2 :=
        funext fun ω ↦ by ring
      have hadd : ∫ ω, (X s.1 ω - X t.1 ω) ^ 2 ∂P₁ =
          (∫ ω, X s.1 ω ^ 2 ∂P₁ - 2 * ∫ ω, X s.1 ω * X t.1 ω ∂P₁) + ∫ ω, X t.1 ω ^ 2 ∂P₁ := by
        have hadd1 := integral_add ((hsq s).sub hmul) (hsq t)
        have hadd2 := integral_sub (hsq s) hmul
        rw [integral_const_mul] at hadd2
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hadd2
        rw [h1]; exact hadd1.trans (by rw [hadd2])
      have hcov_st : CX s t = ∫ ω, X s.1 ω * X t.1 ω ∂P₁ := by
        simp [CX, covariance_eq_sub (hX2 s) (hX2 t), ZX, hEX s.1 s.2, hEX t.1 t.2]
      have hcov_ss : CX s s = ∫ ω, (X s.1 ω) ^ 2 ∂P₁ := by
        simp [CX, covariance_eq_sub (hX2 s) (hX2 s), ZX, hEX s.1 s.2, sq]
      have hcov_tt : CX t t = ∫ ω, (X t.1 ω) ^ 2 ∂P₁ := by
        simp [CX, covariance_eq_sub (hX2 t) (hX2 t), ZX, hEX t.1 t.2, sq]
      linarith
    have hsubY : ∫ ω, (Y s.1 ω - Y t.1 ω) ^ 2 ∂P₂ = CY s s - 2 * CY s t + CY t t := by
      have hY2 (k : F) : MemLp (Y k.1) 2 P₂ := (hY.hasGaussianLaw_eval k.1).memLp_two
      have hsq (k : F) : Integrable (fun ω ↦ Y k.1 ω ^ 2) P₂ := (hY2 k).integrable_sq
      have hmul : Integrable (fun ω ↦ 2 * (Y s.1 ω * Y t.1 ω)) P₂ :=
        ((hY2 s).integrable_mul (hY2 t)).const_mul 2
      have h1 : (fun ω ↦ (Y s.1 ω - Y t.1 ω) ^ 2) =
          fun ω ↦ (Y s.1 ω ^ 2 - 2 * (Y s.1 ω * Y t.1 ω)) + Y t.1 ω ^ 2 :=
        funext fun ω ↦ by ring
      have hadd : ∫ ω, (Y s.1 ω - Y t.1 ω) ^ 2 ∂P₂ =
          (∫ ω, Y s.1 ω ^ 2 ∂P₂ - 2 * ∫ ω, Y s.1 ω * Y t.1 ω ∂P₂) + ∫ ω, Y t.1 ω ^ 2 ∂P₂ := by
        have hadd1 := integral_add ((hsq s).sub hmul) (hsq t)
        have hadd2 := integral_sub (hsq s) hmul
        rw [integral_const_mul] at hadd2
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd1 hadd2
        rw [h1]; exact hadd1.trans (by rw [hadd2])
      have hcov_st : CY s t = ∫ ω, Y s.1 ω * Y t.1 ω ∂P₂ := by
        simp [CY, covariance_eq_sub (hY2 s) (hY2 t), ZY, hEY s.1 s.2, hEY t.1 t.2]
      have hcov_ss : CY s s = ∫ ω, (Y s.1 ω) ^ 2 ∂P₂ := by
        simp [CY, covariance_eq_sub (hY2 s) (hY2 s), ZY, hEY s.1 s.2, sq]
      have hcov_tt : CY t t = ∫ ω, (Y t.1 ω) ^ 2 ∂P₂ := by
        simp [CY, covariance_eq_sub (hY2 t) (hY2 t), ZY, hEY t.1 t.2, sq]
      linarith
    linarith [hinc s.1 s.2 t.1 t.2, hCX_diag s, hCX_diag t]
  let μ₀ : Measure (F → ℝ) := Measure.pi (fun _ : F ↦ gaussianReal 0 1)
  let μ := μ₀.prod μ₀
  let GX : (F → ℝ) → F → ℝ := fun g s ↦ ∑ k : F, AX s k * g k
  let GY : (F → ℝ) → F → ℝ := fun g s ↦ ∑ k : F, AY s k * g k
  have hGX_law : μ₀.map GX = P₁.map (fun ω s ↦ ZX s ω) := by
    have hcomp1 : GX = WithLp.ofLp ∘ (Matrix.toEuclideanCLM (𝕜 := ℝ) AX) ∘ WithLp.toLp 2 := by
      ext g s
      change (∑ k : F, AX s k * g k) = (AX.mulVec g) s
      rfl
    have hcomp2 : (fun ω s ↦ ZX s ω) =
        WithLp.ofLp ∘ fun ω ↦ WithLp.toLp 2 (fun s ↦ ZX s ω) := rfl
    have hCX_eq : CX = Matrix.of fun i j : F ↦
        cov[fun ω ↦ F.restrict (fun x ↦ X x ω) i, fun ω ↦ F.restrict (fun x ↦ X x ω) j; P₁] := rfl
    have hclmX : (⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) AX)) =
        Matrix.toEuclideanLin (𝕜 := ℝ) AX := rfl
    rw [hcomp1, hcomp2, ← Measure.map_map (WithLp.measurable_ofLp 2 _)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) AX).continuous.measurable.comp
          (WithLp.measurable_toLp 2 _)),
      ← Measure.map_map (Matrix.toEuclideanCLM (𝕜 := ℝ) AX).continuous.measurable
        (WithLp.measurable_toLp 2 _),
      map_pi_eq_stdGaussian, hclmX,
      show (stdGaussian (EuclideanSpace ℝ F)).map (Matrix.toEuclideanLin (𝕜 := ℝ) AX) =
        multivariateGaussian 0 CX by simp [multivariateGaussian, AX],
      hCX_eq, ← hlawX.map_eq,
      AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_ofLp 2 _).aemeasurable
        hlawX.aemeasurable]
    rfl
  have hGY_law : μ₀.map GY = P₂.map (fun ω s ↦ ZY s ω) := by
    have hcomp1 : GY = WithLp.ofLp ∘ (Matrix.toEuclideanCLM (𝕜 := ℝ) AY) ∘ WithLp.toLp 2 := by
      ext g s
      change (∑ k : F, AY s k * g k) = (AY.mulVec g) s
      rfl
    have hcomp2 : (fun ω s ↦ ZY s ω) =
        WithLp.ofLp ∘ fun ω ↦ WithLp.toLp 2 (fun s ↦ ZY s ω) := rfl
    have hCY_eq : CY = Matrix.of fun i j : F ↦
        cov[fun ω ↦ F.restrict (fun x ↦ Y x ω) i, fun ω ↦ F.restrict (fun x ↦ Y x ω) j; P₂] := rfl
    have hclmY : (⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) AY)) =
        Matrix.toEuclideanLin (𝕜 := ℝ) AY := rfl
    rw [hcomp1, hcomp2, ← Measure.map_map (WithLp.measurable_ofLp 2 _)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ) AY).continuous.measurable.comp
          (WithLp.measurable_toLp 2 _)),
      ← Measure.map_map (Matrix.toEuclideanCLM (𝕜 := ℝ) AY).continuous.measurable
        (WithLp.measurable_toLp 2 _),
      map_pi_eq_stdGaussian, hclmY,
      show (stdGaussian (EuclideanSpace ℝ F)).map (Matrix.toEuclideanLin (𝕜 := ℝ) AY) =
        multivariateGaussian 0 CY by simp [multivariateGaussian, AY],
      hCY_eq, ← hlawY.map_eq,
      AEMeasurable.map_map_of_aemeasurable (WithLp.measurable_ofLp 2 _).aemeasurable
        hlawY.aemeasurable]
    rfl
  obtain ⟨M₁, M₂, _, _, hall⟩ := smoothTransition_deriv_bdd
  let Z : ℝ → (F → ℝ) × (F → ℝ) → F → ℝ :=
    fun θ p s ↦ Real.cos θ * GX p.1 s + Real.sin θ * GY p.2 s
  have hstep_n (n : ℕ) :
      let φ : ℝ → ℝ := fun u ↦ 1 - Real.smoothTransition (((n : ℝ) + 1) * (u - lam))
      let Φ : (F → ℝ) → ℝ := fun z ↦ 1 - ∏ s : F, φ (z s)
      ∫ ω, Φ (fun s ↦ ZX s ω) ∂P₁ ≤ ∫ ω, Φ (fun s ↦ ZY s ω) ∂P₂ := by
    intro φ Φ
    have hc_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hφ_cd : ContDiff ℝ 2 φ :=
      contDiff_const.sub ((Real.smoothTransition.contDiff (n := 2)).comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))
    have hφ_01 (u : ℝ) : 0 ≤ φ u ∧ φ u ≤ 1 :=
      ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
        sub_le_self _ (Real.smoothTransition.nonneg _)⟩
    have hφ_deriv (u : ℝ) :
        deriv φ u = -((n : ℝ) + 1) * deriv Real.smoothTransition (((n : ℝ) + 1) * (u - lam)) := by
      have hd1 : HasDerivAt (fun x ↦ ((n : ℝ) + 1) * (x - lam)) ((n : ℝ) + 1) u := by
        simpa using ((hasDerivAt_id u).sub_const lam).const_mul ((n : ℝ) + 1)
      have hd2 := (((Real.smoothTransition.contDiff (n := 2)).differentiable (by norm_num))
        (((n : ℝ) + 1) * (u - lam))).hasDerivAt.comp u hd1
      have hd3 := ((hasDerivAt_const u (1 : ℝ)).sub hd2).deriv
      change deriv (fun x ↦ 1 - Real.smoothTransition (((n : ℝ) + 1) * (x - lam))) u = _
      rw [show (fun x ↦ 1 - Real.smoothTransition (((n : ℝ) + 1) * (x - lam))) =
        (fun x ↦ 1) - Real.smoothTransition ∘ fun x ↦ ((n : ℝ) + 1) * (x - lam) from rfl, hd3]
      ring
    have hφ_deriv2 (u : ℝ) :
        deriv (deriv φ) u = -((n : ℝ) + 1) ^ 2 *
          deriv (deriv Real.smoothTransition) (((n : ℝ) + 1) * (u - lam)) := by
      simp_rw [funext hφ_deriv]
      have hd1 : HasDerivAt (fun x ↦ ((n : ℝ) + 1) * (x - lam)) ((n : ℝ) + 1) u := by
        simpa using ((hasDerivAt_id u).sub_const lam).const_mul ((n : ℝ) + 1)
      have hd2 := (((Real.smoothTransition.contDiff (n := 2)).deriv' (n := 1)).differentiable
        (by norm_num) (((n : ℝ) + 1) * (u - lam))).hasDerivAt.comp u hd1
      exact (hd2.const_mul (-((n : ℝ) + 1))).deriv.trans (by ring)
    have hφ_nonpos (u : ℝ) : deriv φ u ≤ 0 := by
      rw [hφ_deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hall _).1
    have hφ_b1 (u : ℝ) : |deriv φ u| ≤ ((n : ℝ) + 1) * M₁ := by
      rw [hφ_deriv, abs_mul, abs_neg, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (hall _).2.1 hc_pos.le
    have hφ_b2 (u : ℝ) : |deriv (deriv φ) u| ≤ ((n : ℝ) + 1) ^ 2 * M₂ := by
      rw [hφ_deriv2, abs_mul, abs_neg, abs_of_pos (sq_pos_of_pos hc_pos)]
      exact mul_le_mul_of_nonneg_left (hall _).2.2 (sq_nonneg _)
    let G₁ : F → (F → ℝ) → ℝ := fun s z ↦ -(∏ r ∈ Finset.univ.erase s, φ (z r)) * deriv φ (z s)
    let H₂ : F → F → (F → ℝ) → ℝ := fun s t z ↦
      if s = t then -(∏ r ∈ Finset.univ.erase s, φ (z r)) * deriv (deriv φ) (z s)
      else -(∏ r ∈ (Finset.univ.erase s).erase t, φ (z r)) * deriv φ (z t) * deriv φ (z s)
    have hΦ_cont : Continuous Φ := by
      have _ := hφ_cd.continuous
      dsimp only [Φ]
      fun_prop
    have hZ_p_cont (t : ℝ) : Continuous (fun p : (F → ℝ) × (F → ℝ) ↦ Z t p) :=
      continuous_pi fun s ↦ by dsimp only [Z, GX, GY]; fun_prop
    let Fint : ℝ → ℝ := fun θ ↦ ∫ p, Φ (Z θ p) ∂μ
    have hF_deriv (θ : ℝ) : HasDerivAt Fint
        (Real.sin θ * Real.cos θ * ∑ s : F, ∑ t : F,
          (CY s t - CX s t) * ∫ p, H₂ s t (Z θ p) ∂μ) θ := by
      have hG₁_bdd (s : F) (z : F → ℝ) : |G₁ s z| ≤ ((n : ℝ) + 1) * M₁ := by
        dsimp only [G₁]
        have hp := Finset.prod_nonneg (s := Finset.univ.erase s) fun r _ ↦ (hφ_01 (z r)).1
        have hp1 := Finset.prod_le_one₀ (s := Finset.univ.erase s)
          (fun r _ ↦ (hφ_01 (z r)).1) fun r _ ↦ (hφ_01 (z r)).2
        rw [abs_mul, abs_neg, abs_of_nonneg hp]
        exact (mul_le_mul hp1 (hφ_b1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      let B : ((F → ℝ) × (F → ℝ)) → ℝ :=
        fun p ↦ (((n : ℝ) + 1) * M₁) * ∑ s : F, (|GX p.1 s| + |GY p.2 s|)
      have hGX_int (s : F) : Integrable (fun g ↦ |GX g s|) μ₀ := by
        have hint (k : F) : Integrable (fun g : F → ℝ ↦ |AX s k| * |g k|) μ₀ :=
          ((measurePreserving_eval (fun _ : F ↦ gaussianReal 0 1)
            k).integrable_comp_of_integrable
            (IsGaussian.integrable_id (μ := gaussianReal 0 1))).norm.const_mul |AX s k|
        refine (integrable_finsetSum Finset.univ fun k _ ↦ hint k).mono'
          (by fun_prop) (.of_forall fun g ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs]
        dsimp only [GX]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul])
      have hGY_int (s : F) : Integrable (fun g ↦ |GY g s|) μ₀ := by
        have hint (k : F) : Integrable (fun g : F → ℝ ↦ |AY s k| * |g k|) μ₀ :=
          ((measurePreserving_eval (fun _ : F ↦ gaussianReal 0 1)
            k).integrable_comp_of_integrable
            (IsGaussian.integrable_id (μ := gaussianReal 0 1))).norm.const_mul |AY s k|
        refine (integrable_finsetSum Finset.univ fun k _ ↦ hint k).mono'
          (by fun_prop) (.of_forall fun g ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs]
        dsimp only [GY]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul])
      have hB_int : Integrable B μ := (integrable_finsetSum Finset.univ fun s _ ↦
        ((hGX_int s).comp_fst μ₀).add ((hGY_int s).comp_snd μ₀)).const_mul _
      let F' : ℝ → ((F → ℝ) × (F → ℝ)) → ℝ :=
        fun θ p ↦ ∑ s : F, G₁ s (Z θ p) * (-Real.sin θ * GX p.1 s + Real.cos θ * GY p.2 s)
      have hdiff_pt (θ : ℝ) (p : (F → ℝ) × (F → ℝ)) :
          HasDerivAt (fun t ↦ Φ (Z t p)) (F' θ p) θ := by
        have hZ_hd (s : F) :
            HasDerivAt (fun t ↦ Z t p s) (-Real.sin θ * GX p.1 s + Real.cos θ * GY p.2 s) θ := by
          convert ((Real.hasDerivAt_cos θ).mul_const (GX p.1 s)).add
            ((Real.hasDerivAt_sin θ).mul_const (GY p.2 s))
        have hd_prod := HasDerivAt.finsetProd (u := Finset.univ)
          (f := fun s t ↦ φ (Z t p s)) fun s _ ↦
            ((hφ_cd.differentiable (by norm_num)) _).hasDerivAt.comp θ (hZ_hd s)
        have hfun_eq : (fun t ↦ Φ (Z t p)) = (fun _ ↦ 1) - ∏ s : F, fun t ↦ φ (Z t p s) := by
          ext t; simp [Φ]
        rw [hfun_eq]
        refine ((hasDerivAt_const θ (1 : ℝ)).sub hd_prod).congr_deriv ?_
        simp only [F', G₁, zero_sub, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by simp [smul_eq_mul]; ring
      have hφ_d1c : Continuous (deriv φ) := (hφ_cd.deriv' (n := 1)).continuous
      have hφ_d2c : Continuous (deriv (deriv φ)) :=
        ((hφ_cd.deriv' (n := 1)).deriv' (n := 0)).continuous
      have hGX_p_cont (s : F) : Continuous (fun p : (F → ℝ) × (F → ℝ) ↦ GX p.1 s) := by
        dsimp only [GX]; fun_prop
      have hGY_p_cont (s : F) : Continuous (fun p : (F → ℝ) × (F → ℝ) ↦ GY p.2 s) := by
        dsimp only [GY]; fun_prop
      have hG₁_cont (t : ℝ) (s : F) : Continuous (fun p ↦ G₁ s (Z t p)) := by
        have _ := hφ_cd.continuous
        have _ := hZ_p_cont t
        dsimp only [G₁]; fun_prop
      have hF'_cont (t : ℝ) : Continuous (F' t) := by
        have _ := hG₁_cont t
        dsimp only [F']; fun_prop
      have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t p ↦ Φ (Z t p))
        (F' := F') (bound := B) Filter.univ_mem
        (Eventually.of_forall fun t ↦ (hΦ_cont.comp (hZ_p_cont t)).aestronglyMeasurable)
        (Integrable.of_bound (hΦ_cont.comp (hZ_p_cont θ)).aestronglyMeasurable 1
          (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_le]
            have hp0 := Finset.prod_nonneg (s := Finset.univ) fun s _ ↦ (hφ_01 (Z θ p s)).1
            have hp1 := Finset.prod_le_one₀ (s := Finset.univ) (fun s _ ↦ (hφ_01 (Z θ p s)).1)
              fun s _ ↦ (hφ_01 (Z θ p s)).2
            exact ⟨by linarith, by linarith⟩))
        (hF'_cont θ).aestronglyMeasurable
        (.of_forall fun p t _ ↦ by
          rw [Real.norm_eq_abs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          dsimp only [B]
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul (hG₁_bdd s _) ?_ (abs_nonneg _) (by positivity)
          calc |-Real.sin t * GX p.1 s + Real.cos t * GY p.2 s|
              ≤ |-Real.sin t * GX p.1 s| + |Real.cos t * GY p.2 s| := abs_add_le _ _
            _ = |Real.sin t| * |GX p.1 s| + |Real.cos t| * |GY p.2 s| := by
                rw [abs_mul, abs_mul, abs_neg]
            _ ≤ 1 * |GX p.1 s| + 1 * |GY p.2 s| := add_le_add
                (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one t) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one t) (abs_nonneg _))
            _ = |GX p.1 s| + |GY p.2 s| := by ring)
        hB_int (.of_forall fun p t _ ↦ hdiff_pt t p)
      have hG₁X_int (s : F) :
          Integrable (fun p : (F → ℝ) × (F → ℝ) ↦ G₁ s (Z θ p) * GX p.1 s) μ :=
        ((hGX_int s).comp_fst μ₀).mul_const (((n : ℝ) + 1) * M₁) |>.mono'
          ((hG₁_cont θ s).mul (hGX_p_cont s)).aestronglyMeasurable
          (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul_of_nonneg_right (hG₁_bdd s _) (abs_nonneg _)).trans_eq (mul_comm _ _))
      have hG₁Y_int (s : F) :
          Integrable (fun p : (F → ℝ) × (F → ℝ) ↦ G₁ s (Z θ p) * GY p.2 s) μ :=
        ((hGY_int s).comp_snd μ₀).mul_const (((n : ℝ) + 1) * M₁) |>.mono'
          ((hG₁_cont θ s).mul (hGY_p_cont s)).aestronglyMeasurable
          (.of_forall fun p ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul_of_nonneg_right (hG₁_bdd s _) (abs_nonneg _)).trans_eq (mul_comm _ _))
      have hH₂_int (s t : F) : Integrable (fun p : (F → ℝ) × (F → ℝ) ↦ H₂ s t (Z θ p)) μ := by
        have hcont : Continuous (fun p ↦ H₂ s t (Z θ p)) := by
          have _ := hφ_cd.continuous
          have _ := hZ_p_cont θ
          dsimp only [H₂]; split_ifs <;> fun_prop
        refine Integrable.of_bound hcont.aestronglyMeasurable
          (max (((n : ℝ) + 1) ^ 2 * M₂) ((((n : ℝ) + 1) * M₁) ^ 2)) (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        dsimp only [H₂]; split_ifs
        · have hp := Finset.prod_nonneg (s := Finset.univ.erase s) fun r _ ↦ (hφ_01 (Z θ p r)).1
          have hp1 := Finset.prod_le_one₀ (s := Finset.univ.erase s)
            (fun r _ ↦ (hφ_01 (Z θ p r)).1) fun r _ ↦ (hφ_01 (Z θ p r)).2
          rw [abs_mul, abs_neg, abs_of_nonneg hp]
          exact ((mul_le_mul hp1 (hφ_b2 _) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _)).trans (le_max_left _ _)
        · have hp := Finset.prod_nonneg (s := (Finset.univ.erase s).erase t)
            fun r _ ↦ (hφ_01 (Z θ p r)).1
          have hp1 := Finset.prod_le_one₀ (s := (Finset.univ.erase s).erase t)
            (fun r _ ↦ (hφ_01 (Z θ p r)).1) fun r _ ↦ (hφ_01 (Z θ p r)).2
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hp]
          calc (∏ r ∈ (Finset.univ.erase s).erase t, φ (Z θ p r)) *
                |deriv φ (Z θ p t)| * |deriv φ (Z θ p s)|
              ≤ 1 * (((n : ℝ) + 1) * M₁) * (((n : ℝ) + 1) * M₁) :=
                mul_le_mul (mul_le_mul hp1 (hφ_b1 _) (abs_nonneg _) zero_le_one)
                  (hφ_b1 _) (abs_nonneg _) (by positivity)
            _ = (((n : ℝ) + 1) * M₁) ^ 2 := by ring
            _ ≤ max (((n : ℝ) + 1) ^ 2 * M₂) ((((n : ℝ) + 1) * M₁) ^ 2) := le_max_right _ _
      have hibp_X : ∑ s : F, ∫ p, G₁ s (Z θ p) * GX p.1 s ∂μ =
          Real.cos θ * ∑ s : F, ∑ t : F, CX s t * ∫ p, H₂ s t (Z θ p) ∂μ := by
        have hslice (g' : F → ℝ) := slepian_ibp_pi φ hφ_cd hφ_01 hφ_b1 hφ_b2
          (fun s ↦ Real.sin θ * GY g' s) (Real.cos θ) AX CX
          (CFC.sqrt_nonneg CX).isSelfAdjoint (CFC.sqrt_mul_sqrt_self CX hCX.nonneg)
        have hZ1 (g g' : F → ℝ) : Z θ (g, g') = fun r ↦
            Real.sin θ * GY g' r + Real.cos θ * ∑ k : F, AX r k * g k :=
          funext fun r ↦ by dsimp only [Z, GX]; ring
        have hL (s : F) : ∫ p, G₁ s (Z θ p) * GX p.1 s ∂μ =
            ∫ g' : F → ℝ, ∫ g : F → ℝ,
              G₁ s (fun r ↦ Real.sin θ * GY g' r + Real.cos θ * ∑ k : F, AX r k * g k) *
                (∑ k : F, AX s k * g k) ∂μ₀ ∂μ₀ := by
          rw [integral_prod_symm _ (hG₁X_int s)]
          refine integral_congr_ae (.of_forall fun g' ↦ integral_congr_ae (.of_forall fun g ↦ ?_))
          dsimp only; rw [hZ1 g g']
        have hL_int (s : F) : Integrable (fun g' : F → ℝ ↦ ∫ g : F → ℝ,
            G₁ s (fun r ↦ Real.sin θ * GY g' r + Real.cos θ * ∑ k : F, AX r k * g k) *
              (∑ k : F, AX s k * g k) ∂μ₀) μ₀ :=
          (hG₁X_int s).integral_prod_right.congr (.of_forall fun g' ↦
            integral_congr_ae (.of_forall fun g ↦ by dsimp only; rw [hZ1 g g']))
        have hR (s t : F) : ∫ p, H₂ s t (Z θ p) ∂μ =
            ∫ g' : F → ℝ, ∫ g : F → ℝ,
              H₂ s t (fun r ↦ Real.sin θ * GY g' r + Real.cos θ * ∑ k : F, AX r k * g k)
                ∂μ₀ ∂μ₀ := by
          rw [integral_prod_symm _ (hH₂_int s t)]
          refine integral_congr_ae (.of_forall fun g' ↦ integral_congr_ae (.of_forall fun g ↦ ?_))
          dsimp only; rw [hZ1 g g']
        have hR_int (s t : F) : Integrable (fun g' : F → ℝ ↦ ∫ g : F → ℝ,
            H₂ s t (fun r ↦ Real.sin θ * GY g' r + Real.cos θ * ∑ k : F, AX r k * g k) ∂μ₀)
            μ₀ :=
          (hH₂_int s t).integral_prod_right.congr (.of_forall fun g' ↦
            integral_congr_ae (.of_forall fun g ↦ by dsimp only; rw [hZ1 g g']))
        have hL_eq : ∑ s : F, ∫ p, G₁ s (Z θ p) * GX p.1 s ∂μ =
            ∫ g' : F → ℝ, ∑ s : F, ∫ g : F → ℝ,
              G₁ s (fun r ↦ Real.sin θ * GY g' r + Real.cos θ * ∑ k : F, AX r k * g k) *
                (∑ k : F, AX s k * g k) ∂μ₀ ∂μ₀ := by
          rw [Finset.sum_congr rfl fun s _ ↦ hL s,
            ← integral_finsetSum Finset.univ fun s _ ↦ hL_int s]
        have hR_eq : Real.cos θ * ∑ s : F, ∑ t : F, CX s t * ∫ p, H₂ s t (Z θ p) ∂μ =
            ∫ g' : F → ℝ, Real.cos θ * ∑ s : F, ∑ t : F, CX s t * ∫ g : F → ℝ,
              H₂ s t (fun r ↦ Real.sin θ * GY g' r + Real.cos θ * ∑ k : F, AX r k * g k)
                ∂μ₀ ∂μ₀ := by
          rw [integral_const_mul,
            integral_finsetSum Finset.univ fun s _ ↦ integrable_finsetSum Finset.univ fun t _ ↦
              (hR_int s t).const_mul (CX s t)]
          congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun t _ ↦ (hR_int s t).const_mul (CX s t)]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [integral_const_mul, hR s t]
        rw [hL_eq, hR_eq]
        exact integral_congr_ae (.of_forall hslice)
      have hibp_Y : ∑ s : F, ∫ p, G₁ s (Z θ p) * GY p.2 s ∂μ =
          Real.sin θ * ∑ s : F, ∑ t : F, CY s t * ∫ p, H₂ s t (Z θ p) ∂μ := by
        have hslice (g : F → ℝ) := slepian_ibp_pi φ hφ_cd hφ_01 hφ_b1 hφ_b2
          (fun s ↦ Real.cos θ * GX g s) (Real.sin θ) AY CY
          (CFC.sqrt_nonneg CY).isSelfAdjoint (CFC.sqrt_mul_sqrt_self CY hCY.nonneg)
        have hL (s : F) : ∫ p, G₁ s (Z θ p) * GY p.2 s ∂μ =
            ∫ g : F → ℝ, ∫ g' : F → ℝ,
              G₁ s (fun r ↦ Real.cos θ * GX g r + Real.sin θ * ∑ k : F, AY r k * g' k) *
                (∑ k : F, AY s k * g' k) ∂μ₀ ∂μ₀ := by
          rw [integral_prod _ (hG₁Y_int s)]
        have hR (s t : F) : ∫ p, H₂ s t (Z θ p) ∂μ =
            ∫ g : F → ℝ, ∫ g' : F → ℝ,
              H₂ s t (fun r ↦ Real.cos θ * GX g r + Real.sin θ * ∑ k : F, AY r k * g' k)
                ∂μ₀ ∂μ₀ := by
          rw [integral_prod _ (hH₂_int s t)]
        have hL_eq : ∑ s : F, ∫ p, G₁ s (Z θ p) * GY p.2 s ∂μ =
            ∫ g : F → ℝ, ∑ s : F, ∫ g' : F → ℝ,
              G₁ s (fun r ↦ Real.cos θ * GX g r + Real.sin θ * ∑ k : F, AY r k * g' k) *
                (∑ k : F, AY s k * g' k) ∂μ₀ ∂μ₀ := by
          rw [Finset.sum_congr rfl fun s _ ↦ hL s,
            ← integral_finsetSum Finset.univ fun s _ ↦ (hG₁Y_int s).integral_prod_left]
        have hR_eq : Real.sin θ * ∑ s : F, ∑ t : F, CY s t * ∫ p, H₂ s t (Z θ p) ∂μ =
            ∫ g : F → ℝ, Real.sin θ * ∑ s : F, ∑ t : F, CY s t * ∫ g' : F → ℝ,
              H₂ s t (fun r ↦ Real.cos θ * GX g r + Real.sin θ * ∑ k : F, AY r k * g' k)
                ∂μ₀ ∂μ₀ := by
          rw [integral_const_mul,
            integral_finsetSum Finset.univ fun s _ ↦ integrable_finsetSum Finset.univ fun t _ ↦
              ((hH₂_int s t).integral_prod_left).const_mul (CY s t)]
          congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [integral_finsetSum Finset.univ fun t _ ↦
            ((hH₂_int s t).integral_prod_left).const_mul (CY s t)]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [integral_const_mul, hR s t]
        rw [hL_eq, hR_eq]
        exact integral_congr_ae (.of_forall hslice)
      refine hdom.2.congr_deriv ?_
      have hsplit : ∫ p, F' θ p ∂μ =
          (-Real.sin θ) * ∑ s : F, ∫ p, G₁ s (Z θ p) * GX p.1 s ∂μ +
            Real.cos θ * ∑ s : F, ∫ p, G₁ s (Z θ p) * GY p.2 s ∂μ := by
        have hpt : F' θ = fun p ↦ (-Real.sin θ) * ∑ s : F, G₁ s (Z θ p) * GX p.1 s +
            Real.cos θ * ∑ s : F, G₁ s (Z θ p) * GY p.2 s := by
          ext p; dsimp only [F']; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hpt, integral_add ((integrable_finsetSum Finset.univ fun s _ ↦ hG₁X_int s).const_mul _)
            ((integrable_finsetSum Finset.univ fun s _ ↦ hG₁Y_int s).const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun s _ ↦ hG₁X_int s,
          integral_finsetSum Finset.univ fun s _ ↦ hG₁Y_int s]
      rw [hsplit, hibp_X, hibp_Y]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    have hmono : MonotoneOn Fint (Icc 0 (π / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (π / 2))
        (fun θ _ ↦ (hF_deriv θ).continuousAt.continuousWithinAt)
        (fun θ _ ↦ (hF_deriv θ).differentiableAt.differentiableWithinAt) fun θ hθ ↦ ?_
      rw [interior_Icc] at hθ
      rw [(hF_deriv θ).deriv]
      refine mul_nonneg (mul_nonneg
        (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2.le.trans (by linarith [Real.pi_pos])⟩)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩)) ?_
      refine Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun t _ ↦ ?_
      by_cases hst : s = t
      · subst hst; simp [hCX_diag s]
      · have hCY_le : CY s t - CX s t ≤ 0 := sub_nonpos.mpr (hCY_le_CX s t)
        have hH₂_nonpos : ∀ p, H₂ s t (Z θ p) ≤ 0 := fun p ↦ by
          dsimp only [H₂]; rw [ite_eq_right hst]
          have hp := Finset.prod_nonneg (s := (Finset.univ.erase s).erase t)
            fun r _ ↦ (hφ_01 (Z θ p r)).1
          have hneg : -(∏ r ∈ (Finset.univ.erase s).erase t, φ (Z θ p r)) ≤ 0 := neg_nonpos.mpr hp
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg_of_nonpos_of_nonpos hneg (hφ_nonpos (Z θ p t))) (hφ_nonpos (Z θ p s))
        exact mul_nonneg_of_nonpos_of_nonpos hCY_le (integral_nonpos hH₂_nonpos)
    have hle_F := hmono ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity)
    have h0_eq : Fint 0 = ∫ ω, Φ (fun s ↦ ZX s ω) ∂P₁ := by
      have hZ0 : (fun p : (F → ℝ) × (F → ℝ) ↦ Φ (Z 0 p)) = fun p ↦ Φ (GX p.1) := by
        ext p; simp [Z]
      have hGX_int_Φ : Integrable (fun g ↦ Φ (GX g)) μ₀ :=
        Integrable.of_bound (hΦ_cont.comp (by fun_prop)).aestronglyMeasurable 1
          (.of_forall fun g ↦ by
            rw [Real.norm_eq_abs, abs_le]
            have hp0 := Finset.prod_nonneg (s := Finset.univ) fun s _ ↦ (hφ_01 (GX g s)).1
            have hp1 := Finset.prod_le_one₀ (s := Finset.univ) (fun s _ ↦ (hφ_01 (GX g s)).1)
              fun s _ ↦ (hφ_01 (GX g s)).2
            exact ⟨by linarith, by linarith⟩)
      have hid1 : Fint 0 = ∫ g : F → ℝ, Φ (GX g) ∂μ₀ := by
        dsimp only [Fint]
        rw [hZ0, integral_prod _ (hGX_int_Φ.comp_fst μ₀)]
        simp_rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hid1, ← integral_map (by fun_prop) hΦ_cont.aestronglyMeasurable, hGX_law,
        integral_map (aemeasurable_pi_iff.mpr fun s ↦ (hX.hasGaussianLaw_eval s.1).aemeasurable)
          hΦ_cont.aestronglyMeasurable]
    have hpi2_eq : Fint (π / 2) = ∫ ω, Φ (fun s ↦ ZY s ω) ∂P₂ := by
      have hZ1 : (fun p : (F → ℝ) × (F → ℝ) ↦ Φ (Z (π / 2) p)) = fun p ↦ Φ (GY p.2) := by
        ext p; simp [Z]
      have hGY_int_Φ : Integrable (fun g ↦ Φ (GY g)) μ₀ :=
        Integrable.of_bound (hΦ_cont.comp (by fun_prop)).aestronglyMeasurable 1
          (.of_forall fun g ↦ by
            rw [Real.norm_eq_abs, abs_le]
            have hp0 := Finset.prod_nonneg (s := Finset.univ) fun s _ ↦ (hφ_01 (GY g s)).1
            have hp1 := Finset.prod_le_one₀ (s := Finset.univ) (fun s _ ↦ (hφ_01 (GY g s)).1)
              fun s _ ↦ (hφ_01 (GY g s)).2
            exact ⟨by linarith, by linarith⟩)
      have hid2 : Fint (π / 2) = ∫ g : F → ℝ, Φ (GY g) ∂μ₀ := by
        dsimp only [Fint]
        rw [hZ1, integral_prod_symm _ (hGY_int_Φ.comp_snd μ₀)]
        simp_rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rw [hid2, ← integral_map (by fun_prop) hΦ_cont.aestronglyMeasurable, hGY_law,
        integral_map (aemeasurable_pi_iff.mpr fun s ↦ (hY.hasGaussianLaw_eval s.1).aemeasurable)
          hΦ_cont.aestronglyMeasurable]
    linarith
  have hstep_n' (n : ℕ) :
      ∫ ω, (1 - ∏ s : F, (1 - Real.smoothTransition (((n : ℝ) + 1) * (X s.1 ω - lam)))) ∂P₁ ≤
        ∫ ω, (1 - ∏ s : F, (1 - Real.smoothTransition (((n : ℝ) + 1) * (Y s.1 ω - lam)))) ∂P₂ :=
    hstep_n n
  exact le_of_tendsto_of_tendsto
    (slepian_lim_tail P₁ hF X (fun i _ ↦ (hX.hasGaussianLaw_eval i).aemeasurable) lam)
    (slepian_lim_tail P₂ hF Y (fun i _ ↦ (hY.hasGaussianLaw_eval i).aemeasurable) lam)
    (.of_forall hstep_n')

/-- **Slepian inequality on `[0, T]`**: for centered a.s. continuous Gaussian
processes `X, Y` on `[0, T]` with equal marginal variances and
`E[(X_s - X_t)^2] ≤ E[(Y_s - Y_t)^2]` for all `s, t ∈ [0, T]`,
`P₁ {lam < processRunningMax X T} ≤ P₂ {lam < processRunningMax Y T}` for all `lam : ℝ`. -/
theorem slepian_Icc {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℝ≥0 → Ω₁ → ℝ} {Y : ℝ≥0 → Ω₂ → ℝ} {T : ℝ≥0}
    (hX : IsGaussianProcess X P₁) (hY : IsGaussianProcess Y P₂)
    (hEX : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P₁ = 0)
    (hEY : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, Y t ω ∂P₂ = 0)
    (hcontX : ∀ᵐ ω ∂P₁, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (hcontY : ∀ᵐ ω ∂P₂, ContinuousOn (Y · ω) (Icc (0 : ℝ≥0) T))
    (hdiag : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P₁ = ∫ ω, (Y t ω) ^ 2 ∂P₂)
    (hinc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X s ω - X t ω) ^ 2 ∂P₁ ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P₂)
    (lam : ℝ) :
    P₁.real {ω | lam < processRunningMax X T ω} ≤
      P₂.real {ω | lam < processRunningMax Y T ω} := by
  have := hX.isProbabilityMeasure
  have := hY.isProbabilityMeasure
  have hfin (n : ℕ) :
      P₁.real {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ X t ω)} ≤
        P₂.real {ω | lam < (dyadicGrid T n).sup' (dyadicGrid_nonempty T n) (fun t ↦ Y t ω)} :=
    slepian_finset hX hY (dyadicGrid_nonempty T n)
      (fun t ht ↦ hEX t (dyadicGrid_subset_Icc n ht))
      (fun t ht ↦ hEY t (dyadicGrid_subset_Icc n ht))
      (fun t ht ↦ hdiag t (dyadicGrid_subset_Icc n ht))
      (fun s hs t ht ↦ hinc s (dyadicGrid_subset_Icc n hs) t (dyadicGrid_subset_Icc n ht)) lam
  exact le_of_tendsto_of_tendsto (slepian_tendsto_dyadic_tail hcontX lam)
    (slepian_tendsto_dyadic_tail hcontY lam) (.of_forall hfin)

end Slepian

/-! ### 2. Dębicki–Tomanek Moment Bounds (`\label{estimative_RfBm}`) -/

section DebickiTomanek

/-- Integrability of `(processRunningMax X T) ^ γ` for every `γ ≥ 0` when `X` is a centered
a.s. continuous Gaussian process on `[0, T]` with `X 0 =ᵐ 0`. -/
theorem integrable_processRunningMax_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    Integrable (fun ω ↦ (processRunningMax X T ω) ^ γ) P := by
  have := hX.isProbabilityMeasure
  let σSq : ℝ := ⨆ t : Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P
  have hK : IsCompact ((fun t : ℝ≥0 ↦ ∫ ω, (X t ω) ^ 2 ∂P) '' Icc (0 : ℝ≥0) T) :=
    isCompact_Icc.image_of_continuousOn
      (continuousOn_integral_sq_Icc_of_ae_continuousOn hX hmean hcont)
  have hbdd : BddAbove (range fun t : Icc (0 : ℝ≥0) T ↦ ∫ ω, (X t ω) ^ 2 ∂P) := by
    obtain ⟨M, hM⟩ := hK.bddAbove; exact ⟨M, fun _ ⟨t, ht⟩ ↦ ht ▸ hM ⟨t.1, t.2, rfl⟩⟩
  have hσ_nn : 0 ≤ σSq := le_trans (integral_nonneg fun _ ↦ sq_nonneg _)
    (le_ciSup hbdd ⟨0, ⟨le_rfl, zero_le⟩⟩)
  have hsub := hasSubgaussianMGF_processRunningMax_sub_integral hX hmean hcont
    (Real.sqrt_nonneg _) (fun t ht ↦ by rw [Real.sq_sqrt hσ_nn]; exact le_ciSup hbdd ⟨t, ht⟩)
  have hM_int := integrable_processRunningMax_of_isGaussianProcess hX hmean hcont
  let m : ℝ := ∫ ω, processRunningMax X T ω ∂P
  let n : ℕ := ⌈γ⌉₊ + 1
  have hn_ge : γ ≤ (n : ℝ) := (Nat.le_ceil γ).trans (by exact_mod_cast Nat.le_succ _)
  let B : Ω → ℝ := fun ω ↦ 1 + (2 : ℝ) ^ n *
    ((Nat.factorial n : ℝ) * (Real.exp (processRunningMax X T ω - m) +
      Real.exp (-(processRunningMax X T ω - m))) + |m| ^ n)
  have hB_int : Integrable B P := by
    have h1 := hsub.integrable_exp_mul 1
    have h2 := hsub.integrable_exp_mul (-1)
    simp_rw [one_mul, neg_one_mul] at h1 h2
    exact (integrable_const 1).add (((((h1.add h2).const_mul _).add
      (integrable_const (|m| ^ n)))).const_mul ((2 : ℝ) ^ n))
  have hM_nn : ∀ᵐ ω ∂P, 0 ≤ processRunningMax X T ω := by
    filter_upwards [hcont, h0] with ω hω h0ω
    simp only [Pi.zero_apply] at h0ω
    have hK' : IsCompact ((fun t ↦ X t ω) '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hω
    exact h0ω.symm.trans_le (le_csSup hK'.bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)
  refine hB_int.mono' ((hM_int.aemeasurable.pow_const γ).aestronglyMeasurable) ?_
  filter_upwards [hM_nn] with ω hω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hω γ)]
  have hrpow_le : (processRunningMax X T ω) ^ γ ≤ 1 + (processRunningMax X T ω) ^ n := by
    by_cases hle1 : processRunningMax X T ω ≤ 1
    · linarith [Real.rpow_le_one hω hle1 hγ, pow_nonneg hω n]
    · push Not at hle1
      have h := Real.rpow_le_rpow_of_exponent_le hle1.le hn_ge
      rw [Real.rpow_natCast] at h
      linarith
  have hpow_le : (processRunningMax X T ω) ^ n ≤
      (2 : ℝ) ^ n * (|processRunningMax X T ω - m| ^ n + |m| ^ n) := by
    have h1 : processRunningMax X T ω ≤ 2 * max |processRunningMax X T ω - m| |m| := by
      have habs : processRunningMax X T ω ≤ |processRunningMax X T ω - m| + |m| :=
        calc processRunningMax X T ω = (processRunningMax X T ω - m) + m := by ring
          _ ≤ |processRunningMax X T ω - m| + |m| := add_le_add (le_abs_self _) (le_abs_self _)
      linarith [le_max_left |processRunningMax X T ω - m| |m|,
        le_max_right |processRunningMax X T ω - m| |m|]
    calc (processRunningMax X T ω) ^ n
        ≤ (2 * max |processRunningMax X T ω - m| |m|) ^ n := pow_le_pow_left₀ hω h1 n
      _ = (2 : ℝ) ^ n * (max |processRunningMax X T ω - m| |m|) ^ n := mul_pow _ _ n
      _ ≤ (2 : ℝ) ^ n * (|processRunningMax X T ω - m| ^ n + |m| ^ n) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total |processRunningMax X T ω - m| |m| with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (processRunningMax X T ω - m)) n]
          · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg m) n]
  have hexp_le : |processRunningMax X T ω - m| ^ n ≤
      (Nat.factorial n : ℝ) * (Real.exp (processRunningMax X T ω - m) +
        Real.exp (-(processRunningMax X T ω - m))) := by
    have hfac := Real.pow_div_factorial_le_exp _ (abs_nonneg (processRunningMax X T ω - m)) n
    have hfac_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 := (div_le_iff₀ hfac_pos).mp hfac
    have h2 : Real.exp |processRunningMax X T ω - m| ≤
        Real.exp (processRunningMax X T ω - m) + Real.exp (-(processRunningMax X T ω - m)) := by
      rcases abs_cases (processRunningMax X T ω - m) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; linarith [Real.exp_pos (-(processRunningMax X T ω - m))]
      · rw [h]; linarith [Real.exp_pos (processRunningMax X T ω - m)]
    calc |processRunningMax X T ω - m| ^ n
        ≤ Real.exp |processRunningMax X T ω - m| * (Nat.factorial n : ℝ) := h1
      _ = (Nat.factorial n : ℝ) * Real.exp |processRunningMax X T ω - m| := mul_comm _ _
      _ ≤ (Nat.factorial n : ℝ) * (Real.exp (processRunningMax X T ω - m) +
            Real.exp (-(processRunningMax X T ω - m))) :=
          mul_le_mul_of_nonneg_left h2 hfac_pos.le
  calc (processRunningMax X T ω) ^ γ
      ≤ 1 + (processRunningMax X T ω) ^ n := hrpow_le
    _ ≤ 1 + (2 : ℝ) ^ n * (|processRunningMax X T ω - m| ^ n + |m| ^ n) := by linarith
    _ ≤ B ω := by
        dsimp only [B]
        gcongr

private lemma integral_processRunningMax_timeChangedWiener_rpow
    (σSq : ℝ≥0 → ℝ) {T : ℝ≥0}
    (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_mono : MonotoneOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_0 : σSq 0 = 0) {γ : ℝ} (hγ : 0 ≤ γ) :
    let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess (σSq t).toNNReal ω
    ∫ ω, (processRunningMax Y T ω) ^ γ ∂stdWienerInfinitePi =
      (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) := by
  intro Y
  have hσ_nn (t : ℝ≥0) (ht : t ∈ Icc 0 T) : 0 ≤ σSq t :=
    hσ_0 ▸ hσ_mono (Set.left_mem_Icc.mpr zero_le) ht ht.1
  have him_eq : (fun t ↦ (σSq t).toNNReal) '' Icc 0 T = Icc 0 (σSq T).toNNReal := by
    ext u
    simp only [Set.mem_image, Set.mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact Real.toNNReal_le_toNNReal (hσ_mono ⟨zero_le, ht⟩ (Set.right_mem_Icc.mpr zero_le) ht)
    · intro hu
      have hmem : (u : ℝ) ∈ Icc (σSq 0) (σSq T) := by
        rw [hσ_0]
        exact ⟨u.coe_nonneg,
          (Real.le_toNNReal_iff_coe_le (hσ_nn T (Set.right_mem_Icc.mpr zero_le))).mp hu⟩
      obtain ⟨t, ht, htu⟩ := intermediate_value_Icc zero_le hσ_cont hmem
      exact ⟨t, ht.2, by simp [htu]⟩
  have hmax_eq (ω : ℕ → C(unitInterval, ℝ)) :
      processRunningMax Y T ω = processRunningMax gluedWienerProcess (σSq T).toNNReal ω := by
    have hcomp : (fun t ↦ gluedWienerProcess (σSq t).toNNReal ω) '' Icc 0 T =
        (gluedWienerProcess · ω) '' ((fun t ↦ (σSq t).toNNReal) '' Icc 0 T) :=
      (Set.image_image (gluedWienerProcess · ω) (fun t ↦ (σSq t).toNNReal) (Icc 0 T)).symm
    rw [processRunningMax_def, processRunningMax_def]
    change sSup ((fun t ↦ gluedWienerProcess (σSq t).toNNReal ω) '' Icc 0 T) = _
    rw [hcomp, him_eq]
  simp_rw [hmax_eq]
  rcases (hσ_nn T (Set.right_mem_Icc.mpr zero_le)).eq_or_lt with hT0 | hTpos
  · have hu0 : (σSq T).toNNReal = 0 := Real.toNNReal_of_nonpos hT0.symm.le
    rw [hu0]
    simp_rw [processRunningMax_zero, gluedWienerProcess_zero]
    rw [← hT0]
    rcases hγ.eq_or_lt with rfl | hγ_pos
    · rw [show ((0 + 1 : ℝ) / 2) = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
      simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr Real.pi_pos)]
    · rw [Real.zero_rpow hγ_pos.ne', integral_zero,
        Real.zero_rpow (by positivity : γ / 2 ≠ 0), zero_mul, zero_mul, zero_mul]
  · have hu_pos : 0 < (σSq T).toNNReal := Real.toNNReal_pos.mpr hTpos
    have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
    have hlaw := hfilt.hasLaw_processRunningMax_foldedNormalMeasure
      continuous_gluedWienerProcess gluedWienerProcess_zero hu_pos
    have hcoe : ((σSq T).toNNReal : ℝ) = σSq T := Real.coe_toNNReal _ hTpos.le
    rw [hcoe] at hlaw
    have hs_pos : 0 < √(σSq T) := Real.sqrt_pos.mpr hTpos
    have hfold_eq : TauCeti.Probability.foldedNormalMeasure 0 √(σSq T) =
        (gaussianReal 0 1).map (fun z : ℝ ↦ √(σSq T) * |z|) := by
      have h1 : (gaussianReal 0 1).map (fun z : ℝ ↦ √(σSq T) * |z|) =
          ((gaussianReal 0 1).map (|·|)).map (fun x : ℝ ↦ √(σSq T) * x) :=
        (Measure.map_map (measurable_const.mul measurable_id) continuous_abs.measurable).symm
      rw [h1, TauCeti.Probability.gaussianReal_map_abs_eq_foldedNormalMeasure 0 one_ne_zero]
      simp only [NNReal.coe_one, Real.sqrt_one]
      rw [TauCeti.Probability.foldedNormalMeasure_map_const_mul hs_pos 0 1, mul_one, mul_zero]
    have hpow_meas : Measurable (fun x : ℝ ↦ x ^ γ) := measurable_id.pow_const γ
    have h1 := hlaw.integral_comp hpow_meas.aestronglyMeasurable
    have hmap_meas : AEMeasurable (fun z : ℝ ↦ √(σSq T) * |z|) (gaussianReal 0 1) := by fun_prop
    rw [hfold_eq, integral_map hmap_meas hpow_meas.aestronglyMeasurable] at h1
    change ∫ ω, (processRunningMax gluedWienerProcess (σSq T).toNNReal ω) ^ γ
        ∂stdWienerInfinitePi = _ at h1
    rw [h1]
    have hmul : (fun z : ℝ ↦ (√(σSq T) * |z|) ^ γ) =
        fun z : ℝ ↦ (√(σSq T)) ^ γ * |z| ^ γ :=
      funext fun z ↦ Real.mul_rpow hs_pos.le (abs_nonneg z)
    rw [hmul, integral_const_mul]
    have hmom : ∫ z : ℝ, |z| ^ γ ∂gaussianReal 0 1 =
        (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) / √π :=
      stdGaussianAbsMoment_eq_gamma (by linarith)
    have hsqrt_pow : (√(σSq T)) ^ γ = (σSq T) ^ (γ / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTpos.le]
      congr 1; ring
    rw [hmom, hsqrt_pow]
    ring

private lemma aemeasurable_processRunningMax_of_ae_continuousOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T)) :
    AEMeasurable (processRunningMax X T) P :=
  aemeasurable_of_tendsto_metrizable_ae'
    (fun n ↦ aemeasurable_sup' (dyadicGrid_nonempty T n) fun t _ ↦
      (hX.hasGaussianLaw_eval t).aemeasurable)
    (hcont.mono fun _ hω ↦ tendsto_sup'_dyadicGrid_processRunningMax hω)

private lemma processRunningMax_nonneg_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T)) (h0 : X 0 =ᵐ[P] 0) :
    ∀ᵐ ω ∂P, 0 ≤ processRunningMax X T ω := by
  filter_upwards [hcont, h0] with ω hω h0ω
  simp only [Pi.zero_apply] at h0ω
  have hK : IsCompact ((fun t ↦ X t ω) '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hω
  exact h0ω.symm.trans_le (le_csSup hK.bddAbove ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)

private lemma debicki_tomanek_compare {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₁ → ℝ} {g : Ω₂ → ℝ} (hf_nn : ∀ᵐ ω ∂P₁, 0 ≤ f ω) (hg_nn : ∀ᵐ ω ∂P₂, 0 ≤ g ω)
    (_hf_meas : AEMeasurable f P₁) (_hg_meas : AEMeasurable g P₂)
    {γ : ℝ} (hγ : 0 ≤ γ) (hf_int : Integrable (fun ω ↦ (f ω) ^ γ) P₁)
    (hg_int : Integrable (fun ω ↦ (g ω) ^ γ) P₂)
    (htail : ∀ u : ℝ, P₁.real {ω | u < f ω} ≤ P₂.real {ω | u < g ω}) :
    ∫ ω, (f ω) ^ γ ∂P₁ ≤ ∫ ω, (g ω) ^ γ ∂P₂ := by
  rcases hγ.eq_or_lt with rfl | hγ_pos
  · simp
  · have hf_pow_nn : ∀ᵐ ω ∂P₁, 0 ≤ (f ω) ^ γ :=
      hf_nn.mono fun ω hω ↦ Real.rpow_nonneg hω γ
    have hg_pow_nn : ∀ᵐ ω ∂P₂, 0 ≤ (g ω) ^ γ :=
      hg_nn.mono fun ω hω ↦ Real.rpow_nonneg hω γ
    have hlin_le : ∫⁻ ω, ENNReal.ofReal ((f ω) ^ γ) ∂P₁ ≤
        ∫⁻ ω, ENNReal.ofReal ((g ω) ^ γ) ∂P₂ := by
      rw [lintegral_eq_lintegral_meas_lt P₁ hf_pow_nn hf_int.aemeasurable,
        lintegral_eq_lintegral_meas_lt P₂ hg_pow_nn hg_int.aemeasurable]
      refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun u hu ↦ ?_)
      have hiff {y : ℝ} (hy : 0 ≤ y) : u < y ^ γ ↔ u ^ (1 / γ) < y := by
        have h1 : (u ^ (1 / γ)) ^ γ = u := by
          rw [← Real.rpow_mul (le_of_lt hu), one_div_mul_cancel hγ_pos.ne', Real.rpow_one]
        constructor
        · intro h
          by_contra! hle
          have hpow := Real.rpow_le_rpow hy hle hγ_pos.le
          linarith [h1]
        · intro h
          have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg (le_of_lt hu) _) h hγ_pos
          rwa [h1] at hpow
      have hP1 : P₁ {ω | u < (f ω) ^ γ} = P₁ {ω | u ^ (1 / γ) < f ω} :=
        measure_congr (hf_nn.mono fun ω hω ↦ by simp [hiff hω])
      have hP2 : P₂ {ω | u < (g ω) ^ γ} = P₂ {ω | u ^ (1 / γ) < g ω} :=
        measure_congr (hg_nn.mono fun ω hω ↦ by simp [hiff hω])
      rw [hP1, hP2, ← ofReal_measureReal (measure_ne_top P₁ _),
        ← ofReal_measureReal (measure_ne_top P₂ _)]
      exact ENNReal.ofReal_le_ofReal (htail (u ^ (1 / γ)))
    rw [integral_eq_lintegral_of_nonneg_ae hf_pow_nn hf_int.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hg_pow_nn hg_int.aestronglyMeasurable]
    exact ENNReal.toReal_mono (by
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_pow_nn]
      exact ENNReal.ofReal_lt_top.ne) hlin_le

private lemma timeChangedWiener_diag_and_inc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P) (h0 : X 0 =ᵐ[P] 0)
    (σSq : ℝ≥0 → ℝ) (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_mono : MonotoneOn σSq (Icc (0 : ℝ≥0) T)) (hσ_0 : σSq 0 = 0)
    (hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t)) :
    let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess (σSq t).toNNReal ω
    IsGaussianProcess Y stdWienerInfinitePi ∧
      (∀ t, ∫ ω, Y t ω ∂stdWienerInfinitePi = 0) ∧
      (∀ ω, ContinuousOn (Y · ω) (Icc (0 : ℝ≥0) T)) ∧
      (∀ ω, Y 0 ω = 0) ∧
      (∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, (X t ω) ^ 2 ∂P = ∫ ω, (Y t ω) ^ 2 ∂stdWienerInfinitePi) ∧
      (∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
        ∫ ω, (Y s ω - Y t ω) ^ 2 ∂stdWienerInfinitePi = |σSq t - σSq s|) := by
  intro Y
  have := hX.isProbabilityMeasure
  have hσ_nn (t : ℝ≥0) (ht : t ∈ Icc 0 T) : 0 ≤ σSq t :=
    hσ_0 ▸ hσ_mono (Set.left_mem_Icc.mpr zero_le) ht ht.1
  have hW_sq (a b : ℝ≥0) :
      ∫ ω, (gluedWienerProcess a ω - gluedWienerProcess b ω) ^ 2 ∂stdWienerInfinitePi =
        dist a b := by
    have hlaw := isPreBrownianReal_gluedWienerProcess.hasLaw_sub a b
    have hcmp := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable
    dsimp only [Function.comp_def, Pi.sub_apply] at hcmp
    rw [hcmp, TauCeti.Probability.integral_sq_gaussianReal]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    change dist a.1 b.1 = dist a b
    rfl
  refine ⟨isPreBrownianReal_gluedWienerProcess.isGaussianProcess.comp_right _,
    fun _ ↦ isPreBrownianReal_gluedWienerProcess.integral_eval _,
    fun ω ↦ (continuous_gluedWienerProcess ω).comp_continuousOn
      (continuous_real_toNNReal.continuousOn.comp hσ_cont (mapsTo_univ _ _)),
    fun ω ↦ by simp [Y, hσ_0], fun t ht ↦ ?_, fun s hs t ht ↦ ?_⟩
  · have hX_eq : ∫ ω, (X t ω) ^ 2 ∂P = σSq t := by
      have h1 := hvar_inc 0 ⟨le_rfl, zero_le⟩ t ht
      rw [ite_eq_left zero_le, tsub_zero] at h1
      rw [← h1]
      exact integral_congr_ae (h0.mono fun ω h0ω ↦ by
        simp only [Pi.zero_apply] at h0ω
        dsimp only; rw [h0ω, sub_zero])
    have hY_eq : ∫ ω, (Y t ω) ^ 2 ∂stdWienerInfinitePi = σSq t := by
      have h1 := hW_sq (σSq t).toNNReal 0
      simpa [Y, gluedWienerProcess_zero, NNReal.dist_eq, sub_zero,
        abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal _ (hσ_nn t ht),
        abs_of_nonneg (hσ_nn t ht)] using h1
    exact hX_eq.trans hY_eq.symm
  · have h1 := hW_sq (σSq t).toNNReal (σSq s).toNNReal
    have heq : (fun ω ↦ (Y s ω - Y t ω) ^ 2) = fun ω ↦ (Y t ω - Y s ω) ^ 2 :=
      funext fun ω ↦ by ring
    rw [heq, h1, NNReal.dist_eq, Real.coe_toNNReal _ (hσ_nn t ht),
      Real.coe_toNNReal _ (hσ_nn s hs)]

/-- **Dębicki–Tomanek lower bound for subadditive increment variance**:
for a centered a.s. continuous Gaussian process `X` on `[0, T]` with `X 0 =ᵐ 0`,
`E[(X t - X s)^2] = σSq |t - s|`, and subadditive variance `σSq(t) ≤ σSq(t - s) + σSq(s)`
for `0 ≤ s ≤ t ≤ T` (continuous and monotone on `[0, T]`),
`(σSq T)^(γ/2) * (1 / √π) * 2^(γ/2) * Γ((γ + 1)/2) ≤ E[(processRunningMax X T) ^ γ]`
for all `γ ≥ 0`. -/
theorem debicki_tomanek_subadditive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) (σSq : ℝ≥0 → ℝ)
    (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_mono : MonotoneOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_0 : σSq 0 = 0)
    (hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t))
    (hsubadd : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq t ≤ σSq (t - s) + σSq s)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) ≤
      ∫ ω, (processRunningMax X T ω) ^ γ ∂P := by
  have := hX.isProbabilityMeasure
  obtain ⟨hY_gauss, hY_mean, hY_cont, hY0, hdiag, hY_inc⟩ :=
    timeChangedWiener_diag_and_inc hX h0 σSq hσ_cont hσ_mono hσ_0 hvar_inc
  let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess (σSq t).toNNReal ω
  have hinc (s : ℝ≥0) (hs : s ∈ Icc 0 T) (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      ∫ ω, (Y s ω - Y t ω) ^ 2 ∂stdWienerInfinitePi ≤ ∫ ω, (X s ω - X t ω) ^ 2 ∂P := by
    have hX_eq : ∫ ω, (X s ω - X t ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t) := by
      have := hvar_inc s hs t ht
      rwa [show ∫ ω, (X s ω - X t ω) ^ 2 ∂P = ∫ ω, (X t ω - X s ω) ^ 2 ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by ring)]
    rw [hX_eq, hY_inc s hs t ht]
    rcases le_total s t with hst | hts
    · rw [ite_eq_left hst,
        abs_of_nonneg (sub_nonneg.mpr (hσ_mono hs ht hst))]
      linarith [hsubadd s t zero_le hst ht.2]
    · rcases eq_or_lt_of_le hts with rfl | hlt
      · simp [hσ_0]
      · rw [ite_eq_right (not_le.mpr hlt),
          abs_of_nonpos (sub_nonpos.mpr (hσ_mono ht hs hlt.le)), neg_sub]
        linarith [hsubadd t s zero_le hlt.le hs.2]
  have htail (u : ℝ) :
      stdWienerInfinitePi.real {ω | u < processRunningMax Y T ω} ≤
        P.real {ω | u < processRunningMax X T ω} :=
    slepian_Icc hY_gauss hX (fun t _ ↦ hY_mean t) hmean (.of_forall hY_cont) hcont
      (fun t ht ↦ (hdiag t ht).symm) hinc u
  have hcmp := debicki_tomanek_compare
    (processRunningMax_nonneg_ae (.of_forall hY_cont) (.of_forall hY0))
    (processRunningMax_nonneg_ae hcont h0)
    (aemeasurable_processRunningMax_of_ae_continuousOn hY_gauss (.of_forall hY_cont))
    (aemeasurable_processRunningMax_of_ae_continuousOn hX hcont)
    hγ
    (integrable_processRunningMax_rpow hY_gauss (fun t _ ↦ hY_mean t) (.of_forall hY_cont)
      (.of_forall hY0) hγ)
    (integrable_processRunningMax_rpow hX hmean hcont h0 hγ) htail
  have heq := integral_processRunningMax_timeChangedWiener_rpow σSq hσ_cont hσ_mono hσ_0 hγ
  exact heq.symm.trans_le hcmp

/-- **Dębicki–Tomanek upper bound for superadditive increment variance**:
for a centered a.s. continuous Gaussian process `X` on `[0, T]` with `X 0 =ᵐ 0`,
`E[(X t - X s)^2] = σSq |t - s|`, and superadditive variance `σSq(t - s) + σSq(s) ≤ σSq(t)`
for `0 ≤ s ≤ t ≤ T` (continuous and monotone on `[0, T]`),
`E[(processRunningMax X T) ^ γ] ≤ (σSq T)^(γ/2) * (1 / √π) * 2^(γ/2) * Γ((γ + 1)/2)`
for all `γ ≥ 0`. -/
theorem debicki_tomanek_superadditive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) (σSq : ℝ≥0 → ℝ)
    (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_mono : MonotoneOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_0 : σSq 0 = 0)
    (hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t))
    (hsupadd : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq (t - s) + σSq s ≤ σSq t)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫ ω, (processRunningMax X T ω) ^ γ ∂P ≤
      (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) := by
  have := hX.isProbabilityMeasure
  obtain ⟨hY_gauss, hY_mean, hY_cont, hY0, hdiag, hY_inc⟩ :=
    timeChangedWiener_diag_and_inc hX h0 σSq hσ_cont hσ_mono hσ_0 hvar_inc
  let Y : ℝ≥0 → (ℕ → C(unitInterval, ℝ)) → ℝ := fun t ω ↦ gluedWienerProcess (σSq t).toNNReal ω
  have hinc (s : ℝ≥0) (hs : s ∈ Icc 0 T) (t : ℝ≥0) (ht : t ∈ Icc 0 T) :
      ∫ ω, (X s ω - X t ω) ^ 2 ∂P ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂stdWienerInfinitePi := by
    have hX_eq : ∫ ω, (X s ω - X t ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t) := by
      have := hvar_inc s hs t ht
      rwa [show ∫ ω, (X s ω - X t ω) ^ 2 ∂P = ∫ ω, (X t ω - X s ω) ^ 2 ∂P from
        integral_congr_ae (.of_forall fun ω ↦ by ring)]
    rw [hX_eq, hY_inc s hs t ht]
    rcases le_total s t with hst | hts
    · rw [ite_eq_left hst,
        abs_of_nonneg (sub_nonneg.mpr (hσ_mono hs ht hst))]
      linarith [hsupadd s t zero_le hst ht.2]
    · rcases eq_or_lt_of_le hts with rfl | hlt
      · simp [hσ_0]
      · rw [ite_eq_right (not_le.mpr hlt),
          abs_of_nonpos (sub_nonpos.mpr (hσ_mono ht hs hlt.le)), neg_sub]
        linarith [hsupadd t s zero_le hlt.le hs.2]
  have htail (u : ℝ) :
      P.real {ω | u < processRunningMax X T ω} ≤
        stdWienerInfinitePi.real {ω | u < processRunningMax Y T ω} :=
    slepian_Icc hX hY_gauss hmean (fun t _ ↦ hY_mean t) hcont (.of_forall hY_cont) hdiag hinc u
  have hcmp := debicki_tomanek_compare
    (processRunningMax_nonneg_ae hcont h0)
    (processRunningMax_nonneg_ae (.of_forall hY_cont) (.of_forall hY0))
    (aemeasurable_processRunningMax_of_ae_continuousOn hX hcont)
    (aemeasurable_processRunningMax_of_ae_continuousOn hY_gauss (.of_forall hY_cont))
    hγ
    (integrable_processRunningMax_rpow hX hmean hcont h0 hγ)
    (integrable_processRunningMax_rpow hY_gauss (fun t _ ↦ hY_mean t) (.of_forall hY_cont)
      (.of_forall hY0) hγ) htail
  exact hcmp.trans_eq
    (integral_processRunningMax_timeChangedWiener_rpow σSq hσ_cont hσ_mono hσ_0 hγ)

/-- **Dębicki–Tomanek moment bounds for running suprema**:
combined subadditive lower bound and superadditive upper bound under strictly
increasing continuous variance `σSq` with `σSq 0 = 0` and stationary increments. -/
theorem debicki_tomanek {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0) (σSq : ℝ≥0 → ℝ)
    (hσ_cont : ContinuousOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_strict : StrictMonoOn σSq (Icc (0 : ℝ≥0) T))
    (hσ_0 : σSq 0 = 0)
    (hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq t ≤ σSq (t - s) + σSq s) →
      (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) ≤
        ∫ ω, (processRunningMax X T ω) ^ γ ∂P) ∧
    ((∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq (t - s) + σSq s ≤ σSq t) →
      ∫ ω, (processRunningMax X T ω) ^ γ ∂P ≤
        (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2)) :=
  ⟨fun hsub ↦ debicki_tomanek_subadditive hX hmean hcont h0 σSq hσ_cont hσ_strict.monotoneOn
      hσ_0 hvar_inc hsub hγ,
   fun hsup ↦ debicki_tomanek_superadditive hX hmean hcont h0 σSq hσ_cont hσ_strict.monotoneOn
      hσ_0 hvar_inc hsup hγ⟩

/-- **Dębicki–Tomanek moment bounds for stationary-increment processes**: stationary increments
phrased via `HasLaw (X t - X s) (P.map (X (t - s))) P` automatically yield
`E[(X t - X s)^2] = σSq |t - s|` for `σSq t = E[(X t)^2]`. -/
theorem debicki_tomanek_of_hasLaw_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX : IsGaussianProcess X P)
    (hmean : ∀ t ∈ Icc (0 : ℝ≥0) T, ∫ ω, X t ω ∂P = 0)
    (hcont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Icc (0 : ℝ≥0) T))
    (h0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ s t : ℝ≥0, s ≤ t → HasLaw (fun ω ↦ X t ω - X s ω) (P.map (X (t - s))) P)
    (hσ_strict : StrictMonoOn (fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P) (Icc (0 : ℝ≥0) T))
    {γ : ℝ} (hγ : 0 ≤ γ) :
    let σSq : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P
    ((∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq t ≤ σSq (t - s) + σSq s) →
      (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2) ≤
        ∫ ω, (processRunningMax X T ω) ^ γ ∂P) ∧
    ((∀ s t, 0 ≤ s → s ≤ t → t ≤ T → σSq (t - s) + σSq s ≤ σSq t) →
      ∫ ω, (processRunningMax X T ω) ^ γ ∂P ≤
        (σSq T) ^ (γ / 2) * (1 / √π) * (2 : ℝ) ^ (γ / 2) * Real.Gamma ((γ + 1) / 2)) := by
  let σSq : ℝ≥0 → ℝ := fun t ↦ ∫ ω, (X t ω) ^ 2 ∂P
  have hσ_cont : ContinuousOn σSq (Icc 0 T) :=
    continuousOn_integral_sq_Icc_of_ae_continuousOn hX hmean hcont
  have hσ_0 : σSq 0 = 0 := by
    dsimp [σSq]
    rw [integral_congr_ae (h0.mono fun ω hω ↦ by
      simp only [Pi.zero_apply] at hω; rw [hω, zero_pow two_ne_zero])]
    change ∫ _ω : Ω, (0 : ℝ) ∂P = 0
    simp
  have hvar_inc : ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
      ∫ ω, (X t ω - X s ω) ^ 2 ∂P = σSq (if s ≤ t then t - s else s - t) := by
    intro s _ t _
    rcases le_total s t with hst | hts
    · rw [ite_eq_left hst]
      have hl := (hstat s t hst).integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
      have hr := integral_map (hX.hasGaussianLaw_eval (t - s)).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable (f := fun x : ℝ ↦ x ^ 2)
      exact hl.trans hr
    · rcases eq_or_lt_of_le hts with rfl | hlt
      · simp [hσ_0]
      · rw [ite_eq_right (not_le.mpr hlt),
          show ∫ ω, (X t ω - X s ω) ^ 2 ∂P = ∫ ω, (X s ω - X t ω) ^ 2 ∂P from
            integral_congr_ae (.of_forall fun ω ↦ by ring)]
        have hl := (hstat t s hts).integral_comp (measurable_id.pow_const 2).aestronglyMeasurable
        have hr := integral_map (hX.hasGaussianLaw_eval (s - t)).aemeasurable
          (measurable_id.pow_const 2).aestronglyMeasurable (f := fun x : ℝ ↦ x ^ 2)
        exact hl.trans hr
  exact debicki_tomanek hX hmean hcont h0 σSq hσ_cont hσ_strict hσ_0 hvar_inc hγ

end DebickiTomanek

end Papers.arxiv_2408_08240
