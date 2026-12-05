module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Thu Nguyen, "Goldbach representations
   with several primes", arXiv:2409.13368, https://arxiv.org/abs/2409.13368, DOI:
   https://doi.org/10.1016/j.jnt.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Papers.arxiv_2409_13368.Defs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gallagher–Fejér Short-Interval `L²` Bound and Dirichlet Kernel Estimate

This module formalizes the Gallagher–Fejér short-interval `L²` inequality, zero-density /
unit-interval zero-count estimates, and the pointwise Dirichlet kernel bound from
Thi Thu Nguyen, *Goldbach representations with several primes* (`arXiv:2409.13368v1`, §2.3 & §4):

* `shortIntervalCenteredSum` and `shortIntervalCenteredSum_def`: the centered short-interval
  Chebyshev sum `∑_{t - h < n ≤ t, 1 ≤ n ≤ ⌊x⌋} (Λ(n) - 1)` and its definitional equation.
* `integral_norm_expSumCentered_sq_le`: Gallagher–Fejér short-interval `L²` inequality bounding
  `∫_{-1/(2h)}^{1/(2h)} ‖S_0(α, x)‖² dα` by `(π² / h²) ∫_0^{x+h} (∑_{t-h < n ≤ t} Λ_0(n))² dt`.
* `exists_sum_zetaZeroOrder_floor_im_le`, `exists_gaussian_zero_double_sum_le`, and
  `exists_integral_norm_cpow_zero_sum_le`: mean-square zero-sum estimates over dyadic intervals,
  together with `re_mem_zetaZerosInBox_le_zetaZeroSup`, `re_mem_zetaZerosInBox_eq_half_of_rh`,
  `measurable_shortIntervalCenteredSum`, `log_le_rpow_div`, `continuousOn_finset_sum'`,
  `stronglyMeasurable_expSumCentered_on`, `expSumCentered_eq_sum_ite`, and
  `norm_expSumCentered_le_sum_abs`.
* `norm_dirichletKernel_le`: pointwise Dirichlet kernel bound `‖I(X, α)‖ ≤ min(X, 1 / (2|α|))`.

* **Source correspondence** (`arXiv:2409.13368v1`): §2.3 and §4 Gallagher–Fejér `L²` inequality
  and Dirichlet kernel bound (used for Lemma `\label{EX}` and `\eqref{I_0}`).
* **Source discrepancies**: None.

All statements are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Real Set Topology
open scoped BigOperators ArithmeticFunction

namespace Papers.arxiv_2409_13368

/-! ### 1. Elementary character, trigonometric, continuity, and Gaussian helpers -/

private lemma norm_sq_eq_mul_conj_re (z : ℂ) : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma continuous_finset_sum' {ι X β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → X → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma continuousOn_finset_sum' {ι X β : Type*} [TopologicalSpace X] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {S : Set X} (f : ι → X → β)
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  have hint : ∀ r : Finset ι, (∀ i ∈ r, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun t ↦ ∑ i ∈ r, f i t) volume a b := fun r ↦ by
    induction r using Finset.induction_on with
    | empty => intro _; simp [intervalIntegrable_const]
    | insert i r hi ih =>
      intro hr; simp only [Finset.sum_insert hi]
      exact (hr i (Finset.mem_insert_self i r)).add
        (ih fun j hj ↦ hr j (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (hint s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), ih fun j hj ↦
        hf j (Finset.mem_insert_of_mem hj)]

private lemma norm_one_sub_addChar (θ : ℝ) :
    ‖1 - addChar θ‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hsq : ‖1 - addChar θ‖ ^ 2 = (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, addChar_def, harg, Complex.sub_re, Complex.one_re,
      Complex.exp_ofReal_mul_I_re, Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im,
      zero_sub, show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul',
      Real.sin_two_mul, mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * θ), sq_nonneg (Real.sin (Real.pi * θ))]
  nlinarith [norm_nonneg (1 - addChar θ), abs_nonneg (Real.sin (Real.pi * θ))]

private lemma norm_expSumCentered_neg (α x : ℝ) :
    ‖expSumCentered (-α) x‖ = ‖expSumCentered α x‖ := by
  have hconj : expSumCentered (-α) x = starRingEnd ℂ (expSumCentered α x) := by
    simp only [expSumCentered_def, map_sum, map_mul, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [show (n : ℝ) * (-α) =
      -((n : ℝ) * α) by ring, addChar_neg]
  rw [hconj, Complex.norm_conj]

private lemma integral_addChar_neg_mul (a b : ℝ) {α : ℝ} (hα : α ≠ 0) :
    ∫ t in a..b, addChar (-t * α) =
      (addChar (-a * α) - addChar (-b * α)) / (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)) := by
  set c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I * (α : ℂ))
  have hc : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hα))
  have hfun : ∀ t : ℝ, addChar (-t * α) = Complex.exp (c * (t : ℂ)) := fun t ↦ by
    rw [addChar_def]; congr 1; dsimp only [c]; push_cast; ring
  have hd : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) / c) (addChar (-t * α)) t := fun t _ ↦ by
    have h2 := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp.div_const c
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one] at h2
    have hval : Complex.exp (c * (t : ℂ)) * (c * 1) / c = addChar (-t * α) := by
      rw [hfun t]
      field_simp [hc]
    rwa [hval] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by simp_rw [hfun]; fun_prop) a b), ← hfun a, ← hfun b]
  dsimp only [c]; field_simp [hc]; ring

private lemma integral_exp_neg_mul_sq_mul_cos {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ∫ α : ℝ, Real.exp (-a * α ^ 2) * Real.cos (ξ * α) =
      Real.sqrt (Real.pi / a) * Real.exp (-ξ ^ 2 / (4 * a)) := by
  have hre := congrArg Complex.re
    (fourierIntegral_gaussian (by simpa using ha : 0 < ((a : ℂ)).re) (ξ : ℂ))
  have h1 : ∀ α : ℝ, Complex.I * (ξ : ℂ) * (α : ℂ) = ((ξ * α : ℝ) : ℂ) * Complex.I :=
    fun _ ↦ by push_cast; ring
  have h2 : ∀ α : ℝ, -(a : ℂ) * (α : ℂ) ^ 2 = ((-a * α ^ 2 : ℝ) : ℂ) := fun _ ↦ by push_cast; ring
  have hlhs : (∫ α : ℝ, Complex.exp (Complex.I * (ξ : ℂ) * (α : ℂ)) *
      Complex.exp (-(a : ℂ) * (α : ℂ) ^ 2)).re = ∫ α : ℝ, Real.exp (-a * α ^ 2) *
        Real.cos (ξ * α) := by
    have hint : Integrable (fun α : ℝ ↦
        Complex.exp (Complex.I * (ξ : ℂ) * (α : ℂ)) * Complex.exp (-(a : ℂ) * (α : ℂ) ^ 2)) :=
      (integrable_exp_neg_mul_sq ha).mono' (by fun_prop) (Filter.Eventually.of_forall fun α ↦ by
        rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul, h2, ← Complex.ofReal_exp,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun α ↦ by
      simp only [Complex.reCLM_apply, h1, h2, ← Complex.ofReal_exp, Complex.mul_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]; ring)
  have hrhs : (((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(ξ : ℂ) ^ 2 / (4 * (a : ℂ)))).re = Real.sqrt (Real.pi / a) *
        Real.exp (-ξ ^ 2 / (4 * a)) := by
    have hsqrt : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) = ((Real.sqrt (Real.pi / a) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    rw [hsqrt, show -(ξ : ℂ) ^ 2 / (4 * (a : ℂ)) = ((-ξ ^ 2 / (4 * a) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_re]
  linarith [hre, hlhs, hrhs]

lemma log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : η * Real.log x ≤ x ^ η := by
    rw [Real.rpow_def_of_pos hx, mul_comm (Real.log x)]
    exact (Real.add_one_le_exp _).trans' (by linarith)
  calc Real.log x = (1 / η) * (η * Real.log x) := by field_simp [hη.ne']
    _ ≤ (1 / η) * x ^ η := mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### 2. Gallagher–Fejér short-interval `L²` bound -/

/-- Short-interval centered Chebyshev sum `∑_{t - h < n ≤ t, 1 ≤ n ≤ ⌊x⌋} (Λ(n) - 1)`. -/
noncomputable def shortIntervalCenteredSum (x h t : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t),
    vonMangoldtCentered n

/-- Definitional unfolding of `shortIntervalCenteredSum`. -/
@[simp]
theorem shortIntervalCenteredSum_def (x h t : ℝ) :
    shortIntervalCenteredSum x h t =
      ∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t),
        vonMangoldtCentered n := rfl

private lemma shortIntervalCenteredSum_eq_sum_indicator (x h t : ℝ) :
    shortIntervalCenteredSum x h t =
      ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
        (Set.Ico (n : ℝ) ((n : ℝ) + h)).indicator (fun _ ↦ vonMangoldtCentered n) t := by
  rw [shortIntervalCenteredSum, Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases ht : t - h < (n : ℝ) ∧ (n : ℝ) ≤ t
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot ht).elim),
      Set.indicator_of_mem (⟨ht.2, by linarith [ht.1]⟩ : t ∈ Set.Ico (n : ℝ) ((n : ℝ) + h))]
  · have hnot : t ∉ Set.Ico (n : ℝ) ((n : ℝ) + h) := by
      simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at ht ⊢
      rcases ht with h1 | h2
      · exact Or.inr (by linarith)
      · exact Or.inl h2
    rw [ite_eq_right_iff.mpr (fun hpos ↦ (ht hpos).elim), Set.indicator_of_notMem hnot]

lemma measurable_shortIntervalCenteredSum (x h : ℝ) :
    Measurable (shortIntervalCenteredSum x h) := by
  rw [show shortIntervalCenteredSum x h = fun t ↦ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
      (Set.Ico (n : ℝ) ((n : ℝ) + h)).indicator (fun _ ↦ vonMangoldtCentered n) t from
    funext (shortIntervalCenteredSum_eq_sum_indicator x h)]
  exact Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico

private lemma abs_shortIntervalCenteredSum_le (x h t : ℝ) :
    |shortIntervalCenteredSum x h t| ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, |vonMangoldtCentered n| :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _)

private lemma integral_shortIntervalCenteredSum_mul_addChar {x h α : ℝ}
    (hx : 1 ≤ x) (hh1 : 1 ≤ h) (hα : α ≠ 0) :
    ∫ t in (0 : ℝ)..(x + h), (shortIntervalCenteredSum x h t : ℂ) * addChar (-t * α) =
      ((1 - addChar (-h * α)) / (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ))) *
        expSumCentered (-α) x := by
  have hx0 : 0 ≤ x := by linarith
  have hxh0 : 0 ≤ x + h := by linarith
  have hcongr : ∫ t in (0 : ℝ)..(x + h), (shortIntervalCenteredSum x h t : ℂ) * addChar (-t * α) =
      ∫ t in (0 : ℝ)..(x + h), ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊,
        ((Set.Ico (n : ℝ) ((n : ℝ) + h)).indicator (fun _ ↦ (vonMangoldtCentered n : ℂ)) t) *
          addChar (-t * α) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [shortIntervalCenteredSum_eq_sum_indicator, Complex.ofReal_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ ↦ by by_cases ht : t ∈ Set.Ico (n : ℝ) ((n : ℝ) +
        h) <;> simp [ht]
  rw [hcongr, intervalIntegral_finset_sum]
  · rw [expSumCentered_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hnh_le : (n : ℝ) + h ≤ x + h := by linarith [(Nat.le_floor_iff hx0).mp hn.2]
    have hind_eq : ∫ t in (0 : ℝ)..(x + h),
        ((Set.Ico (n : ℝ) ((n : ℝ) + h)).indicator (fun _ ↦ (vonMangoldtCentered n : ℂ)) t) *
          addChar (-t * α) =
        (vonMangoldtCentered n : ℂ) * ∫ t in (n : ℝ)..((n : ℝ) + h), addChar (-t * α) := by
      rw [intervalIntegral.integral_of_le hxh0, intervalIntegral.integral_of_le (by linarith)]
      have hsub : Set.Ico (n : ℝ) ((n : ℝ) + h) ⊆ Set.Ioc (0 : ℝ) (x + h) := fun t ht ↦ by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
        exact ⟨by linarith [ht.1], (ht.2.trans_le hnh_le).le⟩
      have hfun : ∀ t : ℝ,
          ((Set.Ico (n : ℝ) ((n : ℝ) + h)).indicator (fun _ ↦ (vonMangoldtCentered n : ℂ)) t) *
            addChar (-t * α) =
          (Set.Ico (n : ℝ) ((n : ℝ) + h)).indicator
            (fun s ↦ (vonMangoldtCentered n : ℂ) * addChar (-s * α)) t := fun t ↦ by
        by_cases ht : t ∈ Set.Ico (n : ℝ) ((n : ℝ) + h) <;> simp [ht]
      simp_rw [hfun]
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr hsub,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Ico_eq_integral_Ioo,
        MeasureTheory.integral_const_mul]
    rw [hind_eq, integral_addChar_neg_mul (n : ℝ) ((n : ℝ) + h) hα]
    have hsub_addChar : addChar (-(n : ℝ) * α) - addChar (-((n : ℝ) + h) * α) =
        (1 - addChar (-h * α)) * addChar ((n : ℝ) * (-α)) := by
      rw [show -((n : ℝ) + h) * α = -(n : ℝ) * α + (-h * α) by ring, addChar_add,
        show -(n : ℝ) * α = (n : ℝ) * (-α) by ring]; ring
    rw [hsub_addChar]; ring
  · intro n _
    rw [intervalIntegrable_iff, Set.uIoc_of_le hxh0]
    refine ⟨((measurable_const.indicator measurableSet_Ico).mul
      (Complex.continuous_exp.measurable.comp (by fun_prop))).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (C :=
        |vonMangoldtCentered n|) (Filter.Eventually.of_forall fun t ↦ ?_)⟩
    rw [norm_mul, norm_addChar, mul_one]
    by_cases ht : t ∈ Set.Ico (n : ℝ) ((n : ℝ) + h) <;> simp [ht]

private lemma integral_gaussian_shortInterval_fourier_sq_le {x h : ℝ} (hx : 1 ≤ x) (hh1 : 1 ≤ h) :
    ∫ α : ℝ, Real.exp (-Real.pi * h ^ 2 * α ^ 2) *
        ‖∫ t in (0 : ℝ)..(x + h),
          (shortIntervalCenteredSum x h t : ℂ) * addChar (-t * α)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..(x + h), (shortIntervalCenteredSum x h t) ^ 2 := by
  have hxh0 : 0 ≤ x + h := by linarith
  have hh0 : 0 < h := by linarith
  set A : ℝ → ℝ := shortIntervalCenteredSum x h
  set M : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, |vonMangoldtCentered n|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA_meas : Measurable A := measurable_shortIntervalCenteredSum x h
  have hA_bd : ∀ t : ℝ, |A t| ≤ M := abs_shortIntervalCenteredSum_le x h
  set I : Set ℝ := Set.Ioc 0 (x + h)
  let μ : Measure ℝ := volume.restrict I
  have hμ_fin : IsFiniteMeasure μ := by dsimp only [μ, I]; infer_instance
  have hμprod : μ.prod μ = volume.restrict (I ×ˢ I) := Measure.prod_restrict I I
  have hfin_prod : IsFiniteMeasure (volume.restrict (I ×ˢ I)) := hμprod ▸ inferInstance
  have hnorm_sq : ∀ α : ℝ,
      ‖∫ t in (0 : ℝ)..(x + h), (A t : ℂ) * addChar (-t * α)‖ ^ 2 =
        ∫ p : ℝ × ℝ in I ×ˢ I, A p.1 * A p.2 * Real.cos (2 * Real.pi * (p.2 - p.1) * α) := by
    intro α
    set z : ℂ := ∫ t in (0 : ℝ)..(x + h), (A t : ℂ) * addChar (-t * α)
    have hmul_z : z * starRingEnd ℂ z =
        ∫ p : ℝ × ℝ in I ×ˢ I, ((A p.1 * A p.2 : ℝ) : ℂ) * addChar ((p.2 - p.1) * α) := by
      rw [show z = ∫ t in I, (A t : ℂ) * addChar (-t * α) from intervalIntegral.integral_of_le hxh0,
        ← integral_conj, ← hμprod, ← MeasureTheory.integral_prod_mul (μ := μ) (ν := μ), hμprod]
      refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
        fun p _ ↦ ?_
      simp only [map_mul, Complex.conj_ofReal, ← addChar_neg]
      calc ((A p.1 : ℂ) * addChar (-p.1 * α)) * ((A p.2 : ℂ) * addChar (-(-p.2 * α)))
          = ((A p.1 : ℂ) * (A p.2 : ℂ)) * (addChar (-p.1 * α) * addChar (-(-p.2 * α))) := by ring
        _ = ((A p.1 * A p.2 : ℝ) : ℂ) * addChar ((p.2 - p.1) * α) := by
            rw [← addChar_add, show -p.1 * α + -(-p.2 * α) =
              (p.2 - p.1) * α by ring, Complex.ofReal_mul]
    have hprod_int : IntegrableOn (fun p : ℝ × ℝ ↦
        ((A p.1 * A p.2 : ℝ) : ℂ) * addChar ((p.2 - p.1) * α)) (I ×ˢ I) :=
      Integrable.of_bound (C := M * M)
        (((Complex.continuous_ofReal.measurable.comp
          ((hA_meas.comp measurable_fst).mul (hA_meas.comp measurable_snd))).mul
          (Complex.continuous_exp.measurable.comp (by fun_prop))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p ↦ by
          rw [norm_mul, norm_addChar, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hA_bd p.1) (hA_bd p.2) (abs_nonneg _) hM_nn)
    rw [norm_sq_eq_mul_conj_re, hmul_z, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hprod_int]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      fun p _ ↦ ?_
    have harg : 2 * (Real.pi : ℂ) * Complex.I * (((p.2 - p.1) * α : ℝ) : ℂ) =
        ((2 * Real.pi * (p.2 - p.1) * α : ℝ) : ℂ) * Complex.I := by push_cast; ring
    simp only [Complex.reCLM_apply, addChar_def, harg, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
        sub_zero]
  simp_rw [hnorm_sq]
  set G : ℝ → ℝ × ℝ → ℝ := fun α p ↦
    Real.exp (-Real.pi * h ^ 2 * α ^ 2) * (A p.1 * A p.2 * Real.cos (2 * Real.pi * (p.2 - p.1) * α))
  have hG_int : Integrable (Function.uncurry G) (volume.prod (μ.prod μ)) := by
    refine (((integrable_exp_neg_mul_sq (show 0 < Real.pi * h ^ 2 by positivity)).const_mul
      (M * M)).comp_fst (ν := μ.prod μ)).mono' (by dsimp only [Function.uncurry, G]; fun_prop)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only [Function.uncurry, G]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
      show Real.exp (-Real.pi * h ^ 2 * q.1 ^ 2) =
        Real.exp (-(Real.pi * h ^ 2) * q.1 ^ 2) by ring_nf]
    have h1 : |A q.2.1| * |A q.2.2| * |Real.cos (2 * Real.pi * (q.2.2 - q.2.1) * q.1)| ≤
      M * M * 1 :=
      mul_le_mul (mul_le_mul (hA_bd q.2.1) (hA_bd q.2.2) (abs_nonneg _) hM_nn)
        (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
    nlinarith [Real.exp_pos (-(Real.pi * h ^ 2) * q.1 ^ 2)]
  have hswap := MeasureTheory.integral_integral_swap hG_int; rw [hμprod] at hswap
  have hpull : (∫ α : ℝ, Real.exp (-Real.pi * h ^ 2 * α ^ 2) *
      ∫ p : ℝ × ℝ in I ×ˢ I, A p.1 * A p.2 * Real.cos (2 * Real.pi * (p.2 - p.1) * α)) =
      ∫ α : ℝ, ∫ p : ℝ × ℝ in I ×ˢ I, G α p :=
    integral_congr_ae (Filter.Eventually.of_forall fun α ↦ by
      dsimp only [G]; rw [← MeasureTheory.integral_const_mul])
  rw [hpull, hswap]
  let K : ℝ → ℝ := fun u ↦ (1 / h) * Real.exp (-Real.pi * u ^ 2 / h ^ 2)
  have hK_nn : ∀ u : ℝ, 0 ≤ K u := fun u ↦ by dsimp only [K]; positivity
  have hK_le : ∀ u : ℝ, K u ≤ 1 / h := fun u ↦ by
    dsimp only [K]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg u)) (sq_nonneg h)))
  have hinner : ∫ p : ℝ × ℝ in I ×ˢ I, ∫ α : ℝ, G α p =
      ∫ p : ℝ × ℝ in I ×ˢ I, (A p.1 * A p.2) * K (p.2 - p.1) := by
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc)
      fun p _ ↦ ?_
    have hcongr : (fun α : ℝ ↦ G α p) = fun α : ℝ ↦
        (A p.1 * A p.2) * (Real.exp (-(Real.pi * h ^ 2) * α ^ 2) *
          Real.cos ((2 * Real.pi * (p.2 - p.1)) * α)) := by ext α; dsimp only [G]; ring_nf
    rw [hcongr, integral_const_mul, integral_exp_neg_mul_sq_mul_cos (by positivity)]
    dsimp only [K]
    have hdiv : Real.pi / (Real.pi * h ^ 2) = (1 / h) ^ 2 :=
      by field_simp [Real.pi_ne_zero, hh0.ne']
    have hexp_eq : -(2 * Real.pi * (p.2 - p.1)) ^ 2 / (4 * (Real.pi * h ^ 2)) =
        -Real.pi * (p.2 - p.1) ^ 2 / h ^ 2 := by field_simp [Real.pi_ne_zero, hh0.ne']; ring
    rw [hdiv, Real.sqrt_sq (by positivity), hexp_eq]
  rw [hinner]
  have hint_K : ∀ f : ℝ × ℝ → ℝ, Measurable f → (∀ p, |f p| ≤ M * M) →
      IntegrableOn (fun p : ℝ × ℝ ↦ f p * K (p.2 - p.1)) (I ×ˢ I) := fun f hf hfb ↦
    Integrable.of_bound (C := M * M * (1 / h))
      ((hf.mul (by dsimp only [K]; fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn _)]
        exact mul_le_mul (hfb p) (hK_le _) (hK_nn _) (by positivity))
  have hint_sq1 := hint_K (fun p ↦ A p.1 ^ 2) ((hA_meas.comp measurable_fst).pow_const 2) fun p ↦ by
    rw [abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
    exact mul_le_mul (hA_bd p.1) (hA_bd p.1) (abs_nonneg _) hM_nn
  have hint_sq2 := hint_K (fun p ↦ A p.2 ^ 2) ((hA_meas.comp measurable_snd).pow_const 2) fun p ↦ by
    rw [abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
    exact mul_le_mul (hA_bd p.2) (hA_bd p.2) (abs_nonneg _) hM_nn
  have hamgm : ∫ p : ℝ × ℝ in I ×ˢ I, (A p.1 * A p.2) * K (p.2 - p.1) ≤
      (1 / 2 : ℝ) * (∫ p : ℝ × ℝ in I ×ˢ I, A p.1 ^ 2 * K (p.2 - p.1)) +
        (1 / 2 : ℝ) * (∫ p : ℝ × ℝ in I ×ˢ I, A p.2 ^ 2 * K (p.2 - p.1)) := by
    have hle := MeasureTheory.setIntegral_mono_on
      (hint_K (fun p ↦ A p.1 * A p.2)
        ((hA_meas.comp measurable_fst).mul (hA_meas.comp measurable_snd))
        fun p ↦ by rw [abs_mul]; exact mul_le_mul (hA_bd p.1) (hA_bd p.2) (abs_nonneg _) hM_nn)
      ((hint_sq1.const_mul (1 / 2)).add (hint_sq2.const_mul (1 / 2)))
      (measurableSet_Ioc.prod measurableSet_Ioc) fun p _ ↦ by
        dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (A p.1 - A p.2), hK_nn (p.2 - p.1)]
    have hadd := MeasureTheory.integral_add (hint_sq1.const_mul (1 / 2))
      (hint_sq2.const_mul (1 / 2))
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hadd
    exact hle.trans_eq hadd
  have hint_sq1_prod : Integrable (fun p : ℝ × ℝ ↦ A p.1 ^ 2 * K (p.2 - p.1)) (μ.prod μ) :=
    hμprod ▸ hint_sq1
  have hsym : ∫ p : ℝ × ℝ in I ×ˢ I, A p.2 ^ 2 * K (p.2 - p.1) =
      ∫ p : ℝ × ℝ in I ×ˢ I, A p.1 ^ 2 * K (p.2 - p.1) := by
    rw [← hμprod, MeasureTheory.integral_prod _ (hμprod ▸ hint_sq2),
      MeasureTheory.integral_prod _ hint_sq1_prod, MeasureTheory.integral_integral_swap
        (hμprod ▸ hint_sq2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦
      integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [show K (t - s) = K (s - t) by dsimp only [K]; ring_nf]))
  have hK_eq : K = fun v : ℝ ↦ (1 / h) * Real.exp (-(Real.pi / h ^ 2) * v ^ 2) := by
    ext v; dsimp only [K]; ring_nf
  have hK_int_one : ∫ v : ℝ, K v = 1 := by
    rw [hK_eq, integral_const_mul, integral_gaussian (Real.pi / h ^ 2)]
    have hdiv : Real.pi / (Real.pi / h ^ 2) = h ^ 2 := by field_simp [Real.pi_ne_zero, hh0.ne']
    rw [hdiv, Real.sqrt_sq hh0.le]; field_simp [hh0.ne']
  have h1_bound : ∫ p : ℝ × ℝ in I ×ˢ I, A p.1 ^ 2 * K (p.2 - p.1) ≤ ∫ t in I, A t ^ 2 := by
    rw [← hμprod, MeasureTheory.integral_prod _ hint_sq1_prod]
    simp_rw [MeasureTheory.integral_const_mul]
    have hint_A2 : Integrable (fun t : ℝ ↦ A t ^ 2) μ :=
      Integrable.of_bound (C := M * M) (by fun_prop) (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self]
        exact mul_le_mul (hA_bd t) (hA_bd t) (abs_nonneg _) hM_nn)
    have hK_sub : ∀ t : ℝ, ∫ s in I, K (s - t) ≤ 1 := fun t ↦ by
      rw [← hK_int_one, ← MeasureTheory.integral_sub_right_eq_self K t]
      exact MeasureTheory.setIntegral_le_integral
        ((hK_eq ▸ (integrable_exp_neg_mul_sq (by positivity)).const_mul (1 / h)).comp_sub_right t)
        (Filter.Eventually.of_forall fun _ ↦ hK_nn _)
    refine MeasureTheory.integral_mono_ae (hint_A2.mono'
      ((hA_meas.pow_const 2).stronglyMeasurable.mul
        (StronglyMeasurable.integral_prod_right' (ν := μ)
          ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
            K (p.2 - p.1)).stronglyMeasurable))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
          abs_of_nonneg (MeasureTheory.integral_nonneg fun _ ↦ hK_nn _)]
        exact mul_le_of_le_one_right (sq_nonneg _) (hK_sub t))) hint_A2
      (Filter.Eventually.of_forall fun t ↦ mul_le_of_le_one_right (sq_nonneg _) (hK_sub t))
  rw [intervalIntegral.integral_of_le hxh0]; linarith [hamgm, hsym, h1_bound]

/-- Gallagher–Fejér short-interval `L²` inequality: for `x ≥ 1` and `1 ≤ h`,
`∫_{-1/(2h)}^{1/(2h)} ‖S_0(α, x)‖² dα ≤ (π² / h²) ∫_0^{x+h} (∑_{t-h < n ≤ t} Λ_0(n))² dt`. -/
theorem integral_norm_expSumCentered_sq_le {x h : ℝ} (hx : 1 ≤ x) (hh1 : 1 ≤ h) :
    ∫ α in (-1 / (2 * h))..(1 / (2 * h)), ‖expSumCentered α x‖ ^ 2 ≤
      (Real.pi ^ 2 / h ^ 2) * ∫ t in (0 : ℝ)..(x + h),
        (∑ n ∈ (Finset.Icc (1 : ℕ) ⌊x⌋₊).filter (fun n : ℕ ↦ t - h < (n : ℝ) ∧ (n : ℝ) ≤ t),
          vonMangoldtCentered n) ^ 2 := by
  have hh0 : 0 < h := by linarith
  have hlo_le_hi : -1 / (2 * h) ≤ 1 / (2 * h) := by
    rw [neg_div]; linarith [show (0 : ℝ) ≤ 1 / (2 * h) by positivity]
  set F : ℝ → ℂ := fun α ↦
    ∫ t in (0 : ℝ)..(x + h), (shortIntervalCenteredSum x h t : ℂ) * addChar (-t * α)
  have hpt : ∀ α ∈ Set.Ioc (-1 / (2 * h)) (1 / (2 * h)), α ≠ 0 →
      ‖expSumCentered α x‖ ^ 2 ≤
        (Real.pi ^ 2 / h ^ 2) * (Real.exp (-Real.pi * h ^ 2 * α ^ 2) * ‖F α‖ ^ 2) := by
    intro α hα hα0
    have habs_le : |α| ≤ 1 / (2 * h) :=
      abs_le.mpr ⟨by have h := hα.1; rw [neg_div] at h; exact h.le, hα.2⟩
    have habs_pos : 0 < |α| := abs_pos.mpr hα0
    have hha : h * |α| ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left habs_le hh0.le).trans_eq (by field_simp [hh0.ne'])
    have hθ_le : Real.pi * h * |α| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hjordan : 2 * h * |α| ≤ |Real.sin (Real.pi * h * α)| := by
      have hsin_abs : |Real.sin (Real.pi * h * α)| = Real.sin (Real.pi * h * |α|) := by
        rcases le_or_gt 0 α with hpos | hneg
        · rw [abs_of_nonneg hpos] at hθ_le ⊢
          exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by linarith [Real.pi_pos]))
        · rw [abs_of_neg hneg] at hθ_le ⊢
          rw [show Real.pi * h * -α = -(Real.pi * h * α) by ring, Real.sin_neg]
          have hpih : 0 < Real.pi * h := mul_pos Real.pi_pos hh0
          exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith)
            (by linarith [Real.pi_pos]))
      rw [hsin_abs]
      exact (Real.mul_le_sin (by positivity) hθ_le).trans_eq' (by field_simp [Real.pi_ne_zero])
    have hF_norm : ‖F α‖ = (|Real.sin (Real.pi * h * α)| / (Real.pi * |α|)) *
      ‖expSumCentered α x‖ := by
      dsimp only [F]
      rw [integral_shortIntervalCenteredSum_mul_addChar hx hh1 hα0, norm_mul, norm_div,
        norm_one_sub_addChar (-h * α), norm_expSumCentered_neg,
        show ‖2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)‖ = 2 * Real.pi * |α| by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs],
        show |Real.sin (Real.pi * (-h * α))| = |Real.sin (Real.pi * h * α)| by
          rw [show Real.pi * (-h * α) = -(Real.pi * h * α) by ring, Real.sin_neg, abs_neg]]
      field_simp [Real.pi_ne_zero, habs_pos.ne']
    have hsin_ratio : 2 * h / Real.pi ≤ |Real.sin (Real.pi * h * α)| / (Real.pi * |α|) := by
      rw [div_le_div_iff₀ Real.pi_pos (by positivity)]; nlinarith [Real.pi_pos]
    have hsq_F : (4 * h ^ 2 / Real.pi ^ 2) * ‖expSumCentered α x‖ ^ 2 ≤ ‖F α‖ ^ 2 := by
      have h1 : ((2 * h / Real.pi) * ‖expSumCentered α x‖) ^ 2 ≤ ‖F α‖ ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _), hF_norm]
        exact mul_le_mul_of_nonneg_right hsin_ratio (norm_nonneg _)
      linarith [show (4 * h ^ 2 / Real.pi ^ 2) * ‖expSumCentered α x‖ ^ 2 =
        ((2 * h / Real.pi) * ‖expSumCentered α x‖) ^ 2 by ring]
    have hgauss_ge : (1 / 4 : ℝ) ≤ Real.exp (-Real.pi * h ^ 2 * α ^ 2) := by
      have hexp_le : Real.pi * h ^ 2 * α ^ 2 ≤ 1 := by
        have hsq_le : (h * |α|) ^ 2 ≤ 1 / 4 :=
          by nlinarith [sq_nonneg (1 / 2 - h * |α|), show 0 ≤ h * |α| by positivity]
        rw [show Real.pi * h ^ 2 * α ^ 2 = Real.pi * (h * |α|) ^ 2 by rw [mul_pow, sq_abs]; ring]
        nlinarith [Real.pi_pos, Real.pi_lt_four]
      have h4 : Real.exp (Real.pi * h ^ 2 * α ^ 2) ≤ 4 :=
        by linarith [Real.exp_le_exp.mpr hexp_le, Real.exp_one_lt_d9]
      rw [show Real.exp (-Real.pi * h ^ 2 * α ^ 2) = 1 / Real.exp (Real.pi * h ^ 2 * α ^ 2) by
        rw [one_div, ← Real.exp_neg]; congr 1; ring]
      exact one_div_le_one_div_of_le (Real.exp_pos _) h4
    calc ‖expSumCentered α x‖ ^ 2
        = (Real.pi ^ 2 / (4 * h ^ 2)) * ((4 * h ^ 2 / Real.pi ^ 2) * ‖expSumCentered α x‖ ^ 2) := by
            field_simp [Real.pi_ne_zero, hh0.ne']
      _ ≤ (Real.pi ^ 2 / (4 * h ^ 2)) * ‖F α‖ ^ 2 := mul_le_mul_of_nonneg_left hsq_F (by positivity)
      _ ≤ (Real.pi ^ 2 / h ^ 2) * (Real.exp (-Real.pi * h ^ 2 * α ^ 2) * ‖F α‖ ^ 2) := by
            have : ‖F α‖ ^ 2 ≤ 4 * (Real.exp (-Real.pi * h ^ 2 * α ^ 2) * ‖F α‖ ^ 2) :=
              by nlinarith [sq_nonneg ‖F α‖]
            exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by ring)
  set M : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) ⌊x⌋₊, |vonMangoldtCentered n|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hF_bd : ∀ α : ℝ, ‖F α‖ ≤ M * (x + h) := fun α ↦ by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x + h)
      (f := fun t ↦ (shortIntervalCenteredSum x h t : ℂ) * addChar (-t * α)) (C := M) fun t _ ↦ by
        rw [norm_mul, norm_addChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_shortIntervalCenteredSum_le x h t
    rwa [sub_zero, abs_of_nonneg (by linarith)] at h1
  have hF_meas : StronglyMeasurable F := by
    dsimp only [F]; simp_rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ x + h)]
    exact StronglyMeasurable.integral_prod_right'
      ((Complex.continuous_ofReal.measurable.comp
        ((measurable_shortIntervalCenteredSum x h).comp measurable_snd)).mul
        (by simp_rw [addChar_def]; fun_prop : Measurable fun p : ℝ × ℝ ↦
          addChar (-p.2 * p.1))).stronglyMeasurable
  have hG_int : Integrable (fun α : ℝ ↦ Real.exp (-Real.pi * h ^ 2 * α ^ 2) * ‖F α‖ ^ 2) := by
    refine ((integrable_exp_neg_mul_sq (show 0 < Real.pi * h ^ 2 by positivity)).const_mul
      ((M * (x + h)) ^ 2)).mono'
      (((by fun_prop : Measurable fun α : ℝ ↦ Real.exp
        (-Real.pi * h ^ 2 * α ^ 2)).stronglyMeasurable.mul
        (hF_meas.norm.pow 2)).aestronglyMeasurable) (Filter.Eventually.of_forall fun α ↦ ?_)
    have hexp_eq : Real.exp (-Real.pi * h ^ 2 * α ^ 2) = Real.exp (-(Real.pi * h ^ 2) * α ^ 2) :=
      by congr 1; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _),
      hexp_eq, mul_comm]
    have hsq : ‖F α‖ ^ 2 ≤ (M * (x + h)) ^ 2 := sq_le_sq.mpr
      (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hF_bd α)
    exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(Real.pi * h ^ 2) * α ^ 2)).le
  have hS0_cont : Continuous (fun α : ℝ ↦ ‖expSumCentered α x‖ ^ 2) := by
    simp_rw [expSumCentered_def]
    exact (continuous_finset_sum' _ _ fun _ _ ↦
      continuous_const.mul (by simp_rw [addChar_def]; fun_prop)).norm.pow 2
  have hae : ∀ᵐ α ∂(volume.restrict (Set.Ioc (-1 / (2 * h)) (1 / (2 * h)))),
      ‖expSumCentered α x‖ ^ 2 ≤ (Real.pi ^ 2 / h ^ 2) *
        (Real.exp (-Real.pi * h ^ 2 * α ^ 2) * ‖F α‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_restrict_of_ae
        (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with α hα hα0
    exact hpt α hα hα0
  have hint1 : ∫ α in (-1 / (2 * h))..(1 / (2 * h)), ‖expSumCentered α x‖ ^ 2 ≤
      (Real.pi ^ 2 / h ^ 2) * ∫ α in (-1 / (2 * h))..(1 / (2 * h)),
        Real.exp (-Real.pi * h ^ 2 * α ^ 2) * ‖F α‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hlo_le_hi, intervalIntegral.integral_of_le hlo_le_hi,
      ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono_ae hS0_cont.integrableOn_Ioc
      ((hG_int.const_mul _).integrableOn) hae
  have hint2 : ∫ α in (-1 / (2 * h))..(1 / (2 * h)), Real.exp (-Real.pi * h ^ 2 * α ^ 2) *
    ‖F α‖ ^ 2 ≤
      ∫ α : ℝ, Real.exp (-Real.pi * h ^ 2 * α ^ 2) * ‖F α‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hlo_le_hi]
    exact MeasureTheory.setIntegral_le_integral hG_int (Filter.Eventually.of_forall fun _ ↦
      by positivity)
  have hpi_nn : 0 ≤ Real.pi ^ 2 / h ^ 2 := by positivity
  exact hint1.trans ((mul_le_mul_of_nonneg_left hint2 hpi_nn).trans
    (mul_le_mul_of_nonneg_left (integral_gaussian_shortInterval_fourier_sq_le hx hh1) hpi_nn))

/-! ### 3. Short-interval variance of `ψ` under RH and under `zetaZeroSup` -/

lemma re_mem_zetaZerosInBox_le_zetaZeroSup {T' : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 T') : ρ.re ≤ zetaZeroSup := by
  obtain ⟨hζ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
  obtain ⟨hgt0, _⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  have hξ := ExplicitPrimeAbundancy.zetaEntireCompletion_eq_zero_of_riemannZeta_eq_zero hζ hgt0
  let z : Complex.ZetaZeroSupport :=
    ⟨ρ, (Complex.divisor_zetaEntireCompletion_ne_zero_iff ρ).mpr hξ⟩
  exact (re_zetaZeroVal_le_zetaZeroSup ⟨z, ⟨0, Complex.zetaZeroMult_pos z⟩⟩).trans_eq'
    (by simp [z, Complex.zetaZeroVal_def])

lemma re_mem_zetaZerosInBox_eq_half_of_rh (hRH : RiemannHypothesis) {T' : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ RiemannZeta.zetaZerosInBox 0 T') : ρ.re = 1 / 2 := by
  obtain ⟨hζ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
  obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  have h1 : ρ ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hlt1; linarith
  have htriv : ¬ ∃ n : ℕ, ρ = -2 * (↑n + 1) := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    simp only [mul_re, neg_re, re_ofNat, im_ofNat, neg_im, add_re, add_im, natCast_re,
      natCast_im, one_re, one_im] at hre
    linarith [hgt0, (Nat.cast_nonneg (α := ℝ) n)]
  exact hRH ρ hζ htriv h1

lemma exists_sum_zetaZeroOrder_floor_im_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T' : ℝ) (k : ℤ),
      ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ Int.floor ρ.im = k),
        (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ C * Real.log (|(k : ℝ)| + 4) := by
  obtain ⟨C₁, hC₁, hunit⟩ := RiemannZeta.exists_zetaZeroCount_unit_strip_le
  set N₂ : ℕ := RiemannZeta.zetaZeroCount 0 2
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨(N₂ : ℝ) / Real.log 4 + 2 * C₁ + 1, by positivity, fun T' k ↦ ?_⟩
  set S_k := (RiemannZeta.zetaZerosInBox 0 T').filter (fun ρ ↦ Int.floor ρ.im = k)
  have hlog_ge4 : Real.log 4 ≤ Real.log (|(k : ℝ)| + 4) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg (k : ℝ)])
  have hlog_nn : 0 ≤ Real.log (|(k : ℝ)| + 4) := hlog4.le.trans hlog_ge4
  have hnat_abs : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  by_cases hsmall : k.natAbs ≤ 1
  · have hsub : S_k ⊆ RiemannZeta.zetaZerosInBox 0 2 := fun ρ hρ ↦ by
      rw [Finset.mem_filter] at hρ
      obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ.1
      have him_lo := Int.floor_le ρ.im; rw [hρ.2] at him_lo
      have him_hi := Int.lt_floor_add_one ρ.im; rw [hρ.2] at him_hi
      obtain ⟨hk1, hk2⟩ := abs_le.mp (hnat_abs ▸ (by exact_mod_cast hsmall : (k.natAbs : ℝ) ≤ 1))
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hcast : ∑ ρ ∈ S_k, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ (N₂ : ℝ) := by
      rw [← Nat.cast_sum]; exact_mod_cast Finset.sum_le_sum_of_subset hsub
    calc ∑ ρ ∈ S_k, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤ (N₂ : ℝ) := hcast
      _ = ((N₂ : ℝ) / Real.log 4) * Real.log 4 := by field_simp [hlog4.ne']
      _ ≤ ((N₂ : ℝ) / Real.log 4) * Real.log (|(k : ℝ)| + 4) := by gcongr
      _ ≤ ((N₂ : ℝ) / Real.log 4 + 2 * C₁ + 1) * Real.log (|(k : ℝ)| + 4) := by nlinarith
  · push Not at hsmall
    set m : ℕ := k.natAbs - 2
    have hm_eq : (m : ℝ) + 2 = |(k : ℝ)| := by
      rw [← hnat_abs]; dsimp only [m]; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub_hi : S_k ⊆ RiemannZeta.zetaZerosInBox 0 ((m : ℝ) + 3) := fun ρ hρ ↦ by
      rw [Finset.mem_filter] at hρ
      obtain ⟨hζ, hlo, hhi, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ.1
      have him_lo := Int.floor_le ρ.im; rw [hρ.2] at him_lo
      have him_hi := Int.lt_floor_add_one ρ.im; rw [hρ.2] at him_hi
      have habs : |ρ.im| ≤ |(k : ℝ)| + 1 :=
        abs_le.mpr ⟨by linarith [neg_abs_le (k : ℝ)], by linarith [le_abs_self (k : ℝ)]⟩
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
    have hdisj_lo : Disjoint S_k (RiemannZeta.zetaZerosInBox 0 ((m : ℝ) + 1)) := by
      rw [Finset.disjoint_left]; intro ρ h1 h2; rw [Finset.mem_filter] at h1
      have him_lo := Int.floor_le ρ.im; rw [h1.2] at him_lo
      have him_hi := Int.lt_floor_add_one ρ.im; rw [h1.2] at him_hi
      have him_le := abs_le.mp (RiemannZeta.mem_zetaZerosInBox.mp h2).2.2.2
      rcases le_or_gt (0 : ℤ) k with hk0 | hkneg
      · rw [abs_of_nonneg (Int.cast_nonneg hk0)] at hm_eq; linarith
      · rw [abs_of_neg (Int.cast_lt_zero.mpr hkneg)] at hm_eq; linarith
    have hbox_sub : RiemannZeta.zetaZerosInBox 0 ((m : ℝ) + 1) ⊆
        RiemannZeta.zetaZerosInBox 0 ((m : ℝ) + 3) := fun ρ hρ ↦ by
      obtain ⟨hζ, hlo, hhi, him⟩ := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, by linarith⟩
    have hnat_le : ∑ ρ ∈ S_k, RiemannZeta.zetaZeroOrder ρ ≤
        (RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 3) - RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 2)) +
        (RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 2) - RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 1)) :=
          by
      have hs : ∑ ρ ∈ S_k, RiemannZeta.zetaZeroOrder ρ ≤
          ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 ((m : ℝ) + 3)) \
            (RiemannZeta.zetaZerosInBox 0 ((m : ℝ) + 1)), RiemannZeta.zetaZeroOrder ρ :=
        Finset.sum_le_sum_of_subset fun ρ hρ ↦
          Finset.mem_sdiff.mpr ⟨hsub_hi hρ, Finset.disjoint_left.mp hdisj_lo hρ⟩
      have hsd := Finset.sum_sdiff (f := RiemannZeta.zetaZeroOrder) hbox_sub
      have hm1 := RiemannZeta.zetaZeroCount_mono_right (σ := 0) (by linarith : (m : ℝ) + 1 ≤ m + 2)
      have hm2 := RiemannZeta.zetaZeroCount_mono_right (σ := 0) (by linarith : (m : ℝ) + 2 ≤ m + 3)
      change ∑ ρ ∈ (RiemannZeta.zetaZerosInBox 0 ((m : ℝ) + 3)) \
          (RiemannZeta.zetaZerosInBox 0 ((m : ℝ) + 1)), RiemannZeta.zetaZeroOrder ρ +
        RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 1) =
        RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 3) at hsd
      omega
    have hu1 := hunit ((m : ℝ) + 2) (by positivity)
    rw [show (m : ℝ) + 2 + 1 = m + 3 by ring] at hu1
    have hu2 := hunit ((m : ℝ) + 1) (by positivity)
    rw [show (m : ℝ) + 1 + 1 = m + 2 by ring] at hu2
    have hlog1 : Real.log ((m : ℝ) + 2 + 2) ≤ Real.log (|(k : ℝ)| + 4) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlog2 : Real.log ((m : ℝ) + 1 + 2) ≤ Real.log (|(k : ℝ)| + 4) :=
      Real.log_le_log (by positivity) (by linarith)
    have hcast : ∑ ρ ∈ S_k, (RiemannZeta.zetaZeroOrder ρ : ℝ) ≤
        ((RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 3) -
            RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 2) : ℕ) : ℝ) +
          ((RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 2) -
            RiemannZeta.zetaZeroCount 0 ((m : ℝ) + 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_sum, ← Nat.cast_add]; exact_mod_cast hnat_le
    have : 0 ≤ (N₂ : ℝ) / Real.log 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlog1 hC₁.le, mul_le_mul_of_nonneg_left hlog2 hC₁.le]

private lemma exists_gaussian_zero_double_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {T' : ℝ} {S : Finset ℂ}
      (_ : S ⊆ RiemannZeta.zetaZerosInBox 0 T') {b : ℂ → ℝ} (_ : ∀ ρ ∈ S, 0 ≤ b ρ),
      ∑ ρ₁ ∈ S, ∑ ρ₂ ∈ S,
        (RiemannZeta.zetaZeroOrder ρ₁ : ℝ) * (RiemannZeta.zetaZeroOrder ρ₂ : ℝ) *
          b ρ₁ * b ρ₂ * Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4) ≤
        C * ∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℝ) * b ρ ^ 2 * Real.log (|ρ.im| + 4) := by
  classical
  obtain ⟨C_u, hC_u, hunit⟩ := exists_sum_zetaZeroOrder_floor_im_le
  refine ⟨30 * C_u, by positivity, fun {T' S} hS {b} hb ↦ ?_⟩
  let m : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ)
  let B : Finset ℤ := S.image (fun ρ ↦ Int.floor ρ.im)
  let S_k : ℤ → Finset ℂ := fun k ↦ S.filter (fun ρ ↦ Int.floor ρ.im = k)
  let W : ℤ → ℝ := fun k ↦ ∑ ρ ∈ S_k k, m ρ * b ρ
  let d : ℤ → ℤ → ℕ := fun k₁ k₂ ↦ (k₁ - k₂).natAbs - 1
  have hexp_le : ∀ k₁ k₂ : ℤ, ∀ ρ₁ ∈ S_k k₁, ∀ ρ₂ ∈ S_k k₂,
      Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4) ≤ (4 / 5 : ℝ) ^ (d k₁ k₂) := by
    intro k₁ k₂ ρ₁ hρ₁ ρ₂ hρ₂
    have hk1 := (Finset.mem_filter.mp hρ₁).2; have hk2 := (Finset.mem_filter.mp hρ₂).2
    have hlo1 := Int.floor_le ρ₁.im; rw [hk1] at hlo1
    have hhi1 := Int.lt_floor_add_one ρ₁.im; rw [hk1] at hhi1
    have hlo2 := Int.floor_le ρ₂.im; rw [hk2] at hlo2
    have hhi2 := Int.lt_floor_add_one ρ₂.im; rw [hk2] at hhi2
    have hd_le : (d k₁ k₂ : ℝ) ≤ |ρ₁.im - ρ₂.im| := by
      rcases le_or_gt (k₁ - k₂).natAbs 1 with h0 | hpos
      · have hd0 : d k₁ k₂ = 0 := by dsimp only [d]; omega
        rw [hd0, Nat.cast_zero]; exact abs_nonneg _
      · have hd_cast : (d k₁ k₂ : ℝ) = ((k₁ - k₂).natAbs : ℝ) - 1 := by
          dsimp only [d]; rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hd_cast, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
        rcases le_total k₁ k₂ with hle | hge
        · have hk12 : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) := by exact_mod_cast (show k₁ + 2 ≤ k₂ by omega)
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · have hk21 : (k₂ : ℝ) + 2 ≤ (k₁ : ℝ) := by exact_mod_cast (show k₂ + 2 ≤ k₁ by omega)
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    have hd_sq : (d k₁ k₂ : ℝ) ≤ (ρ₁.im - ρ₂.im) ^ 2 :=
      (by exact_mod_cast Nat.le_self_pow (by decide) (d k₁ k₂) : (d k₁ k₂ : ℝ) ≤
        (d k₁ k₂ : ℝ) ^ 2).trans
        ((sq_le_sq.mpr (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_abs]; exact hd_le)).trans_eq
          (sq_abs _))
    have hr_le : Real.exp (-1 / 4 : ℝ) ≤ 4 / 5 := by
      rw [show Real.exp (-1 / 4 : ℝ) = 1 / Real.exp (1 / 4 : ℝ) by
        rw [one_div, ← Real.exp_neg]; congr 1; ring]
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5 / 4)
        (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)])).trans_eq (by norm_num)
    calc Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4)
        ≤ Real.exp (-(d k₁ k₂ : ℝ) / 4) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1 / 4 : ℝ)) ^ (d k₁ k₂) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (4 / 5 : ℝ) ^ (d k₁ k₂) := pow_le_pow_left₀ (Real.exp_pos _).le hr_le _
  have hpart1 : ∀ f : ℂ → ℝ, ∑ ρ ∈ S, f ρ = ∑ k ∈ B, ∑ ρ ∈ S_k k, f ρ := fun f ↦
    (Finset.sum_fiberwise_of_maps_to (fun ρ hρ ↦ Finset.mem_image_of_mem _ hρ) f).symm
  have hgrp : ∑ ρ₁ ∈ S, ∑ ρ₂ ∈ S,
        m ρ₁ * m ρ₂ * b ρ₁ * b ρ₂ * Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4) ≤
      ∑ k₁ ∈ B, ∑ k₂ ∈ B, W k₁ * W k₂ * (4 / 5 : ℝ) ^ (d k₁ k₂) := by
    rw [hpart1]; refine Finset.sum_le_sum fun k₁ _ ↦ ?_
    simp_rw [hpart1]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun k₂ _ ↦ ?_
    dsimp only [W]; rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun ρ₁ hρ₁ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun ρ₂ hρ₂ ↦ ?_
    have h1 := hb ρ₁ (Finset.filter_subset _ S hρ₁); have h2 := hb ρ₂ (Finset.filter_subset _ S hρ₂)
    exact (mul_le_mul_of_nonneg_left (hexp_le k₁ k₂ ρ₁ hρ₁ ρ₂ hρ₂) (by positivity)).trans_eq'
      (by ring)
  have hrow_sum : ∀ k₁ : ℤ, ∑ k₂ ∈ B, (4 / 5 : ℝ) ^ (d k₁ k₂) ≤ 15 := by
    intro k₁; set M : ℕ := B.sup (fun k₂ ↦ d k₁ k₂) + 1
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k₂ ↦ d k₁ k₂) (t := Finset.range M)
      (fun k₂ hk₂ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hk₂)))]
    have hcard_le : ∀ r : ℕ, (B.filter (fun k₂ ↦ d k₁ k₂ = r)).card ≤ 3 := fun r ↦ by
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · have hsub0 : B.filter (fun k₂ ↦ d k₁ k₂ = 0) ⊆ {k₁ - 1, k₁, k₁ + 1} := fun k₂ hk₂ ↦ by
          have hm := (Finset.mem_filter.mp hk₂).2; dsimp only [d] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have h2 : ({k₁, k₁ + 1} : Finset ℤ).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        exact (Finset.card_le_card hsub0).trans ((Finset.card_insert_le _ _).trans (by omega))
      · have hsub1 : B.filter (fun k₂ ↦ d k₁ k₂ = r) ⊆
            {k₁ - ((r : ℤ) + 1), k₁ + ((r : ℤ) + 1)} := fun k₂ hk₂ ↦ by
          have hm := (Finset.mem_filter.mp hk₂).2; dsimp only [d] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        exact (Finset.card_le_card hsub1).trans ((Finset.card_insert_le _ _).trans (by simp))
    have hgeom : ∑ r ∈ Finset.range M, (4 / 5 : ℝ) ^ r ≤ 5 := by
      have h1 : ∀ N : ℕ, ∑ r ∈ Finset.range N, (4 / 5 : ℝ) ^ r = 5 * (1 - (4 / 5 : ℝ) ^ N) := by
        intro N; induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      rw [h1]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 4 / 5 by norm_num) M]
    calc ∑ r ∈ Finset.range M, ∑ k₂ ∈ B.filter (fun k₂ ↦ d k₁ k₂ = r), (4 / 5 : ℝ) ^ (d k₁ k₂)
        ≤ ∑ r ∈ Finset.range M, (3 : ℝ) * (4 / 5 : ℝ) ^ r := Finset.sum_le_sum fun r _ ↦ by
          rw [Finset.sum_congr rfl fun k₂ hk₂ ↦ by rw [(Finset.mem_filter.mp hk₂).2],
            Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le r) (by positivity)
      _ = 3 * ∑ r ∈ Finset.range M, (4 / 5 : ℝ) ^ r := by rw [Finset.mul_sum]
      _ ≤ 15 := by linarith
  have hamgm_B : ∑ k₁ ∈ B, ∑ k₂ ∈ B, W k₁ * W k₂ * (4 / 5 : ℝ) ^ (d k₁ k₂) ≤
    15 * ∑ k ∈ B, W k ^ 2 := by
    have h1 : ∑ k₁ ∈ B, ∑ k₂ ∈ B, W k₁ * W k₂ * (4 / 5 : ℝ) ^ (d k₁ k₂) ≤
        (∑ k₁ ∈ B, ∑ k₂ ∈ B, (1 / 2 : ℝ) * W k₁ ^ 2 * (4 / 5 : ℝ) ^ (d k₁ k₂)) +
          (∑ k₁ ∈ B, ∑ k₂ ∈ B, (1 / 2 : ℝ) * W k₂ ^ 2 * (4 / 5 : ℝ) ^ (d k₁ k₂)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ ?_
      nlinarith [sq_nonneg (W k₁ - W k₂), show (0 : ℝ) ≤ (4 / 5 : ℝ) ^ (d k₁ k₂) by positivity]
    have hsym_B : ∑ k₁ ∈ B, ∑ k₂ ∈ B, (1 / 2 : ℝ) * W k₂ ^ 2 * (4 / 5 : ℝ) ^ (d k₁ k₂) =
        ∑ k₁ ∈ B, ∑ k₂ ∈ B, (1 / 2 : ℝ) * W k₁ ^ 2 * (4 / 5 : ℝ) ^ (d k₁ k₂) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by
        dsimp only [d]; rw [← Int.natAbs_neg, neg_sub]
    have hsum1 : ∑ k₁ ∈ B, ∑ k₂ ∈ B, (1 / 2 : ℝ) * W k₁ ^ 2 * (4 / 5 : ℝ) ^ (d k₁ k₂) ≤
        (15 / 2 : ℝ) * ∑ k₁ ∈ B, W k₁ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k₁ _ ↦ ?_
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (hrow_sum k₁) (by positivity)).trans_eq (by ring)
    linarith
  have hWk_sq : ∀ k ∈ B, W k ^ 2 ≤ (2 * C_u) * ∑ ρ ∈ S_k k, m ρ * b ρ ^ 2 *
    Real.log (|ρ.im| + 4) := by
    intro k _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S_k k)
      (fun ρ ↦ Real.sqrt (m ρ)) (fun ρ ↦ Real.sqrt (m ρ) * b ρ)
    have hW_eq : ∑ ρ ∈ S_k k, Real.sqrt (m ρ) * (Real.sqrt (m ρ) * b ρ) = W k :=
      Finset.sum_congr rfl fun ρ _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    have hsq1 : ∑ ρ ∈ S_k k, Real.sqrt (m ρ) ^ 2 = ∑ ρ ∈ S_k k, m ρ :=
      Finset.sum_congr rfl fun ρ _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    have hsq2 : ∑ ρ ∈ S_k k, (Real.sqrt (m ρ) * b ρ) ^ 2 = ∑ ρ ∈ S_k k, m ρ * b ρ ^ 2 :=
      Finset.sum_congr rfl fun ρ _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [hW_eq, hsq1, hsq2] at hcs
    have hmult_le : ∑ ρ ∈ S_k k, m ρ ≤ C_u * Real.log (|(k : ℝ)| + 4) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ ↦ by
        rw [Finset.mem_filter] at hρ ⊢; exact ⟨hS hρ.1, hρ.2⟩)
        fun _ _ _ ↦ Nat.cast_nonneg _).trans (hunit T' k)
    have hlog_pt : ∀ ρ ∈ S_k k, Real.log (|(k : ℝ)| + 4) ≤ 2 * Real.log (|ρ.im| + 4) :=
      fun ρ hρ ↦ by
      have hk_eq := (Finset.mem_filter.mp hρ).2
      have hlo := Int.floor_le ρ.im; rw [hk_eq] at hlo
      have hhi := Int.lt_floor_add_one ρ.im; rw [hk_eq] at hhi
      have hk_abs : |(k : ℝ)| ≤ |ρ.im| + 1 :=
        abs_le.mpr ⟨by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩
      calc Real.log (|(k : ℝ)| + 4) ≤ Real.log ((|ρ.im| + 4) ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith [abs_nonneg ρ.im])
        _ = 2 * Real.log (|ρ.im| + 4) := by rw [Real.log_pow]; push_cast; rfl
    calc W k ^ 2
        ≤ (∑ ρ ∈ S_k k, m ρ) * (∑ ρ ∈ S_k k, m ρ * b ρ ^ 2) := hcs
      _ ≤ (C_u * Real.log (|(k : ℝ)| + 4)) * (∑ ρ ∈ S_k k, m ρ * b ρ ^ 2) :=
            mul_le_mul_of_nonneg_right hmult_le (Finset.sum_nonneg fun _ _ ↦ by positivity)
      _ ≤ (2 * C_u) * ∑ ρ ∈ S_k k, m ρ * b ρ ^ 2 * Real.log (|ρ.im| + 4) := by
            rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
            have h1 := mul_le_mul_of_nonneg_left (hlog_pt ρ hρ)
              (show 0 ≤ C_u * (m ρ * b ρ ^ 2) by positivity)
            linarith [show C_u * (m ρ * b ρ ^ 2) * (2 * Real.log (|ρ.im| + 4)) =
              2 * C_u * (m ρ * b ρ ^ 2 * Real.log (|ρ.im| + 4)) by ring,
              show C_u * Real.log (|(k : ℝ)| + 4) * (m ρ * b ρ ^ 2) =
              C_u * (m ρ * b ρ ^ 2) * Real.log (|(k : ℝ)| + 4) by ring]
  calc ∑ ρ₁ ∈ S, ∑ ρ₂ ∈ S, m ρ₁ * m ρ₂ * b ρ₁ * b ρ₂ * Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4)
      ≤ ∑ k₁ ∈ B, ∑ k₂ ∈ B, W k₁ * W k₂ * (4 / 5 : ℝ) ^ (d k₁ k₂) := hgrp
    _ ≤ 15 * ∑ k ∈ B, W k ^ 2 := hamgm_B
    _ ≤ 15 * ∑ k ∈ B, (2 * C_u) * ∑ ρ ∈ S_k k, m ρ * b ρ ^ 2 * Real.log (|ρ.im| + 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hWk_sq) (by norm_num)
    _ = (30 * C_u) * ∑ ρ ∈ S, m ρ * b ρ ^ 2 * Real.log (|ρ.im| + 4) := by
          rw [← Finset.mul_sum, ← hpart1]; ring

lemma exists_integral_norm_cpow_zero_sum_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y a b T' : ℝ} {S : Finset ℂ}
      (_ : 0 < Y) (_ : Y / 2 ≤ a) (_ : a ≤ b) (_ : b ≤ 2 * Y)
      (_ : S ⊆ RiemannZeta.zetaZerosInBox 0 T') (w : ℂ → ℂ),
      ∫ t in a..b, ‖∑ ρ ∈ S, (RiemannZeta.zetaZeroOrder ρ : ℂ) * w ρ * (t : ℂ) ^ ρ‖ ^ 2 ≤
        C * Y * ∑ ρ ∈ S,
          (RiemannZeta.zetaZeroOrder ρ : ℝ) * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
            Real.log (|ρ.im| + 4) := by
  obtain ⟨C_b, hC_b, hbkt⟩ := exists_gaussian_zero_double_sum_le
  refine ⟨18 * Real.sqrt Real.pi * C_b, by positivity, fun {Y a b T' S} hY ha hab hb hS w ↦ ?_⟩
  let m : ℂ → ℝ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ)
  let mc : ℂ → ℂ := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℂ)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  set u₁ : ℝ := Real.log a; set u₂ : ℝ := Real.log b; set u₀ : ℝ := (u₁ + u₂) / 2
  have hu₁₂ : u₁ ≤ u₂ := Real.log_le_log ha_pos hab
  have hu_diff : u₂ - u₁ ≤ 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.add_one_le_exp 1]
    exact ((Real.log_div hb_pos.ne' ha_pos.ne').symm.trans_le
      (Real.log_le_log (div_pos hb_pos ha_pos) ((div_le_iff₀ ha_pos).mpr (by linarith)))).trans
      ((Real.log_le_log (by norm_num) h4).trans_eq (Real.log_exp 2))
  have hu₀_le : u₀ ≤ Real.log (2 * Y) := by
    have hu₂_le := Real.log_le_log hb_pos hb; dsimp only [u₀]; linarith
  let E : ℝ → ℝ := fun u ↦ ‖∑ ρ ∈ S, mc ρ * w ρ * Complex.exp ((u : ℂ) * ρ)‖ ^ 2
  have hE_cont : Continuous E :=
    (continuous_finset_sum' S _ fun _ _ ↦ continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))).norm.pow 2
  have hcov : ∫ t in a..b, ‖∑ ρ ∈ S, mc ρ * w ρ * (t : ℂ) ^ ρ‖ ^ 2 ≤
    (2 * Y) * ∫ u in u₁..u₂, E u := by
    let g : ℝ → ℝ := fun t ↦ ‖∑ ρ ∈ S, mc ρ * w ρ * ((max t (Y / 2) : ℝ) : ℂ) ^ ρ‖ ^ 2
    have hg_cont : Continuous g :=
      (continuous_finset_sum' S _ fun _ _ ↦ continuous_const.mul
        (Continuous.cpow (Complex.continuous_ofReal.comp (continuous_id.max continuous_const))
          continuous_const (fun t ↦ Or.inl (by
            dsimp only [Function.comp_apply, id]; rw [Complex.ofReal_re]
            exact lt_of_lt_of_le (by positivity) (le_max_right t (Y / 2)))))).norm.pow 2
    have h := intervalIntegral.integral_comp_mul_deriv
      (f := Real.exp) (f' := Real.exp) (a := u₁) (b := u₂)
      (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn hg_cont
    dsimp only [u₁, u₂] at h; rw [Real.exp_log ha_pos, Real.exp_log hb_pos] at h
    have hcov_eq : ∫ t in a..b, ‖∑ ρ ∈ S, mc ρ * w ρ * (t : ℂ) ^ ρ‖ ^ 2 =
        ∫ u in u₁..u₂, E u * Real.exp u := by
      calc ∫ t in a..b, ‖∑ ρ ∈ S, mc ρ * w ρ * (t : ℂ) ^ ρ‖ ^ 2
          = ∫ t in a..b, g t := intervalIntegral.integral_congr fun t ht ↦ by
              rw [Set.uIcc_of_le hab] at ht; dsimp only [g]; rw [max_eq_left (ha.trans ht.1)]
        _ = ∫ u in u₁..u₂, (g ∘ Real.exp) u * Real.exp u := h.symm
        _ = ∫ u in u₁..u₂, E u * Real.exp u := intervalIntegral.integral_congr fun u hu ↦ by
              rw [Set.uIcc_of_le hu₁₂] at hu; dsimp only [g, E, Function.comp_apply]
              rw [max_eq_left (ha.trans ((Real.exp_log ha_pos).symm.trans_le
                (Real.exp_le_exp.mpr hu.1)))]
              refine congrArg (fun z : ℂ ↦ ‖z‖ ^ 2 * Real.exp u) (Finset.sum_congr rfl fun ρ _ ↦ ?_)
              rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'),
                ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]
    rw [hcov_eq, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hu₁₂
      ((hE_cont.mul Real.continuous_exp).intervalIntegrable u₁ u₂)
      ((hE_cont.const_mul (2 * Y)).intervalIntegrable u₁ u₂) fun u hu ↦ ?_
    rw [mul_comm (2 * Y)]
    exact mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr hu.2).trans ((Real.exp_log hb_pos).le.trans hb)) (sq_nonneg _)
  set M₀ : ℝ := ∑ ρ ∈ S, m ρ * ‖w ρ‖
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hG_int : Integrable (fun u : ℝ ↦ Real.exp (-(u - u₀) ^ 2) * E u) := by
    have hdom : Integrable (fun u : ℝ ↦ M₀ ^ 2 * Real.exp (2 * |u| - (u - u₀) ^ 2)) := by
      have hquad : ∀ u : ℝ, 2 * |u| - (u - u₀) ^ 2 ≤ 2 * |u₀| + 4 - (1 / 2 : ℝ) * (u - u₀) ^ 2 :=
        fun u ↦ by
        have habs : |u| ≤ |u - u₀| + |u₀| := by simpa using abs_add_le (u - u₀) u₀
        nlinarith [sq_nonneg (|u - u₀| - 2), sq_abs (u - u₀)]
      refine (((integrable_exp_neg_mul_sq
        (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right u₀).const_mul
        (M₀ ^ 2 * Real.exp (2 * |u₀| + 4))).mono' (by fun_prop)
          (Filter.Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _),
        mul_assoc (M₀ ^ 2), ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hquad u])) (sq_nonneg _)
    refine hdom.mono' ((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (-(u - u₀) ^ 2)).mul
      hE_cont.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
    have hsum_le : ∑ ρ ∈ S, m ρ * ‖w ρ‖ * Real.exp (ρ.re * u) ≤ M₀ * Real.exp |u| := by
      dsimp only [M₀]; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl (hS hρ)
      have hru : ρ.re * u ≤ |u| := by
        rcases le_or_gt 0 u with hu0 | huneg
        · rw [abs_of_nonneg hu0]; nlinarith
        · rw [abs_of_neg huneg]; nlinarith
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hru) (by positivity)
    have hE_u : E u ≤ M₀ ^ 2 * Real.exp (2 * |u|) := by
      have h1 : E u ≤ (∑ ρ ∈ S, m ρ * ‖w ρ‖ * Real.exp (ρ.re * u)) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
        rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp,
          show ((u : ℂ) * ρ).re = ρ.re * u by simp [mul_comm]])
      exact h1.trans ((pow_le_pow_left₀
        (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le 2).trans_eq
        (by rw [mul_pow, ← Real.exp_nat_mul]; simp))
    exact (mul_le_mul_of_nonneg_left hE_u (Real.exp_pos _).le).trans_eq
      (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
  have h1_le : ∫ u in u₁..u₂, E u ≤ 3 * ∫ u : ℝ, Real.exp (-(u - u₀) ^ 2) * E u := by
    rw [intervalIntegral.integral_of_le hu₁₂, ← MeasureTheory.integral_const_mul]
    have hmono := MeasureTheory.setIntegral_mono_on (hE_cont.integrableOn_Ioc (a := u₁) (b := u₂))
      (hG_int.const_mul 3).integrableOn measurableSet_Ioc fun u hu ↦ by
        have habs_u : |u - u₀| ≤ 1 := abs_le.mpr ⟨by dsimp only [u₀]; linarith [hu.1],
          by dsimp only [u₀]; linarith [hu.2]⟩
        have hsq_u : (u - u₀) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u - u₀)]
        have hexp3 : Real.exp ((u - u₀) ^ 2) ≤ 3 := by
          linarith [Real.exp_le_exp.mpr hsq_u, Real.exp_one_lt_d9]
        have hinv : (1 : ℝ) ≤ 3 * Real.exp (-(u - u₀) ^ 2) := by
          rw [show Real.exp (-(u - u₀) ^ 2) = 1 / Real.exp ((u - u₀) ^ 2) by
            rw [one_div, ← Real.exp_neg]]
          linarith [one_div_le_one_div_of_le (Real.exp_pos _) hexp3]
        nlinarith [show 0 ≤ E u by dsimp only [E]; exact sq_nonneg _]
    exact hmono.trans (MeasureTheory.setIntegral_le_integral (hG_int.const_mul 3)
      (Filter.Eventually.of_forall fun u ↦ by dsimp only [E]; positivity))
  have hshift : ∫ u : ℝ, Real.exp (-(u - u₀) ^ 2) * E u = ∫ v : ℝ, Real.exp (-v ^ 2) *
    E (v + u₀) := by
    simpa only [add_sub_cancel_right] using (MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ ↦ Real.exp (-(u - u₀) ^ 2) * E u) u₀).symm
  let term : ℂ → ℂ → ℝ → ℝ := fun ρ₁ ρ₂ v ↦
    Real.exp (-v ^ 2) * (mc ρ₁ * w ρ₁ * Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₁) *
      starRingEnd ℂ (mc ρ₂ * w ρ₂ * Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₂))).re
  have hexp_pt : ∀ v : ℝ, Real.exp (-v ^ 2) * E (v + u₀) = ∑ ρ₁ ∈ S, ∑ ρ₂ ∈ S, term ρ₁ ρ₂ v := by
    intro v; dsimp only [E, term]
    rw [norm_sq_eq_mul_conj_re, map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Complex.re_sum, Finset.mul_sum]
  have hterm_int : ∀ ρ₁ ρ₂ : ℂ, Integrable (term ρ₁ ρ₂) := fun ρ₁ ρ₂ ↦ by
    set s12 : ℝ := ρ₁.re + ρ₂.re
    set C12 : ℝ := m ρ₁ * ‖w ρ₁‖ * (m ρ₂ * ‖w ρ₂‖) * Real.exp (s12 * u₀ + s12 ^ 2 / 4)
    refine (((integrable_exp_neg_mul_sq zero_lt_one).comp_sub_right (s12 / 2)).const_mul
      C12).mono' (by dsimp only [term]; fun_prop) (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [term]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hre_le : |(mc ρ₁ * w ρ₁ * Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₁) *
        starRingEnd ℂ (mc ρ₂ * w ρ₂ * Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₂))).re| ≤
        m ρ₁ * ‖w ρ₁‖ * (m ρ₂ * ‖w ρ₂‖) * Real.exp (s12 * (v + u₀)) := by
      refine (Complex.abs_re_le_norm _).trans_eq ?_
      rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_exp, Complex.norm_exp,
        show (((v + u₀ : ℝ) : ℂ) * ρ₁).re = ρ₁.re * (v + u₀) by simp; ring,
        show (((v + u₀ : ℝ) : ℂ) * ρ₂).re = ρ₂.re * (v + u₀) by simp; ring]
      calc m ρ₁ * ‖w ρ₁‖ * Real.exp (ρ₁.re * (v + u₀)) *
              (m ρ₂ * ‖w ρ₂‖ * Real.exp (ρ₂.re * (v + u₀)))
          = m ρ₁ * ‖w ρ₁‖ * (m ρ₂ * ‖w ρ₂‖) *
              (Real.exp (ρ₁.re * (v + u₀)) * Real.exp (ρ₂.re * (v + u₀))) := by ring
        _ = m ρ₁ * ‖w ρ₁‖ * (m ρ₂ * ‖w ρ₂‖) * Real.exp (s12 * (v + u₀)) := by
            rw [← Real.exp_add]; congr 2; dsimp only [s12]; ring
    exact (mul_le_mul_of_nonneg_left hre_le (Real.exp_pos _).le).trans_eq (by
      dsimp only [C12]; rw [mul_left_comm, ← Real.exp_add, mul_assoc _ (Real.exp _), ← Real.exp_add]
      congr 2; ring)
  have hterm_bd : ∀ ρ₁ ∈ S, ∀ ρ₂ ∈ S, ∫ v : ℝ, term ρ₁ ρ₂ v ≤
      3 * Real.sqrt Real.pi * (m ρ₁ * m ρ₂ * (‖w ρ₁‖ * (2 * Y) ^ ρ₁.re) *
        (‖w ρ₂‖ * (2 * Y) ^ ρ₂.re) * Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4)) := by
    intro ρ₁ hρ₁ ρ₂ hρ₂
    obtain ⟨h1gt, h1lt⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl (hS hρ₁)
    obtain ⟨h2gt, h2lt⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl (hS hρ₂)
    set μ : ℝ := (ρ₁.re + ρ₂.re) / 2; set Δ : ℝ := ρ₁.im - ρ₂.im
    set z₀ : ℂ := mc ρ₁ * w ρ₁ * starRingEnd ℂ (mc ρ₂ * w ρ₂) *
      Complex.exp (((ρ₁.re + ρ₂.re) * u₀ : ℝ) : ℂ) * Complex.exp ((Δ * u₀ : ℝ) * Complex.I)
    have hterm_eq : ∀ v : ℝ, term ρ₁ ρ₂ v =
        (z₀ * ((Real.exp (μ ^ 2) : ℝ) : ℂ) *
          (((Real.exp (-(v - μ) ^ 2) : ℝ) : ℂ) * Complex.exp ((Δ * v : ℝ) * Complex.I))).re := by
      intro v; dsimp only [term]
      have hexp_prod : Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₁) *
          starRingEnd ℂ (Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₂)) =
          Complex.exp (((ρ₁.re + ρ₂.re) * u₀ : ℝ) : ℂ) * Complex.exp ((Δ * u₀ : ℝ) * Complex.I) *
            (((Real.exp (2 * μ * v) : ℝ) : ℂ) * Complex.exp ((Δ * v : ℝ) * Complex.I)) := by
        rw [← Complex.exp_conj, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add]; congr 1
        dsimp only [μ, Δ]
        simp only [map_mul, Complex.conj_ofReal]
        conv_lhs => rw [(Complex.re_add_im ρ₁).symm, (Complex.re_add_im ρ₂).symm]
        simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_add,
          Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
      have hmul : mc ρ₁ * w ρ₁ * Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₁) *
          starRingEnd ℂ (mc ρ₂ * w ρ₂ * Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₂)) =
          z₀ * (((Real.exp (2 * μ * v) : ℝ) : ℂ) * Complex.exp ((Δ * v : ℝ) * Complex.I)) := by
        simp only [map_mul]
        calc mc ρ₁ * w ρ₁ * Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₁) *
                (starRingEnd ℂ (mc ρ₂) * starRingEnd ℂ (w ρ₂) *
                  starRingEnd ℂ (Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₂)))
            = mc ρ₁ * w ρ₁ * (starRingEnd ℂ (mc ρ₂) * starRingEnd ℂ (w ρ₂)) *
                (Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₁) *
                  starRingEnd ℂ (Complex.exp (((v + u₀ : ℝ) : ℂ) * ρ₂))) := by ring
          _ = _ := by rw [hexp_prod]; dsimp only [z₀]; simp only [map_mul]; ring
      rw [hmul, ← Complex.re_ofReal_mul]
      congr 1
      have hsq' : Real.exp (-v ^ 2) * Real.exp (2 * μ * v) =
          Real.exp (μ ^ 2) * Real.exp (-(v - μ) ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      calc ((Real.exp (-v ^ 2) : ℝ) : ℂ) *
              (z₀ * (((Real.exp (2 * μ * v) : ℝ) : ℂ) * Complex.exp ((Δ * v : ℝ) * Complex.I)))
          = z₀ * ((((Real.exp (-v ^ 2) * Real.exp (2 * μ * v) : ℝ) : ℂ)) *
              Complex.exp ((Δ * v : ℝ) * Complex.I)) := by push_cast; ring
        _ = _ := by rw [hsq']; push_cast; ring
    simp_rw [hterm_eq]
    let g₀ : ℝ → ℂ := fun w ↦ ((Real.exp (-w ^ 2) : ℝ) : ℂ) * Complex.exp ((Δ * w : ℝ) * Complex.I)
    have hg₀_int : Integrable g₀ :=
      (integrable_exp_neg_mul_sq zero_lt_one).mono' (by dsimp only [g₀]; fun_prop)
        (Filter.Eventually.of_forall fun w ↦ by
          dsimp only [g₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one,
            show -1 * w ^ 2 = -w ^ 2 by ring])
    have hg₀_val : ∫ w : ℝ, g₀ w = ((Real.sqrt Real.pi * Real.exp (-Δ ^ 2 / 4) : ℝ) : ℂ) := by
      have hre : (∫ w : ℝ, g₀ w).re = Real.sqrt Real.pi * Real.exp (-Δ ^ 2 / 4) := by
        change (Complex.reCLM (∫ w : ℝ, g₀ w)) = _
        rw [← Complex.reCLM.integral_comp_comm hg₀_int]
        have h1 : (fun w : ℝ ↦ Complex.reCLM (g₀ w)) =
            fun w : ℝ ↦ Real.exp (-1 * w ^ 2) * Real.cos (Δ * w) := funext fun w ↦ by
          dsimp only [g₀, Complex.reCLM_apply]
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]; ring_nf
        rw [h1, integral_exp_neg_mul_sq_mul_cos zero_lt_one, div_one, mul_one]
      have him : (∫ w : ℝ, g₀ w).im = 0 := by
        change (Complex.imCLM (∫ w : ℝ, g₀ w)) = 0
        rw [← Complex.imCLM.integral_comp_comm hg₀_int]
        have h1 : (fun w : ℝ ↦ Complex.imCLM (g₀ w)) =
            fun w : ℝ ↦ Real.exp (-w ^ 2) * Real.sin (Δ * w) := funext fun w ↦ by
          dsimp only [g₀, Complex.imCLM_apply]
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
        rw [h1]
        have hodd := MeasureTheory.integral_neg_eq_self
          (fun w : ℝ ↦ Real.exp (-w ^ 2) * Real.sin (Δ * w)) volume
        have hneg : (fun w : ℝ ↦ Real.exp (-(-w) ^ 2) * Real.sin (Δ * -w)) =
            fun w : ℝ ↦ -(Real.exp (-w ^ 2) * Real.sin (Δ * w)) := funext fun w ↦ by
          rw [neg_sq, show Δ * -w = -(Δ * w) by ring, Real.sin_neg]; ring
        rw [hneg, integral_neg] at hodd; linarith
      exact Complex.ext (hre.trans (Complex.ofReal_re _).symm)
        (him.trans (Complex.ofReal_im _).symm)
    have hshift_c : ∫ v : ℝ,
        (z₀ * ((Real.exp (μ ^ 2) : ℝ) : ℂ) *
          (((Real.exp (-(v - μ) ^ 2) : ℝ) : ℂ) * Complex.exp ((Δ * v : ℝ) * Complex.I))).re =
        (z₀ * ((Real.exp (μ ^ 2) : ℝ) : ℂ) * Complex.exp ((Δ * μ : ℝ) * Complex.I) *
          ((Real.sqrt Real.pi * Real.exp (-Δ ^ 2 / 4) : ℝ) : ℂ)).re := by
      have hcongr : (fun v : ℝ ↦
          z₀ * ((Real.exp (μ ^ 2) : ℝ) : ℂ) *
            (((Real.exp (-(v - μ) ^ 2) : ℝ) : ℂ) * Complex.exp ((Δ * v : ℝ) * Complex.I))) =
          fun v : ℝ ↦ (z₀ * ((Real.exp (μ ^ 2) : ℝ) : ℂ) * Complex.exp ((Δ * μ : ℝ) * Complex.I)) *
            g₀ (v - μ) := funext fun v ↦ by
        dsimp only [g₀]
        have hadd : Complex.exp ((Δ * v : ℝ) * Complex.I) =
            Complex.exp ((Δ * μ : ℝ) * Complex.I) * Complex.exp ((Δ * (v - μ) : ℝ) * Complex.I) :=
              by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hadd]; ring
      simp_rw [congr_fun hcongr]
      have hcomm := Complex.reCLM.integral_comp_comm
        ((hg₀_int.comp_sub_right μ).const_mul
          (z₀ * ((Real.exp (μ ^ 2) : ℝ) : ℂ) * Complex.exp ((Δ * μ : ℝ) * Complex.I)))
      simp only [Complex.reCLM_apply] at hcomm
      rw [hcomm, integral_const_mul, MeasureTheory.integral_sub_right_eq_self g₀ μ, hg₀_val]
    rw [hshift_c]
    have hexp_μ : Real.exp (μ ^ 2) ≤ 3 := by
      have hμ2 : μ ^ 2 ≤ 1 := by dsimp only [μ]; nlinarith
      linarith [Real.exp_le_exp.mpr hμ2, Real.exp_one_lt_d9]
    have hz₀_norm : ‖z₀‖ ≤ m ρ₁ * m ρ₂ * (‖w ρ₁‖ * (2 * Y) ^ ρ₁.re) *
      (‖w ρ₂‖ * (2 * Y) ^ ρ₂.re) := by
      dsimp only [z₀, mc, m]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_natCast, Complex.norm_exp, Complex.ofReal_re,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      have hexp_u₀ : Real.exp ((ρ₁.re + ρ₂.re) * u₀) ≤ (2 * Y) ^ ρ₁.re * (2 * Y) ^ ρ₂.re := by
        rw [← Real.rpow_add (by positivity), Real.rpow_def_of_pos (by positivity)]
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hexp_u₀ (by positivity)).trans_eq (by ring)
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖z₀‖ * Real.exp (μ ^ 2) * (Real.sqrt Real.pi * Real.exp (-Δ ^ 2 / 4))
        ≤ ‖z₀‖ * 3 * (Real.sqrt Real.pi * Real.exp (-Δ ^ 2 / 4)) := by gcongr
      _ ≤ (m ρ₁ * m ρ₂ * (‖w ρ₁‖ * (2 * Y) ^ ρ₁.re) * (‖w ρ₂‖ * (2 * Y) ^ ρ₂.re)) * 3 *
            (Real.sqrt Real.pi * Real.exp (-Δ ^ 2 / 4)) := by gcongr
      _ = _ := by dsimp only [Δ]; ring
  have hgauss_core : ∫ u : ℝ, Real.exp (-(u - u₀) ^ 2) * E u ≤
      3 * Real.sqrt Real.pi * C_b * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) *
        Real.log (|ρ.im| + 4) := by
    rw [hshift]; simp_rw [hexp_pt]
    rw [integral_finset_sum' _ _ fun ρ₁ _ ↦ integrable_finset_sum' _ _ fun ρ₂ _ ↦ hterm_int ρ₁ ρ₂]
    simp_rw [integral_finset_sum' _ _ fun _ _ ↦ hterm_int _ _]
    have hb_sum : ∑ ρ₁ ∈ S, ∑ ρ₂ ∈ S,
          m ρ₁ * m ρ₂ * (‖w ρ₁‖ * (2 * Y) ^ ρ₁.re) * (‖w ρ₂‖ * (2 * Y) ^ ρ₂.re) *
            Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4) ≤
        C_b * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4) := by
      refine (hbkt hS (fun _ _ ↦ by positivity)).trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast ((2 * Y) ^ ρ.re) 2, ← Real.rpow_mul (by positivity)]
      have hpow2 : (2 * Y) ^ (ρ.re * ((2 : ℕ) : ℝ)) = (2 * Y) ^ (2 * ρ.re) := by
        congr 1
        push_cast; ring
      rw [hpow2]; ring
    calc ∑ ρ₁ ∈ S, ∑ ρ₂ ∈ S, ∫ v : ℝ, term ρ₁ ρ₂ v
        ≤ ∑ ρ₁ ∈ S, ∑ ρ₂ ∈ S, 3 * Real.sqrt Real.pi *
            (m ρ₁ * m ρ₂ * (‖w ρ₁‖ * (2 * Y) ^ ρ₁.re) * (‖w ρ₂‖ * (2 * Y) ^ ρ₂.re) *
              Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4)) :=
          Finset.sum_le_sum fun ρ₁ _ ↦ Finset.sum_le_sum fun ρ₂ hρ₂ ↦ hterm_bd ρ₁ ‹_› ρ₂ hρ₂
      _ = 3 * Real.sqrt Real.pi * ∑ ρ₁ ∈ S, ∑ ρ₂ ∈ S,
            m ρ₁ * m ρ₂ * (‖w ρ₁‖ * (2 * Y) ^ ρ₁.re) * (‖w ρ₂‖ * (2 * Y) ^ ρ₂.re) *
              Real.exp (-(ρ₁.im - ρ₂.im) ^ 2 / 4) := by simp_rw [← Finset.mul_sum]
      _ ≤ 3 * Real.sqrt Real.pi *
            (C_b * ∑ ρ ∈ S, m ρ * ‖w ρ‖ ^ 2 * (2 * Y) ^ (2 * ρ.re) * Real.log (|ρ.im| + 4)) :=
          mul_le_mul_of_nonneg_left hb_sum (by positivity)
      _ = _ := by ring
  refine hcov.trans ((mul_le_mul_of_nonneg_left (a := 2 * Y)
    (h1_le.trans (mul_le_mul_of_nonneg_left hgauss_core (by norm_num)))
    (mul_nonneg zero_le_two hY.le)).trans_eq (by ring))

/-! ### 4. Dirichlet kernel bound (`\label{I_0'}`) -/

/-- Pointwise Dirichlet kernel bound `‖I(X, α)‖ ≤ min(X, 1 / (2 |α|))` for `X ≥ 1` and
`0 < |α| ≤ 1 / 2`. -/
theorem norm_dirichletKernel_le {X α : ℝ} (hX : 1 ≤ X)
    (hα : α ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (hα0 : α ≠ 0) :
    ‖dirichletKernel X α‖ ≤ min X (1 / (2 * |α|)) := by
  have hX0 : 0 ≤ X := by linarith
  have habs_le : |α| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hα.1], hα.2⟩
  have habs_pos : 0 < |α| := abs_pos.mpr hα0
  refine le_min ?_ ?_
  · rw [dirichletKernel_def]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, addChar ((n : ℝ) * α)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖addChar ((n : ℝ) * α)‖ := norm_sum_le _ _
      _ = (⌊X⌋₊ : ℝ) := by simp [Finset.sum_const]
      _ ≤ X := Nat.floor_le hX0
  · have htele : (1 - addChar α) * dirichletKernel X α =
        addChar α - addChar (((⌊X⌋₊ + 1 : ℕ) : ℝ) * α) := by
      rw [dirichletKernel_def, sub_mul, one_mul, Finset.mul_sum]
      have hshift : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, addChar α * addChar ((n : ℝ) * α) =
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, addChar (((n + 1 : ℕ) : ℝ) * α) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [← addChar_add]; congr 1; push_cast; ring
      rw [hshift]
      induction ⌊X⌋₊ with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
        push_cast at ih ⊢; linear_combination ih
    have hnorm_prod : ‖1 - addChar α‖ * ‖dirichletKernel X α‖ ≤ 2 := by
      rw [← norm_mul, htele]
      calc ‖addChar α - addChar (((⌊X⌋₊ + 1 : ℕ) : ℝ) * α)‖
          ≤ ‖addChar α‖ + ‖addChar (((⌊X⌋₊ + 1 : ℕ) : ℝ) * α)‖ := norm_sub_le _ _
        _ = 2 := by simp only [norm_addChar]; norm_num
    have hsin_ge : 4 * |α| ≤ ‖1 - addChar α‖ := by
      rw [norm_one_sub_addChar]
      have hθ_le : Real.pi * |α| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have hsin_abs : |Real.sin (Real.pi * α)| = Real.sin (Real.pi * |α|) := by
        rcases le_or_gt 0 α with hpos | hneg
        · rw [abs_of_nonneg hpos] at hθ_le ⊢
          exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by linarith [Real.pi_pos]))
        · rw [abs_of_neg hneg] at hθ_le ⊢
          rw [show Real.pi * -α = -(Real.pi * α) by ring, Real.sin_neg]
          exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
            (by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
      rw [hsin_abs]
      have h1 := Real.mul_le_sin (by positivity) hθ_le
      have h2 : 2 * |α| ≤ Real.sin (Real.pi * |α|) := by
        rwa [show 2 / Real.pi * (Real.pi * |α|) = 2 * |α| by field_simp [Real.pi_ne_zero]] at h1
      linarith
    have h4_le : (4 * |α|) * ‖dirichletKernel X α‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right hsin_ge (norm_nonneg _)).trans hnorm_prod
    rw [le_div_iff₀ (by positivity)]; linarith

lemma stronglyMeasurable_expSumCentered_on (X : ℝ) :
    StronglyMeasurable fun p : ℝ × ℝ ↦
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
        if (n : ℝ) ≤ p.2 then (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * p.1) else 0 := by
  refine (Finset.measurable_sum _ fun _ _ ↦ Measurable.ite
    (measurableSet_le measurable_const measurable_snd)
    (measurable_const.mul (by simp_rw [addChar_def]; fun_prop)) measurable_const).stronglyMeasurable

lemma expSumCentered_eq_sum_ite {α x X : ℝ} (hx : x ≤ 2 * X) :
    expSumCentered α x = ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊,
      if (n : ℝ) ≤ x then (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α) else 0 := by
  rw [expSumCentered_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hn1, hnx⟩
    have hx0 : 0 ≤ x := by
      by_contra hlt; push Not at hlt
      rw [Nat.floor_of_nonpos hlt.le] at hnx; omega
    exact ⟨⟨hn1, hnx.trans (Nat.floor_mono hx)⟩, (Nat.le_floor_iff hx0).mp hnx⟩
  · rintro ⟨⟨hn1, _⟩, hnx⟩
    by_cases hx0 : 0 ≤ x
    · exact ⟨hn1, (Nat.le_floor_iff hx0).mpr hnx⟩
    · exfalso; have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith

lemma norm_expSumCentered_le_sum_abs {α x X : ℝ} (hx : x ≤ 2 * X) :
    ‖expSumCentered α x‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, |vonMangoldtCentered n| := by
  rw [expSumCentered_def]
  calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α)‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(vonMangoldtCentered n : ℂ) * addChar ((n : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |vonMangoldtCentered n| := by
        simp [norm_addChar, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, |vonMangoldtCentered n| :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hx)) fun _ _ _ ↦ abs_nonneg _

end Papers.arxiv_2409_13368
