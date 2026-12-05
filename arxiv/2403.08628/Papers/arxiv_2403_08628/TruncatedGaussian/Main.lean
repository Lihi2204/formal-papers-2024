module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Barreto, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for truncated Gaussian and exponential random
   variables", arXiv:2403.08628, https://arxiv.org/abs/2403.08628. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08628.TruncatedGaussian.Concavity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Truncated Gaussian Optimal Sub-Gaussian Variance Proxy: Main Theorems

Completes the truncated Gaussian sub-Gaussian variance proxy analysis of Section 2
(`arXiv:2403.08628`) under standard Lean axioms, combining the log-MGF difference calculus,
strict convexity/concavity of `gaussh`, finite asymmetric and symmetric cases, and endpoint
standardization to establish the closed-form optimal variance proxy and strict sub-Gaussianity
characterization for all standard and general interval-truncated Gaussian laws.

## Main declarations

- `Papers.arxiv_2403_08628.gaussDiff`, `Papers.arxiv_2403_08628.gaussHDiff`,
  `Papers.arxiv_2403_08628.hasDerivAt_gaussDiff`,
  `Papers.arxiv_2403_08628.hasDerivAt_gaussHDiff`,
  `Papers.arxiv_2403_08628.strictMonoOn_Iic_deriv_gaussHDiff`,
  `Papers.arxiv_2403_08628.strictAntiOn_Ici_deriv_gaussHDiff`: difference functions
  `f_{α, β; w}` and `h_{α, β; w}` and unimodality of `h'_{α, β; w}`.
- `Papers.arxiv_2403_08628.gausshDeriv_zero_eq_variance_sub_one`,
  `Papers.arxiv_2403_08628.variance_truncatedNormal_finite_pos`: exact variance identity at `0`
  and strict positivity of truncated Gaussian variance.
- `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormal_finite`,
  `Papers.arxiv_2403_08628.isStrictlySubgaussian_truncatedNormal_finite_iff`: optimal variance
  proxy and symmetry characterization on finite intervals `(α, β)`.
- `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormal_standard`,
  `Papers.arxiv_2403_08628.isStrictlySubgaussian_truncatedNormal_standard_iff`,
  `Papers.arxiv_2403_08628.isStrictlySubgaussian_truncatedNormal_standard_iff_explicit`:
  complete standard truncated Gaussian theorem over `EReal`.
- `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormal_nonstandard`,
  `Papers.arxiv_2403_08628.optimalVarianceProxy_truncatedNormal_nonstandard_eq`,
  `Papers.arxiv_2403_08628.isStrictlySubgaussian_truncatedNormal_nonstandard_iff`,
  `Papers.arxiv_2403_08628.optimalVarianceProxy_of_hasLaw_truncatedNormal`,
  `Papers.arxiv_2403_08628.isStrictlySubgaussian_of_hasLaw_truncatedNormal`:
  complete non-standard truncated Gaussian theorem for `N(μ, v)` and arbitrary random variables
  with truncated Gaussian law.

## Source correspondence

Corresponds to Section 2 of Barreto–Marchal–Arbel (`arXiv:2403.08628`):
- Proof of finite asymmetric and symmetric cases: `gaussDiff`, `gaussHDiff`,
  `optimalVarianceProxy_truncatedNormal_finite_of_add_ne_zero`,
  `optimalVarianceProxy_truncatedNormal_finite_symm`.
- Theorem `\label{thm:main_trunc_normal_standard}`:
  `optimalVarianceProxy_truncatedNormal_standard`,
  `isStrictlySubgaussian_truncatedNormal_standard_iff`,
  `isStrictlySubgaussian_truncatedNormal_standard_iff_explicit`.
- Theorem `\label{thm:main_trunc_normal_non_standard}`:
  `optimalVarianceProxy_truncatedNormal_nonstandard`,
  `optimalVarianceProxy_truncatedNormal_nonstandard_eq`,
  `isStrictlySubgaussian_truncatedNormal_nonstandard_iff`,
  `optimalVarianceProxy_of_hasLaw_truncatedNormal`,
  `isStrictlySubgaussian_of_hasLaw_truncatedNormal`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2403_08628

/-! ### 1. Difference Functions `gaussDiff` and `gaussHDiff` -/

section DifferenceFunctions

/-- Difference `f_{α, β; w}(θ) = f_{α, β}(θ) - p_{α, β; w}(θ)` between the log-ratio function
and the comparison parabola. -/
noncomputable def gaussDiff (α β w θ : ℝ) : ℝ :=
  gaussf α β θ - gaussP α β w θ

/-- Definitional unfolding of `gaussDiff`. -/
theorem gaussDiff_def (α β w θ : ℝ) :
    gaussDiff α β w θ = gaussf α β θ - gaussP α β w θ :=
  rfl

/-- Derivative `h_{α, β; w}(θ) = h_{α, β}(θ) - (2 w θ + c_{α, β})` of `gaussDiff α β w`. -/
noncomputable def gaussHDiff (α β w θ : ℝ) : ℝ :=
  gaussh α β θ - (2 * w * θ + gaussC α β)

/-- Definitional unfolding of `gaussHDiff`. -/
theorem gaussHDiff_def (α β w θ : ℝ) :
    gaussHDiff α β w θ = gaussh α β θ - (2 * w * θ + gaussC α β) :=
  rfl

/-- Vanishing of `gaussDiff α β w` at `0` when `α < β`. -/
@[simp]
theorem gaussDiff_zero {α β : ℝ} (hαβ : α < β) (w : ℝ) : gaussDiff α β w 0 = 0 := by
  simp [gaussDiff_def, gaussf_zero hαβ]

/-- Vanishing of `gaussHDiff α β w` at `0`. -/
@[simp]
theorem gaussHDiff_zero (α β w : ℝ) : gaussHDiff α β w 0 = 0 := by
  simp [gaussHDiff_def]

/-- Derivative of `gaussDiff α β w` with respect to `θ`. -/
theorem hasDerivAt_gaussDiff {α β : ℝ} (hαβ : α < β) (w θ : ℝ) :
    HasDerivAt (gaussDiff α β w) (gaussHDiff α β w θ) θ := by
  rw [funext (gaussDiff_def α β w), gaussHDiff_def]
  exact (hasDerivAt_gaussf hαβ θ).sub (hasDerivAt_gaussP α β w θ)

/-- Derivative of `gaussHDiff α β w` with respect to `θ`. -/
theorem hasDerivAt_gaussHDiff {α β : ℝ} (hαβ : α < β) (w θ : ℝ) :
    HasDerivAt (gaussHDiff α β w) (gausshDeriv α β θ - 2 * w) θ := by
  rw [funext (gaussHDiff_def α β w)]
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * w * t + gaussC α β) (2 * w) θ := by
    simpa using ((hasDerivAt_id' θ).const_mul (2 * w)).add_const (gaussC α β)
  exact (hasDerivAt_gaussh hαβ θ).sub hlin

/-- Pointwise derivative formula for `gaussHDiff α β w`. -/
@[simp]
theorem deriv_gaussHDiff {α β : ℝ} (hαβ : α < β) (w θ : ℝ) :
    deriv (gaussHDiff α β w) θ = gausshDeriv α β θ - 2 * w :=
  (hasDerivAt_gaussHDiff hαβ w θ).deriv

private lemma differentiable_gausshDeriv {α β : ℝ} (hαβ : α < β) :
    Differentiable ℝ (gausshDeriv α β) := by
  have hpdf : ∀ c : ℝ, Differentiable ℝ (fun t : ℝ ↦ (c - t) * gaussianPDFReal 0 1 (c - t)) := by
    intro c t
    have h1 : DifferentiableAt ℝ (fun u : ℝ ↦ c - u) t := by fun_prop
    have h2 : DifferentiableAt ℝ (gaussianPDFReal 0 1) (c - t) :=
      (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (c - t)).differentiableAt
    exact h1.mul (h2.comp t h1)
  have hF : Differentiable ℝ (gaussF α β) := fun t ↦ (hasDerivAt_gaussF α β t).differentiableAt
  have hh : Differentiable ℝ (gaussh α β) := fun t ↦ (hasDerivAt_gaussh hαβ t).differentiableAt
  rw [funext (gausshDeriv_def α β)]
  exact (((hpdf α).sub (hpdf β)).div hF (gaussF_ne_zero hαβ)).sub (hh.pow 2)

/-- Derivative of `deriv (gaussHDiff α β w)` with respect to `θ`. -/
theorem hasDerivAt_deriv_gaussHDiff {α β : ℝ} (hαβ : α < β) (w θ : ℝ) :
    HasDerivAt (deriv (gaussHDiff α β w)) (deriv^[2] (gaussh α β) θ) θ := by
  have hd : Differentiable ℝ (deriv (gaussh α β)) := by
    rw [funext (deriv_gaussh hαβ)]
    exact differentiable_gausshDeriv hαβ
  have heq : deriv (gaussHDiff α β w) = fun t : ℝ ↦ deriv (gaussh α β) t - 2 * w := by
    ext t
    rw [deriv_gaussHDiff hαβ, deriv_gaussh hαβ]
  rw [heq, Function.iterate_succ_apply' deriv 1, Function.iterate_one]
  exact (hd θ).hasDerivAt.sub_const (2 * w)

/-- Pointwise second derivative formula for `gaussHDiff α β w`. -/
theorem deriv_two_gaussHDiff_eq {α β : ℝ} (hαβ : α < β) (w θ : ℝ) :
    deriv^[2] (gaussHDiff α β w) θ = deriv^[2] (gaussh α β) θ := by
  rw [Function.iterate_succ_apply' deriv 1, Function.iterate_one,
    (hasDerivAt_deriv_gaussHDiff hαβ w θ).deriv]

/-- Strict monotonicity of `deriv (gaussHDiff α β w)` on `(-∞, θ₀]`. -/
theorem strictMonoOn_Iic_deriv_gaussHDiff {α β : ℝ} (hαβ : α < β) (w : ℝ) :
    StrictMonoOn (deriv (gaussHDiff α β w)) (Set.Iic (gaussTheta0 α β)) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic _) ?_ fun θ hθ ↦ ?_
  · exact (Differentiable.continuous fun t ↦
      (hasDerivAt_deriv_gaussHDiff hαβ w t).differentiableAt).continuousOn
  · rw [interior_Iic, Set.mem_Iio] at hθ
    rw [(hasDerivAt_deriv_gaussHDiff hαβ w θ).deriv]
    exact deriv_two_gaussh_lt_theta0_pos hαβ hθ

/-- Strict antitonicity of `deriv (gaussHDiff α β w)` on `[θ₀, +∞)`. -/
theorem strictAntiOn_Ici_deriv_gaussHDiff {α β : ℝ} (hαβ : α < β) (w : ℝ) :
    StrictAntiOn (deriv (gaussHDiff α β w)) (Set.Ici (gaussTheta0 α β)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ fun θ hθ ↦ ?_
  · exact (Differentiable.continuous fun t ↦
      (hasDerivAt_deriv_gaussHDiff hαβ w t).differentiableAt).continuousOn
  · rw [interior_Ici, Set.mem_Ioi] at hθ
    rw [(hasDerivAt_deriv_gaussHDiff hαβ w θ).deriv]
    exact deriv_two_gaussh_gt_theta0_neg hαβ hθ

end DifferenceFunctions

/-! ### 2. Variance Identity at `0` and Variance Positivity -/

section VarianceIdentity

/-- Identity relating `gausshDeriv α β 0` to the variance of `N(0, 1)` truncated to `(α, β)`. -/
theorem gausshDeriv_zero_eq_variance_sub_one {α β : ℝ} (hαβ : α < β) :
    gausshDeriv α β 0 =
      Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)] - 1 := by
  rw [TauCeti.Probability.variance_id_truncatedNormalMeasure_eq_cdf_zero_one one_ne_zero hαβ
    subset_rfl Set.Ioo_subset_Icc_self, gausshDeriv_def, gaussh_zero, gaussC_def, gaussF_zero]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, one_mul]
  ring

/-- The variance of a standard Gaussian truncated to a nonempty finite interval `(α, β)` is
strictly positive. -/
theorem variance_truncatedNormal_finite_pos {α β : ℝ} (hαβ : α < β) :
    0 < Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)] := by
  let μT := TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)
  have hprob : IsProbabilityMeasure μT :=
    TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt one_ne_zero
      (EReal.coe_lt_coe_iff.mpr hαβ) (by simp)
  refine lt_of_le_of_ne (variance_nonneg id μT) ?_
  intro hvar0
  have hae : ∀ᵐ x ∂μT, x = ∫ y, y ∂μT := by
    simpa [id_eq] using ae_eq_integral_of_variance_eq_zero
      (TauCeti.Probability.memLp_id_truncatedNormalMeasure 0 1 (Set.Ioo α β) 2) hvar0.symm
  set c : ℝ := ∫ y, y ∂μT
  set m : ℝ := (α + β) / 2
  have hdisj : c ∉ Set.Ioo α m ∨ c ∉ Set.Ioo m β := by
    by_contra! hmem
    linarith [hmem.1.2, hmem.2.1]
  have hsub_zero : ∀ a' b' : ℝ, a' < b' → Set.Ioo a' b' ⊆ Set.Ioo α β →
      c ∉ Set.Ioo a' b' → False := by
    intro a' b' ha'b' hsub hc
    have hnull : μT (Set.Ioo a' b') = 0 :=
      measure_mono_null (fun x hx ↦ show x ≠ c from fun hxc ↦ hc (hxc ▸ hx)) (ae_iff.mp hae)
    have hpos : 0 < μT (Set.Ioo a' b') := by
      have hm_ab : MeasurableSet (Set.Ioo α β) := isOpen_Ioo.measurableSet
      rw [show μT = ProbabilityTheory.cond (gaussianReal 0 1) (Set.Ioo α β) from
        TauCeti.Probability.truncatedNormalMeasure_def 0 1 (Set.Ioo α β),
        ProbabilityTheory.cond_apply hm_ab, Set.inter_eq_right.mpr hsub]
      refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) ?_
      simpa [EReal.preimage_coe_Ioo] using
        (TauCeti.Probability.gaussianReal_preimage_Ioo_pos 0 one_ne_zero
          (EReal.coe_lt_coe_iff.mpr ha'b')).ne'
    exact hpos.ne' hnull
  rcases hdisj with hc1 | hc2
  · exact hsub_zero α m (by dsimp [m]; linarith)
      (Set.Ioo_subset_Ioo_right (by dsimp [m]; linarith)) hc1
  · exact hsub_zero m β (by dsimp [m]; linarith)
      (Set.Ioo_subset_Ioo_left (by dsimp [m]; linarith)) hc2

end VarianceIdentity

/-! ### 3. Finite Asymmetric Case (`α < β`, `α + β ≠ 0`) -/

section FiniteAsymmetric

private lemma gaussDiff_le_zero_and_var_lt_of_theta0_pos {α β : ℝ} (hαβ : α < β)
    (hθ₀ : 0 < gaussTheta0 α β) :
    (∀ θ : ℝ, gaussDiff α β (-gaussC α β / (2 * gaussTheta0 α β)) θ ≤ 0) ∧
      Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)] <
        truncNormalStdOptVP (α : EReal) (β : EReal) := by
  set θ₀ : ℝ := gaussTheta0 α β
  set w_c : ℝ := -gaussC α β / (2 * θ₀)
  have hθ₀_ne : θ₀ ≠ 0 := hθ₀.ne'
  have hsum : α + β ≠ 0 := by
    intro h
    have h0 : θ₀ = 0 := by
      change gaussTheta0 α β = 0
      rw [gaussTheta0_def, h, zero_div]
    exact hθ₀_ne h0
  have hlin_θ₀ : 2 * w_c * θ₀ + gaussC α β = 0 := by
    dsimp [w_c]
    field_simp [hθ₀_ne]
    ring
  have hlin_two : 2 * w_c * (2 * θ₀) + gaussC α β = -gaussC α β := by
    dsimp [w_c]
    field_simp [hθ₀_ne]
    ring
  let H : ℝ → ℝ := gaussHDiff α β w_c
  let F : ℝ → ℝ := gaussDiff α β w_c
  have hH0 : H 0 = 0 := gaussHDiff_zero α β w_c
  have hHθ₀ : H θ₀ = 0 := by
    dsimp [H]
    rw [gaussHDiff_def, gaussh_theta0, hlin_θ₀, sub_zero]
  have hH2θ₀ : H (2 * θ₀) = 0 := by
    dsimp [H]
    rw [gaussHDiff_def, gaussh_two_theta0, hlin_two, sub_self]
  have hF0 : F 0 = 0 := gaussDiff_zero hαβ w_c
  have hF2θ₀ : F (2 * θ₀) = 0 := by
    dsimp [F]
    rw [gaussDiff_def, gaussf_two_theta0 hαβ, gaussP_def, zero_sub, neg_eq_zero]
    dsimp [w_c]
    field_simp [hθ₀_ne]
    ring
  have hH_cont : Continuous H :=
    Differentiable.continuous fun t ↦ (hasDerivAt_gaussHDiff hαβ w_c t).differentiableAt
  obtain ⟨θ₁, hθ₁, hderiv_θ₁⟩ := exists_deriv_eq_zero hθ₀ hH_cont.continuousOn (hH0.trans hHθ₀.symm)
  obtain ⟨θ₂, hθ₂, hderiv_θ₂⟩ :=
    exists_deriv_eq_zero (by linarith : θ₀ < 2 * θ₀) hH_cont.continuousOn (hHθ₀.trans hH2θ₀.symm)
  have hmono_L : StrictMonoOn (deriv H) (Set.Iic θ₀) := strictMonoOn_Iic_deriv_gaussHDiff hαβ w_c
  have hanti_R : StrictAntiOn (deriv H) (Set.Ici θ₀) := strictAntiOn_Ici_deriv_gaussHDiff hαβ w_c
  have hderiv_neg_L : ∀ θ < θ₁, deriv H θ < 0 := fun θ hθ ↦ by
    have hlt := hmono_L (hθ.le.trans hθ₁.2.le) hθ₁.2.le hθ
    rwa [hderiv_θ₁] at hlt
  have hderiv_pos_M : ∀ θ ∈ Set.Ioo θ₁ θ₂, 0 < deriv H θ := fun θ hθ ↦ by
    rcases lt_trichotomy θ θ₀ with hlt | rfl | hgt
    · have h := hmono_L hθ₁.2.le hlt.le hθ.1
      rwa [hderiv_θ₁] at h
    · have h := hmono_L hθ₁.2.le le_rfl hθ₁.2
      rwa [hderiv_θ₁] at h
    · have h := hanti_R hgt.le hθ₂.1.le hθ.2
      rwa [hderiv_θ₂] at h
  have hderiv_neg_R : ∀ θ > θ₂, deriv H θ < 0 := fun θ hθ ↦ by
    have hlt := hanti_R hθ₂.1.le (hθ₂.1.le.trans hθ.le) hθ
    rwa [hderiv_θ₂] at hlt
  have hH_anti_L : StrictAntiOn H (Set.Iic θ₁) :=
    strictAntiOn_of_deriv_neg (convex_Iic θ₁) hH_cont.continuousOn fun θ hθ ↦ by
      rw [interior_Iic, Set.mem_Iio] at hθ
      exact hderiv_neg_L θ hθ
  have hH_mono_M : StrictMonoOn H (Set.Icc θ₁ θ₂) :=
    strictMonoOn_of_deriv_pos (convex_Icc θ₁ θ₂) hH_cont.continuousOn fun θ hθ ↦ by
      rw [interior_Icc] at hθ
      exact hderiv_pos_M θ hθ
  have hH_anti_R : StrictAntiOn H (Set.Ici θ₂) :=
    strictAntiOn_of_deriv_neg (convex_Ici θ₂) hH_cont.continuousOn fun θ hθ ↦ by
      rw [interior_Ici, Set.mem_Ioi] at hθ
      exact hderiv_neg_R θ hθ
  have hH_nonneg_1 : ∀ θ ≤ (0 : ℝ), 0 ≤ H θ := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ with rfl | hlt
    · exact hH0.ge
    · have := hH_anti_L (hlt.le.trans hθ₁.1.le) hθ₁.1.le hlt
      linarith [hH0]
  have hH_nonpos_2 : ∀ θ ∈ Set.Icc (0 : ℝ) θ₀, H θ ≤ 0 := fun θ hθ ↦ by
    rcases le_or_gt θ θ₁ with h1 | h1
    · rcases eq_or_lt_of_le hθ.1 with rfl | h0
      · exact hH0.le
      · have := hH_anti_L hθ₁.1.le h1 h0
        linarith [hH0]
    · rcases eq_or_lt_of_le hθ.2 with rfl | h2
      · exact hHθ₀.le
      · have := hH_mono_M ⟨h1.le, hθ.2.trans hθ₂.1.le⟩ ⟨hθ₁.2.le, hθ₂.1.le⟩ h2
        linarith [hHθ₀]
  have hH_nonneg_3 : ∀ θ ∈ Set.Icc θ₀ (2 * θ₀), 0 ≤ H θ := fun θ hθ ↦ by
    rcases le_or_gt θ θ₂ with h2 | h2
    · rcases eq_or_lt_of_le hθ.1 with rfl | h1
      · exact hHθ₀.ge
      · have := hH_mono_M ⟨hθ₁.2.le, hθ₂.1.le⟩ ⟨hθ₁.2.le.trans h1.le, h2⟩ h1
        linarith [hHθ₀]
    · rcases eq_or_lt_of_le hθ.2 with rfl | h3
      · exact hH2θ₀.ge
      · have := hH_anti_R h2.le hθ₂.2.le h3
        linarith [hH2θ₀]
  have hH_nonpos_4 : ∀ θ ≥ 2 * θ₀, H θ ≤ 0 := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ with rfl | hgt
    · exact hH2θ₀.le
    · have := hH_anti_R hθ₂.2.le (hθ₂.2.le.trans hgt.le) hgt
      linarith [hH2θ₀]
  have hF_diff : Differentiable ℝ F := fun t ↦ (hasDerivAt_gaussDiff hαβ w_c t).differentiableAt
  have hF_cont : Continuous F := hF_diff.continuous
  have hF_mono_1 : MonotoneOn F (Set.Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0) hF_cont.continuousOn hF_diff.differentiableOn
      fun θ hθ ↦ by
        rw [interior_Iic, Set.mem_Iio] at hθ
        rw [(hasDerivAt_gaussDiff hαβ w_c θ).deriv]
        exact hH_nonneg_1 θ hθ.le
  have hF_anti_2 : AntitoneOn F (Set.Icc 0 θ₀) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 θ₀) hF_cont.continuousOn hF_diff.differentiableOn
      fun θ hθ ↦ by
        rw [interior_Icc] at hθ
        rw [(hasDerivAt_gaussDiff hαβ w_c θ).deriv]
        exact hH_nonpos_2 θ ⟨hθ.1.le, hθ.2.le⟩
  have hF_mono_3 : MonotoneOn F (Set.Icc θ₀ (2 * θ₀)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc θ₀ (2 * θ₀)) hF_cont.continuousOn
      hF_diff.differentiableOn fun θ hθ ↦ by
        rw [interior_Icc] at hθ
        rw [(hasDerivAt_gaussDiff hαβ w_c θ).deriv]
        exact hH_nonneg_3 θ ⟨hθ.1.le, hθ.2.le⟩
  have hF_anti_4 : AntitoneOn F (Set.Ici (2 * θ₀)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici (2 * θ₀)) hF_cont.continuousOn hF_diff.differentiableOn
      fun θ hθ ↦ by
        rw [interior_Ici, Set.mem_Ioi] at hθ
        rw [(hasDerivAt_gaussDiff hαβ w_c θ).deriv]
        exact hH_nonpos_4 θ hθ.le
  have hF_le : ∀ θ : ℝ, F θ ≤ 0 := fun θ ↦ by
    rcases le_or_gt θ 0 with h1 | h1
    · simpa [hF0] using hF_mono_1 h1 le_rfl h1
    · rcases le_or_gt θ θ₀ with h2 | h2
      · simpa [hF0] using hF_anti_2 ⟨le_rfl, hθ₀.le⟩ ⟨h1.le, h2⟩ h1.le
      · rcases le_or_gt θ (2 * θ₀) with h3 | h3
        · simpa [hF2θ₀] using hF_mono_3 ⟨h2.le, h3⟩ ⟨by linarith, le_rfl⟩ h3
        · simpa [hF2θ₀] using hF_anti_4 le_rfl h3.le h3.le
  have hvar_lt :
      Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)] <
        truncNormalStdOptVP (α : EReal) (β : EReal) := by
    have h0_neg : deriv H 0 < 0 := hderiv_neg_L 0 hθ₁.1
    change deriv (gaussHDiff α β w_c) 0 < 0 at h0_neg
    rw [deriv_gaussHDiff hαβ, gausshDeriv_zero_eq_variance_sub_one hαβ] at h0_neg
    rw [truncNormalStdOptVP_coe_eq_one_sub_gaussC_div hsum]
    have h2wc : 2 * w_c = -(gaussC α β / θ₀) := by
      dsimp [w_c]
      field_simp [hθ₀_ne]
    linarith
  exact ⟨hF_le, hvar_lt⟩

private theorem optimalVarianceProxy_truncatedNormal_finite_of_theta0_pos {α β : ℝ}
    (hαβ : α < β) (hθ₀ : 0 < gaussTheta0 α β) :
    optimalVarianceProxy id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)) =
      ENNReal.ofReal (truncNormalStdOptVP (α : EReal) (β : EReal)) := by
  let μT := TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)
  obtain ⟨hdiff_le, hvar_lt⟩ := gaussDiff_le_zero_and_var_lt_of_theta0_pos hαβ hθ₀
  have hopt_pos : 0 < truncNormalStdOptVP (α : EReal) (β : EReal) :=
    (variance_nonneg id μT).trans_lt hvar_lt
  let c₀ : ℝ≥0 := ⟨truncNormalStdOptVP (α : EReal) (β : EReal), hopt_pos.le⟩
  have hsum : α + β ≠ 0 := by
    intro h
    have h0 : gaussTheta0 α β = 0 := by rw [gaussTheta0_def, h, zero_div]
    exact hθ₀.ne' h0
  have hw_eq : ((c₀ : ℝ) - 1) / 2 = -gaussC α β / (2 * gaussTheta0 α β) := by
    change (truncNormalStdOptVP (α : EReal) (β : EReal) - 1) / 2 =
      -gaussC α β / (2 * gaussTheta0 α β)
    rw [truncNormalStdOptVP_coe_eq_one_sub_gaussC_div hsum]
    ring
  rw [ENNReal.ofReal_eq_coe_nnreal hopt_pos.le]
  refine optimalVarianceProxy_eq_of_isLeast (c₀ := c₀) ?_ ?_
  · simp only [id_eq]
    rw [hasSubgaussianMGF_truncatedNormal_finite_iff hαβ c₀, hw_eq]
    intro θ
    have h := hdiff_le θ
    rw [gaussDiff_def, gaussf_def, gaussP_def] at h
    rw [gaussf_def]
    linarith
  · intro c hc
    by_contra! hlt
    have hclt : (c : ℝ) < (c₀ : ℝ) := NNReal.coe_lt_coe.mpr hlt
    set w : ℝ := ((c : ℝ) - 1) / 2
    set w_c : ℝ := -gaussC α β / (2 * gaussTheta0 α β)
    have hw_lt : w < w_c := by
      dsimp [w]
      rw [← hw_eq]
      linarith
    simp only [id_eq] at hc
    have hbd := (hasSubgaussianMGF_truncatedNormal_finite_iff hαβ c).mp hc (2 * gaussTheta0 α β)
    rw [gaussf_two_theta0 hαβ] at hbd
    have hP_wc : w_c * (2 * gaussTheta0 α β) ^ 2 + gaussC α β * (2 * gaussTheta0 α β) = 0 := by
      dsimp [w_c]
      field_simp [hθ₀.ne']
      ring
    have hsq_pos : 0 < (2 * gaussTheta0 α β) ^ 2 := sq_pos_of_ne_zero (by linarith)
    have hP_lt : w * (2 * gaussTheta0 α β) ^ 2 + gaussC α β * (2 * gaussTheta0 α β) < 0 := by
      nlinarith
    dsimp only [w] at hP_lt
    linarith

/-- Optimal sub-Gaussian variance proxy of `N(0, 1)` truncated to a finite asymmetric interval
`(α, β)` with `α < β` and `α + β ≠ 0`. -/
theorem optimalVarianceProxy_truncatedNormal_finite_of_add_ne_zero {α β : ℝ} (hαβ : α < β)
    (hsum : α + β ≠ 0) :
    optimalVarianceProxy id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)) =
      ENNReal.ofReal (truncNormalStdOptVP (α : EReal) (β : EReal)) := by
  by_cases hθ₀ : 0 < gaussTheta0 α β
  · exact optimalVarianceProxy_truncatedNormal_finite_of_theta0_pos hαβ hθ₀
  · have hθ₀_neg : gaussTheta0 α β < 0 := by
      refine lt_of_le_of_ne (not_lt.mp hθ₀) ?_
      rw [gaussTheta0_def]
      exact div_ne_zero hsum two_ne_zero
    have hθ₀' : 0 < gaussTheta0 (-β) (-α) := by
      rw [gaussTheta0_def] at hθ₀_neg ⊢
      linarith
    have h := optimalVarianceProxy_truncatedNormal_finite_of_theta0_pos (neg_lt_neg hαβ) hθ₀'
    have hneg := optimalVarianceProxy_truncatedNormalMeasure_neg (α : EReal) (β : EReal)
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.preimage_coe_Ioo, EReal.preimage_coe_Ioo] at hneg
    rw [← hneg, h, EReal.coe_neg, EReal.coe_neg, truncNormalStdOptVP_neg]

/-- In the finite asymmetric case (`α < β`, `α + β ≠ 0`), the truncated standard Gaussian variance
is strictly smaller than the optimal variance proxy `truncNormalStdOptVP α β`. -/
theorem variance_lt_truncNormalStdOptVP_of_add_ne_zero {α β : ℝ} (hαβ : α < β)
    (hsum : α + β ≠ 0) :
    Var[id; TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)] <
      truncNormalStdOptVP (α : EReal) (β : EReal) := by
  by_cases hθ₀ : 0 < gaussTheta0 α β
  · exact (gaussDiff_le_zero_and_var_lt_of_theta0_pos hαβ hθ₀).2
  · have hθ₀_neg : gaussTheta0 α β < 0 := by
      refine lt_of_le_of_ne (not_lt.mp hθ₀) ?_
      rw [gaussTheta0_def]
      exact div_ne_zero hsum two_ne_zero
    have hθ₀' : 0 < gaussTheta0 (-β) (-α) := by
      rw [gaussTheta0_def] at hθ₀_neg ⊢
      linarith
    have h := (gaussDiff_le_zero_and_var_lt_of_theta0_pos (neg_lt_neg hαβ) hθ₀').2
    have hvar := variance_truncatedNormalMeasure_neg (α : EReal) (β : EReal)
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.preimage_coe_Ioo, EReal.preimage_coe_Ioo] at hvar
    rw [hvar, EReal.coe_neg, EReal.coe_neg, truncNormalStdOptVP_neg] at h
    exact h

/-- A standard Gaussian truncated to a finite asymmetric interval `(α, β)` (`α < β`, `α + β ≠ 0`)
is never strictly sub-Gaussian. -/
theorem not_isStrictlySubgaussian_truncatedNormal_finite_of_add_ne_zero {α β : ℝ} (hαβ : α < β)
    (hsum : α + β ≠ 0) :
    ¬ IsStrictlySubgaussian id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)) := by
  intro hstrict
  have hEq := hstrict.eq
  rw [optimalVarianceProxy_truncatedNormal_finite_of_add_ne_zero hαβ hsum] at hEq
  have hlt := variance_lt_truncNormalStdOptVP_of_add_ne_zero hαβ hsum
  have hopt_nn : 0 ≤ truncNormalStdOptVP (α : EReal) (β : EReal) :=
    (variance_nonneg _ _).trans hlt.le
  exact hlt.ne' ((ENNReal.ofReal_eq_ofReal_iff hopt_nn (variance_nonneg _ _)).mp hEq)

end FiniteAsymmetric

/-! ### 4. Finite Symmetric Case (`α = -β`, `β > 0`) -/

section FiniteSymmetric

private lemma gaussDiff_le_zero_symm {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    gaussDiff (-β) β
      ((truncNormalStdOptVP ((-β : ℝ) : EReal) (β : EReal) - 1) / 2) θ ≤ 0 := by
  set v_c : ℝ := truncNormalStdOptVP ((-β : ℝ) : EReal) (β : EReal)
  set w_c : ℝ := (v_c - 1) / 2
  have hlt : -β < β := neg_lt_self hβ
  have hθ₀ : gaussTheta0 (-β) β = 0 := by
    rw [gaussTheta0_def]
    ring
  let H : ℝ → ℝ := gaussHDiff (-β) β w_c
  let F : ℝ → ℝ := gaussDiff (-β) β w_c
  have hH0 : H 0 = 0 := gaussHDiff_zero (-β) β w_c
  have hF0 : F 0 = 0 := gaussDiff_zero hlt w_c
  have hderiv0 : deriv H 0 = 0 := by
    dsimp [H]
    rw [deriv_gaussHDiff hlt, gausshDeriv_zero_eq_variance_sub_one hlt,
      variance_truncatedNormal_symm_eq_truncNormalStdOptVP hβ]
    change v_c - 1 - 2 * w_c = 0
    dsimp [w_c]
    ring
  have hmono_L : StrictMonoOn (deriv H) (Set.Iic 0) := by
    simpa [hθ₀] using strictMonoOn_Iic_deriv_gaussHDiff hlt w_c
  have hanti_R : StrictAntiOn (deriv H) (Set.Ici 0) := by
    simpa [hθ₀] using strictAntiOn_Ici_deriv_gaussHDiff hlt w_c
  have hderiv_nonpos : ∀ t : ℝ, deriv H t ≤ 0 := fun t ↦ by
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact ((hmono_L h.le le_rfl h).trans_eq hderiv0).le
    · exact hderiv0.le
    · exact ((hanti_R le_rfl h.le h).trans_eq hderiv0).le
  have hH_anti : Antitone H :=
    antitone_of_deriv_nonpos (fun t ↦ (hasDerivAt_gaussHDiff hlt w_c t).differentiableAt)
      hderiv_nonpos
  have hF_diff : Differentiable ℝ F := fun t ↦ (hasDerivAt_gaussDiff hlt w_c t).differentiableAt
  have hF_cont : Continuous F := hF_diff.continuous
  have hF_mono : MonotoneOn F (Set.Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0) hF_cont.continuousOn hF_diff.differentiableOn
      fun t ht ↦ by
        rw [interior_Iic, Set.mem_Iio] at ht
        rw [(hasDerivAt_gaussDiff hlt w_c t).deriv]
        exact hH0.symm.trans_le (hH_anti ht.le)
  have hF_anti : AntitoneOn F (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hF_cont.continuousOn hF_diff.differentiableOn
      fun t ht ↦ by
        rw [interior_Ici, Set.mem_Ioi] at ht
        rw [(hasDerivAt_gaussDiff hlt w_c t).deriv]
        exact (hH_anti ht.le).trans_eq hH0
  rcases le_or_gt θ 0 with hθ | hθ
  · simpa [hF0] using hF_mono hθ le_rfl hθ
  · simpa [hF0] using hF_anti le_rfl hθ.le hθ.le

/-- Optimal sub-Gaussian variance proxy of `N(0, 1)` truncated to a symmetric finite interval
`(-β, β)` (`β > 0`). -/
theorem optimalVarianceProxy_truncatedNormal_finite_symm {β : ℝ} (hβ : 0 < β) :
    optimalVarianceProxy id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo (-β) β)) =
      ENNReal.ofReal (truncNormalStdOptVP ((-β : ℝ) : EReal) (β : EReal)) := by
  let μT := TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo (-β) β)
  have hlt : -β < β := neg_lt_self hβ
  have hprob : IsProbabilityMeasure μT :=
    TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt one_ne_zero
      (EReal.coe_lt_coe_iff.mpr hlt) (by rw [EReal.preimage_coe_Ioo])
  set v_c : ℝ := truncNormalStdOptVP ((-β : ℝ) : EReal) (β : EReal)
  have hvar_eq : Var[id; μT] = v_c := variance_truncatedNormal_symm_eq_truncNormalStdOptVP hβ
  have hvc_nn : 0 ≤ v_c := hvar_eq ▸ variance_nonneg id μT
  let c₀ : ℝ≥0 := ⟨v_c, hvc_nn⟩
  have hsg : HasSubgaussianMGF (fun x ↦ x - ∫ y, y ∂μT) c₀ μT := by
    rw [hasSubgaussianMGF_truncatedNormal_finite_iff hlt c₀]
    intro θ
    have h := gaussDiff_le_zero_symm hβ θ
    rw [gaussDiff_def, gaussP_def] at h
    change gaussf (-β) β θ - (((c₀ : ℝ) - 1) / 2 * θ ^ 2 + gaussC (-β) β * θ) ≤ 0 at h
    linarith
  have hle : optimalVarianceProxy id μT ≤ ENNReal.ofReal v_c := by
    rw [ENNReal.ofReal_eq_coe_nnreal hvc_nn]
    exact hsg.optimalVarianceProxy_le
  have hge : ENNReal.ofReal v_c ≤ optimalVarianceProxy id μT := by
    rw [← hvar_eq]
    exact variance_le_optimalVarianceProxy
  exact le_antisymm hle hge

/-- A standard Gaussian truncated to a symmetric finite interval `(-β, β)` (`β > 0`) is strictly
sub-Gaussian. -/
theorem isStrictlySubgaussian_truncatedNormal_finite_symm {β : ℝ} (hβ : 0 < β) :
    IsStrictlySubgaussian id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo (-β) β)) := by
  rw [isStrictlySubgaussian_def, optimalVarianceProxy_truncatedNormal_finite_symm hβ,
    variance_truncatedNormal_symm_eq_truncNormalStdOptVP hβ]

end FiniteSymmetric

/-! ### 5. Main Theorems (Standard and Non-Standard Cases) -/

section MainTheorems

/-- Optimal sub-Gaussian variance proxy of a standard Gaussian truncated to any finite interval
`(α, β)` with `α < β`. -/
theorem optimalVarianceProxy_truncatedNormal_finite {α β : ℝ} (hαβ : α < β) :
    optimalVarianceProxy id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)) =
      ENNReal.ofReal (truncNormalStdOptVP (α : EReal) (β : EReal)) := by
  by_cases hsum : α + β = 0
  · have hα : α = -β := by linarith
    have hβ : 0 < β := by linarith
    subst hα
    exact optimalVarianceProxy_truncatedNormal_finite_symm hβ
  · exact optimalVarianceProxy_truncatedNormal_finite_of_add_ne_zero hαβ hsum

/-- A standard Gaussian truncated to a finite interval `(α, β)` (`α < β`) is strictly sub-Gaussian
if and only if the truncation interval is symmetric around `0` (`α + β = 0`). -/
theorem isStrictlySubgaussian_truncatedNormal_finite_iff {α β : ℝ} (hαβ : α < β) :
    IsStrictlySubgaussian id (TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo α β)) ↔
      α + β = 0 := by
  constructor
  · intro hstrict
    by_contra hsum
    exact not_isStrictlySubgaussian_truncatedNormal_finite_of_add_ne_zero hαβ hsum hstrict
  · intro hsum
    have hα : α = -β := by linarith
    have hβ : 0 < β := by linarith
    subst hα
    exact isStrictlySubgaussian_truncatedNormal_finite_symm hβ

/-- **Main standard truncated Gaussian theorem**: for any extended endpoints `α < β`, the optimal
sub-Gaussian variance proxy of `N(0, 1)` truncated to `(α, β)` equals
`ENNReal.ofReal (truncNormalStdOptVP α β)`. -/
theorem optimalVarianceProxy_truncatedNormal_standard {α β : EReal} (hab : α < β) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Real.toEReal ⁻¹' Set.Ioo α β)) =
      ENNReal.ofReal (truncNormalStdOptVP α β) := by
  induction α with
  | bot =>
    rw [optimalVarianceProxy_truncatedNormal_infinite 0 one_ne_zero hab (Or.inl rfl),
      truncNormalStdOptVP_bot_left, NNReal.coe_one, ENNReal.ofReal_one]
  | top => exact absurd hab not_top_lt
  | coe a =>
    induction β with
    | bot => exact absurd hab not_lt_bot
    | top =>
      rw [optimalVarianceProxy_truncatedNormal_infinite 0 one_ne_zero hab (Or.inr rfl),
        truncNormalStdOptVP_top_right, NNReal.coe_one, ENNReal.ofReal_one]
    | coe b =>
      rw [EReal.preimage_coe_Ioo]
      exact optimalVarianceProxy_truncatedNormal_finite (EReal.coe_lt_coe_iff.mp hab)

/-- **Strict sub-Gaussianity for standard truncated Gaussians**: for any extended endpoints `α < β`,
`N(0, 1)` truncated to `(α, β)` is strictly sub-Gaussian if and only if `α = -β`. -/
theorem isStrictlySubgaussian_truncatedNormal_standard_iff {α β : EReal} (hab : α < β) :
    IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Real.toEReal ⁻¹' Set.Ioo α β)) ↔
      α = -β := by
  induction α with
  | bot =>
    rw [isStrictlySubgaussian_truncatedNormal_infinite_iff 0 one_ne_zero hab (Or.inl rfl)]
    induction β with
    | bot => simp at hab
    | coe b => simp [← EReal.coe_neg]
    | top => simp
  | top => exact absurd hab not_top_lt
  | coe a =>
    induction β with
    | bot => exact absurd hab not_lt_bot
    | top =>
      rw [isStrictlySubgaussian_truncatedNormal_infinite_iff 0 one_ne_zero hab (Or.inr rfl)]
      simp
    | coe b =>
      rw [EReal.preimage_coe_Ioo,
        isStrictlySubgaussian_truncatedNormal_finite_iff (EReal.coe_lt_coe_iff.mp hab),
        ← EReal.coe_neg, EReal.coe_eq_coe_iff]
      constructor <;> intro h <;> linarith

/-- Explicit case-split form of strict sub-Gaussianity for a standard truncated Gaussian on `(α, β)`
with `α < β`: either `(α, β) = (⊥, ⊤)` or both endpoints are finite with `x + y = 0`. -/
theorem isStrictlySubgaussian_truncatedNormal_standard_iff_explicit {α β : EReal} (hab : α < β) :
    IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure 0 1 (Real.toEReal ⁻¹' Set.Ioo α β)) ↔
      (α = ⊥ ∧ β = ⊤) ∨ ∃ x y : ℝ, α = (x : EReal) ∧ β = (y : EReal) ∧ x + y = 0 := by
  rw [isStrictlySubgaussian_truncatedNormal_standard_iff hab]
  induction α with
  | bot =>
    induction β <;> simp [← EReal.coe_neg]
  | top => exact absurd hab not_top_lt
  | coe a =>
    induction β with
    | bot => exact absurd hab not_lt_bot
    | top => simp
    | coe b =>
      simp only [← EReal.coe_neg, EReal.coe_eq_coe_iff, EReal.coe_ne_bot, false_and,
        exists_and_left, false_or]
      constructor
      · intro h
        exact ⟨a, rfl, b, rfl, by linarith⟩
      · rintro ⟨x, hx, y, hy, hsum⟩
        have hxa : x = a := by simpa using hx.symm
        have hyb : y = b := by simpa using hy.symm
        linarith

/-- **Main non-standard truncated Gaussian theorem**: for any Gaussian `N(μ, v)` with `v ≠ 0`
truncated to an extended interval `(a, b)` (`a < b`), the optimal variance proxy equals
`ENNReal.ofReal (truncNormalOptVP μ v a b)`. -/
theorem optimalVarianceProxy_truncatedNormal_nonstandard (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : EReal} (hab : a < b) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) =
      ENNReal.ofReal (truncNormalOptVP μ v a b) := by
  rw [optimalVarianceProxy_truncatedNormalMeasure_eq μ hv a b,
    optimalVarianceProxy_truncatedNormal_standard (stdLower_lt_stdUpper hv hab),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg v), truncNormalOptVP_def]

/-- Expanded piecewise formula for the optimal variance proxy of `N(μ, v)` (`v ≠ 0`) truncated to
`(a, b)` with `a < b`. -/
theorem optimalVarianceProxy_truncatedNormal_nonstandard_eq (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : EReal} (hab : a < b) :
    optimalVarianceProxy id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) =
      ENNReal.ofReal (EReal.rec (v : ℝ) (fun x : ℝ ↦
        EReal.rec (v : ℝ) (fun y : ℝ ↦
          if x + y = 2 * μ then
            (v : ℝ) * (1 - 2 * (y - μ) / √(v : ℝ) *
              (gaussianPDFReal 0 1 ((y - μ) / √(v : ℝ)) /
                (2 * cdf (gaussianReal 0 1) ((y - μ) / √(v : ℝ)) - 1)))
          else
            (v : ℝ) * (1 - 2 * √(v : ℝ) / (y + x - 2 * μ) *
              ((gaussianPDFReal 0 1 ((x - μ) / √(v : ℝ)) -
                  gaussianPDFReal 0 1 ((y - μ) / √(v : ℝ))) /
                (cdf (gaussianReal 0 1) ((y - μ) / √(v : ℝ)) -
                  cdf (gaussianReal 0 1) ((x - μ) / √(v : ℝ))))))
          (v : ℝ) b) (v : ℝ) a) := by
  rw [optimalVarianceProxy_truncatedNormal_nonstandard μ hv hab,
    truncNormalOptVP_eq_nonstandard μ hv a b]

/-- Finite-interval specialization of the main non-standard truncated Gaussian theorem. -/
theorem optimalVarianceProxy_truncatedNormal_nonstandard_finite (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : ℝ} (hab : a < b) :
    optimalVarianceProxy id (TauCeti.Probability.truncatedNormalMeasure μ v (Set.Ioo a b)) =
      ENNReal.ofReal (truncNormalOptVP μ v (a : EReal) (b : EReal)) := by
  simpa [EReal.preimage_coe_Ioo] using
    optimalVarianceProxy_truncatedNormal_nonstandard μ hv (EReal.coe_lt_coe_iff.mpr hab)

/-- **Strict sub-Gaussianity for non-standard truncated Gaussians**: for `v ≠ 0` and `a < b`,
`N(μ, v)` truncated to `(a, b)` is strictly sub-Gaussian if and only if the truncation is
unbounded `(⊥, ⊤)` or finite and symmetric around `μ` (`a + b = 2 * μ`). -/
theorem isStrictlySubgaussian_truncatedNormal_nonstandard_iff (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    {a b : EReal} (hab : a < b) :
    IsStrictlySubgaussian id
        (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) ↔
      (a = ⊥ ∧ b = ⊤) ∨ ∃ x y : ℝ, a = (x : EReal) ∧ b = (y : EReal) ∧ x + y = 2 * μ := by
  have hσ : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  rw [isStrictlySubgaussian_truncatedNormalMeasure_iff μ hv a b,
    isStrictlySubgaussian_truncatedNormal_standard_iff (stdLower_lt_stdUpper hv hab)]
  induction a with
  | bot =>
    induction b with
    | bot => exact absurd hab not_lt_bot
    | coe y => simp [← EReal.coe_neg]
    | top => simp
  | top => exact absurd hab not_top_lt
  | coe x =>
    induction b with
    | bot => exact absurd hab not_lt_bot
    | top => simp
    | coe y =>
      simp only [stdLower_coe, stdUpper_coe, ← EReal.coe_neg, EReal.coe_eq_coe_iff,
        EReal.coe_ne_bot, false_and, exists_and_left, false_or]
      constructor
      · intro h
        refine ⟨x, rfl, y, rfl, ?_⟩
        rw [← neg_div, div_eq_div_iff hσ.ne' hσ.ne'] at h
        linarith [mul_right_cancel₀ hσ.ne' h]
      · rintro ⟨x', hx', y', hy', hsum⟩
        have hxx' : x = x' := by simpa using hx'
        have hyy' : y = y' := by simpa using hy'
        rw [hxx', hyy', ← neg_div]
        congr 1
        linarith

/-- Finite-interval strict sub-Gaussianity characterization for `N(μ, v)` (`v ≠ 0`, `a < b`):
strict sub-Gaussianity holds if and only if `a + b = 2 * μ`. -/
theorem isStrictlySubgaussian_truncatedNormal_nonstandard_finite_iff (μ : ℝ) {v : ℝ≥0}
    (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    IsStrictlySubgaussian id (TauCeti.Probability.truncatedNormalMeasure μ v (Set.Ioo a b)) ↔
      a + b = 2 * μ := by
  have h := isStrictlySubgaussian_truncatedNormal_nonstandard_iff μ hv
    (EReal.coe_lt_coe_iff.mpr hab)
  simp only [EReal.preimage_coe_Ioo, EReal.coe_ne_bot, false_and, exists_and_left,
    EReal.coe_eq_coe_iff, false_or] at h
  rw [h]
  constructor
  · rintro ⟨x, rfl, y, rfl, hsum⟩
    exact hsum
  · intro hsum
    exact ⟨a, rfl, b, rfl, hsum⟩

/-- Optimal sub-Gaussian variance proxy of any real random variable `X` having a truncated normal
law `N(μ, v)` on `(a, b)` with `v ≠ 0` and `a < b`. -/
theorem optimalVarianceProxy_of_hasLaw_truncatedNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : EReal} (hab : a < b)
    (hX : HasLaw X
      (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) P) :
    optimalVarianceProxy X P = ENNReal.ofReal (truncNormalOptVP μ v a b) := by
  rw [optimalVarianceProxy_of_hasLaw hX]
  exact optimalVarianceProxy_truncatedNormal_nonstandard μ hv hab

/-- Strict sub-Gaussianity characterization for any real random variable `X` having a truncated
normal law `N(μ, v)` on `(a, b)` with `v ≠ 0` and `a < b`. -/
theorem isStrictlySubgaussian_of_hasLaw_truncatedNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : EReal} (hab : a < b)
    (hX : HasLaw X
      (TauCeti.Probability.truncatedNormalMeasure μ v (Real.toEReal ⁻¹' Set.Ioo a b)) P) :
    IsStrictlySubgaussian X P ↔
      (a = ⊥ ∧ b = ⊤) ∨ ∃ x y : ℝ, a = (x : EReal) ∧ b = (y : EReal) ∧ x + y = 2 * μ := by
  rw [isStrictlySubgaussian_iff_of_hasLaw hX]
  exact isStrictlySubgaussian_truncatedNormal_nonstandard_iff μ hv hab

/-- Endpoint-invariant optimal variance proxy for any random variable `X` with law
`truncatedNormalMeasure μ v s`, where `s` lies between `Ioo a b` and `Icc a b` in `EReal`,
`v ≠ 0`, and `a < b`. -/
theorem optimalVarianceProxy_of_hasLaw_truncatedNormal_set {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : EReal} (hab : a < b)
    {s : Set ℝ} (hs₁ : Real.toEReal ⁻¹' Set.Ioo a b ⊆ s)
    (hs₂ : s ⊆ Real.toEReal ⁻¹' Set.Icc a b)
    (hX : HasLaw X (TauCeti.Probability.truncatedNormalMeasure μ v s) P) :
    optimalVarianceProxy X P = ENNReal.ofReal (truncNormalOptVP μ v a b) := by
  rw [truncatedNormalMeasure_eq_preimage_Ioo μ hv a b hs₁ hs₂] at hX
  exact optimalVarianceProxy_of_hasLaw_truncatedNormal hv hab hX

/-- Endpoint-invariant strict sub-Gaussianity characterization for any random variable `X` with
law `truncatedNormalMeasure μ v s`, where
`Real.toEReal ⁻¹' Set.Ioo a b ⊆ s ⊆ Real.toEReal ⁻¹' Set.Icc a b`, `v ≠ 0`, and `a < b`. -/
theorem isStrictlySubgaussian_of_hasLaw_truncatedNormal_set {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {a b : EReal} (hab : a < b)
    {s : Set ℝ} (hs₁ : Real.toEReal ⁻¹' Set.Ioo a b ⊆ s)
    (hs₂ : s ⊆ Real.toEReal ⁻¹' Set.Icc a b)
    (hX : HasLaw X (TauCeti.Probability.truncatedNormalMeasure μ v s) P) :
    IsStrictlySubgaussian X P ↔
      (a = ⊥ ∧ b = ⊤) ∨ ∃ x y : ℝ, a = (x : EReal) ∧ b = (y : EReal) ∧ x + y = 2 * μ := by
  rw [truncatedNormalMeasure_eq_preimage_Ioo μ hv a b hs₁ hs₂] at hX
  exact isStrictlySubgaussian_of_hasLaw_truncatedNormal hv hab hX

end MainTheorems

end Papers.arxiv_2403_08628
