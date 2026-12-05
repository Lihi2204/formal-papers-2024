module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/


public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2411_03145.FourierMoments

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Bochner.Fourier.Nonneg

/-!
# `L¹` Inverse Fourier Density Theorems and Signed Counterexample on `ℝⁿ`

Formalizes the `L¹` inverse Fourier density theory from Section 4 (`\label{sec:fullR}`, ll.
840–890) of Philipp J. di Dio, *"Absolutely Continuous
Representing Measures of Moment Sequences with an Emphasis on the Regularity of the Densities"*
(`arXiv:2411.03145v1`), proved under standard Lean axioms.

## Main declarations

* `representsMvMoments_and_isDeterminate_of_charFun_eq_entire`.
* `fourierDensity_bounded_continuous`, `fourierDensity_signed_represents`,
  `fourierDensity_determinate_of_nonneg`.
* `euclideanFinOneEquiv`, `measurePreserving_eval_zero_fin_one`, `finOneNatEquiv`,
  `isEntire_and_mvCharSeriesReal_fin_one_of_mod`, `integrable_inv_one_add_sq_fin_one`,
  `sincSqQuadSeq`, `fourierDensity_signed_moment_counterexample`.

## Source correspondence (`main.tex`)

Theorem 4.1 (`\label{thm:fourierDensity}`, ll. 863–890).

## Formalization notes

* Theorem 4.1(i) (ll. 872–876): `f` entire and `f ∈ L¹` do not imply `x^α g(x) ∈ L¹`
  (`fourierDensity_signed_moment_counterexample`); Theorem 4.1(ii) (`g ≥ 0`) holds unconditionally.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff FourierTransform Real

private lemma tendsto_div_sq_half_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf0 : f 0 = 0) (hd0 : deriv f 0 = 0) :
    Tendsto (fun k : ℕ ↦ f ((k + 1 : ℝ)⁻¹) / (((k + 1 : ℝ)⁻¹) ^ 2 / 2))
      atTop (𝓝 (deriv (deriv f) 0)) := by
  have hdf_diff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    ((by simpa using hf.iterate_deriv' 1 1 : ContDiff ℝ 1 (deriv f)).differentiable
      one_ne_zero).differentiableAt.hasDerivAt
  have hslope_lim : Tendsto (fun y : ℝ ↦ deriv f y / y) (𝓝[≠] 0) (𝓝 (deriv (deriv f) 0)) := by
    have h0 := hd2.tendsto_slope_zero; simp only [hd0, sub_zero] at h0
    exact h0.congr fun y ↦ by simp [div_eq_inv_mul]
  have hex (k : ℕ) : ∃ c ∈ Set.Ioo (0 : ℝ) ((k + 1 : ℝ)⁻¹),
      f ((k + 1 : ℝ)⁻¹) / (((k + 1 : ℝ)⁻¹) ^ 2 / 2) = deriv f c / c := by
    obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f)
      (by positivity : (0 : ℝ) < (k + 1 : ℝ)⁻¹) hdf_diff.continuous.continuousOn
      (fun x _ ↦ hdf_diff.differentiableAt.hasDerivAt) (fun x ↦ x ^ 2 / 2) (fun x ↦ x)
      (by fun_prop) (fun x _ ↦ by simpa using ((hasDerivAt_pow 2 x).div_const 2))
    rw [hf0, sub_zero, zero_pow two_ne_zero, zero_div, sub_zero] at hratio
    exact ⟨c, hc, by rw [div_eq_div_iff (by positivity) hc.1.ne']; linarith⟩
  choose c hc_mem hc_eq using hex; simp_rw [hc_eq]
  refine hslope_lim.comp (tendsto_nhdsWithin_iff.mpr
    ⟨squeeze_zero (fun k ↦ (hc_mem k).1.le) (fun k ↦ (hc_mem k).2.le) ?_,
      Filter.Eventually.of_forall fun k ↦ (hc_mem k).1.ne'⟩)
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

/-- Second derivative of the cosine transform `τ ↦ ∫ cos(τ * x_j) w(x) dμ(x)` under
integrability of `w` and `x_j^2 * w`. -/
theorem hasDerivAt_two_integral_cos_mul {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (j : Fin n) {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw0 : Integrable w μ)
    (hw2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x j) ^ 2 * w x) μ) (t : ℝ) :
    HasDerivAt (deriv fun τ : ℝ ↦ ∫ x, Real.cos (τ * x j) * w x ∂μ)
      (∫ x, -(Real.cos (t * x j) * ((x j) ^ 2 * w x)) ∂μ) t := by
  have hxj : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
    PiLp.continuous_apply 2 (fun _ ↦ ℝ) j
  have hw1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x j| * |w x|) μ :=
    (hw0.norm.add hw2.norm).mono' ((continuous_abs.comp hxj).aestronglyMeasurable.mul hw0.norm.1)
      (.of_forall fun x ↦ by
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_abs, abs_pow]
        nlinarith [sq_nonneg (|x j| - 1), abs_nonneg (w x)])
  have hc_int (τ : ℝ) : Integrable (fun x ↦ Real.cos (τ * x j) * w x) μ :=
    hw0.norm.mono' (((Real.continuous_cos.comp (continuous_const.mul hxj)).aestronglyMeasurable).mul
      hw0.1) (.of_forall fun x ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  have hd1 (s₀ : ℝ) : HasDerivAt (fun τ : ℝ ↦ ∫ x, Real.cos (τ * x j) * w x ∂μ)
      (∫ x, -(Real.sin (s₀ * x j) * (x j * w x)) ∂μ) s₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (.of_forall fun τ ↦ (hc_int τ).1) (hc_int s₀)
      ((((Real.continuous_sin.comp (continuous_const.mul hxj)).aestronglyMeasurable).mul
        (hxj.aestronglyMeasurable.mul hw0.1)).neg)
      (.of_forall fun x τ _ ↦ by
        change ‖-(Real.sin (τ * x j) * (x j * w x))‖ ≤ |x j| * |w x|
        rw [norm_neg, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _))
      hw1 (.of_forall fun x τ _ ↦
        (((hasDerivAt_id τ).mul_const (x j)).cos.mul_const (w x)).congr_deriv (by
          simp only [id_eq, one_mul]; ring))).2
  rw [show (deriv fun τ : ℝ ↦ ∫ x, Real.cos (τ * x j) * w x ∂μ) =
      fun s₀ ↦ ∫ x, -(Real.sin (s₀ * x j) * (x j * w x)) ∂μ from funext fun s₀ ↦ (hd1 s₀).deriv]
  have hs_int (τ : ℝ) : Integrable (fun x ↦ -(Real.sin (τ * x j) * (x j * w x))) μ :=
    hw1.mono' ((((Real.continuous_sin.comp (continuous_const.mul hxj)).aestronglyMeasurable).mul
      (hxj.aestronglyMeasurable.mul hw0.1)).neg) (.of_forall fun x ↦ by
        rw [norm_neg, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
    (.of_forall fun τ ↦ (hs_int τ).1) (hs_int t)
    ((((Real.continuous_cos.comp (continuous_const.mul hxj)).aestronglyMeasurable).mul hw2.1).neg)
    (.of_forall fun x τ _ ↦ by
      change ‖-(Real.cos (τ * x j) * ((x j) ^ 2 * w x))‖ ≤ ‖(x j) ^ 2 * w x‖
      rw [norm_neg, norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _))
    hw2.norm (.of_forall fun x τ _ ↦
      ((((hasDerivAt_id τ).mul_const (x j)).sin.mul_const (x j * w x)).neg).congr_deriv (by
        simp only [id_eq, one_mul]; ring))).2

/-- **Analytic Characteristic Function Moment and Determinacy Theorem**: if a finite positive
measure `μ` on `EuclideanSpace ℝ (Fin n)` has characteristic function `charFun μ` equal everywhere
to an entire moment series `mvCharSeriesReal (ofRealSeq s)`, then `μ` has finite moments of all
orders equal to `s` and `s` is a determinate moment sequence. -/
theorem representsMvMoments_and_isDeterminate_of_charFun_eq_entire {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure μ]
    (hchar : ∀ z : EuclideanSpace ℝ (Fin n), charFun μ z = mvCharSeriesReal (ofRealSeq s) z) :
    RepresentsMvMoments μ s ∧ IsDeterminateMvMomentSeq s := by
  classical
  have heven_coord (j : Fin n) :
      ∀ m : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x j) ^ (2 * m)) μ := by
    let L : ℝ →L[ℝ] (Fin n → ℂ) :=
      ContinuousLinearMap.pi fun k ↦ if k = j then Complex.ofRealCLM else 0
    let φre : ℝ → ℝ := fun t ↦ (mvCharSeries (ofRealSeq s) (L t)).re
    have hφre_c (N : ℕ) : ContDiff ℝ N φre := Complex.reCLM.contDiff.comp
      ((((analyticOnNhd_mvCharSeries hs).contDiff (n := N)).restrict_scalars ℝ).comp L.contDiff)
    have hφre_eq (t : ℝ) : φre t = ∫ x, Real.cos (t * x j) ∂μ := by
      have hLt : L t = euclideanToComplexVec (t • EuclideanSpace.single j 1) := by
        ext k; simp only [L, ContinuousLinearMap.pi_apply, euclideanToComplexVec_apply,
          PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
        by_cases hk : k = j <;> simp [hk]
      dsimp [φre]; rw [hLt, ← mvCharSeriesReal_apply, ← hchar, charFun_apply]
      have hint_exp : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp ((inner ℝ x (t • EuclideanSpace.single j 1) : ℂ) * Complex.I)) μ :=
        (integrable_cexp_inner_mul (integrable_const (1 : ℂ)) 1 (t • EuclideanSpace.single j 1)
          ).congr (.of_forall fun x ↦ by simp)
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_exp]
      refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [Function.comp_apply]
      rw [Complex.reCLM_apply, real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp only [starRingEnd_apply, star_trivial, one_mul, Complex.exp_ofReal_mul_I_re]
    suffices h_ind : ∀ m : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x j) ^ (2 * m)) μ ∧
        ∀ t : ℝ, (-1 : ℝ) ^ m * iteratedDeriv (2 * m) φre t =
          ∫ x, (x j) ^ (2 * m) * Real.cos (t * x j) ∂μ from fun m ↦ (h_ind m).1
    intro m; induction m with
    | zero => exact ⟨integrable_const 1, fun t ↦ by simp [iteratedDeriv_zero, hφre_eq t]⟩
    | succ m ih =>
      obtain ⟨hint_m, hψ_eq⟩ := ih
      let ψ : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ m * iteratedDeriv (2 * m) φre t
      have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_const.mul <| by
        rw [iteratedDeriv_eq_iterate]; exact (hφre_c (2 + 2 * m)).iterate_deriv' 2 (2 * m)
      have hψ_even (t : ℝ) : ψ (-t) = ψ t := by
        dsimp [ψ]; rw [hψ_eq (-t), hψ_eq t]
        exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [neg_mul, Real.cos_neg])
      have hdψ0 : deriv ψ 0 = 0 := by
        have hd1 : HasDerivAt ψ (deriv ψ 0) 0 :=
          (hψ_c2.differentiable (by norm_num)).differentiableAt.hasDerivAt
        have hd2 : HasDerivAt (fun t : ℝ ↦ ψ (-t)) (-deriv ψ 0) 0 :=
          ((show HasDerivAt ψ (deriv ψ 0) (-(0 : ℝ)) by rw [neg_zero]; exact hd1).comp (0 : ℝ)
            (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
        linarith [hd1.unique (by simpa only [hψ_even] using hd2)]
      have hlim_ψ : Tendsto (fun k : ℕ ↦ (ψ 0 - ψ ((k + 1 : ℝ)⁻¹)) / (((k + 1 : ℝ)⁻¹) ^ 2 / 2))
          atTop (𝓝 (-deriv (deriv ψ) 0)) := by
        have hdf_eq : deriv (fun t : ℝ ↦ ψ 0 - ψ t) = -deriv ψ := funext fun _ ↦ deriv_const_sub _
        exact (show deriv (deriv (fun t : ℝ ↦ ψ 0 - ψ t)) 0 = -deriv (deriv ψ) 0 by
          rw [hdf_eq, deriv.neg]) ▸ tendsto_div_sq_half_of_contDiff_two (contDiff_const.sub hψ_c2)
            (sub_self _) (by rw [hdf_eq, Pi.neg_apply, hdψ0, neg_zero])
      have hcos_i (τ : ℝ) : Integrable (fun x ↦ (x j) ^ (2 * m) * Real.cos (τ * x j)) μ :=
        hint_m.mono' (hint_m.1.mul ((Real.continuous_cos.comp (continuous_const.mul
          (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j))).aestronglyMeasurable)) (.of_forall fun x ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (Even.pow_nonneg ⟨m, by ring⟩ (x j))]
            exact mul_le_of_le_one_right (Even.pow_nonneg ⟨m, by ring⟩ (x j))
              (Real.abs_cos_le_one _))
      let gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
        (x j) ^ (2 * m) * ((1 - Real.cos (((k + 1 : ℝ)⁻¹) * x j)) / (((k + 1 : ℝ)⁻¹) ^ 2 / 2))
      have hgk_nonneg (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ gk k x :=
        mul_nonneg (Even.pow_nonneg ⟨m, by ring⟩ (x j))
          (div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity))
      have hgk_int (k : ℕ) : Integrable (gk k) μ := by
        have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦
            (1 - Real.cos (((k + 1 : ℝ)⁻¹) * x j)) / (((k + 1 : ℝ)⁻¹) ^ 2 / 2)) := by
          have := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j; fun_prop
        refine (hint_m.const_mul (2 / (((k + 1 : ℝ)⁻¹) ^ 2 / 2))).mono'
          (hint_m.1.mul hc.aestronglyMeasurable) (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (hgk_nonneg k x)]; dsimp [gk]; rw [mul_comm (2 / _)]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (by linarith [Real.neg_one_le_cos (((k + 1 : ℝ)⁻¹) * x j)]) (by positivity))
          (Even.pow_nonneg ⟨m, by ring⟩ (x j))
      have hgk_integral (k : ℕ) :
          (∫ x, gk k x ∂μ) = (ψ 0 - ψ ((k + 1 : ℝ)⁻¹)) / (((k + 1 : ℝ)⁻¹) ^ 2 / 2) := by
        dsimp [ψ, gk]; rw [hψ_eq 0, hψ_eq ((k + 1 : ℝ)⁻¹),
          ← integral_sub (hcos_i 0) (hcos_i ((k + 1 : ℝ)⁻¹)), ← integral_div]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [zero_mul, Real.cos_zero]; ring)
      have hgk_pt (x : EuclideanSpace ℝ (Fin n)) : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (gk k x))
          atTop (𝓝 (ENNReal.ofReal ((x j) ^ (2 * (m + 1))))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        let hcos : ℝ → ℝ := fun t ↦ 1 - Real.cos (t * x j)
        have hh_d_eq : deriv hcos = fun t ↦ x j * Real.sin (t * x j) := funext fun t ↦
          ((((hasDerivAt_id t).mul_const (x j)).cos.const_sub 1).congr_deriv
            (by simp only [id_eq, one_mul]; ring)).deriv
        have hhdd0 : deriv (deriv hcos) 0 = (x j) ^ 2 := by
          rw [hh_d_eq]; exact ((((hasDerivAt_id (0 : ℝ)).mul_const (x j)).sin.const_mul
            (x j)).congr_deriv (by simp [sq])).deriv
        have h1 := hhdd0 ▸ tendsto_div_sq_half_of_contDiff_two (by dsimp [hcos]; fun_prop)
          (by simp [hcos]) (by rw [hh_d_eq]; simp)
        rw [show (x j) ^ (2 * (m + 1)) = (x j) ^ (2 * m) * (x j) ^ 2 by
          rw [← pow_add, mul_add, mul_one]]
        exact h1.const_mul ((x j) ^ (2 * m))
      have hfatou : (∫⁻ x, ENNReal.ofReal ((x j) ^ (2 * (m + 1))) ∂μ) < ⊤ := by
        have hmeas_k (k : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (gk k x)) := by
          have := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable; dsimp [gk]; fun_prop
        have hlint_eq (k : ℕ) : (∫⁻ x, ENNReal.ofReal (gk k x) ∂μ) =
            ENNReal.ofReal ((ψ 0 - ψ ((k + 1 : ℝ)⁻¹)) / (((k + 1 : ℝ)⁻¹) ^ 2 / 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hgk_int k) (.of_forall (hgk_nonneg k)),
            hgk_integral k]
        calc (∫⁻ x, ENNReal.ofReal ((x j) ^ (2 * (m + 1))) ∂μ)
            = ∫⁻ x, Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (gk k x)) atTop ∂μ := by
              simp_rw [(hgk_pt _).liminf_eq]
          _ ≤ Filter.liminf (fun k : ℕ ↦ ∫⁻ x, ENNReal.ofReal (gk k x) ∂μ) atTop :=
              lintegral_liminf_le hmeas_k
          _ = ENNReal.ofReal (-deriv (deriv ψ) 0) := by
              simp_rw [hlint_eq]
              exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_ψ).liminf_eq
          _ < ⊤ := ENNReal.ofReal_lt_top
      have hint_succ : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x j) ^ (2 * (m + 1))) μ :=
        ⟨((PiLp.continuous_apply 2 (fun _ ↦ ℝ) j).pow _).aestronglyMeasurable,
          lt_of_le_of_lt (lintegral_mono fun x ↦ by
            rw [← ofReal_norm, Real.norm_of_nonneg (Even.pow_nonneg ⟨m + 1, by ring⟩ (x j))])
            hfatou⟩
      refine ⟨hint_succ, fun t ↦ ?_⟩
      have hw2 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x j) ^ 2 * (x j) ^ (2 * m)) μ :=
        hint_succ.congr (.of_forall fun x ↦ by
          dsimp only; rw [← pow_add, show 2 * (m + 1) = 2 + 2 * m by ring])
      have hψ_fun : ψ = fun τ ↦ ∫ x, Real.cos (τ * x j) * (x j) ^ (2 * m) ∂μ := funext fun τ ↦
        (hψ_eq τ).trans (integral_congr_ae (.of_forall fun x ↦ mul_comm _ _))
      have hdd_eq : deriv (deriv ψ) t = -∫ x, (x j) ^ (2 * (m + 1)) * Real.cos (t * x j) ∂μ := by
        rw [hψ_fun, (hasDerivAt_two_integral_cos_mul j hint_m hw2 t).deriv, integral_neg]; congr 1
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only; rw [show Real.cos (t * x j) * ((x j) ^ 2 * (x j) ^ (2 * m)) =
            ((x j) ^ 2 * (x j) ^ (2 * m)) * Real.cos (t * x j) by ring,
            ← pow_add, show 2 + 2 * m = 2 * (m + 1) by ring])
      have hiter : iteratedDeriv (2 * (m + 1)) φre t = (-1 : ℝ) ^ m * deriv (deriv ψ) t := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, iteratedDeriv_succ, iteratedDeriv_succ]
        have hd1 : deriv ψ = fun s₀ ↦ (-1 : ℝ) ^ m * deriv (iteratedDeriv (2 * m) φre) s₀ :=
          funext fun _ ↦ deriv_const_mul_field _
        rw [show deriv (deriv ψ) t = (-1 : ℝ) ^ m * deriv (deriv (iteratedDeriv (2 * m) φre)) t by
          rw [hd1, deriv_const_mul_field], ← mul_assoc, ← pow_add,
          Even.neg_one_pow ⟨m, by ring⟩, one_mul]
      have hsign : (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ m * deriv (deriv ψ) t) =
          -deriv (deriv ψ) t := by
        rw [show (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ m * deriv (deriv ψ) t) =
            (-1 : ℝ) ^ (2 * m) * (-deriv (deriv ψ) t) by rw [pow_succ, two_mul, pow_add]; ring,
          Even.neg_one_pow ⟨m, by ring⟩, one_mul]
      rw [hiter, hsign, hdd_eq, neg_neg]
  have hint_all (α : Fin n → ℕ) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ j, x j ^ α j) μ := by
    let d := ∑ i : Fin n, α i
    let dom : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 1 + ∑ j : Fin n, (x j) ^ (2 * d)
    have hdom_int : Integrable dom μ :=
      (integrable_const 1).add (integrable_finsetSum _ fun j _ ↦ heven_coord j d)
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ j, x j ^ α j) := by
      have (j : Fin n) := PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j; fun_prop
    refine hdom_int.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]; simp_rw [abs_pow]
    by_cases hall : ∀ j : Fin n, |x j| ≤ 1
    · have h1 := Finset.prod_le_one₀ (s := Finset.univ) (f := fun j : Fin n ↦ |x j| ^ α j)
        (fun _ _ ↦ by positivity) fun j _ ↦ pow_le_one₀ (abs_nonneg _) (hall j)
      have h2 : 0 ≤ ∑ j : Fin n, (x j) ^ (2 * d) :=
        Finset.sum_nonneg fun j _ ↦ Even.pow_nonneg ⟨d, by ring⟩ (x j)
      dsimp [dom]; linarith
    · push Not at hall; obtain ⟨j₁, hj₁⟩ := hall
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |x j|)
        ⟨j₁, Finset.mem_univ j₁⟩
      have h1_lt : 1 < |x j₀| := lt_of_lt_of_le hj₁ (hj₀ j₁ (Finset.mem_univ j₁))
      have hprod_le : (∏ j : Fin n, |x j| ^ α j) ≤ (x j₀) ^ (2 * d) :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
          pow_le_pow_left₀ (abs_nonneg _) (hj₀ j (Finset.mem_univ j)) _).trans <|
          (Finset.prod_pow_eq_pow_sum _ _ _).trans_le <|
            (pow_le_pow_right₀ h1_lt.le (by omega)).trans_eq (Even.pow_abs ⟨d, by ring⟩ (x j₀))
      have hj₀_le := Finset.single_le_sum (f := fun j : Fin n ↦ (x j) ^ (2 * d))
        (fun j _ ↦ Even.pow_nonneg ⟨d, by ring⟩ (x j)) (Finset.mem_univ j₀)
      dsimp [dom]; linarith
  have hrep : RepresentsMvMoments μ s := by
    rw [representsMvMoments_iff]; refine ⟨inferInstance, hint_all, fun α ↦ ?_⟩
    have hint_c (β : Fin n → ℕ) :
        Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (∏ k, (x k : ℂ) ^ β k) * (1 : ℂ)) μ :=
      (Complex.ofRealCLM.integrable_comp (hint_all β)).congr (.of_forall fun x ↦ by simp)
    have hval := integral_monomial_mul_eq_of_fourier_eq_mvCharSeriesReal hs hint_c
      (fun z ↦ by simpa only [mul_one, ← charFun_apply] using hchar z) α
    rw [show (∫ x : EuclideanSpace ℝ (Fin n), (∏ k, (x k : ℂ) ^ α k) * (1 : ℂ) ∂μ) =
        ((∫ x, (∏ k, x k ^ α k) ∂μ : ℝ) : ℂ) by
      rw [← integral_complex_ofReal]; exact integral_congr_ae (.of_forall fun x ↦ by simp),
      ofRealSeq_apply] at hval
    exact Complex.ofReal_injective hval
  refine ⟨hrep, isDeterminateMvMomentSeq_iff.mpr ⟨⟨μ, hrep⟩, fun ν₁ ν₂ h₁ h₂ ↦ ?_⟩⟩
  have := h₁.isFiniteMeasure; have := h₂.isFiniteMeasure
  exact Measure.ext_of_charFun (funext fun z ↦ by
    rw [charFun_eq_mvCharSeriesReal_of_representsMvMoments hs h₁ z,
      charFun_eq_mvCharSeriesReal_of_representsMvMoments hs h₂ z])

/-! ### `L¹` Inverse Fourier Density Theorem and Signed Counterexample -/

/-- Unconditional boundedness and continuity of `fourierMomentDensityReal s` when
`mvCharSeriesReal (ofRealSeq s)` is entire and `L¹`-integrable on `ℝⁿ`. -/
theorem fourierDensity_bounded_continuous {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : Integrable (mvCharSeriesReal (ofRealSeq s)) volume) :
    Continuous (fourierMomentDensityReal s) ∧ ∀ x : EuclideanSpace ℝ (Fin n),
      |fourierMomentDensityReal s x| ≤
        (2 * Real.pi) ^ (-(n : ℝ)) * ∫ z, ‖mvCharSeriesReal (ofRealSeq s) z‖ := by
  have hf_sc : Integrable
      (fun v : EuclideanSpace ℝ (Fin n) ↦ mvCharSeriesReal (ofRealSeq s) ((2 * Real.pi) • v))
      volume := (integrable_comp_smul_iff volume _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)).mpr hf
  have hcont_c : Continuous (fourierMomentDensity (ofRealSeq s)) := by
    rw [funext (fourierMomentDensity_eq_fourier_comp_smul (ofRealSeq s))]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      continuous_inner hf_sc
  refine ⟨by
    rw [show fourierMomentDensityReal s = fun x ↦ (fourierMomentDensity (ofRealSeq s) x).re from
      funext (fourierMomentDensityReal_apply s)]
    exact Complex.continuous_re.comp hcont_c, fun x ↦ ?_⟩
  rw [show |fourierMomentDensityReal s x| = ‖fourierMomentDensity (ofRealSeq s) x‖ by
      rw [fourierMomentDensity_ofRealSeq_eq_re hs x, Complex.norm_real, Real.norm_eq_abs],
    fourierMomentDensity_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans_eq ?_) (by positivity)
  refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only
  rw [norm_mul, show -Complex.I * (inner ℝ x z : ℂ) = ((-inner ℝ x z : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Fourier transform identity recovering `mvCharSeriesReal (ofRealSeq s)` from `L¹` inverse
density `fourierMomentDensityReal s`. -/
theorem fourier_of_fourierMomentDensityReal_eq {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : Integrable (mvCharSeriesReal (ofRealSeq s)) volume)
    (hg : Integrable (fourierMomentDensityReal s) volume) (z : EuclideanSpace ℝ (Fin n)) :
    (∫ x : EuclideanSpace ℝ (Fin n),
      Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * (fourierMomentDensityReal s x : ℂ)) =
      mvCharSeriesReal (ofRealSeq s) z := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let f_sc : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun v ↦ mvCharSeriesReal (ofRealSeq s) ((2 * Real.pi) • v)
  have hf_sc_cont : Continuous f_sc :=
    (continuous_mvCharSeriesReal hs).comp (continuous_id'.const_smul (2 * Real.pi))
  have hf_sc_int : Integrable f_sc volume :=
    (integrable_comp_smul_iff volume _ hpi_pos.ne').mpr hf
  have h𝓕_eq : 𝓕 f_sc = fun x ↦ (fourierMomentDensityReal s x : ℂ) := funext fun x ↦ by
    rw [← fourierMomentDensity_eq_fourier_comp_smul, fourierMomentDensity_ofRealSeq_eq_re hs]
  have hinv := congrFun (hf_sc_cont.fourierInv_fourier_eq hf_sc_int
    (by rw [h𝓕_eq]; exact Complex.ofRealCLM.integrable_comp hg)) ((2 * Real.pi)⁻¹ • z)
  rw [← show f_sc ((2 * Real.pi)⁻¹ • z) = mvCharSeriesReal (ofRealSeq s) z by
      dsimp [f_sc]; rw [smul_smul, mul_inv_cancel₀ hpi_pos.ne', one_smul],
    ← hinv, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
  rw [h𝓕_eq, smul_eq_mul, real_inner_smul_right]; congr 2; push_cast; field_simp [hpi_pos.ne']

/-- Signed `L¹` Fourier-moment representation: if `mvCharSeriesReal (ofRealSeq s)` is entire and
`L¹`-integrable, and all polynomial moments against `fourierMomentDensityReal s` are integrable,
then `fourierMomentDensityReal s` represents `s`. -/
theorem fourierDensity_signed_represents {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : Integrable (mvCharSeriesReal (ofRealSeq s)) volume)
    (hg_mom : ∀ α : Fin n → ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∏ j, x j ^ α j) * fourierMomentDensityReal s x) volume) (α : Fin n → ℕ) :
    s α = ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, x j ^ α j) * fourierMomentDensityReal s x := by
  have hg0 : Integrable (fourierMomentDensityReal s) volume := by simpa using hg_mom 0
  have hint_c (β : Fin n → ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∏ k, (x k : ℂ) ^ β k) * (fourierMomentDensityReal s x : ℂ)) volume :=
    (Complex.ofRealCLM.integrable_comp (hg_mom β)).congr (.of_forall fun x ↦ by simp)
  have hval := integral_monomial_mul_eq_of_fourier_eq_mvCharSeriesReal hs hint_c
    (fourier_of_fourierMomentDensityReal_eq hs hf hg0) α
  rw [show (∫ x, (∏ k, (x k : ℂ) ^ α k) * (fourierMomentDensityReal s x : ℂ)) =
      ((∫ x, (∏ k, x k ^ α k) * fourierMomentDensityReal s x : ℝ) : ℂ) by
    rw [← integral_complex_ofReal]; exact integral_congr_ae (.of_forall fun x ↦ by simp),
    ofRealSeq_apply] at hval
  exact (Complex.ofReal_injective hval).symm

/-- **Unconditional Nonnegative `L¹` Inverse Fourier Density Determinacy**: if
`mvCharSeriesReal (ofRealSeq s)` is entire and `L¹`-integrable, and `fourierMomentDensityReal s`
is nonnegative everywhere on `ℝⁿ`, then `fourierMomentDensityReal s` is automatically `L¹`-
integrable and `volume.withDensity (ENNReal.ofReal ∘ fourierMomentDensityReal s)` is the unique
positive representing measure of the determinate moment sequence `s`. -/
theorem fourierDensity_determinate_of_nonneg {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : Integrable (mvCharSeriesReal (ofRealSeq s)) volume)
    (hg_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ fourierMomentDensityReal s x) :
    Integrable (fourierMomentDensityReal s) volume ∧
      RepresentsMvMoments
        (volume.withDensity fun x ↦ ENNReal.ofReal (fourierMomentDensityReal s x)) s ∧
      IsDeterminateMvMomentSeq s := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let f_sc : EuclideanSpace ℝ (Fin n) → ℂ :=
    fun v ↦ mvCharSeriesReal (ofRealSeq s) ((2 * Real.pi) • v)
  have hf_sc_cont : Continuous f_sc :=
    (continuous_mvCharSeriesReal hs).comp (continuous_id'.const_smul (2 * Real.pi))
  have hf_sc_int : Integrable f_sc volume :=
    (integrable_comp_smul_iff volume _ hpi_pos.ne').mpr hf
  have h𝓕_eq (x : EuclideanSpace ℝ (Fin n)) :
      𝓕 f_sc x = (fourierMomentDensityReal s x : ℂ) := by
    rw [← fourierMomentDensity_eq_fourier_comp_smul, fourierMomentDensity_ofRealSeq_eq_re hs]
  obtain ⟨hg_cont, hM⟩ := fourierDensity_bounded_continuous hs hf
  set M := (2 * Real.pi) ^ (-(n : ℝ)) * ∫ z, ‖mvCharSeriesReal (ofRealSeq s) z‖
  let cseq : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)
  have hc_top : Tendsto cseq atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  let gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun k x ↦ Real.exp (-(cseq k)⁻¹ * ‖x‖ ^ 2) * fourierMomentDensityReal s x
  have hgk_nonneg (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ gk k x :=
    mul_nonneg (Real.exp_pos _).le (hg_nonneg x)
  have hb_re (k : ℕ) : 0 < (((cseq k)⁻¹ : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]; dsimp [cseq]; positivity
  have hJ_int (k : ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (-(((cseq k)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
        2 * Real.pi * Complex.I * (inner ℝ (0 : EuclideanSpace ℝ (Fin n)) x : ℂ))) volume :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (hb_re k) _ _
  have hgk_int (k : ℕ) : Integrable (gk k) volume := by
    have hgauss_r : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(cseq k)⁻¹ * ‖x‖ ^ 2)) volume := (hJ_int k).norm.congr (.of_forall fun x ↦ by
      simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero]
      rw [show -(((cseq k)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-(cseq k)⁻¹ * ‖x‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_exp_ofReal])
    refine (hgauss_r.mul_const (max M 0)).mono' (((Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).mul hg_cont).aestronglyMeasurable)
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hgk_nonneg k x)]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans ((hM x).trans (le_max_left M 0))) (Real.exp_pos _).le
  have hflip (k : ℕ) : ((∫ x, gk k x : ℝ) : ℂ) = ∫ w : EuclideanSpace ℝ (Fin n),
      (((Real.pi * cseq k : ℂ) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / 2 : ℂ) *
        Complex.exp (-(Real.pi : ℂ) ^ 2 * (cseq k : ℂ) *
          (‖(0 : EuclideanSpace ℝ (Fin n)) - w‖ : ℂ) ^ 2)) • f_sc w) := by
    have h1 := (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ (EuclideanSpace ℝ (Fin n)))
      Real.continuous_fourierChar continuous_inner (hJ_int k) hf_sc_int).symm
    rw [show (innerₗ (EuclideanSpace ℝ (Fin n))).flip = innerₗ (EuclideanSpace ℝ (Fin n)) by
      ext x y; exact real_inner_comm x y] at h1
    have h_lhs : (∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp (-(((cseq k)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (inner ℝ (0 : EuclideanSpace ℝ (Fin n)) x : ℂ)) •
          𝓕 f_sc x) = ((∫ x, gk k x : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only [gk]
      simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, add_zero, h𝓕_eq x, smul_eq_mul]
      rw [show -(((cseq k)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-(cseq k)⁻¹ * ‖x‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [← h_lhs]; refine h1.trans (integral_congr_ae (.of_forall fun w ↦ ?_))
    change (𝓕 (fun x : EuclideanSpace ℝ (Fin n) ↦
        Complex.exp (-(((cseq k)⁻¹ : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
          2 * Real.pi * Complex.I * (inner ℝ (0 : EuclideanSpace ℝ (Fin n)) x : ℂ))) w) •
        f_sc w = _
    rw [fourier_gaussian_innerProductSpace' (hb_re k) 0 w]; congr 1
    push_cast; rw [div_inv_eq_mul, div_inv_eq_mul]; ring_nf
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x, gk k x) atTop (𝓝 (s 0)) := by
    have hlim_c := (Real.tendsto_integral_gaussian_smul' hf_sc_int
      (v := (0 : EuclideanSpace ℝ (Fin n))) hf_sc_cont.continuousAt).comp hc_top
    rw [show f_sc 0 = (s 0 : ℂ) by simp [f_sc]] at hlim_c
    have hlim_re := Complex.continuous_re.continuousAt.tendsto.comp hlim_c
    simp only [Complex.ofReal_re] at hlim_re
    exact hlim_re.congr fun k ↦ by
      dsimp only [Function.comp_apply]; rw [← hflip k, Complex.ofReal_re]
  have hgk_pt (x : EuclideanSpace ℝ (Fin n)) : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (gk k x))
      atTop (𝓝 (ENNReal.ofReal (fourierMomentDensityReal s x))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hinv0 : Tendsto (fun k : ℕ ↦ -(cseq k)⁻¹ * ‖x‖ ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hc_top).neg).mul_const (‖x‖ ^ 2)
    simpa [gk] using (Real.continuous_exp.continuousAt.tendsto.comp hinv0).mul_const
      (fourierMomentDensityReal s x)
  have hfatou : (∫⁻ x, ENNReal.ofReal (fourierMomentDensityReal s x) ∂volume) < ⊤ := by
    have hmeas_k (k : ℕ) : Measurable (fun x ↦ ENNReal.ofReal (gk k x)) :=
      (((Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))).mul hg_cont).measurable).ennreal_ofReal
    calc (∫⁻ x, ENNReal.ofReal (fourierMomentDensityReal s x) ∂volume)
        = ∫⁻ x, Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (gk k x)) atTop ∂volume := by
          simp_rw [(hgk_pt _).liminf_eq]
      _ ≤ Filter.liminf (fun k : ℕ ↦ ∫⁻ x, ENNReal.ofReal (gk k x) ∂volume) atTop :=
          lintegral_liminf_le hmeas_k
      _ = ENNReal.ofReal (s 0) := by
          simp_rw [fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hgk_int k)
            (.of_forall (hgk_nonneg k))).symm]
          exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_int).liminf_eq
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hg_int : Integrable (fourierMomentDensityReal s) volume :=
    ⟨hg_cont.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (hg_nonneg x)]) hfatou⟩
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (fourierMomentDensityReal s x)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hfatou⟩
  have hchar (z : EuclideanSpace ℝ (Fin n)) :
      charFun μ z = mvCharSeriesReal (ofRealSeq s) z := by
    rw [charFun_apply]; dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul hg_cont.measurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← fourier_of_fourierMomentDensityReal_eq hs hf hg_int z]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hg_nonneg x), Complex.real_smul, mul_comm]
  exact ⟨hg_int, representsMvMoments_and_isDeterminate_of_charFun_eq_entire hs hchar⟩

/-- Isometric linear equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
noncomputable def euclideanFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0; map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun r := EuclideanSpace.single 0 r
  left_inv x := by ext i; rw [Fin.eq_zero i]; simp [EuclideanSpace.single]
  right_inv _ := by simp [EuclideanSpace.single]
  norm_map' x := by
    change |x 0| = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

@[simp, grind =]
theorem euclideanFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanFinOneEquiv x = x 0 := by rfl

@[simp, grind =]
theorem euclideanFinOneEquiv_symm_apply (r : ℝ) :
    euclideanFinOneEquiv.symm r = EuclideanSpace.single 0 r := by rfl

/-- Coordinate projection `x ↦ x 0` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin 1)`. -/
theorem measurePreserving_eval_zero_fin_one :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) volume volume :=
  euclideanFinOneEquiv.measurePreserving

/-- Equivalence between `ℕ` and `Fin 1 → ℕ`. -/
def finOneNatEquiv : ℕ ≃ (Fin 1 → ℕ) where
  toFun m _ := m; invFun α := α 0; left_inv _ := rfl; right_inv α := by ext i; rw [Fin.eq_zero i]

@[simp, grind =]
theorem finOneNatEquiv_apply (m : ℕ) (i : Fin 1) : finOneNatEquiv m i = m := by rfl

@[simp, grind =]
theorem finOneNatEquiv_symm_apply (α : Fin 1 → ℕ) : finOneNatEquiv.symm α = α 0 := by rfl

private lemma summable_and_tsum_of_mod_ne_zero {p : ℕ} (hp : 0 < p) {F : ℕ → ℂ} {a : ℂ}
    (h0 : ∀ m : ℕ, m % p ≠ 0 → F m = 0) (hsub : HasSum (fun k : ℕ ↦ F (p * k)) a) :
    Summable F ∧ (∑' m : ℕ, F m) = a := by
  let S : Set ℕ := {m : ℕ | m % p = 0}
  let eqv : ℕ ≃ S :=
    { toFun := fun k ↦ ⟨p * k, Nat.mul_mod_right p k⟩, invFun := fun m ↦ m.1 / p
      left_inv := fun k ↦ Nat.mul_div_right k hp
      right_inv := fun m ↦ Subtype.ext (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero m.2)) }
  have hsum : Summable F := (summable_subtype_iff_indicator.mp
    (eqv.summable_iff.mp hsub.summable)).congr fun m ↦ by
      by_cases hm : m % p = 0
      · exact Set.indicator_of_mem hm F
      · rw [Set.indicator_of_notMem hm, h0 m hm]
  have hsupp : Function.support F ⊆ S := fun m hm ↦ by by_contra hnot; exact hm (h0 m hnot)
  exact ⟨hsum, by rw [← tsum_subtype_eq_of_support_subset hsupp, ← eqv.tsum_eq]; exact hsub.tsum_eq⟩

/-- Entireness and closed-form evaluation on `EuclideanSpace ℝ (Fin 1)` for a `p`-periodic sparse
real moment sequence supported on indices `α 0 ≡ 0 (mod p)`. -/
theorem isEntire_and_mvCharSeriesReal_fin_one_of_mod {p : ℕ} (hp : 0 < p)
    {s : (Fin 1 → ℕ) → ℝ} {φ : ℂ → ℂ} (h0 : ∀ α : Fin 1 → ℕ, α 0 % p ≠ 0 → s α = 0)
    (hsub : ∀ u : ℂ,
      HasSum (fun k : ℕ ↦ mvCharSeriesTerm (ofRealSeq s) (fun _ ↦ u) (fun _ ↦ p * k)) (φ u)) :
    IsEntireMvCharSeries (ofRealSeq s) ∧
      ∀ z : EuclideanSpace ℝ (Fin 1), mvCharSeriesReal (ofRealSeq s) z = φ (z 0 : ℂ) := by
  have hmain (u : ℂ) := summable_and_tsum_of_mod_ne_zero hp
    (F := fun m : ℕ ↦ mvCharSeriesTerm (ofRealSeq s) (fun _ ↦ u) (fun _ ↦ m))
    (fun m hm ↦ by simp [mvCharSeriesTerm_apply, ofRealSeq_apply, h0 (fun _ ↦ m) hm]) (hsub u)
  refine ⟨isEntireMvCharSeries_iff.mpr fun w ↦ ?_, fun z ↦ ?_⟩
  · rw [← finOneNatEquiv.summable_iff, show w = fun _ ↦ w 0 by ext i; rw [Fin.eq_zero i]]
    exact (hmain (w 0)).1
  · rw [mvCharSeriesReal_apply, mvCharSeries_apply, ← finOneNatEquiv.tsum_eq,
      show euclideanToComplexVec z = fun _ ↦ (z 0 : ℂ) by
        ext i; rw [Fin.eq_zero i, euclideanToComplexVec_apply]]
    exact (hmain (z 0 : ℂ)).2

/-- Lebesgue integrability of `(1 + (t 0) ^ 2)⁻¹` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem integrable_inv_one_add_sq_fin_one :
    Integrable (fun t : EuclideanSpace ℝ (Fin 1) ↦ (1 + (t 0) ^ 2)⁻¹) volume :=
  (measurePreserving_eval_zero_fin_one.integrable_comp_emb
    euclideanFinOneEquiv.toHomeomorph.measurableEmbedding).mpr integrable_inv_one_add_sq

/-- Real moment-like sequence `sincSqQuadSeq` (`s_{4k} = (-1)^k (4k)! / (2k+1)!`, `0` otherwise)
whose characteristic series sums to `sin(z²)/z² ∈ L¹(ℝ) ∩ L²(ℝ)`. -/
noncomputable def sincSqQuadSeq : (Fin 1 → ℕ) → ℝ := fun α ↦ if α 0 % 4 = 0 then
    (-1 : ℝ) ^ (α 0 / 4) * ((α 0).factorial : ℝ) / ((2 * (α 0 / 4) + 1).factorial : ℝ) else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.sincSqQuadSeq`. -/
theorem sincSqQuadSeq_def : sincSqQuadSeq = fun α ↦ if α 0 % 4 = 0 then
    (-1 : ℝ) ^ (α 0 / 4) * ((α 0).factorial : ℝ) / ((2 * (α 0 / 4) + 1).factorial : ℝ) else 0 := by
  rfl

@[simp, grind =]
theorem sincSqQuadSeq_apply (α : Fin 1 → ℕ) : sincSqQuadSeq α = if α 0 % 4 = 0 then
    (-1 : ℝ) ^ (α 0 / 4) * ((α 0).factorial : ℝ) / ((2 * (α 0 / 4) + 1).factorial : ℝ) else 0 := by
  rfl

/-- **Signed `L¹ ∩ L²` Counterexample**: for `sincSqQuadSeq`, `mvCharSeriesReal` is entire and
belongs to `L¹(ℝ) ∩ L²(ℝ)` (`f(t) = sin(t²)/t²`), yet no `g ∈ L¹(ℝ)` with `x₀² g(x) ∈ L¹(ℝ)` has
Fourier transform `f`. -/
theorem fourierDensity_signed_moment_counterexample :
    IsEntireMvCharSeries (ofRealSeq sincSqQuadSeq) ∧
      (∀ t : EuclideanSpace ℝ (Fin 1), mvCharSeriesReal (ofRealSeq sincSqQuadSeq) t =
        if t 0 = 0 then 1 else Complex.sin ((t 0 : ℂ) ^ 2) / ((t 0 : ℂ) ^ 2)) ∧
      Integrable (mvCharSeriesReal (ofRealSeq sincSqQuadSeq)) volume ∧
      MemLp (mvCharSeriesReal (ofRealSeq sincSqQuadSeq)) 2 volume ∧
      ¬ ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ, Integrable g volume ∧
        Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 * g x) volume ∧
        ∀ z : EuclideanSpace ℝ (Fin 1), (∫ x : EuclideanSpace ℝ (Fin 1),
          Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * (g x : ℂ)) =
            mvCharSeriesReal (ofRealSeq sincSqQuadSeq) z := by
  obtain ⟨hs, hval_c⟩ := isEntire_and_mvCharSeriesReal_fin_one_of_mod (by norm_num : 0 < 4)
    (s := sincSqQuadSeq) (φ := fun u : ℂ ↦ if u = 0 then 1 else Complex.sin (u ^ 2) / u ^ 2)
    (fun α hα ↦ by simp [sincSqQuadSeq_apply, hα]) fun u ↦ by
      have hsub_eq (k : ℕ) : mvCharSeriesTerm (ofRealSeq sincSqQuadSeq) (fun _ ↦ u)
          (fun _ ↦ 4 * k) = (-1 : ℂ) ^ k * u ^ (4 * k) / ((2 * k + 1).factorial : ℂ) := by
        rw [mvCharSeriesTerm_apply, ofRealSeq_apply, sincSqQuadSeq_apply]
        have hI : Complex.I ^ (4 * k) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
        have hfac_ne : ((4 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.mul_mod_right 4 k, ↓reduceIte,
          Nat.mul_div_right k (by omega : 0 < 4), hI, one_mul]
        push_cast; field_simp [hfac_ne]
      have hk_sum : HasSum (fun k : ℕ ↦
            (-1 : ℂ) ^ k * u ^ (4 * k) / ((2 * k + 1).factorial : ℂ))
          (if u = 0 then 1 else Complex.sin (u ^ 2) / u ^ 2) := by
        by_cases hu : u = 0
        · subst hu; simp only [↓reduceIte]
          exact (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k ↦ by
            by_cases hk0 : k = 0 <;> simp [hk0]
        · simp only [hu, ↓reduceIte, div_eq_inv_mul (Complex.sin _)]
          refine ((Complex.hasSum_sin (u ^ 2)).mul_left (u ^ 2)⁻¹).congr_fun fun k ↦ ?_
          rw [show (u ^ 2) ^ (2 * k + 1) = u ^ 2 * u ^ (4 * k) by rw [← pow_mul]; ring]
          field_simp [pow_ne_zero 2 hu]
      exact hk_sum.congr_fun hsub_eq
  have hval (t : EuclideanSpace ℝ (Fin 1)) : mvCharSeriesReal (ofRealSeq sincSqQuadSeq) t =
      if t 0 = 0 then 1 else Complex.sin ((t 0 : ℂ) ^ 2) / ((t 0 : ℂ) ^ 2) := by
    simpa [Complex.ofReal_eq_zero] using hval_c t
  have hbound1 (t : EuclideanSpace ℝ (Fin 1)) :
      ‖mvCharSeriesReal (ofRealSeq sincSqQuadSeq) t‖ ≤ 1 := by
    rw [hval t]; split_ifs with ht0
    · simp
    · rw [show Complex.sin ((t 0 : ℂ) ^ 2) / ((t 0 : ℂ) ^ 2) =
          ((Real.sin ((t 0) ^ 2) / (t 0) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero ht0),
        div_le_one (sq_pos_of_ne_zero ht0)]
      simpa only [abs_of_nonneg (sq_nonneg (t 0))] using
        (Real.abs_sin_le_abs : |Real.sin ((t 0) ^ 2)| ≤ |(t 0) ^ 2|)
  have hf_int : Integrable (mvCharSeriesReal (ofRealSeq sincSqQuadSeq)) volume := by
    refine (integrable_inv_one_add_sq_fin_one.const_mul 2).mono'
      (continuous_mvCharSeriesReal hs).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    by_cases ht1 : |t 0| ≤ 1
    · have hsq : (t 0) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) ht1
      exact (hbound1 t).trans (by rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith)
    · push Not at ht1; have ht0 : t 0 ≠ 0 := fun h0 ↦ by simp [h0] at ht1; linarith
      have hsq : 1 < (t 0) ^ 2 := by rw [← sq_abs]; exact one_lt_pow₀ ht1 two_ne_zero
      rw [hval t, ite_eq_right_iff.mpr fun h ↦ False.elim (ht0 h),
        show Complex.sin ((t 0 : ℂ) ^ 2) / ((t 0 : ℂ) ^ 2) =
          ((Real.sin ((t 0) ^ 2) / (t 0) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero ht0)]
      exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)).trans
        (by rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hf_l2 : MemLp (mvCharSeriesReal (ofRealSeq sincSqQuadSeq)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (continuous_mvCharSeriesReal hs).aestronglyMeasurable]
    refine hf_int.norm.mono' ((continuous_mvCharSeriesReal hs).norm.pow 2).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left (norm_nonneg _) (hbound1 t)
  refine ⟨hs, hval, hf_int, hf_l2, ?_⟩; rintro ⟨g, hg0, hg2, hfour⟩
  let h : ℝ → ℝ := fun u ↦ ∫ x : EuclideanSpace ℝ (Fin 1), Real.cos (u * x 0) * g x
  have hh_eq (u : ℝ) (hu : u ≠ 0) : h u = Real.sin (u ^ 2) / u ^ 2 := by
    have hz := congrArg Complex.re (hfour (u • EuclideanSpace.single 0 1))
    rw [hval] at hz
    simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one, hu] at hz
    rw [show Complex.sin ((u : ℂ) ^ 2) / ((u : ℂ) ^ 2) =
        ((Real.sin (u ^ 2) / u ^ 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at hz
    rw [← hz]
    have hint_c := integrable_cexp_inner_mul (Complex.ofRealCLM.integrable_comp hg0) 1
      (u • EuclideanSpace.single 0 1)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (by simpa using hint_c)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [Function.comp_apply]
    rw [Complex.reCLM_apply, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial, one_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  let uk : ℕ → ℝ := fun k ↦ Real.sqrt (Real.pi / 2 + 2 * Real.pi * (k : ℝ))
  have huk_pos (k : ℕ) : 0 < uk k := Real.sqrt_pos.mpr (by positivity)
  have huk_sq (k : ℕ) : (uk k) ^ 2 = Real.pi / 2 + 2 * Real.pi * (k : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hrl_lim : Tendsto (fun k : ℕ ↦ deriv (deriv h) (uk k)) atTop (𝓝 0) := by
    let wk : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ (-(uk k / (2 * Real.pi))) • EuclideanSpace.single 0 1
    have hwk_cocompact : Tendsto wk atTop (cocompact (EuclideanSpace ℝ (Fin 1))) := by
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 ?_
      simp_rw [show ∀ k : ℕ, dist (wk k) 0 = uk k / (2 * Real.pi) from fun k ↦ by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg,
          abs_of_pos (div_pos (huk_pos k) (by positivity)), PiLp.norm_single, norm_one, mul_one]]
      exact (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _
        ((tendsto_const_mul_atTop_of_pos (by positivity)).mpr
          tendsto_natCast_atTop_atTop))).atTop_mul_const (by positivity)
    have hrl_re := (Complex.continuous_re.continuousAt.tendsto.comp
      ((tendsto_integral_exp_inner_smul_cocompact
        (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ (((x 0) ^ 2 * g x : ℝ) : ℂ))).comp
          hwk_cocompact)).neg
    simp only [Complex.zero_re, neg_zero] at hrl_re
    refine hrl_re.congr fun k ↦ ?_; dsimp only [Function.comp_apply]
    rw [(hasDerivAt_two_integral_cos_mul (μ := volume) 0 hg0 hg2 (uk k)).deriv, integral_neg]
    congr 1
    have hint_wk : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
        𝐞 (-inner ℝ v (wk k)) • (((v 0) ^ 2 * g v : ℝ) : ℂ)) volume :=
      (Complex.ofRealCLM.integrable_comp hg2).norm.mono'
        (((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const).neg).aestronglyMeasurable).smul
          (Complex.ofRealCLM.integrable_comp hg2).1)
        (.of_forall fun x ↦ by dsimp only; rw [Circle.norm_smul]; rfl)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_wk]
    refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only [Function.comp_apply, wk]
    rw [Complex.reCLM_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp only [starRingEnd_apply, star_trivial, one_mul, neg_mul, neg_neg]
    rw [show 2 * Real.pi * (uk k / (2 * Real.pi) * x 0) = uk k * x 0 by
      field_simp [Real.pi_ne_zero], Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hexplicit_dd (k : ℕ) : deriv (deriv h) (uk k) = -4 + 6 / (uk k) ^ 4 := by
    let φ : ℝ → ℝ := fun u ↦ Real.sin (u ^ 2) / u ^ 2
    let φ1 : ℝ → ℝ := fun u ↦ 2 * Real.cos (u ^ 2) / u - 2 * Real.sin (u ^ 2) / u ^ 3
    have hφ_nhd : h =ᶠ[𝓝 (uk k)] φ := by
      filter_upwards [isOpen_ne.mem_nhds (huk_pos k).ne'] with u hu using hh_eq u hu
    have hd1_φ (u : ℝ) (hu : u ≠ 0) : HasDerivAt φ (φ1 u) u := by
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      refine (hsq.sin.div hsq (pow_ne_zero 2 hu)).congr_deriv ?_; dsimp [φ1]; field_simp [hu]
    have hderiv_nhd : deriv h =ᶠ[𝓝 (uk k)] φ1 := hφ_nhd.deriv.trans <| by
      filter_upwards [isOpen_ne.mem_nhds (huk_pos k).ne'] with u hu using (hd1_φ u hu).deriv
    have hd2_φ : HasDerivAt φ1 (-4 * Real.sin ((uk k) ^ 2) - 6 * Real.cos ((uk k) ^ 2) /
        (uk k) ^ 2 + 6 * Real.sin ((uk k) ^ 2) / (uk k) ^ 4) (uk k) := by
      have hu : uk k ≠ 0 := (huk_pos k).ne'
      have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * uk k) (uk k) := by
        simpa using hasDerivAt_pow 2 (uk k)
      have hp3 : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * (uk k) ^ 2) (uk k) := by
        simpa using hasDerivAt_pow 3 (uk k)
      refine (((hsq.cos.const_mul 2).div (hasDerivAt_id (uk k)) hu).sub
        ((hsq.sin.const_mul 2).div hp3 (pow_ne_zero 3 hu))).congr_deriv ?_
      simp only [id_eq]; field_simp [hu]; ring
    have hsin1 : Real.sin ((uk k) ^ 2) = 1 := by
      rw [huk_sq k, show Real.pi / 2 + 2 * Real.pi * (k : ℝ) =
        Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring, Real.sin_add_nat_mul_two_pi,
        Real.sin_pi_div_two]
    have hcos0 : Real.cos ((uk k) ^ 2) = 0 := by
      rw [huk_sq k, show Real.pi / 2 + 2 * Real.pi * (k : ℝ) =
        Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi,
        Real.cos_pi_div_two]
    rw [hderiv_nhd.deriv_eq, hd2_φ.deriv, hsin1, hcos0]; ring
  have hlim_neg4 : Tendsto (fun k : ℕ ↦ deriv (deriv h) (uk k)) atTop (𝓝 (-4)) := by
    simp_rw [hexplicit_dd]
    have hu4 : Tendsto (fun k : ℕ ↦ (uk k) ^ 4) atTop atTop := by
      rw [show (fun k : ℕ ↦ (uk k) ^ 4) =
          fun k : ℕ ↦ (Real.pi / 2 + 2 * Real.pi * (k : ℝ)) ^ 2 by
        ext k; rw [show (uk k) ^ 4 = ((uk k) ^ 2) ^ 2 by ring, huk_sq]]
      exact (tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_left _ _
        ((tendsto_const_mul_atTop_of_pos (by positivity)).mpr tendsto_natCast_atTop_atTop))
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp hu4).const_mul 6).const_add (-4)
  have habs := tendsto_nhds_unique hrl_lim hlim_neg4; norm_num at habs


end Papers.arxiv_2411_03145
