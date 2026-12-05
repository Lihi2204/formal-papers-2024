module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Variance Reduction and Low
   Sample Complexity in Stochastic Optimization via Proximal Point Method", arXiv:2402.08992v3,
   https://arxiv.org/abs/2402.08992. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08992.MainResults
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Deterministic and Continuous-Noise Non-Vacuity Witnesses

This module constructs concrete deterministic (`Unit`) and uncountable continuous-noise (`Ω = ℝ`)
`CompositeObjective` instances satisfying `(A1)`–`(A5)` and proves joint non-vacuity witnesses for
`sppm_high_prob_convergence`, `sppm_sample_complexity`, and `sppm_single_iter_bound_random` at
genuinely small target accuracy `\varepsilon = 1/10` and with uncountable-range random proximal
centers.

## Main declarations

- `Papers.arxiv_2402_08992.nonvacuousProblem`,
  `Papers.arxiv_2402_08992.sppm_high_prob_convergence_nonvacuous`: 1D deterministic (`Unit`,
  `\sigma = 0`) witness at `\varepsilon = 1/10 < 1/2`.
- `Papers.arxiv_2402_08992.continuousNoiseProblem`,
  `Papers.arxiv_2402_08992.sppm_continuous_noise_nonvacuous`: 2D continuous-noise (`Ω = ℝ`,
  `\sigma = 1 > 0`) witness for `sppm_high_prob_convergence` at `\varepsilon = 1/10`.
- `Papers.arxiv_2402_08992.continuous1DProblem`,
  `Papers.arxiv_2402_08992.sppm_single_iter_bound_continuous_random`: 1D continuous-noise
  (`Ω = ℝ`, `\sigma = 1 > 0`) witness for `sppm_single_iter_bound_random` with uncountable-range
  `Z`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2402_08992

attribute [local instance] CompositeObjective.isProbabilityMeasure_P

section NonVacuity

private lemma nonvacuous_half_norm_sq_hasGradientAt {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_tendsto]
  have hid (y : EuclideanSpace ℝ (Fin d)) :
      (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ = (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
    rw [show ‖y‖ ^ 2 = ‖(y - x) + x‖ ^ 2 by rw [sub_add_cancel], norm_add_sq_real,
      real_inner_comm (y - x) x]; ring
  have hsimp : (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖y - x‖⁻¹ * ‖(1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪x, y - x⟫_ℝ‖) =
      fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - x‖ := by
    ext y; rw [hid y, norm_mul, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hyx : y = x
    · simp [hyx]
    · have hpos : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx); field_simp
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖y - x‖) := by fun_prop
  rw [hsimp]; simpa using hcont.tendsto x

private lemma half_norm_sq_strongConvex_on {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Convex ℝ S) : StrongConvexOn S (1 : ℝ) (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have h := CompositeObjective.half_norm_sq_strongConvex (d := d) 1 0
  refine ⟨hS, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h2 := h.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [sub_zero, mul_one, div_one] at h2; exact h2

private lemma closedBall_diam_le_two {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.closedBall 0 1) (hy : y ∈ Metric.closedBall 0 1) : ‖x - y‖ ≤ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy; linarith [norm_sub_le x y]

/-- Concrete 1D deterministic `CompositeObjective` (`\mu = 1`, `L = 2`, `\kappa = 2`,
`\sigma = 0`, `D = 2`, `\mathrm{dom}\, h = [-1, 1]`). -/
noncomputable def nonvacuousProblem : CompositeObjective 1 Unit where
  f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  h := fun _ ↦ 0
  domH := Metric.closedBall 0 1
  gradF := fun x ↦ x
  F := fun x _ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  s := fun x _ ↦ x
  P := Measure.dirac ()
  μ := 1
  L := 2
  σ := 0
  D := 2
  isProbabilityMeasure_P := inferInstance
  mu_pos := zero_lt_one
  L_pos := zero_lt_two
  sigma_nonneg := le_rfl
  D_pos := zero_lt_two
  domH_nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  domH_closed := Metric.isClosed_closedBall
  domH_convex := convex_closedBall 0 1
  h_lsc := continuousOn_const.lowerSemicontinuousOn
  h_convex := convexOn_const 0 (convex_closedBall 0 1)
  f_strongConvex := half_norm_sq_strongConvex_on (convex_closedBall 0 1)
  f_hasGradientAt := fun x _ ↦ nonvacuous_half_norm_sq_hasGradientAt x
  gradF_lipschitz := fun x _ y _ ↦ by linarith [norm_nonneg (x - y)]
  domH_diam := fun _ hx _ hy ↦ closedBall_diam_le_two hx hy
  oracleF_unbiased := fun _ _ ↦ by simp
  oracleS_unbiased := fun _ _ ↦ by simp
  oracleS_variance := fun _ _ ↦ by simp
  oracleF_meas := measurable_const.mul (measurable_fst.norm.pow_const 2)
  oracleS_meas := measurable_fst
  gradF_meas := measurable_id
  oracleF_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_integrable := fun _ _ ↦ Integrable.of_finite
  oracleS_sq_integrable := fun _ _ ↦ Integrable.of_finite

private lemma nonvacuousProblem_globalMin : nonvacuousProblem.globalMin = 0 := by
  symm
  refine nonvacuousProblem.globalMin_eq_of_isMinOn
    (show (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall 0 1 from
      Metric.mem_closedBall_self zero_le_one) fun x _ ↦ ?_
  dsimp only [Set.mem_ofPred_eq]
  rw [CompositeObjective.compositeObj_apply, CompositeObjective.compositeObj_apply]
  change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 0
  norm_num

private lemma dirac_iIndepFun_const {ι : Type*} :
    iIndepFun (fun (_ : ι) (_ : Unit) ↦ ()) (Measure.dirac ()) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hall : ∀ idx ∈ S, () ∈ sets idx
  · rw [show (⋂ idx ∈ S, (fun _ : Unit ↦ ()) ⁻¹' sets idx) = Set.univ by ext ⟨⟩; simpa using hall,
      measure_univ]
    exact (Finset.prod_eq_one fun idx hidx ↦ by simp [Set.indicator_of_mem (hall idx hidx)]).symm
  · push Not at hall; obtain ⟨idx₀, hidx₀, hnot⟩ := hall
    have hinter : (⋂ idx ∈ S, (fun _ : Unit ↦ ()) ⁻¹' sets idx) = ∅ := by
      ext ⟨⟩; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ hnot (h idx₀ hidx₀)
    have heach : (fun _ : Unit ↦ ()) ⁻¹' sets idx₀ = ∅ := by ext ⟨⟩; simp [hnot]
    rw [hinter, measure_empty, Finset.prod_eq_zero hidx₀ (by rw [heach, measure_empty])]

/-- Joint non-vacuity witness for `sppm_high_prob_convergence` and `sppm_sample_complexity` on
`nonvacuousProblem` (`\bar{z}_0 = e_1 \ne x_*`, `\varepsilon = 1/10`, `p = 1/2`, `\lambda = 3`). -/
theorem sppm_high_prob_convergence_nonvacuous :
    let prob := nonvacuousProblem
    let zBar₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let wBar : Unit → EuclideanSpace ℝ (Fin 1) := fun _ ↦
      sppmBestIterateW (n := sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2))
        (q := sppmParamQ prob 3 (1 / 10)) prob zBar₀
        (sppmParamAlpha prob 3 (1 / 10)) 3 (sppmParamI prob 3 (1 / 10))
        (sppmParamK prob zBar₀ 3 (1 / 10)) (fun _ _ _ ↦ ()) (fun _ _ _ ↦ ())
        (one_le_sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) (one_le_sppmParamK prob zBar₀ 3 (1 / 10))
    zBar₀ ≠ prob.globalMin ∧
    prob.compositeObj zBar₀ - prob.globalMinVal = 1 / 2 ∧
    (1 - (1 / 2 : ℝ)) ≤
      (Measure.dirac ()).real {_ω | ∃ k ∈ Finset.Icc 1 (sppmParamK prob zBar₀ 3 (1 / 10)),
        prob.compositeObj (sppmIterateW (q := sppmParamQ prob 3 (1 / 10)) prob zBar₀
          (sppmParamAlpha prob 3 (1 / 10)) 3 (sppmParamI prob 3 (1 / 10))
          (fun _ _ _ ↦ ()) (fun _ _ _ ↦ ())
          (one_le_sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) k) -
          prob.globalMinVal ≤ 1 / 10} ∧
    (∀ ω, wBar ω ∈ prob.domH) ∧
    (1 - (1 / 2 : ℝ)) ≤
      (Measure.dirac ()).real {ω | prob.compositeObj (wBar ω) - prob.globalMinVal ≤ 1 / 10} ∧
    (sppmSampleCount (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2))
        (sppmParamQ prob 3 (1 / 10)) (sppmParamI prob 3 (1 / 10))
        (sppmParamK prob zBar₀ 3 (1 / 10)) : ℝ) ≤
      (72 * Real.log
          (2 * (Real.log (1 + prob.μ * prob.D ^ 2 / (21 * (1 / 10))) / Real.log (8 / 7) + 2) /
            (1 / 2)) + 2) *
        (Real.log (1 + prob.μ * prob.D ^ 2 / (21 * (1 / 10))) / Real.log (8 / 7) + 2) *
        (6629 * max prob.condNum (prob.condNum * prob.σ ^ 2 / (prob.μ * (1 / 10))) *
          (Real.log
            (max 1
              (4416 * prob.condNum * (prob.σ * prob.D + prob.L * prob.D ^ 2 / 2) / (1 / 10))) +
            1)) := by
  intro prob zBar₀ wBar
  have hzBar₀ : zBar₀ ∈ prob.domH := by
    rw [show prob.domH = Metric.closedBall 0 1 from rfl, Metric.mem_closedBall, dist_zero_right]
    simp [zBar₀, PiLp.norm_single]
  have hne : zBar₀ ≠ prob.globalMin := by
    rw [show prob.globalMin = 0 from nonvacuousProblem_globalMin]
    intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq; simp [zBar₀] at h0
  have hgap : prob.compositeObj zBar₀ - prob.globalMinVal = 1 / 2 := by
    rw [CompositeObjective.globalMinVal_def,
      show prob.globalMin = 0 from nonvacuousProblem_globalMin,
      CompositeObjective.compositeObj_apply, CompositeObjective.compositeObj_apply]
    change (1 / 2 : ℝ) * ‖zBar₀‖ ^ 2 + 0 -
      ((1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 + 0) = 1 / 2
    simp [zBar₀, PiLp.norm_single]
  have hlaw : (Measure.dirac ()).map (fun _ : Unit ↦ ()) = prob.P := by
    rw [Measure.map_const, measure_univ, one_smul]; rfl
  have hint_F1 : ∀ k < sppmParamK prob zBar₀ 3 (1 / 10), ∀ z ∈ prob.domH,
      ∀ j : Fin (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)),
      Integrable (fun r : EuclideanSpace ℝ (Fin 1) × Unit ↦ prob.F r.1 r.2)
        (((Measure.dirac ()).map (fun _ : Unit ↦
          pssIterateX prob z (sppmParamAlpha prob 3 (1 / 10)) 3 (fun _ ↦ ()) 1)).prod prob.P) :=
    fun _ _ _ _ _ ↦ by
      rw [Measure.map_const, measure_univ, one_smul, show prob.P = Measure.dirac () from rfl,
        Measure.dirac_prod_dirac]
      exact integrable_dirac eNorm_lt_top
  have hcov_le : ∀ k < sppmParamK prob zBar₀ 3 (1 / 10), ∀ z ∈ prob.domH,
      ∀ j : Fin (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)),
      4 * max 0 (ppmGradIterateCov prob z (sppmParamAlpha prob 3 (1 / 10)) 3
        (sppmParamI prob 3 (1 / 10)) (fun _ _ ↦ ()) (Measure.dirac ())) ≤
        sppmParamTau prob (1 / 10) / 2 := fun _ _ _ _ _ ↦ by
    simp only [ppmGradIterateCov_def, integral_dirac, sub_self, inner_zero_left, max_self, mul_zero]
    rw [show sppmParamTau prob (1 / 10) = (1 / 10) / (2 * (12 + 57 * prob.condNum)) from rfl,
      CompositeObjective.condNum_def, show prob.L = 2 from rfl, show prob.μ = 1 from rfl]
    norm_num
  have hκ : 1 ≤ prob.condNum := by
    rw [CompositeObjective.condNum_def, show prob.L = 2 from rfl, show prob.μ = 1 from rfl]
    norm_num
  have hsc := sppm_sample_complexity prob hzBar₀ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [show prob.μ = 1 from rfl]; norm_num) hκ
    (fun _ _ _ ↦ measurable_const) (fun _ _ _ ↦ measurable_const)
    (fun _ _ _ ↦ hlaw) (fun _ _ _ ↦ hlaw) dirac_iIndepFun_const hint_F1 hcov_le
  have hconv : (1 - (1 / 2 : ℝ)) ≤
      (Measure.dirac ()).real {ω | ∃ k ∈ Finset.Icc 1 (sppmParamK prob zBar₀ 3 (1 / 10)),
        prob.compositeObj (sppmIterateW (q := sppmParamQ prob 3 (1 / 10)) prob zBar₀
          (sppmParamAlpha prob 3 (1 / 10)) 3 (sppmParamI prob 3 (1 / 10))
          (fun _ _ _ ↦ ()) (fun _ _ _ ↦ ())
          (one_le_sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) k) -
          prob.globalMinVal ≤ 1 / 10} := by
    refine hsc.2.1.trans (measureReal_mono fun ω hω ↦ Set.mem_ofPred_eq.mpr ?_)
    have hω' := Set.mem_ofPred_eq.mp hω
    rw [sub_le_iff_le_add] at hω'
    obtain ⟨k, hk, hle⟩ :=
      (sppmBestIterateW_le_iff prob zBar₀ _ 3 _ _ _ _ _ _ (1 / 10 + prob.globalMinVal)).mp hω'
    exact ⟨k, hk, sub_le_iff_le_add.mpr hle⟩
  exact ⟨hne, hgap, hconv, hsc.1, hsc.2.1,
    hsc.2.2.2.2.2 (by rw [show prob.μ = 1 from rfl]; norm_num)⟩

private noncomputable def uniformIccNegOneOne : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

private lemma isProbabilityMeasure_uniformIccNegOneOne :
    IsProbabilityMeasure uniformIccNegOneOne where
  measure_univ := by
    rw [uniformIccNegOneOne, smul_apply, Measure.restrict_apply .univ, Set.univ_inter,
      Real.volume_Icc, smul_eq_mul, show (1 : ℝ) - -1 = 2 by norm_num,
      show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num,
      show (1 / 2 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ from one_div 2]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def clipUnit (ξ : ℝ) : ℝ := max (-1 : ℝ) (min (1 : ℝ) ξ)

private lemma abs_clipUnit_le_one (ξ : ℝ) : |clipUnit ξ| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clipUnit_sq_le_one (ξ : ℝ) : clipUnit ξ ^ 2 ≤ 1 := by
  rw [← sq_abs, sq]
  exact (mul_le_mul (abs_clipUnit_le_one ξ) (abs_clipUnit_le_one ξ)
    (abs_nonneg _) zero_le_one).trans (by norm_num)

private lemma measurable_clipUnit : Measurable clipUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).measurable

private lemma integral_clipUnit_uniform : ∫ ξ, clipUnit ξ ∂uniformIccNegOneOne = 0 := by
  have : IsProbabilityMeasure uniformIccNegOneOne := isProbabilityMeasure_uniformIccNegOneOne
  have hmap : uniformIccNegOneOne.map Neg.neg = uniformIccNegOneOne := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, uniformIccNegOneOne, smul_apply, smul_apply,
      Measure.restrict_apply (measurable_neg hs), Measure.restrict_apply hs]
    have hpre : Neg.neg ⁻¹' s ∩ Set.Icc (-1 : ℝ) 1 = Neg.neg ⁻¹' (s ∩ Set.Icc (-1 : ℝ) 1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ ⟨by linarith, by linarith⟩⟩
    rw [hpre, ← Measure.map_apply measurable_neg (hs.inter measurableSet_Icc),
      Measure.map_neg_eq_self (volume : Measure ℝ)]
  have h1 : ∫ ξ, clipUnit ξ ∂uniformIccNegOneOne = ∫ ξ, clipUnit (-ξ) ∂uniformIccNegOneOne := by
    conv_lhs => rw [← hmap, integral_map measurable_neg.aemeasurable
      measurable_clipUnit.aestronglyMeasurable]
  have hodd : ∀ ξ : ℝ, clipUnit (-ξ) = -clipUnit ξ := fun ξ ↦ by
    simp only [clipUnit, min_def, max_def]; split_ifs <;> linarith
  rw [integral_congr_ae (ae_of_all _ hodd), integral_neg] at h1; linarith

private lemma integrable_clipUnit_uniform : Integrable clipUnit uniformIccNegOneOne := by
  have : IsProbabilityMeasure uniformIccNegOneOne := isProbabilityMeasure_uniformIccNegOneOne
  exact Integrable.of_bound measurable_clipUnit.aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ by simpa [Real.norm_eq_abs] using abs_clipUnit_le_one ξ)

private lemma integrable_clipUnit_sq_uniform :
    Integrable (fun ξ ↦ clipUnit ξ ^ 2) uniformIccNegOneOne := by
  have : IsProbabilityMeasure uniformIccNegOneOne := isProbabilityMeasure_uniformIccNegOneOne
  exact Integrable.of_bound (measurable_clipUnit.pow_const 2).aestronglyMeasurable 1
    (ae_of_all _ fun ξ ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact clipUnit_sq_le_one ξ)

private lemma clip_single_eq {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    x + EuclideanSpace.single j (clipUnit ξ) =
      x + clipUnit ξ • EuclideanSpace.single j (1 : ℝ) := by
  ext i; by_cases hi : i = j <;> simp [hi]

private lemma clip_norm_sq_eq {d : ℕ} (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) :
    ‖x + EuclideanSpace.single j (clipUnit ξ) - x‖ ^ 2 = clipUnit ξ ^ 2 := by
  rw [add_sub_cancel_left, PiLp.norm_single, Real.norm_eq_abs, sq_abs]

private noncomputable def mkContinuousClipProblem {d : ℕ} (j : Fin d)
    (domH : Set (EuclideanSpace ℝ (Fin d))) (hne : domH.Nonempty) (hcl : IsClosed domH)
    (hcv : Convex ℝ domH) (hdiam : ∀ x ∈ domH, ∀ y ∈ domH, ‖x - y‖ ≤ 2) :
    CompositeObjective d ℝ where
  f := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  h := fun _ ↦ 0
  domH := domH
  gradF := fun x ↦ x
  F := fun x ξ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 + clipUnit ξ * x j
  s := fun x ξ ↦ x + EuclideanSpace.single j (clipUnit ξ)
  P := uniformIccNegOneOne
  μ := 1
  L := 2
  σ := 1
  D := 2
  isProbabilityMeasure_P := isProbabilityMeasure_uniformIccNegOneOne
  mu_pos := zero_lt_one
  L_pos := zero_lt_two
  sigma_nonneg := zero_le_one
  D_pos := zero_lt_two
  domH_nonempty := hne
  domH_closed := hcl
  domH_convex := hcv
  h_lsc := continuousOn_const.lowerSemicontinuousOn
  h_convex := convexOn_const 0 hcv
  f_strongConvex := half_norm_sq_strongConvex_on hcv
  f_hasGradientAt := fun x _ ↦ nonvacuous_half_norm_sq_hasGradientAt x
  gradF_lipschitz := fun x _ y _ ↦ by linarith [norm_nonneg (x - y)]
  domH_diam := hdiam
  oracleF_unbiased := fun x _ ↦ by
    have : IsProbabilityMeasure uniformIccNegOneOne := isProbabilityMeasure_uniformIccNegOneOne
    rw [integral_add (integrable_const _) (integrable_clipUnit_uniform.mul_const _),
      integral_const, integral_mul_const, integral_clipUnit_uniform]; simp
  oracleS_unbiased := fun x _ ↦ by
    have : IsProbabilityMeasure uniformIccNegOneOne := isProbabilityMeasure_uniformIccNegOneOne
    simp_rw [clip_single_eq]
    rw [integral_add (integrable_const x) (integrable_clipUnit_uniform.smul_const _),
      integral_const, integral_smul_const, integral_clipUnit_uniform]; simp
  oracleS_variance := fun x _ ↦ by
    have : IsProbabilityMeasure uniformIccNegOneOne := isProbabilityMeasure_uniformIccNegOneOne
    simp_rw [clip_norm_sq_eq]
    exact (integral_mono integrable_clipUnit_sq_uniform (integrable_const 1)
      clipUnit_sq_le_one).trans (by simp)
  oracleF_meas := by
    change Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + clipUnit p.2 * p.1 j)
    exact (measurable_const.mul (measurable_fst.norm.pow_const 2)).add
      ((measurable_clipUnit.comp measurable_snd).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp measurable_fst))
  oracleS_meas := by
    rw [show Function.uncurry (fun (x : EuclideanSpace ℝ (Fin d)) (ξ : ℝ) ↦
        x + EuclideanSpace.single j (clipUnit ξ)) =
        fun p ↦ p.1 + clipUnit p.2 • EuclideanSpace.single j (1 : ℝ) from
      funext fun ⟨x, ξ⟩ ↦ clip_single_eq j x ξ]
    exact measurable_fst.add ((measurable_clipUnit.comp measurable_snd).smul_const _)
  gradF_meas := measurable_id
  oracleF_integrable := fun _ _ ↦ by
    have : IsProbabilityMeasure uniformIccNegOneOne := isProbabilityMeasure_uniformIccNegOneOne
    exact (integrable_const _).add (integrable_clipUnit_uniform.mul_const _)
  oracleS_integrable := fun x _ ↦ by
    have : IsProbabilityMeasure uniformIccNegOneOne := isProbabilityMeasure_uniformIccNegOneOne
    simp_rw [clip_single_eq]
    exact (integrable_const x).add (integrable_clipUnit_uniform.smul_const _)
  oracleS_sq_integrable := fun x _ ↦ by
    simp_rw [clip_norm_sq_eq]; exact integrable_clipUnit_sq_uniform

private lemma iIndepFun_infinitePi_id {ι : Type*} (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) (Measure.infinitePi μ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hinter : (⋂ i ∈ S, (fun ω : ι → ℝ ↦ ω i) ⁻¹' sets i) =
      (S : Set ι).pi (fun i ↦ if hi : i ∈ S then sets i else Set.univ) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    exact forall₂_congr fun i hi ↦ by simp [hi]
  rw [hinter, Measure.infinitePi_pi μ (fun i hi ↦ by simp [hi, hsets i hi])]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [hi, ↓reduceDIte]
  rw [← Measure.infinitePi_map_eval μ i, Measure.map_apply (measurable_pi_apply i) (hsets i hi)]

/-- Concrete 2D continuous-noise `CompositeObjective` (`Ω = ℝ`, uniform on `[-1, 1]`, `\mu = 1`,
`L = 2`, `\kappa = 2`, `\sigma = 1 > 0`, `D = 2`, `\mathrm{dom}\, h = [-1, 1] \times \{0\}`). -/
noncomputable def continuousNoiseProblem : CompositeObjective 2 ℝ :=
  mkContinuousClipProblem (1 : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0} ⟨0, by simp⟩
    (by
      rw [show {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 = 0} =
          ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Set.Icc (-1 : ℝ) 1) ∩
            ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' {0}) by ext x; simp]
      exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)))
    (fun x hx y hy a b ha hb hab ↦ by
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
      exact ⟨convex_Icc (-1 : ℝ) 1 hx.1 hy.1 ha hb hab, by rw [hx.2, hy.2]; ring⟩)
    (fun x hx y hy ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
      have hdiff : |x 0 - y 0| ≤ 2 :=
        abs_le.mpr ⟨by linarith [hx.1.1, hy.1.2], by linarith [hx.1.2, hy.1.1]⟩
      have hsq : ‖x - y‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, hx.2, hy.2,
          sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      exact (Real.sqrt_sq (norm_nonneg _)).symm.le.trans (Real.sqrt_le_iff.mpr ⟨by norm_num, hsq⟩))

private lemma continuousNoiseProblem_globalMin : continuousNoiseProblem.globalMin = 0 := by
  symm
  refine continuousNoiseProblem.globalMin_eq_of_isMinOn
    (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ continuousNoiseProblem.domH from ⟨by norm_num, rfl⟩)
    fun x _ ↦ ?_
  dsimp only [Set.mem_ofPred_eq]
  rw [CompositeObjective.compositeObj_apply, CompositeObjective.compositeObj_apply]
  change (1 / 2 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + 0 ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2 + 0
  norm_num

private lemma continuousNoise_pssSubproblemMinimizer_eq (x₀ : EuclideanSpace ℝ (Fin 2))
    {lam : ℝ} (hlam : 0 < lam) (S : EuclideanSpace ℝ (Fin 2)) :
    pssSubproblemMinimizer continuousNoiseProblem x₀ lam S =
      pssSubproblemMinimizer continuousNoiseProblem x₀ lam (EuclideanSpace.single 0 (S 0)) := by
  set xStar := pssSubproblemMinimizer continuousNoiseProblem x₀ lam S
  have hxStar_mem := pssSubproblemMinimizer_mem continuousNoiseProblem x₀ hlam S
  have hobj_eq : ∀ x ∈ continuousNoiseProblem.domH,
      pssSubproblemObj continuousNoiseProblem x₀ lam S x =
        pssSubproblemObj continuousNoiseProblem x₀ lam (EuclideanSpace.single 0 (S 0)) x :=
    fun x hx ↦ by
      simp only [pssSubproblemObj_def, PiLp.inner_apply, Fin.sum_univ_two, hx.2, inner_zero_right,
        PiLp.single_apply, Fin.isValue, ↓reduceIte]
  have hxStar_min' :
      IsMinOn (pssSubproblemObj continuousNoiseProblem x₀ lam (EuclideanSpace.single 0 (S 0)))
        continuousNoiseProblem.domH xStar := fun x hx ↦ by
    have hle := pssSubproblemMinimizer_isMinOn continuousNoiseProblem x₀ hlam S hx
    dsimp only [Set.mem_ofPred_eq] at hle ⊢
    rwa [← hobj_eq x hx, ← hobj_eq xStar hxStar_mem]
  exact (existsUnique_isMinOn_pssSubproblemObj continuousNoiseProblem x₀ hlam
    (EuclideanSpace.single 0 (S 0))).unique ⟨hxStar_mem, hxStar_min'⟩
    ⟨pssSubproblemMinimizer_mem continuousNoiseProblem x₀ hlam _,
     pssSubproblemMinimizer_isMinOn continuousNoiseProblem x₀ hlam _⟩

private lemma continuousNoise_pss_eq_const (z : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (ξ : ℕ → ℝ) :
    ∀ i : ℕ, 1 ≤ i →
      (pssGradSeq continuousNoiseProblem z α lam ξ i) 0 =
        (pssGradSeq continuousNoiseProblem z α lam (fun _ ↦ 0) i) 0 ∧
      pssIterateX continuousNoiseProblem z α lam ξ i =
        pssIterateX continuousNoiseProblem z α lam (fun _ ↦ 0) i ∧
      pssIterateY continuousNoiseProblem z α lam ξ i =
        pssIterateY continuousNoiseProblem z α lam (fun _ ↦ 0) i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    have hS0 : (pssGradSeq continuousNoiseProblem z α lam ξ 1) 0 =
        (pssGradSeq continuousNoiseProblem z α lam (fun _ ↦ 0) 1) 0 := by
      rw [pssGradSeq_one, pssGradSeq_one]; rfl
    have hX : pssIterateX continuousNoiseProblem z α lam ξ 1 =
        pssIterateX continuousNoiseProblem z α lam (fun _ ↦ 0) 1 := by
      rw [pssIterateX_one, pssIterateX_one, continuousNoise_pssSubproblemMinimizer_eq z hlam,
        continuousNoise_pssSubproblemMinimizer_eq z hlam (pssGradSeq _ z α lam _ 1), hS0]
    exact ⟨hS0, hX, by rw [pssIterateY_one, pssIterateY_one, hX]⟩
  | succ k hk ih =>
    obtain ⟨hSk, hXk, hYk⟩ := ih; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hs0 : ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), (continuousNoiseProblem.s x r) 0 = x 0 :=
      fun x r ↦ by change x 0 + (EuclideanSpace.single (1 : Fin 2) (clipUnit r)) 0 = x 0; simp
    have hS_next : (pssGradSeq continuousNoiseProblem z α lam ξ (m + 2)) 0 =
        (pssGradSeq continuousNoiseProblem z α lam (fun _ ↦ 0) (m + 2)) 0 := by
      rw [pssGradSeq_succ, pssGradSeq_succ]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs0, hSk, hXk]
    have hX_next : pssIterateX continuousNoiseProblem z α lam ξ (m + 2) =
        pssIterateX continuousNoiseProblem z α lam (fun _ ↦ 0) (m + 2) := by
      rw [pssIterateX_succ, pssIterateX_succ, continuousNoise_pssSubproblemMinimizer_eq z hlam,
        continuousNoise_pssSubproblemMinimizer_eq z hlam (pssGradSeq _ z α lam _ (m + 2)), hS_next]
    exact ⟨hS_next, hX_next, by rw [pssIterateY_succ, pssIterateY_succ, hYk, hX_next]⟩

/-- Non-vacuity witness for `sppm_high_prob_convergence` on uncountable `Ω = ℝ`
(`continuousNoiseProblem`, `\sigma = 1 > 0`, `\bar{z}_0 = e_1 \ne x_*`, `\varepsilon = 1/10`). -/
theorem sppm_continuous_noise_nonvacuous :
    let prob := continuousNoiseProblem
    let zBar₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let ι := ℕ × (Fin (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) × ℕ ⊕
      Fin (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) × Fin (sppmParamQ prob 3 (1 / 10)))
    let P₀ : Measure (ι → ℝ) := Measure.infinitePi (fun _ ↦ prob.P)
    0 < prob.σ ∧ zBar₀ ≠ prob.globalMin ∧
    1 - (1 / 2 : ℝ) ≤
      P₀.real {ω | ∃ k ∈ Finset.Icc 1 (sppmParamK prob zBar₀ 3 (1 / 10)),
        prob.compositeObj (sppmIterateW (q := sppmParamQ prob 3 (1 / 10)) prob zBar₀
          (sppmParamAlpha prob 3 (1 / 10)) 3 (sppmParamI prob 3 (1 / 10))
          (fun m j i ↦ ω (m, Sum.inl (j, i))) (fun m j i ↦ ω (m, Sum.inr (j, i)))
          (one_le_sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) k) -
          prob.globalMinVal ≤ 1 / 10} := by
  intro prob zBar₀ ι P₀
  have hzBar₀ : zBar₀ ∈ prob.domH := show zBar₀ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ zBar₀ 1 = 0 from
    ⟨by simp [zBar₀], by simp [zBar₀]⟩
  have hne : zBar₀ ≠ prob.globalMin := by
    rw [show prob.globalMin = 0 from continuousNoiseProblem_globalMin]
    intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [zBar₀] at h0
  let ξ_pss : ℕ → Fin (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) → ℕ → (ι → ℝ) → ℝ :=
    fun k j i ω ↦ ω (k, Sum.inl (j, i))
  let ξ_rge : ℕ → Fin (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) →
      Fin (sppmParamQ prob 3 (1 / 10)) → (ι → ℝ) → ℝ :=
    fun k j i ω ↦ ω (k, Sum.inr (j, i))
  have hξ_indep : iIndepFun (fun idx : ι ↦
      Sum.elim (Function.uncurry (ξ_pss idx.1)) (Function.uncurry (ξ_rge idx.1)) idx.2) P₀ := by
    rw [show (fun idx : ι ↦ Sum.elim (Function.uncurry (ξ_pss idx.1))
        (Function.uncurry (ξ_rge idx.1)) idx.2) = fun idx (ω : ι → ℝ) ↦ ω idx from by
      funext idx ω; rcases idx with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> rfl]
    exact iIndepFun_infinitePi_id _
  have hint_F1 : ∀ k < sppmParamK prob zBar₀ 3 (1 / 10), ∀ z ∈ prob.domH,
      ∀ j : Fin (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)),
      Integrable (fun r : EuclideanSpace ℝ (Fin 2) × ℝ ↦ prob.F r.1 r.2)
        ((P₀.map (fun ω ↦ pssIterateX prob z (sppmParamAlpha prob 3 (1 / 10)) 3
          (fun m ↦ ξ_pss k j m ω) 1)).prod prob.P) := by
    intro k _ z _ j
    let x₁ := pssIterateX prob z (sppmParamAlpha prob 3 (1 / 10)) 3 (fun _ ↦ 0) 1
    rw [show (fun ω ↦ pssIterateX prob z (sppmParamAlpha prob 3 (1 / 10)) 3
          (fun m ↦ ξ_pss k j m ω) 1) = fun _ ↦ x₁ from
        funext fun ω ↦ (continuousNoise_pss_eq_const z (sppmParamAlpha prob 3 (1 / 10))
          (by norm_num : (0 : ℝ) < 3) _ 1 le_rfl).2.1,
      Measure.map_const, measure_univ, one_smul]
    have hae : ∀ᵐ r ∂((Measure.dirac x₁).prod prob.P), r.1 = x₁ := by
      rw [ae_iff, show {r : EuclideanSpace ℝ (Fin 2) × ℝ | ¬ r.1 = x₁} = {x₁}ᶜ ×ˢ Set.univ by
        ext r; simp, Measure.prod_prod]; simp
    refine Integrable.mono' (integrable_const ((1 / 2 : ℝ) * ‖x₁‖ ^ 2 + |x₁ 1|))
      prob.oracleF_meas.aestronglyMeasurable (hae.mono fun r hr ↦ ?_)
    rw [hr, show prob.F x₁ r.2 = (1 / 2 : ℝ) * ‖x₁‖ ^ 2 + clipUnit r.2 * x₁ 1 from rfl,
      Real.norm_eq_abs]
    have hle := mul_le_of_le_one_left (abs_nonneg (x₁ 1)) (abs_clipUnit_le_one r.2)
    rw [← abs_mul] at hle
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hκ : 1 ≤ prob.condNum := by
    rw [CompositeObjective.condNum_def, show prob.L = 2 from rfl, show prob.μ = 1 from rfl]
    norm_num
  have hlam_mu : 3 ≤ (3 : ℝ) * prob.μ := by rw [show prob.μ = 1 from rfl]; norm_num
  obtain ⟨_, hτ_eq, hM1, hα0, hα1, htau_step, hI1, htol_le, hq1, hq_ge, _⟩ :=
    sppm_decoupled_parameter_bounds prob zBar₀ (lam := 3) (ε := 1 / 10) (p := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hκ
  have hτ_bound : ∀ k < sppmParamK prob zBar₀ 3 (1 / 10), ∀ z ∈ prob.domH,
      ∀ j : Fin (sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)),
      8 * ppmTolM prob (sppmParamAlpha prob 3 (1 / 10)) 3
          (sppmParamM prob 3 (1 / 10)) (sppmParamI prob 3 (1 / 10)) +
        4 * max 0 (ppmGradIterateCov prob z (sppmParamAlpha prob 3 (1 / 10)) 3
          (sppmParamI prob 3 (1 / 10)) (fun m ↦ ξ_pss k j m) P₀) ≤
        sppmParamTau prob (1 / 10) := fun k _ z _ j ↦ by
    have hcov_zero : ppmGradIterateCov prob z (sppmParamAlpha prob 3 (1 / 10)) 3
        (sppmParamI prob 3 (1 / 10)) (fun m ↦ ξ_pss k j m) P₀ = 0 := by
      rw [ppmGradIterateCov_def]
      have hx_const : ∀ ω : ι → ℝ,
          pssIterateX prob z (sppmParamAlpha prob 3 (1 / 10)) 3 (fun m ↦ ξ_pss k j m ω)
            (sppmParamI prob 3 (1 / 10) + 1) =
          pssIterateX prob z (sppmParamAlpha prob 3 (1 / 10)) 3 (fun _ ↦ 0)
            (sppmParamI prob 3 (1 / 10) + 1) := fun ω ↦
        (continuousNoise_pss_eq_const z (sppmParamAlpha prob 3 (1 / 10))
          (by norm_num : (0 : ℝ) < 3) _ (sppmParamI prob 3 (1 / 10) + 1) (by omega)).2.1
      simp_rw [hx_const]
      simp [Measure.real]
    rw [hcov_zero, max_self, mul_zero, add_zero]; exact htol_le.trans (by linarith)
  exact ⟨by rw [show prob.σ = 1 from rfl]; exact zero_lt_one, hne,
    sppm_high_prob_convergence (K := sppmParamK prob zBar₀ 3 (1 / 10))
      (n := sppmParamN prob zBar₀ 3 (1 / 10) (1 / 2)) (q := sppmParamQ prob 3 (1 / 10))
      (I := sppmParamI prob 3 (1 / 10)) (P₀ := P₀) prob hzBar₀ hα0 hα1 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hq1 hM1 hI1 hlam_mu hκ htau_step hq_ge hτ_eq.le
      le_rfl le_rfl
      (fun _ _ _ ↦ measurable_pi_apply _) (fun _ _ _ ↦ measurable_pi_apply _)
      (fun _ _ _ ↦ Measure.infinitePi_map_eval _ _) (fun _ _ _ ↦ Measure.infinitePi_map_eval _ _)
      hξ_indep hint_F1 hτ_bound⟩

/-- Concrete 1D continuous-noise `CompositeObjective` (`Ω = ℝ`, `\sigma = 1 > 0`,
`\mathrm{dom}\, h = [-1, 1]`) for `sppm_single_iter_bound_random` with uncountable `Z`. -/
noncomputable def continuous1DProblem : CompositeObjective 1 ℝ :=
  mkContinuousClipProblem (0 : Fin 1) (Metric.closedBall 0 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall (convex_closedBall 0 1)
    (fun _ hx _ hy ↦ closedBall_diam_le_two hx hy)

/-- Witness for `sppm_single_iter_bound_random` on 1D continuous `Ω = ℝ` noise (`σ = 1 > 0`)
with uncountable-range random proximal center `Z : Ω₀ → EuclideanSpace ℝ (Fin 1)`. -/
theorem sppm_single_iter_bound_continuous_random :
    let prob := continuous1DProblem
    let lam : ℝ := 3
    let I : ℕ := 1
    let n : ℕ := 100
    let α : ℝ := 13 / 15
    let τ : ℝ := 8 * ppmTol prob α lam I + 16 / 3
    let q : ℕ := Nat.ceil (18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ)) + 1
    let ι := Option (Fin n × ℕ ⊕ Fin n × Fin q)
    let P₀ : Measure (ι → ℝ) := Measure.infinitePi (fun _ ↦ prob.P)
    let Z : (ι → ℝ) → EuclideanSpace ℝ (Fin 1) :=
      fun ω ↦ EuclideanSpace.single (0 : Fin 1) (max (-1 : ℝ) (min (1 : ℝ) (ω none)))
    ¬ (Set.range Z).Countable ∧
    1 - 2 * Real.exp (-(n : ℝ) / 72) ≤
      P₀.real {ω |
        let out := pbOutput prob lam (Z ω)
          (sppmStepCandidates prob (Z ω) α lam I (fun j m ↦ ω (some (Sum.inl (j, m)))))
          (fun j i ↦ ω (some (Sum.inr (j, i)))) (by norm_num)
        prob.compositeObj out.2 - prob.globalMinVal -
          (1 / (2 * lam)) * ‖prob.globalMin - Z ω‖ ^ 2 +
          (1 + lam * prob.μ) / (lam * (4 + lam * prob.μ)) * ‖prob.globalMin - out.1‖ ^ 2 ≤
        12 * τ + 57 * prob.condNum * τ} := by
  intro prob lam I n α τ q ι P₀ Z
  have hZ_clip : ∀ ω, Z ω = EuclideanSpace.single (0 : Fin 1) (clipUnit (ω none)) := fun _ ↦ rfl
  have hZ_uncountable : ¬ (Set.range Z).Countable := fun hcnt ↦ by
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) '' Set.range Z := by
      intro r hr
      refine ⟨Z (fun _ ↦ r), ⟨fun _ ↦ r, rfl⟩, ?_⟩
      simp [Z, min_eq_right hr.2, max_eq_right hr.1]
    have h0 := ((hcnt.image fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0).mono hsub).measure_zero
      (volume : Measure ℝ)
    rw [Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num] at h0; exact absurd h0 (by simp)
  have hZ_meas : Measurable Z := by
    rw [show Z = fun ω : ι → ℝ ↦ clipUnit (ω none) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
      funext fun ω ↦ by ext i; fin_cases i; simp [hZ_clip, clipUnit]]
    exact (measurable_clipUnit.comp (measurable_pi_apply none)).smul_const _
  have hZ_mem : ∀ ω, Z ω ∈ prob.domH := fun ω ↦ by
    rw [show prob.domH = Metric.closedBall 0 1 from rfl, Metric.mem_closedBall,
      dist_zero_right, hZ_clip, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_clipUnit_le_one (ω none)
  have hα0 : (0 : ℝ) < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hκ : 1 ≤ prob.condNum := by
    rw [CompositeObjective.condNum_def, show prob.L = 2 from rfl, show prob.μ = 1 from rfl]
    norm_num
  have htau_step : pssStepsizeCond I lam prob.L α := by
    rw [pssStepsizeCond_iff, show prob.L = 2 from rfl]; norm_num [I, lam, α]
  have hq_bound : 18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ) ≤ (q : ℝ) := by
    dsimp only [q]; push_cast
    linarith [Nat.le_ceil (18 * (1 + lam * prob.μ) * prob.σ ^ 2 / (lam * prob.L ^ 2 * τ))]
  let ξ_pss : Fin n → ℕ → (ι → ℝ) → ℝ := fun j m ω ↦ ω (some (Sum.inl (j, m)))
  let ξ_rge : Fin n → Fin q → (ι → ℝ) → ℝ := fun j i ω ↦ ω (some (Sum.inr (j, i)))
  have hcoord_indep := iIndepFun_infinitePi_id (fun _ : ι ↦ prob.P)
  have hξ_indep : iIndepFun (Sum.elim (Function.uncurry ξ_pss) (Function.uncurry ξ_rge)) P₀ := by
    rw [show Sum.elim (Function.uncurry ξ_pss) (Function.uncurry ξ_rge) =
        fun idx (ω : ι → ℝ) ↦ ω (some idx) from by
      funext idx ω; rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl]
    exact hcoord_indep.precomp (g := some) (fun _ _ h ↦ Option.some.inj h)
  have hindep_ZW : IndepFun Z
      (fun ω (idx : Fin n × ℕ ⊕ Fin n × Fin q) ↦
        Sum.elim (Function.uncurry ξ_pss) (Function.uncurry ξ_rge) idx ω) P₀ := by
    let S : Bool → Set ι := fun b ↦ if b then {none} else Set.range some
    have hdisj : Pairwise (Function.onFun Disjoint S) := fun b₁ b₂ hne ↦ by
      rw [Function.onFun, Set.disjoint_left]
      cases b₁ <;> cases b₂ <;> simp only [S, Bool.false_eq_true, ↓reduceIte,
        Set.mem_singleton_iff, Set.mem_range]
      · exact absurd rfl hne
      · rintro _ ⟨_, h⟩ rfl; cases h
      · rintro _ rfl ⟨_, h⟩; cases h
      · exact absurd rfl hne
    have hfam := (iIndepFun_family_of_disjoint hcoord_indep
      (fun idx ↦ measurable_pi_apply idx) hdisj).indepFun (by decide : true ≠ false)
    rw [show Z = (fun u : S true → ℝ ↦
          clipUnit (u ⟨none, rfl⟩) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∘
        fun ω (p : S true) ↦ ω p.1 from by ext ω i; fin_cases i; simp [hZ_clip, clipUnit],
      show (fun ω (idx : Fin n × ℕ ⊕ Fin n × Fin q) ↦
          Sum.elim (Function.uncurry ξ_pss) (Function.uncurry ξ_rge) idx ω) =
        (fun (u : S false → ℝ) idx ↦ u ⟨some idx, ⟨idx, rfl⟩⟩) ∘ fun ω (p : S false) ↦ ω p.1 from
        by ext ω idx; rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl]
    exact hfam.comp ((measurable_clipUnit.comp (measurable_pi_apply _)).smul_const _)
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hint_F1 : ∀ z ∈ prob.domH, ∀ j : Fin n,
      Integrable (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ prob.F p.1 p.2)
        ((P₀.map (fun ω ↦ pssIterateX prob z α lam (fun m ↦ ξ_pss j m ω) 1)).prod prob.P) := by
    intro z hz j
    have hae : ∀ᵐ p ∂((P₀.map (fun ω ↦ pssIterateX prob z α lam (fun m ↦ ξ_pss j m ω) 1)).prod
        prob.P), p.1 ∈ prob.domH := by
      rw [ae_iff, show {p : EuclideanSpace ℝ (Fin 1) × ℝ | ¬ p.1 ∈ prob.domH} =
        prob.domHᶜ ×ˢ Set.univ by ext p; simp, Measure.prod_prod, Measure.map_apply
        (measurable_pssIterateX prob z α hlam (fun _ ↦ measurable_pi_apply _) 1)
        prob.domH_closed.measurableSet.compl]
      simp [show (fun ω ↦ pssIterateX prob z α lam (fun m ↦ ξ_pss j m ω) 1) ⁻¹' prob.domHᶜ = ∅ by
        ext ω; simp [(pssIterate_mem prob hz hα0.le hα1.le hlam _ 1).1]]
    refine Integrable.mono' (integrable_const (3 / 2 : ℝ)) prob.oracleF_meas.aestronglyMeasurable
      (hae.mono fun p hp ↦ ?_)
    rw [show prob.domH = Metric.closedBall 0 1 from rfl, Metric.mem_closedBall,
      dist_zero_right] at hp
    have hp0_abs : |p.1 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p.1 0).trans hp
    rw [show prob.F p.1 p.2 = (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + clipUnit p.2 * p.1 0 from rfl,
      Real.norm_eq_abs]
    have h1 : |(1 / 2 : ℝ) * ‖p.1‖ ^ 2| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity), sq]
      have := mul_le_mul hp hp (norm_nonneg _) zero_le_one; linarith
    have h2 : |clipUnit p.2 * p.1 0| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_clipUnit_le_one p.2) hp0_abs (abs_nonneg _) zero_le_one).trans
        (one_mul 1).le
    exact (abs_add_le _ _).trans (by linarith)
  have hτ_bound : ∀ z ∈ prob.domH, ∀ j : Fin n,
      8 * ppmTol prob α lam I +
        4 * max 0 (ppmGradIterateCov prob z α lam I (fun m ↦ ξ_pss j m) P₀) ≤ τ := fun z hz j ↦ by
    have hcov_le : ppmGradIterateCov prob z α lam I (fun m ↦ ξ_pss j m) P₀ ≤ 4 / lam := by
      rw [ppmGradIterateCov_def]
      let vK : (ι → ℝ) → EuclideanSpace ℝ (Fin 1) := fun ω ↦
        ppmSubgrad lam z (pssIterateX prob z α lam (fun m ↦ ξ_pss j m ω) (I + 1))
      have hv_bound : ∀ ω, ‖vK ω‖ ≤ 2 / lam := fun ω ↦ by
        rw [show vK ω = (1 / lam) • _ from ppmSubgrad_def lam z _, norm_smul,
          Real.norm_of_nonneg (by positivity), show (2 / lam : ℝ) = (1 / lam) * prob.D from by
            rw [show prob.D = 2 from rfl]; ring]
        exact mul_le_mul_of_nonneg_left (prob.domH_diam z hz _
          (pssIterate_mem prob hz hα0.le hα1.le hlam _ (I + 1)).1) (by positivity)
      have hvBar_bound : ‖∫ ω, vK ω ∂P₀‖ ≤ 2 / lam := by
        simpa using norm_integral_le_of_norm_le_const (ae_of_all P₀ hv_bound)
      have hip_bound : ∀ ω, ‖⟪vK ω - ∫ ω', vK ω' ∂P₀,
          pssIterateY prob z α lam (fun m ↦ ξ_pss j m ω) (I + 1)⟫_ℝ‖ ≤ 4 / lam := fun ω ↦ by
        have hw := (pssIterate_mem prob hz hα0.le hα1.le hlam (fun m ↦ ξ_pss j m ω) (I + 1)).2
        rw [show prob.domH = Metric.closedBall 0 1 from rfl, Metric.mem_closedBall,
          dist_zero_right] at hw
        calc ‖⟪vK ω - ∫ ω', vK ω' ∂P₀,
              pssIterateY prob z α lam (fun m ↦ ξ_pss j m ω) (I + 1)⟫_ℝ‖
            ≤ ‖vK ω - ∫ ω', vK ω' ∂P₀‖ *
                ‖pssIterateY prob z α lam (fun m ↦ ξ_pss j m ω) (I + 1)‖ := norm_inner_le_norm _ _
          _ ≤ (‖vK ω‖ + ‖∫ ω', vK ω' ∂P₀‖) * 1 :=
              mul_le_mul (norm_sub_le _ _) hw (norm_nonneg _) (by positivity)
          _ ≤ (2 / lam + 2 / lam) * 1 := by gcongr; exact hv_bound ω
          _ = 4 / lam := by ring
      exact (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (ae_of_all P₀ hip_bound))
    rw [show 4 / lam = 4 / 3 by norm_num [lam]] at hcov_le
    dsimp only [τ]; linarith [max_le (by norm_num : (0 : ℝ) ≤ 4 / 3) hcov_le]
  have hq1 : 1 ≤ q := by dsimp only [q]; exact Nat.le_add_left 1 _
  refine ⟨hZ_uncountable, ?_⟩
  exact sppm_single_iter_bound_random (d := 1) (n := n) (q := q) (I := I) (Ω := ℝ)
    (Ω₀ := ι → ℝ) prob hZ_meas hZ_mem hα0 hα1 hlam (by norm_num) hq1 le_rfl hκ htau_step
    hq_bound (fun _ _ ↦ measurable_pi_apply _) (fun _ _ ↦ measurable_pi_apply _)
    (fun _ _ ↦ Measure.infinitePi_map_eval _ _) (fun _ _ ↦ Measure.infinitePi_map_eval _ _)
    hξ_indep hindep_ZW hint_F1 hτ_bound

end NonVacuity

end Papers.arxiv_2402_08992
