module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Asymmetry of the Relative Entropy in the Regularization of
   Empirical Risk Minimization", arXiv:2410.02833, https://arxiv.org/abs/2410.02833. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_02833.Asymptotics

/-!
# Asymmetry Between Type-I and Type-II ERM-RER

This module formalizes Sections VII.A–VII.B and Appendices Q–S of Daunas, Esnaola, Perlaza,
and Poor (2024), establishing the interplay between relative-entropy asymmetry and empirical
risk transformations connecting the Type-I and Type-II ERM-RER optimization problems.

## Main declarations

* `Papers.arxiv_2410_02833.logEmpiricalRiskFn`, `Papers.arxiv_2410_02833.invExpEmpiricalRiskFn`,
  `invExpShiftedRiskFn`: transformed empirical risk functions $V_{Q,z,\lambda}$
  and $W_{Q,z,\lambda}$, together with the strictly positive shifted transform
  $\bar{K}_{Q,z}(\lambda) + W_{Q,z,\lambda}$.
* `Papers.arxiv_2410_02833.gibbsPartition_logEmpiricalRiskFn`,
  `Papers.arxiv_2410_02833.logPartition_logEmpiricalRiskFn`,
  `Papers.arxiv_2410_02833.helmholtzFreeEnergy_logEmpiricalRiskFn`,
  `Papers.arxiv_2410_02833.gibbsMeasure_logEmpiricalRiskFn_eq_type2Optimal`,
  `Papers.arxiv_2410_02833.integrable_logEmpiricalRiskFn_type2Optimal`,
  `Papers.arxiv_2410_02833.klDiv_type2Optimal_Q_ne_top`,
  `Papers.arxiv_2410_02833.isGibbsMinimizer_logEmpiricalRiskFn_iff_eq_type2Optimal`,
  `Papers.arxiv_2410_02833.isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2CircleMinimizer`,
  `isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2Minimizer`: Type-II to Type-I
  variational equivalence via $V_{Q,z,\lambda}$, including unconditional integrability of
  $V_{Q,z,\lambda}$ and finite reverse KL divergence for $\lambda > \lambda^\star_{Q,z}$.
* `Papers.arxiv_2410_02833.isType2Param_invExpEmpiricalRiskFn`,
  `Papers.arxiv_2410_02833.type2Measure_invExpEmpiricalRiskFn_eq_type1GibbsOf`,
  `Papers.arxiv_2410_02833.integrable_invExpEmpiricalRiskFn_type1GibbsOf`,
  `Papers.arxiv_2410_02833.klDiv_Q_type1GibbsOf_ne_top_of_integrable`,
  `Papers.arxiv_2410_02833.type2Obj_invExpEmpiricalRiskFn_le`,
  `Papers.arxiv_2410_02833.type2Obj_invExpEmpiricalRiskFn_eq_iff`,
  `Papers.arxiv_2410_02833.isType2Minimizer_invExpShiftedRiskFn_iff_isType1Minimizer`,
  `support_type1GibbsOf_eq_support_type2Optimal`: Type-I to Type-II variational
  equivalence via $W_{Q,z,\lambda}$ and its positive shift, and support equality.
* `Papers.arxiv_2410_02833.expectedLogEmpiricalRisk`,
  `Papers.arxiv_2410_02833.log_eq_expectedLogEmpiricalRisk_add_klDiv`,
  `Papers.arxiv_2410_02833.log_eq_expectedLogEmpiricalRisk_self_sub_klDiv`,
  `Papers.arxiv_2410_02833.sensitivityType2`, `Papers.arxiv_2410_02833.sensitivityType2_eq_klDiv`,
  `Papers.arxiv_2410_02833.sensitivityType2_self_eq_jeffreys`,
  `expectedLogEmpiricalRisk_type2Optimal_le_self`: expected log-empirical risk
  identities, sensitivity decomposition, Jeffreys divergence identity at $Q$, and risk inequality.
* `Papers.arxiv_2410_02833.integrable_logEmpiricalRiskFn_type1GibbsOf`,
  `Papers.arxiv_2410_02833.klDiv_type2Optimal_type1GibbsOf_ne_top`,
  `Papers.arxiv_2410_02833.klDiv_type1GibbsOf_type2Optimal_ne_top`,
  `Papers.arxiv_2410_02833.inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type1GibbsOf`,
  `Papers.arxiv_2410_02833.klDiv_type1GibbsOf_sub_klDiv_type2Optimal`,
  `Papers.arxiv_2410_02833.inv_mul_sensitivityType1_add_sensitivityType2`,
  `Papers.arxiv_2410_02833.sensitivityType2_type1GibbsOf`,
  `inv_mul_sensitivityType1_type2Optimal`: exact cross-regularization connection
  identities between the Type-I solution $P^{(Q)}_{z,\lambda}$ and Type-II solution
  $\bar{P}^{(Q)}_{z,\alpha}$.

## Source correspondence

* Section VII (`\label{sec:logERM_RER}`), Theorem 7.1 (`\label{Theo_ERMlogType1To2}`),
  `\label{EqOpERMLinkT2_T1}`, `\label{EqOpERMLinkT1_T2}`, `\label{EqOpType2ToType1}`,
  `\label{EqLogLxy}`, `\label{EqOpType1ToType2}`, `\label{EqFromType2ToType1}`:
  `Papers.arxiv_2410_02833.logEmpiricalRiskFn`, `Papers.arxiv_2410_02833.invExpEmpiricalRiskFn`,
  `Papers.arxiv_2410_02833.invExpShiftedRiskFn`,
  `Papers.arxiv_2410_02833.isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2CircleMinimizer`,
  `Papers.arxiv_2410_02833.isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2Minimizer`,
  `Papers.arxiv_2410_02833.type2Obj_invExpEmpiricalRiskFn_le`,
  `Papers.arxiv_2410_02833.type2Obj_invExpEmpiricalRiskFn_eq_iff`,
  `Papers.arxiv_2410_02833.isType2Minimizer_invExpShiftedRiskFn_iff_isType1Minimizer`,
  `Papers.arxiv_2410_02833.support_type1GibbsOf_eq_support_type2Optimal`.
* Definition (`\label{DefExLogEmpiricalRisk}`, `\label{EqLogRxy}`):
  `Papers.arxiv_2410_02833.expectedLogEmpiricalRisk`.
* Lemma 7.1 (`\label{lemm_LogEmpiricalRisk}`, `\label{EqLemm23_s1}`, `\label{EqLemm23_s2}`),
  Appendix Q (`\label{app_proof_lemm_LogEmpiricalRisk}`):
  `Papers.arxiv_2410_02833.log_eq_expectedLogEmpiricalRisk_add_klDiv`,
  `Papers.arxiv_2410_02833.log_eq_expectedLogEmpiricalRisk_self_sub_klDiv`.
* Definition (`\label{DeflogSensitivity}`, `\label{EqDeflogSensitivity}`), Lemma 7.2
  (`\label{lemm_Gen_Gap_T2}`, `\label{EqGen_Gap_T2}`), Appendix R
  (`\label{app_proof_lemm_Gen_Gap_T2}`), and Corollary 7.3 (`\label{coro_Gen_Gap_T2}`):
  `Papers.arxiv_2410_02833.sensitivityType2`, `Papers.arxiv_2410_02833.sensitivityType2_eq_klDiv`,
  `Papers.arxiv_2410_02833.sensitivityType2_self_eq_jeffreys`,
  `Papers.arxiv_2410_02833.expectedLogEmpiricalRisk_type2Optimal_le_self`.
* Lemma 7.4 (`\label{lemm_connectType1vsType2}`, `\label{EqLemmTp1Tp2ConnKl}`), Corollary 7.5
  (`\label{EqconnT1vsT2DiffT2}`, `\label{EqconnT1vsT2DiffT1}`), and Appendix S
  (`\label{app_lemm_connectType1vsType2}`, `\label{EqProofconnT1vsT2DiffT2}`,
  `\label{EqProofconnT1vsT2DiffT1}`, `\label{EqDiffST1ST2}`,
  `\label{EqProofLogSandSidentity}`):
  `Papers.arxiv_2410_02833.integrable_logEmpiricalRiskFn_type1GibbsOf`,
  `Papers.arxiv_2410_02833.inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type2Optimal`,
  `Papers.arxiv_2410_02833.inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type1GibbsOf`,
  `Papers.arxiv_2410_02833.klDiv_type1GibbsOf_sub_klDiv_type2Optimal`,
  `Papers.arxiv_2410_02833.inv_mul_sensitivityType1_add_sensitivityType2`,
  `Papers.arxiv_2410_02833.sensitivityType2_type1GibbsOf`,
  `Papers.arxiv_2410_02833.inv_mul_sensitivityType1_type2Optimal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real InformationTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2410_02833

section TransformedRisks

variable {M : Type*} [MeasurableSpace M]

/-- The log-empirical risk function `V_{Q, z, lam} θ = log (normFun Q L lam + L θ)` transforming
a Type-II ERM-RER problem into a Type-I Gibbs problem. -/
noncomputable def logEmpiricalRiskFn (Q : Measure M) (L : M → ℝ) (lam : ℝ) (θ : M) : ℝ :=
  Real.log (normFun Q L lam + L θ)

/-- Defining formula for `MeasureTheory.logEmpiricalRiskFn`. -/
theorem logEmpiricalRiskFn_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (θ : M) :
    logEmpiricalRiskFn Q L lam θ = Real.log (normFun Q L lam + L θ) :=
  rfl

/-- `AEMeasurable` property of `logEmpiricalRiskFn` when `L` is `P`-a.e. measurable. -/
theorem aemeasurable_logEmpiricalRiskFn (Q : Measure M) {P : Measure M} {L : M → ℝ}
    (hL : AEMeasurable L P) (lam : ℝ) :
    AEMeasurable (logEmpiricalRiskFn Q L lam) P := by
  rw [funext (logEmpiricalRiskFn_def Q L lam)]
  exact Real.measurable_log.comp_aemeasurable (aemeasurable_const.add hL)

/-- Measurability of `logEmpiricalRiskFn` when `L` is measurable. -/
theorem measurable_logEmpiricalRiskFn (Q : Measure M) {L : M → ℝ} (hL : Measurable L)
    (lam : ℝ) : Measurable (logEmpiricalRiskFn Q L lam) := by
  rw [funext (logEmpiricalRiskFn_def Q L lam)]
  exact Real.measurable_log.comp (measurable_const.add hL)

/-- The inverse-exponential transformed empirical risk function
`W_{Q, z, lam} θ = lam / exp (-(L θ / lam) - K_{Q, L}(-lam⁻¹)) - normFun Q L lam`
transforming a Type-I ERM-RER problem into a Type-II problem. -/
noncomputable def invExpEmpiricalRiskFn (Q : Measure M) (L : M → ℝ) (lam : ℝ) (θ : M) : ℝ :=
  lam / Real.exp (-(L θ / lam) - cumulantGenFun Q L (-lam⁻¹)) - normFun Q L lam

/-- Defining formula for `MeasureTheory.invExpEmpiricalRiskFn`. -/
theorem invExpEmpiricalRiskFn_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (θ : M) :
    invExpEmpiricalRiskFn Q L lam θ =
      lam / Real.exp (-(L θ / lam) - cumulantGenFun Q L (-lam⁻¹)) - normFun Q L lam :=
  rfl

/-- `AEMeasurable` property of `invExpEmpiricalRiskFn` when `L` is `P`-a.e. measurable. -/
theorem aemeasurable_invExpEmpiricalRiskFn (Q : Measure M) {P : Measure M} {L : M → ℝ}
    (hL : AEMeasurable L P) (lam : ℝ) :
    AEMeasurable (invExpEmpiricalRiskFn Q L lam) P := by
  rw [funext (invExpEmpiricalRiskFn_def Q L lam)]
  exact ((aemeasurable_const.div
    (((hL.div_const lam).neg.sub_const _).exp))).sub_const _

/-- Measurability of `invExpEmpiricalRiskFn` when `L` is measurable. -/
theorem measurable_invExpEmpiricalRiskFn (Q : Measure M) {L : M → ℝ} (hL : Measurable L)
    (lam : ℝ) : Measurable (invExpEmpiricalRiskFn Q L lam) := by
  rw [funext (invExpEmpiricalRiskFn_def Q L lam)]
  exact (measurable_const.div (((hL.div_const lam).neg.sub_const _).exp)).sub_const _

/-- The shifted inverse-exponential empirical risk function
`normFun Q L lam + invExpEmpiricalRiskFn Q L lam θ`, which simplifies everywhere to
`lam / exp (-(L θ / lam) - K_{Q, L}(-lam⁻¹))` and is strictly positive for `lam > 0`. -/
noncomputable def invExpShiftedRiskFn (Q : Measure M) (L : M → ℝ) (lam : ℝ) (θ : M) : ℝ :=
  normFun Q L lam + invExpEmpiricalRiskFn Q L lam θ

/-- Defining formula for `MeasureTheory.invExpShiftedRiskFn`. -/
theorem invExpShiftedRiskFn_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (θ : M) :
    invExpShiftedRiskFn Q L lam θ = normFun Q L lam + invExpEmpiricalRiskFn Q L lam θ :=
  rfl

/-- Explicit simplified formula for `MeasureTheory.invExpShiftedRiskFn`. -/
@[simp]
theorem invExpShiftedRiskFn_eq (Q : Measure M) (L : M → ℝ) (lam : ℝ) (θ : M) :
    invExpShiftedRiskFn Q L lam θ =
      lam / Real.exp (-(L θ / lam) - cumulantGenFun Q L (-lam⁻¹)) := by
  rw [invExpShiftedRiskFn_def, invExpEmpiricalRiskFn_def, add_sub_cancel]

/-- Strict positivity of `invExpShiftedRiskFn` whenever `lam > 0`. -/
theorem invExpShiftedRiskFn_pos (Q : Measure M) (L : M → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (θ : M) : 0 < invExpShiftedRiskFn Q L lam θ := by
  rw [invExpShiftedRiskFn_eq]
  exact div_pos hlam (Real.exp_pos _)

/-- Nonnegativity of `invExpShiftedRiskFn` whenever `lam ≥ 0`. -/
theorem invExpShiftedRiskFn_nonneg (Q : Measure M) (L : M → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (θ : M) : 0 ≤ invExpShiftedRiskFn Q L lam θ := by
  rw [invExpShiftedRiskFn_eq]
  exact div_nonneg hlam (Real.exp_pos _).le

/-- `AEMeasurable` property of `invExpShiftedRiskFn` when `L` is `P`-a.e. measurable. -/
theorem aemeasurable_invExpShiftedRiskFn (Q : Measure M) {P : Measure M} {L : M → ℝ}
    (hL : AEMeasurable L P) (lam : ℝ) :
    AEMeasurable (invExpShiftedRiskFn Q L lam) P := by
  rw [funext (invExpShiftedRiskFn_eq Q L lam)]
  exact aemeasurable_const.div (((hL.div_const lam).neg.sub_const _).exp)

/-- Measurability of `invExpShiftedRiskFn` when `L` is measurable. -/
theorem measurable_invExpShiftedRiskFn (Q : Measure M) {L : M → ℝ} (hL : Measurable L)
    (lam : ℝ) : Measurable (invExpShiftedRiskFn Q L lam) := by
  rw [funext (invExpShiftedRiskFn_eq Q L lam)]
  exact measurable_const.div (((hL.div_const lam).neg.sub_const _).exp)

end TransformedRisks

section Type2ToType1

variable {M : Type*} [MeasurableSpace M]

private lemma ae_exp_neg_logEmpiricalRiskFn {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    (fun θ ↦ Real.exp (-(1 * logEmpiricalRiskFn Q L lam θ))) =ᵐ[Q]
      fun θ ↦ lam⁻¹ * (lam / (normFun Q L lam + L θ)) := by
  have hparam := isType2Param_normFun hlam
  filter_upwards [hparam.2.2.1] with θ hpos
  rw [one_mul, logEmpiricalRiskFn_def, Real.exp_neg, Real.exp_log hpos, div_eq_mul_inv,
    inv_mul_cancel_left₀ hparam.1.ne']

/-- For `lam ∈ type2LambdaSet Q L`, the Gibbs weight `exp (-(1 * logEmpiricalRiskFn Q L lam θ))`
is `Q`-integrable. -/
theorem integrable_exp_neg_logEmpiricalRiskFn {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    Integrable (fun θ ↦ Real.exp (-(1 * logEmpiricalRiskFn Q L lam θ))) Q := by
  have hparam := isType2Param_normFun hlam
  exact (hparam.2.2.2.1.const_mul lam⁻¹).congr (ae_exp_neg_logEmpiricalRiskFn hlam).symm

/-- Gibbs partition function of `logEmpiricalRiskFn Q L lam` at unit inverse temperature equals
`lam⁻¹`. -/
theorem gibbsPartition_logEmpiricalRiskFn {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    gibbsPartition Q 1 (logEmpiricalRiskFn Q L lam) = lam⁻¹ := by
  have hparam := isType2Param_normFun hlam
  rw [gibbsPartition_def, integral_congr_ae (ae_exp_neg_logEmpiricalRiskFn hlam),
    integral_const_mul, hparam.2.2.2.2, mul_one]

/-- Log-partition function of `logEmpiricalRiskFn Q L lam` at unit inverse temperature equals
`-Real.log lam`. -/
theorem logPartition_logEmpiricalRiskFn {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    logPartition Q 1 (logEmpiricalRiskFn Q L lam) = -Real.log lam := by
  rw [logPartition_def, gibbsPartition_logEmpiricalRiskFn hlam, Real.log_inv]

/-- Helmholtz free energy of `logEmpiricalRiskFn Q L lam` at unit inverse temperature equals
`Real.log lam`. -/
theorem helmholtzFreeEnergy_logEmpiricalRiskFn {Q : Measure M} {L : M → ℝ} {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    helmholtzFreeEnergy Q 1 (logEmpiricalRiskFn Q L lam) = Real.log lam := by
  rw [helmholtzFreeEnergy_def, logPartition_logEmpiricalRiskFn hlam, div_one, neg_neg]

/-- For every `lam ∈ type2LambdaSet Q L`, the Gibbs measure induced by `logEmpiricalRiskFn Q L lam`
at unit inverse temperature coincides with `type2Optimal Q L lam`. -/
theorem gibbsMeasure_logEmpiricalRiskFn_eq_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    gibbsMeasure Q 1 (logEmpiricalRiskFn Q L lam) = type2Optimal Q L lam := by
  have hparam := isType2Param_normFun hlam
  have hZ := integrable_exp_neg_logEmpiricalRiskFn hlam
  have hrn_gibbs := rnDeriv_gibbsMeasure_self Q 1 (logEmpiricalRiskFn Q L lam)
  have hrn_t2 := rnDeriv_type2Optimal hparam.2.1 lam
  have hrn_eq :
      (gibbsMeasure Q 1 (logEmpiricalRiskFn Q L lam)).rnDeriv Q =ᵐ[Q]
        (type2Optimal Q L lam).rnDeriv Q := by
    filter_upwards [hrn_gibbs, hrn_t2, hparam.2.2.1] with θ hg ht2 hpos
    rw [hg, ht2, gibbsPartition_logEmpiricalRiskFn hlam, one_mul, logEmpiricalRiskFn_def,
      Real.exp_neg, Real.exp_log hpos, type2Density_def, div_inv_eq_mul, mul_comm,
      ← div_eq_mul_inv]
  have : IsProbabilityMeasure (gibbsMeasure Q 1 (logEmpiricalRiskFn Q L lam)) :=
    isProbabilityMeasure_gibbsMeasure hZ
  have : IsProbabilityMeasure (type2Optimal Q L lam) := isProbabilityMeasure_type2Optimal hlam
  have h1 := Measure.withDensity_rnDeriv_eq
    (gibbsMeasure Q 1 (logEmpiricalRiskFn Q L lam)) Q
    (gibbsMeasure_absolutelyContinuous Q 1 (logEmpiricalRiskFn Q L lam))
  have h2 := Measure.withDensity_rnDeriv_eq (type2Optimal Q L lam) Q (by
    rw [type2Optimal_def]
    exact type2Measure_absolutelyContinuous Q L lam (normFun Q L lam))
  rw [← h1, ← h2]
  exact withDensity_congr_ae hrn_eq

private lemma abs_log_div_le_max {c u : ℝ} (hc : 0 < c) (hcu : c ≤ u) :
    |Real.log u| / u ≤ max 1 (|Real.log c| / c) := by
  have hu : 0 < u := hc.trans_le hcu
  rcases le_or_gt 1 u with h1u | hu1
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg h1u
    have hlog_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu]
    rw [abs_of_nonneg hlog_nn]
    exact ((div_le_one hu).mpr hlog_le).trans (le_max_left _ _)
  · have hlog_u_neg : Real.log u < 0 := Real.log_neg hu hu1
    have hc1 : c < 1 := hcu.trans_lt hu1
    have hlog_c_neg : Real.log c < 0 := Real.log_neg hc hc1
    have hlog_le : Real.log c ≤ Real.log u := Real.log_le_log hc hcu
    have habs_le : |Real.log u| ≤ |Real.log c| := by
      rw [abs_of_neg hlog_u_neg, abs_of_neg hlog_c_neg]
      linarith
    have hdiv : |Real.log u| / u ≤ |Real.log c| / c := by
      calc
        |Real.log u| / u ≤ |Real.log c| / u :=
          div_le_div_of_nonneg_right habs_le hu.le
        _ ≤ |Real.log c| / c :=
          div_le_div_of_nonneg_left (abs_nonneg _) hc hcu
    exact hdiv.trans (le_max_right _ _)

/-- Unconditional integrability of `logEmpiricalRiskFn Q L lam` against `type2Optimal Q L lam`
for every `lam > lambdaStar Q L`, requiring no `Integrable L Q` hypothesis. -/
theorem integrable_logEmpiricalRiskFn_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) :
    Integrable (logEmpiricalRiskFn Q L lam) (type2Optimal Q L lam) := by
  have hlam_mem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  have hZ := integrable_exp_neg_logEmpiricalRiskFn hlam_mem
  rw [← gibbsMeasure_logEmpiricalRiskFn_eq_type2Optimal hlam_mem, integrable_gibbsMeasure_iff hZ]
  set c : ℝ := deltaStar Q L + normFun Q L lam
  have hc : 0 < c := deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 hlam
  have hm : AEStronglyMeasurable
      (fun θ ↦ Real.exp (-(1 * logEmpiricalRiskFn Q L lam θ)) • logEmpiricalRiskFn Q L lam θ)
      Q :=
    ((((aemeasurable_logEmpiricalRiskFn Q hLm lam).const_mul 1).neg.exp).mul
      (aemeasurable_logEmpiricalRiskFn Q hLm lam)).aestronglyMeasurable
  refine (integrable_const (max 1 (|Real.log c| / c))).mono' hm ?_
  filter_upwards [ae_deltaStar_le hL0] with θ hθ
  set u : ℝ := normFun Q L lam + L θ
  have hcu : c ≤ u := by
    dsimp only [c, u]
    linarith
  have hu : 0 < u := hc.trans_le hcu
  rw [smul_eq_mul, one_mul, logEmpiricalRiskFn_def, Real.exp_neg, Real.exp_log hu,
    Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hu), inv_mul_eq_div]
  exact abs_log_div_le_max hc hcu

/-- Unconditional finiteness of the reverse KL divergence `klDiv (type2Optimal Q L lam) Q` for
every `lam > lambdaStar Q L`, requiring no `Integrable L Q` hypothesis. -/
theorem klDiv_type2Optimal_Q_ne_top {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : lambdaStar Q L < lam) :
    InformationTheory.klDiv (type2Optimal Q L lam) Q ≠ ⊤ := by
  have hlam_mem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  have hZ := integrable_exp_neg_logEmpiricalRiskFn hlam_mem
  have hHg := integrable_logEmpiricalRiskFn_type2Optimal hLm hL0 hlam
  have : IsProbabilityMeasure (type2Optimal Q L lam) := isProbabilityMeasure_type2Optimal hlam_mem
  have : IsProbabilityMeasure (gibbsMeasure Q 1 (logEmpiricalRiskFn Q L lam)) :=
    isProbabilityMeasure_gibbsMeasure hZ
  rw [← gibbsMeasure_logEmpiricalRiskFn_eq_type2Optimal hlam_mem] at hHg ⊢
  exact (klDiv_gibbsMeasure_ne_top_iff hZ hHg).mp (by simp)

/-- For `lam > lambdaStar Q L`, a measure is a Gibbs minimizer for `logEmpiricalRiskFn Q L lam`
at unit inverse temperature if and only if it equals `type2Optimal Q L lam`. -/
theorem isGibbsMinimizer_logEmpiricalRiskFn_iff_eq_type2Optimal {Q P : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    {lam : ℝ} (hlam : lambdaStar Q L < lam) :
    IsGibbsMinimizer Q 1 (logEmpiricalRiskFn Q L lam) P ↔ P = type2Optimal Q L lam := by
  have hlam_mem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  have hZ := integrable_exp_neg_logEmpiricalRiskFn hlam_mem
  have hHg : Integrable (logEmpiricalRiskFn Q L lam)
      (gibbsMeasure Q 1 (logEmpiricalRiskFn Q L lam)) := by
    rw [gibbsMeasure_logEmpiricalRiskFn_eq_type2Optimal hlam_mem]
    exact integrable_logEmpiricalRiskFn_type2Optimal hLm hL0 hlam
  rw [isGibbsMinimizer_iff_eq_gibbsMeasure zero_lt_one hZ hHg,
    gibbsMeasure_logEmpiricalRiskFn_eq_type2Optimal hlam_mem]

/-- Equivalence between Gibbs minimization of `logEmpiricalRiskFn Q L lam` and ancillary Type-II
minimization over `circleSet Q` when `lam > lambdaStar Q L` and
`klDiv Q (type2Optimal Q L lam) ≠ ⊤`. -/
theorem isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2CircleMinimizer {Q P : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    {lam : ℝ} (hlam : lambdaStar Q L < lam)
    (hkl : InformationTheory.klDiv Q (type2Optimal Q L lam) ≠ ⊤) :
    IsGibbsMinimizer Q 1 (logEmpiricalRiskFn Q L lam) P ↔ IsType2CircleMinimizer Q L lam P := by
  have hlam_mem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  have hparam := isType2Param_normFun hlam_mem
  rw [type2Optimal_def] at hkl
  rw [isGibbsMinimizer_logEmpiricalRiskFn_iff_eq_type2Optimal hLm hL0 hlam,
    type2Optimal_def, isType2CircleMinimizer_iff_eq_type2Measure hL0 hparam hkl]

/-- Equivalence between Gibbs minimization of `logEmpiricalRiskFn Q L lam` and global Type-II
minimization over `triangleDownSet Q` under global nonnegativity of `normFun Q L lam + L` and
finite forward KL divergence `klDiv Q (type2Optimal Q L lam) ≠ ⊤`. -/
theorem isGibbsMinimizer_logEmpiricalRiskFn_iff_isType2Minimizer {Q P : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ)
    {lam : ℝ} (hlam : lambdaStar Q L < lam)
    (hbeta0 : ∀ θ, 0 ≤ normFun Q L lam + L θ)
    (hkl : InformationTheory.klDiv Q (type2Optimal Q L lam) ≠ ⊤) :
    IsGibbsMinimizer Q 1 (logEmpiricalRiskFn Q L lam) P ↔ IsType2Minimizer Q L lam P := by
  have hlam_mem : lam ∈ type2LambdaSet Q L :=
    Ioi_lambdaStar_subset_type2LambdaSet hLm.aemeasurable (ae_of_all Q hL0) hlam
  have hparam := isType2Param_normFun hlam_mem
  rw [type2Optimal_def] at hkl
  rw [isGibbsMinimizer_logEmpiricalRiskFn_iff_eq_type2Optimal hLm.aemeasurable
      (ae_of_all Q hL0) hlam,
    type2Optimal_def, isType2Minimizer_iff_eq_type2Measure hLm hL0 hparam hbeta0 hkl]

end Type2ToType1

section Type1ToType2

variable {M : Type*} [MeasurableSpace M]

private lemma ae_invExp_density_eq {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun θ ↦ Real.exp (-cumulantGenFun Q L (-lam⁻¹) - lam⁻¹ * L θ)) Q ∧
      ∫ θ, Real.exp (-cumulantGenFun Q L (-lam⁻¹) - lam⁻¹ * L θ) ∂Q = 1 := by
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  have hZ_pos : 0 < ∫ θ, Real.exp (-(lam⁻¹ * L θ)) ∂Q := integral_exp_pos hZ
  have hexp_eq (θ : M) :
      Real.exp (-cumulantGenFun Q L (-lam⁻¹) - lam⁻¹ * L θ) =
        (∫ ν, Real.exp (-(lam⁻¹ * L ν)) ∂Q)⁻¹ * Real.exp (-(lam⁻¹ * L θ)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, cumulantGenFun_def]
    have hneg_eq : (fun ν ↦ Real.exp (-lam⁻¹ * L ν)) = fun ν ↦ Real.exp (-(lam⁻¹ * L ν)) := by
      ext ν
      rw [neg_mul]
    rw [hneg_eq, Real.exp_log hZ_pos]
  refine ⟨(hZ.const_mul _).congr (ae_of_all Q fun θ ↦ (hexp_eq θ).symm), ?_⟩
  simp_rw [hexp_eq, integral_const_mul]
  exact inv_mul_cancel₀ hZ_pos.ne'

private lemma isType2Param_invExpShiftedRiskFn {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    IsType2Param Q (invExpShiftedRiskFn Q L lam) lam 0 := by
  obtain ⟨hint, hint_eq⟩ := ae_invExp_density_eq hLm hL0 hlam
  have hdiv_eq (θ : M) :
      lam / (0 + invExpShiftedRiskFn Q L lam θ) =
        Real.exp (-cumulantGenFun Q L (-lam⁻¹) - lam⁻¹ * L θ) := by
    rw [zero_add, invExpShiftedRiskFn_eq, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ hlam.ne']
    congr 1
    rw [div_eq_mul_inv]
    ring
  refine isType2Param_iff.mpr ⟨hlam, aemeasurable_invExpShiftedRiskFn Q hLm lam,
    ae_of_all Q fun θ ↦ ?_, ?_, ?_⟩
  · rw [zero_add]
    exact invExpShiftedRiskFn_pos Q L hlam θ
  · exact hint.congr (ae_of_all Q fun θ ↦ (hdiv_eq θ).symm)
  · simp_rw [hdiv_eq]
    exact hint_eq

/-- For every `lam > 0`, `(lam, normFun Q L lam)` is a valid Type-II parameter pair for the
transformed risk `invExpEmpiricalRiskFn Q L lam`. -/
theorem isType2Param_invExpEmpiricalRiskFn {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    IsType2Param Q (invExpEmpiricalRiskFn Q L lam) lam (normFun Q L lam) := by
  have h := isType2Param_invExpShiftedRiskFn hLm hL0 hlam
  obtain ⟨-, -, hpos, hint, hint_eq⟩ := isType2Param_iff.mp h
  have heq (θ : M) : normFun Q L lam + invExpEmpiricalRiskFn Q L lam θ =
      0 + invExpShiftedRiskFn Q L lam θ := by
    rw [zero_add, invExpShiftedRiskFn_def]
  refine isType2Param_iff.mpr ⟨hlam, aemeasurable_invExpEmpiricalRiskFn Q hLm lam, ?_, ?_, ?_⟩
  · simpa only [← heq] using hpos
  · simpa only [← heq] using hint
  · simpa only [← heq] using hint_eq

/-- For every `lam > 0`, the Type-II measure induced by `invExpEmpiricalRiskFn Q L lam` at shift
`normFun Q L lam` equals `type1GibbsOf Q L lam`. -/
theorem type2Measure_invExpEmpiricalRiskFn_eq_type1GibbsOf {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    {lam : ℝ} (hlam : 0 < lam) :
    type2Measure Q (invExpEmpiricalRiskFn Q L lam) lam (normFun Q L lam) =
      type1GibbsOf Q L lam := by
  have hparam := isType2Param_invExpEmpiricalRiskFn hLm hL0 hlam
  have hrn_t2 := rnDeriv_type2Measure hparam.2.1 lam (normFun Q L lam)
  have hrn_t1 := rnDeriv_type1GibbsOf hLm hL0 hlam
  have hrn_eq :
      (type2Measure Q (invExpEmpiricalRiskFn Q L lam) lam (normFun Q L lam)).rnDeriv Q =ᵐ[Q]
        (type1GibbsOf Q L lam).rnDeriv Q := by
    filter_upwards [hrn_t2, hrn_t1] with θ ht2 ht1
    rw [ht2, ht1, type2Density_def, ← invExpShiftedRiskFn_def, invExpShiftedRiskFn_eq,
      div_div_eq_mul_div, mul_div_cancel_left₀ _ hlam.ne']
    congr 2
    rw [div_eq_mul_inv]
    ring
  have : IsProbabilityMeasure
      (type2Measure Q (invExpEmpiricalRiskFn Q L lam) lam (normFun Q L lam)) :=
    isProbabilityMeasure_type2Measure hparam
  have : IsProbabilityMeasure (type1GibbsOf Q L lam) :=
    isProbabilityMeasure_type1GibbsOf hLm hL0 hlam
  have h1 := Measure.withDensity_rnDeriv_eq
    (type2Measure Q (invExpEmpiricalRiskFn Q L lam) lam (normFun Q L lam)) Q
    (type2Measure_absolutelyContinuous Q _ _ _)
  have h2 := Measure.withDensity_rnDeriv_eq (type1GibbsOf Q L lam) Q
    (type1GibbsOf_absolutelyContinuous Q L lam)
  rw [← h1, ← h2]
  exact withDensity_congr_ae hrn_eq

private theorem type2Measure_invExpShiftedRiskFn_eq_type1GibbsOf {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    {lam : ℝ} (hlam : 0 < lam) :
    type2Measure Q (invExpShiftedRiskFn Q L lam) lam 0 = type1GibbsOf Q L lam := by
  rw [← type2Measure_invExpEmpiricalRiskFn_eq_type1GibbsOf hLm hL0 hlam, type2Measure_def,
    type2Measure_def]
  congr 1 with θ
  rw [type2Density_def, type2Density_def, zero_add, invExpShiftedRiskFn_def]

/-- Unconditional integrability of `invExpEmpiricalRiskFn Q L lam` with respect to
`type1GibbsOf Q L lam` for every `lam > 0`. -/
theorem integrable_invExpEmpiricalRiskFn_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (invExpEmpiricalRiskFn Q L lam) (type1GibbsOf Q L lam) := by
  rw [← type2Measure_invExpEmpiricalRiskFn_eq_type1GibbsOf hLm hL0 hlam]
  exact integrable_type2Measure (isType2Param_invExpEmpiricalRiskFn hLm hL0 hlam)

/-- When `L` is `Q`-integrable and `lam > 0`, the forward KL divergence
`klDiv Q (type1GibbsOf Q L lam)` is finite. -/
theorem klDiv_Q_type1GibbsOf_ne_top_of_integrable {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hLQ : Integrable L Q)
    {lam : ℝ} (hlam : 0 < lam) :
    InformationTheory.klDiv Q (type1GibbsOf Q L lam) ≠ ⊤ := by
  have hparam := isType2Param_invExpEmpiricalRiskFn hLm hL0 hlam
  rw [← type2Measure_invExpEmpiricalRiskFn_eq_type1GibbsOf hLm hL0 hlam,
    klDiv_Q_type2Measure_ne_top_iff hparam]
  have hlog_eq (θ : M) :
      Real.log (normFun Q L lam + invExpEmpiricalRiskFn Q L lam θ) =
        (Real.log lam + cumulantGenFun Q L (-lam⁻¹)) + lam⁻¹ * L θ := by
    rw [← invExpShiftedRiskFn_def, invExpShiftedRiskFn_eq,
      Real.log_div hlam.ne' (Real.exp_pos _).ne', Real.log_exp, div_eq_mul_inv]
    ring
  simp_rw [hlog_eq]
  exact (integrable_const _).add (hLQ.const_mul lam⁻¹)

private lemma type2Obj_invExpEmpiricalRiskFn_sub_eq_g {Q σ : Measure M}
    [IsProbabilityMeasure σ] {L : M → ℝ} {lam : ℝ} {g : M → ℝ}
    (hWg : invExpShiftedRiskFn Q L lam =ᵐ[σ] g)
    (hWσ : Integrable (invExpEmpiricalRiskFn Q L lam) σ) :
    type2Obj Q g lam σ = type2Obj Q (invExpEmpiricalRiskFn Q L lam) lam σ + normFun Q L lam := by
  have hadd : expectedEmpiricalRisk (invExpShiftedRiskFn Q L lam) σ =
      expectedEmpiricalRisk (invExpEmpiricalRiskFn Q L lam) σ + normFun Q L lam := by
    have heq : invExpShiftedRiskFn Q L lam =
        fun θ ↦ invExpEmpiricalRiskFn Q L lam θ + normFun Q L lam := by
      ext θ
      rw [invExpShiftedRiskFn_def, add_comm]
    rw [heq]
    exact expectedEmpiricalRisk_add_const hWσ (normFun Q L lam)
  rw [type2Obj_def, type2Obj_def, expectedEmpiricalRisk_congr_ae hWg.symm, hadd]
  ring

private lemma integrable_invExpShiftedRiskFn_of_integrable {Q σ : Measure M}
    [IsProbabilityMeasure σ] {L : M → ℝ} {lam : ℝ}
    (hWσ : Integrable (invExpEmpiricalRiskFn Q L lam) σ) :
    Integrable (invExpShiftedRiskFn Q L lam) σ :=
  ((integrable_const (normFun Q L lam)).add hWσ).congr
    (ae_of_all σ fun θ ↦ (invExpShiftedRiskFn_def Q L lam θ).symm)

private lemma exists_measurable_nonneg_invExpShiftedRiskFn {Q σ : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L)
    (hLQ : Integrable L Q) {lam : ℝ} (hlam : 0 < lam) (hσ : σ ∈ triangleDownSet Q)
    (hWσ : Integrable (invExpEmpiricalRiskFn Q L lam) σ) :
    ∃ g : M → ℝ, Measurable g ∧ (∀ θ, 0 ≤ g θ) ∧
      invExpShiftedRiskFn Q L lam =ᵐ[σ] g ∧ invExpShiftedRiskFn Q L lam =ᵐ[Q] g ∧
      IsType2Param Q g lam 0 ∧ type2Measure Q g lam 0 = type1GibbsOf Q L lam ∧
      InformationTheory.klDiv Q (type2Measure Q g lam 0) ≠ ⊤ := by
  have : IsProbabilityMeasure σ := hσ.1
  have hWpos_σ : Integrable (invExpShiftedRiskFn Q L lam) σ :=
    integrable_invExpShiftedRiskFn_of_integrable hWσ
  let g : M → ℝ := fun θ ↦ max (hWpos_σ.aemeasurable.mk (invExpShiftedRiskFn Q L lam) θ) 0
  have hg_meas : Measurable g := hWpos_σ.aemeasurable.measurable_mk.max measurable_const
  have hg_nonneg : ∀ θ, 0 ≤ g θ := fun θ ↦ le_max_right _ _
  have hWg_σ : invExpShiftedRiskFn Q L lam =ᵐ[σ] g := by
    filter_upwards [hWpos_σ.aemeasurable.ae_eq_mk] with θ hθ
    dsimp only [g]
    rw [← hθ, max_eq_left (invExpShiftedRiskFn_nonneg Q L hlam.le θ)]
  have hWg_Q : invExpShiftedRiskFn Q L lam =ᵐ[Q] g := hσ.2.ae_le hWg_σ
  have hparam_Wpos := isType2Param_invExpShiftedRiskFn hLm hL0 hlam
  have hparam_g : IsType2Param Q g lam 0 := by
    obtain ⟨-, -, hpos, hint, hint_eq⟩ := isType2Param_iff.mp hparam_Wpos
    refine isType2Param_iff.mpr ⟨hlam, hg_meas.aemeasurable, ?_, ?_, ?_⟩
    · filter_upwards [hWg_Q, hpos] with θ hθ hp
      simpa only [← hθ] using hp
    · refine hint.congr ?_
      filter_upwards [hWg_Q] with θ hθ
      rw [hθ]
    · rw [← hint_eq]
      refine integral_congr_ae ?_
      filter_upwards [hWg_Q] with θ hθ
      rw [hθ]
  have htype2_g : type2Measure Q g lam 0 = type1GibbsOf Q L lam := by
    rw [← type2Measure_invExpShiftedRiskFn_eq_type1GibbsOf hLm hL0 hlam, type2Measure_def,
      type2Measure_def]
    refine withDensity_congr_ae ?_
    filter_upwards [hWg_Q] with θ hθ
    rw [type2Density_def, type2Density_def, hθ]
  have hkl_g : InformationTheory.klDiv Q (type2Measure Q g lam 0) ≠ ⊤ := by
    rw [htype2_g]
    exact klDiv_Q_type1GibbsOf_ne_top_of_integrable hLm hL0 hLQ hlam
  exact ⟨g, hg_meas, hg_nonneg, hWg_σ, hWg_Q, hparam_g, htype2_g, hkl_g⟩

/-- Repaired real Bregman optimality for `invExpEmpiricalRiskFn Q L lam` (with restored `lam`
before `klDiv`): `type1GibbsOf Q L lam` minimizes `type2Obj Q (invExpEmpiricalRiskFn Q L lam) lam`
over all `σ ∈ triangleDownSet Q` with integrable `invExpEmpiricalRiskFn Q L lam` and finite
`klDiv Q σ`. -/
theorem type2Obj_invExpEmpiricalRiskFn_le {Q σ : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hLQ : Integrable L Q)
    {lam : ℝ} (hlam : 0 < lam) (hσ : σ ∈ triangleDownSet Q)
    (hWσ : Integrable (invExpEmpiricalRiskFn Q L lam) σ)
    (hklσ : InformationTheory.klDiv Q σ ≠ ⊤) :
    type2Obj Q (invExpEmpiricalRiskFn Q L lam) lam (type1GibbsOf Q L lam) ≤
      type2Obj Q (invExpEmpiricalRiskFn Q L lam) lam σ := by
  have : IsProbabilityMeasure σ := hσ.1
  have : IsProbabilityMeasure (type1GibbsOf Q L lam) :=
    isProbabilityMeasure_type1GibbsOf hLm hL0 hlam
  obtain ⟨g, hg_meas, hg_nonneg, hWg_σ, hWg_Q, hparam_g, htype2_g, hkl_g⟩ :=
    exists_measurable_nonneg_invExpShiftedRiskFn hLm hL0 hLQ hlam hσ hWσ
  have hWpos_σ : Integrable (invExpShiftedRiskFn Q L lam) σ :=
    integrable_invExpShiftedRiskFn_of_integrable hWσ
  have hWg_P1 : invExpShiftedRiskFn Q L lam =ᵐ[type1GibbsOf Q L lam] g :=
    (type1GibbsOf_absolutelyContinuous Q L lam).ae_le hWg_Q
  have hle := type2Obj_type2Measure_le_of_mem_triangleDownSet hg_meas hg_nonneg hparam_g
    (fun θ ↦ by simpa only [zero_add] using hg_nonneg θ) hkl_g hσ (hWpos_σ.congr hWg_σ) hklσ
  rw [htype2_g] at hle
  have hWP1 := integrable_invExpEmpiricalRiskFn_type1GibbsOf hLm hL0 hlam
  rw [type2Obj_invExpEmpiricalRiskFn_sub_eq_g hWg_P1 hWP1,
    type2Obj_invExpEmpiricalRiskFn_sub_eq_g hWg_σ hWσ] at hle
  linarith

/-- Uniqueness characterization for real Bregman optimality of `invExpEmpiricalRiskFn Q L lam`:
equality in `type2Obj Q (invExpEmpiricalRiskFn Q L lam) lam` holds if and only if
`σ = type1GibbsOf Q L lam`. -/
theorem type2Obj_invExpEmpiricalRiskFn_eq_iff {Q σ : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hLQ : Integrable L Q)
    {lam : ℝ} (hlam : 0 < lam) (hσ : σ ∈ triangleDownSet Q)
    (hWσ : Integrable (invExpEmpiricalRiskFn Q L lam) σ)
    (hklσ : InformationTheory.klDiv Q σ ≠ ⊤) :
    type2Obj Q (invExpEmpiricalRiskFn Q L lam) lam (type1GibbsOf Q L lam) =
        type2Obj Q (invExpEmpiricalRiskFn Q L lam) lam σ ↔
      σ = type1GibbsOf Q L lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have : IsProbabilityMeasure σ := hσ.1
  have : IsProbabilityMeasure (type1GibbsOf Q L lam) :=
    isProbabilityMeasure_type1GibbsOf hLm hL0 hlam
  obtain ⟨g, hg_meas, hg_nonneg, hWg_σ, hWg_Q, hparam_g, htype2_g, hkl_g⟩ :=
    exists_measurable_nonneg_invExpShiftedRiskFn hLm hL0 hLQ hlam hσ hWσ
  have hWpos_σ : Integrable (invExpShiftedRiskFn Q L lam) σ :=
    integrable_invExpShiftedRiskFn_of_integrable hWσ
  have hWg_P1 : invExpShiftedRiskFn Q L lam =ᵐ[type1GibbsOf Q L lam] g :=
    (type1GibbsOf_absolutelyContinuous Q L lam).ae_le hWg_Q
  have hWP1 := integrable_invExpEmpiricalRiskFn_type1GibbsOf hLm hL0 hlam
  have heq_g : type2Obj Q g lam (type2Measure Q g lam 0) = type2Obj Q g lam σ := by
    rw [htype2_g, type2Obj_invExpEmpiricalRiskFn_sub_eq_g hWg_P1 hWP1,
      type2Obj_invExpEmpiricalRiskFn_sub_eq_g hWg_σ hWσ, heq]
  have hg_P1 : Integrable g (type2Measure Q g lam 0) := integrable_type2Measure hparam_g
  have hg_σ : Integrable g σ := hWpos_σ.congr hWg_σ
  rw [type2Obj_eq_toReal_lintegralType2Obj (ae_of_all _ hg_nonneg) hg_P1 hlam hkl_g,
    type2Obj_eq_toReal_lintegralType2Obj (ae_of_all _ hg_nonneg) hg_σ hlam hklσ] at heq_g
  have hL_P1_ne : lintegralEmpiricalRisk g (type2Measure Q g lam 0) ≠ ⊤ := by
    rw [← ofReal_expectedEmpiricalRisk_eq_lintegral hg_P1 (ae_of_all _ hg_nonneg)]
    exact ENNReal.ofReal_ne_top
  have hL_σ_ne : lintegralEmpiricalRisk g σ ≠ ⊤ := by
    rw [← ofReal_expectedEmpiricalRisk_eq_lintegral hg_σ (ae_of_all _ hg_nonneg)]
    exact ENNReal.ofReal_ne_top
  have hObj_P1_ne : lintegralType2Obj Q g lam (type2Measure Q g lam 0) ≠ ⊤ := by
    rw [lintegralType2Obj_def]
    exact ENNReal.add_ne_top.mpr ⟨hL_P1_ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl_g⟩
  have hObj_σ_ne : lintegralType2Obj Q g lam σ ≠ ⊤ := by
    rw [lintegralType2Obj_def]
    exact ENNReal.add_ne_top.mpr ⟨hL_σ_ne, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hklσ⟩
  have hlint_eq : lintegralType2Obj Q g lam (type2Measure Q g lam 0) =
      lintegralType2Obj Q g lam σ :=
    (ENNReal.toReal_eq_toReal_iff' hObj_P1_ne hObj_σ_ne).mp heq_g
  have hmin : IsType2Minimizer Q g lam σ := by
    refine ⟨hσ, fun τ hτ ↦ ?_⟩
    rw [← hlint_eq]
    exact lintegralType2Obj_type2Measure_le_of_mem_triangleDownSet hg_meas hg_nonneg hparam_g
      (fun θ ↦ by simpa only [zero_add] using hg_nonneg θ) hτ
  rw [← htype2_g]
  exact (isType2Minimizer_iff_eq_type2Measure hg_meas hg_nonneg hparam_g
    (fun θ ↦ by simpa only [zero_add] using hg_nonneg θ) hkl_g).mp hmin

/-- Extended Type-II / Type-I minimizer equivalence on the strictly positive shifted risk
`invExpShiftedRiskFn Q L lam` (avoiding `ENNReal.ofReal` clipping of negative
`invExpEmpiricalRiskFn` values). -/
theorem isType2Minimizer_invExpShiftedRiskFn_iff_isType1Minimizer {Q P : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : Measurable L) (hL0 : ∀ θ, 0 ≤ L θ)
    (hLQ : Integrable L Q) {lam : ℝ} (hlam : 0 < lam) :
    IsType2Minimizer Q (invExpShiftedRiskFn Q L lam) lam P ↔ IsType1Minimizer Q L lam P := by
  have hWpos_m := measurable_invExpShiftedRiskFn Q hLm lam
  have hWpos_0 : ∀ θ, 0 ≤ invExpShiftedRiskFn Q L lam θ :=
    invExpShiftedRiskFn_nonneg Q L hlam.le
  have hparam := isType2Param_invExpShiftedRiskFn hLm.aemeasurable (ae_of_all Q hL0) hlam
  have hbeta0 : ∀ θ, 0 ≤ 0 + invExpShiftedRiskFn Q L lam θ := fun θ ↦ by
    simpa only [zero_add] using hWpos_0 θ
  have hkl : InformationTheory.klDiv Q
      (type2Measure Q (invExpShiftedRiskFn Q L lam) lam 0) ≠ ⊤ := by
    rw [type2Measure_invExpShiftedRiskFn_eq_type1GibbsOf hLm.aemeasurable (ae_of_all Q hL0) hlam]
    exact klDiv_Q_type1GibbsOf_ne_top_of_integrable hLm.aemeasurable (ae_of_all Q hL0) hLQ hlam
  rw [isType2Minimizer_iff_eq_type2Measure hWpos_m hWpos_0 hparam hbeta0 hkl,
    type2Measure_invExpShiftedRiskFn_eq_type1GibbsOf hLm.aemeasurable (ae_of_all Q hL0) hlam,
    isType1Minimizer_iff_eq_type1GibbsOf hLm.aemeasurable (ae_of_all Q hL0) hlam]

/-- On any topological measurable space, the Type-I optimal measure `type1GibbsOf Q L lam` and
the Type-II optimal measure `type2Optimal Q L lam` have identical topological support. -/
theorem support_type1GibbsOf_eq_support_type2Optimal [TopologicalSpace M] {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lam ∈ type2LambdaSet Q L) :
    (type1GibbsOf Q L lam).support = (type2Optimal Q L lam).support := by
  have hparam := isType2Param_normFun hlam
  rw [support_type1GibbsOf_eq hparam.2.1 hL0 hparam.1, support_type2Optimal_eq hlam]

end Type1ToType2

section ExpectedLogEmpiricalRiskAndSensitivity

variable {M : Type*} [MeasurableSpace M]

/-- The expected log-empirical risk `Rbar_{Q, z, lam}(P) = ∫ logEmpiricalRiskFn Q L lam dP`.
Callers using Bochner integrals should guard with `Integrable (logEmpiricalRiskFn Q L lam) P`. -/
noncomputable def expectedLogEmpiricalRisk (Q : Measure M) (L : M → ℝ) (lam : ℝ)
    (P : Measure M) : ℝ :=
  ∫ θ, logEmpiricalRiskFn Q L lam θ ∂P

/-- Defining formula for `MeasureTheory.expectedLogEmpiricalRisk`. -/
theorem expectedLogEmpiricalRisk_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    expectedLogEmpiricalRisk Q L lam P = ∫ θ, logEmpiricalRiskFn Q L lam θ ∂P :=
  rfl

/-- Logarithmic regularization identity at the Type-II solution under finite reverse KL
divergence: `log lam = expectedLogEmpiricalRisk Q L lam (type2Optimal Q L lam) +
(klDiv (type2Optimal Q L lam) Q).toReal`. -/
theorem log_eq_expectedLogEmpiricalRisk_add_klDiv_of_ne_top {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L)
    (hkl : InformationTheory.klDiv (type2Optimal Q L lam) Q ≠ ⊤) :
    Real.log lam =
      expectedLogEmpiricalRisk Q L lam (type2Optimal Q L lam) +
        (InformationTheory.klDiv (type2Optimal Q L lam) Q).toReal := by
  have hparam := isType2Param_normFun hlam
  have hP2_prob : IsProbabilityMeasure (type2Optimal Q L lam) :=
    isProbabilityMeasure_type2Optimal hlam
  have hP2_ac : type2Optimal Q L lam ≪ Q := by
    rw [type2Optimal_def]
    exact type2Measure_absolutelyContinuous Q L lam (normFun Q L lam)
  have hkl_val : (InformationTheory.klDiv (type2Optimal Q L lam) Q).toReal =
      ∫ θ, Real.log (lam / (normFun Q L lam + L θ)) ∂(type2Optimal Q L lam) := by
    rw [type2Optimal_def] at hkl ⊢
    exact toReal_klDiv_type2Measure_Q hparam hkl
  have hint_llr : Integrable (fun θ ↦ Real.log (lam / (normFun Q L lam + L θ)))
      (type2Optimal Q L lam) := by
    rw [type2Optimal_def] at hkl ⊢
    exact (klDiv_type2Measure_Q_ne_top_iff hparam).mp hkl
  have hae : (fun θ ↦ Real.log (lam / (normFun Q L lam + L θ))) =ᵐ[type2Optimal Q L lam]
      fun θ ↦ Real.log lam - logEmpiricalRiskFn Q L lam θ := by
    filter_upwards [hP2_ac.ae_le hparam.2.2.1] with θ hpos
    rw [Real.log_div hparam.1.ne' hpos.ne', logEmpiricalRiskFn_def]
  have hV_int : Integrable (logEmpiricalRiskFn Q L lam) (type2Optimal Q L lam) := by
    have hsub : Integrable (fun θ ↦ Real.log lam - logEmpiricalRiskFn Q L lam θ)
        (type2Optimal Q L lam) := hint_llr.congr hae
    exact ((integrable_const (Real.log lam)).sub hsub).congr
      (ae_of_all _ fun θ ↦ by simp)
  rw [integral_congr_ae hae, integral_sub (integrable_const (Real.log lam)) hV_int,
    integral_const, probReal_univ, smul_eq_mul, one_mul, ← expectedLogEmpiricalRisk_def]
    at hkl_val
  linarith

/-- Unconditional logarithmic regularization identity at the Type-II solution for
`lam > lambdaStar Q L`. -/
theorem log_eq_expectedLogEmpiricalRisk_add_klDiv {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) :
    Real.log lam =
      expectedLogEmpiricalRisk Q L lam (type2Optimal Q L lam) +
        (InformationTheory.klDiv (type2Optimal Q L lam) Q).toReal :=
  log_eq_expectedLogEmpiricalRisk_add_klDiv_of_ne_top
    (Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam)
    (klDiv_type2Optimal_Q_ne_top hLm hL0 hlam)

/-- Logarithmic regularization identity at the reference measure `Q` under finite forward KL
divergence: `log lam = expectedLogEmpiricalRisk Q L lam Q -
(klDiv Q (type2Optimal Q L lam)).toReal`. -/
theorem log_eq_expectedLogEmpiricalRisk_self_sub_klDiv_of_ne_top {Q : Measure M}
    [IsProbabilityMeasure Q] {L : M → ℝ} {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L)
    (hkl : InformationTheory.klDiv Q (type2Optimal Q L lam) ≠ ⊤) :
    Real.log lam =
      expectedLogEmpiricalRisk Q L lam Q -
        (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal := by
  have hparam := isType2Param_normFun hlam
  have hkl_val : (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal =
      ∫ θ, Real.log ((normFun Q L lam + L θ) / lam) ∂Q := by
    rw [type2Optimal_def] at hkl ⊢
    exact toReal_klDiv_Q_type2Measure hparam hkl
  have hV_int : Integrable (logEmpiricalRiskFn Q L lam) Q := by
    rw [type2Optimal_def] at hkl
    exact ((klDiv_Q_type2Measure_ne_top_iff hparam).mp hkl).congr
      (ae_of_all Q fun θ ↦ (logEmpiricalRiskFn_def Q L lam θ).symm)
  have hae : (fun θ ↦ Real.log ((normFun Q L lam + L θ) / lam)) =ᵐ[Q]
      fun θ ↦ logEmpiricalRiskFn Q L lam θ - Real.log lam := by
    filter_upwards [hparam.2.2.1] with θ hpos
    rw [Real.log_div hpos.ne' hparam.1.ne', logEmpiricalRiskFn_def]
  rw [integral_congr_ae hae, integral_sub hV_int (integrable_const (Real.log lam)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, ← expectedLogEmpiricalRisk_def]
    at hkl_val
  linarith

/-- Logarithmic regularization identity at the reference measure `Q` when `L` is `Q`-integrable
and `lam ∈ type2LambdaSet Q L`. -/
theorem log_eq_expectedLogEmpiricalRisk_self_sub_klDiv {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLQ : Integrable L Q) {lam : ℝ} (hlam : lam ∈ type2LambdaSet Q L) :
    Real.log lam =
      expectedLogEmpiricalRisk Q L lam Q -
        (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal :=
  log_eq_expectedLogEmpiricalRisk_self_sub_klDiv_of_ne_top hlam (by
    rw [type2Optimal_def]
    exact klDiv_Q_type2Measure_ne_top_of_integrable (isType2Param_normFun hlam) hLQ)

/-- Sensitivity of the expected log-empirical risk:
`Sbar_{Q, lam}(z, P) = Rbar_{Q, z, lam}(P) - Rbar_{Q, z, lam}(type2Optimal Q L lam)`. -/
noncomputable def sensitivityType2 (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) : ℝ :=
  expectedLogEmpiricalRisk Q L lam P - expectedLogEmpiricalRisk Q L lam (type2Optimal Q L lam)

/-- Defining formula for `MeasureTheory.sensitivityType2`. -/
theorem sensitivityType2_def (Q : Measure M) (L : M → ℝ) (lam : ℝ) (P : Measure M) :
    sensitivityType2 Q L lam P =
      expectedLogEmpiricalRisk Q L lam P -
        expectedLogEmpiricalRisk Q L lam (type2Optimal Q L lam) :=
  rfl

/-- Exact Kullback-Leibler decomposition of `sensitivityType2` for any `P ∈ circleSet Q` with
integrable `logEmpiricalRiskFn Q L lam` and finite `klDiv P Q`. -/
theorem sensitivityType2_eq_klDiv {Q P : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam : ℝ} (hlam : lambdaStar Q L < lam)
    (hP : P ∈ circleSet Q) (hVP : Integrable (logEmpiricalRiskFn Q L lam) P)
    (hklP : InformationTheory.klDiv P Q ≠ ⊤) :
    sensitivityType2 Q L lam P =
      (InformationTheory.klDiv P (type2Optimal Q L lam)).toReal -
        (InformationTheory.klDiv P Q).toReal +
        (InformationTheory.klDiv (type2Optimal Q L lam) Q).toReal := by
  have hPprob : IsProbabilityMeasure P := (mem_circleSet_iff.mp hP).1
  have hlam_mem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  have hZ := integrable_exp_neg_logEmpiricalRiskFn hlam_mem
  have hgap := integral_add_inv_mul_toReal_klDiv_sub_helmholtzFreeEnergy
    zero_lt_one hZ hVP hklP
  rw [inv_one, one_mul, ← expectedLogEmpiricalRisk_def,
    helmholtzFreeEnergy_logEmpiricalRiskFn hlam_mem,
    gibbsMeasure_logEmpiricalRiskFn_eq_type2Optimal hlam_mem] at hgap
  have hlog := log_eq_expectedLogEmpiricalRisk_add_klDiv hLm hL0 hlam
  rw [sensitivityType2_def]
  linarith

/-- Jeffreys divergence identity for `sensitivityType2` evaluated at `Q` when `L` is
`Q`-integrable and `lam > lambdaStar Q L`. -/
theorem sensitivityType2_self_eq_jeffreys {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hLQ : Integrable L Q) {lam : ℝ}
    (hlam : lambdaStar Q L < lam) :
    sensitivityType2 Q L lam Q =
      (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal +
        (InformationTheory.klDiv (type2Optimal Q L lam) Q).toReal := by
  have hlam_mem : lam ∈ type2LambdaSet Q L := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 hlam
  have hlog1 := log_eq_expectedLogEmpiricalRisk_add_klDiv hLm hL0 hlam
  have hlog2 := log_eq_expectedLogEmpiricalRisk_self_sub_klDiv hLQ hlam_mem
  rw [sensitivityType2_def]
  linarith

/-- Under `Integrable L Q` and `lam > lambdaStar Q L`, the Type-II optimal measure achieves at
most the expected log-empirical risk of the reference measure `Q`. -/
theorem expectedLogEmpiricalRisk_type2Optimal_le_self {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) (hLQ : Integrable L Q)
    {lam : ℝ} (hlam : lambdaStar Q L < lam) :
    expectedLogEmpiricalRisk Q L lam (type2Optimal Q L lam) ≤
      expectedLogEmpiricalRisk Q L lam Q := by
  have hJ := sensitivityType2_self_eq_jeffreys hLm hL0 hLQ hlam
  rw [sensitivityType2_def] at hJ
  have h1 : 0 ≤ (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal := ENNReal.toReal_nonneg
  have h2 : 0 ≤ (InformationTheory.klDiv (type2Optimal Q L lam) Q).toReal := ENNReal.toReal_nonneg
  linarith

end ExpectedLogEmpiricalRiskAndSensitivity

section CrossRegularizationConnections

variable {M : Type*} [MeasurableSpace M]

/-- Unconditional integrability of `logEmpiricalRiskFn Q L alpha` against `type1GibbsOf Q L lam`
for all `lam > 0` and `alpha > lambdaStar Q L`, requiring no `Integrable L Q` hypothesis. -/
theorem integrable_logEmpiricalRiskFn_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ}
    (hlam : 0 < lam) (halpha : lambdaStar Q L < alpha) :
    Integrable (logEmpiricalRiskFn Q L alpha) (type1GibbsOf Q L lam) := by
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  rw [type1GibbsOf_def, integrable_gibbsMeasure_iff hZ]
  set c : ℝ := deltaStar Q L + normFun Q L alpha
  have hc : 0 < c := deltaStar_add_normFun_pos_of_lambdaStar_lt hLm hL0 halpha
  set C : ℝ := max (|Real.log c|) (|normFun Q L alpha| + lam)
  have hm : AEStronglyMeasurable
      (fun θ ↦ Real.exp (-(lam⁻¹ * L θ)) • logEmpiricalRiskFn Q L alpha θ) Q :=
    (((hLm.const_mul lam⁻¹).neg.exp).mul
      (aemeasurable_logEmpiricalRiskFn Q hLm alpha)).aestronglyMeasurable
  refine (integrable_const C).mono' hm ?_
  filter_upwards [hL0, ae_deltaStar_le hL0] with θ hLθ hδθ
  set u : ℝ := normFun Q L alpha + L θ
  have hcu : c ≤ u := by
    dsimp only [c, u]
    linarith
  have hu : 0 < u := hc.trans_le hcu
  have hy : 0 ≤ lam⁻¹ * L θ := mul_nonneg (inv_nonneg.mpr hlam.le) hLθ
  have hexp_le_one : Real.exp (-(lam⁻¹ * L θ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy)
  have hexp_mul_L : Real.exp (-(lam⁻¹ * L θ)) * L θ ≤ lam := by
    have h1 : lam⁻¹ * L θ ≤ Real.exp (lam⁻¹ * L θ) := by
      linarith [Real.add_one_le_exp (lam⁻¹ * L θ)]
    have h2 : lam⁻¹ * L θ * Real.exp (-(lam⁻¹ * L θ)) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h1
    calc
      Real.exp (-(lam⁻¹ * L θ)) * L θ = lam * (lam⁻¹ * L θ * Real.exp (-(lam⁻¹ * L θ))) := by
        field_simp [hlam.ne']
      _ ≤ lam * 1 := mul_le_mul_of_nonneg_left h2 hlam.le
      _ = lam := mul_one lam
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), logEmpiricalRiskFn_def]
  rcases le_or_gt 1 u with h1u | hu1
  · have hlog_nn : 0 ≤ Real.log u := Real.log_nonneg h1u
    have hlog_le : Real.log u ≤ |normFun Q L alpha| + L θ := by
      linarith [Real.log_le_sub_one_of_pos hu, le_abs_self (normFun Q L alpha)]
    calc
      Real.exp (-(lam⁻¹ * L θ)) * |Real.log u| = Real.exp (-(lam⁻¹ * L θ)) * Real.log u := by
        rw [abs_of_nonneg hlog_nn]
      _ ≤ Real.exp (-(lam⁻¹ * L θ)) * (|normFun Q L alpha| + L θ) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.exp_pos _).le
      _ = Real.exp (-(lam⁻¹ * L θ)) * |normFun Q L alpha| + Real.exp (-(lam⁻¹ * L θ)) * L θ := by
        ring
      _ ≤ 1 * |normFun Q L alpha| + lam :=
        add_le_add (mul_le_mul_of_nonneg_right hexp_le_one (abs_nonneg _)) hexp_mul_L
      _ = |normFun Q L alpha| + lam := by rw [one_mul]
      _ ≤ C := le_max_right _ _
  · have hlog_u_neg : Real.log u < 0 := Real.log_neg hu hu1
    have hc1 : c < 1 := hcu.trans_lt hu1
    have hlog_c_neg : Real.log c < 0 := Real.log_neg hc hc1
    have habs_le : |Real.log u| ≤ |Real.log c| := by
      rw [abs_of_neg hlog_u_neg, abs_of_neg hlog_c_neg]
      linarith [Real.log_le_log hc hcu]
    calc
      Real.exp (-(lam⁻¹ * L θ)) * |Real.log u| ≤ 1 * |Real.log c| :=
        mul_le_mul hexp_le_one habs_le (abs_nonneg _) zero_le_one
      _ = |Real.log c| := one_mul _
      _ ≤ C := le_max_left _ _

/-- Unconditional finiteness of `klDiv (type2Optimal Q L alpha) (type1GibbsOf Q L lam)` for
`lam > 0` and `alpha > lambdaStar Q L`. -/
theorem klDiv_type2Optimal_type1GibbsOf_ne_top {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ}
    (hlam : 0 < lam) (halpha : lambdaStar Q L < alpha) :
    InformationTheory.klDiv (type2Optimal Q L alpha) (type1GibbsOf Q L lam) ≠ ⊤ := by
  have halpha_mem := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 halpha
  have : IsProbabilityMeasure (type2Optimal Q L alpha) :=
    isProbabilityMeasure_type2Optimal halpha_mem
  have hZ := integrable_exp_neg_div_of_nonneg hLm hL0 hlam
  have hLP2 : Integrable L (type2Optimal Q L alpha) := by
    rw [type2Optimal_def]
    exact integrable_type2Measure (isType2Param_normFun halpha_mem)
  rw [type1GibbsOf_def]
  exact klDiv_gibbsMeasure_ne_top hZ hLP2 (klDiv_type2Optimal_Q_ne_top hLm hL0 halpha)

/-- Unconditional finiteness of `klDiv (type1GibbsOf Q L lam) (type2Optimal Q L alpha)` for
`lam > 0` and `alpha > lambdaStar Q L`. -/
theorem klDiv_type1GibbsOf_type2Optimal_ne_top {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ}
    (hlam : 0 < lam) (halpha : lambdaStar Q L < alpha) :
    InformationTheory.klDiv (type1GibbsOf Q L lam) (type2Optimal Q L alpha) ≠ ⊤ := by
  have halpha_mem := Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 halpha
  have : IsProbabilityMeasure (type1GibbsOf Q L lam) :=
    isProbabilityMeasure_type1GibbsOf hLm hL0 hlam
  have hZ := integrable_exp_neg_logEmpiricalRiskFn halpha_mem
  have hVP1 := integrable_logEmpiricalRiskFn_type1GibbsOf hLm hL0 hlam halpha
  rw [← gibbsMeasure_logEmpiricalRiskFn_eq_type2Optimal halpha_mem]
  exact klDiv_gibbsMeasure_ne_top hZ hVP1 (klDiv_type1GibbsOf_ne_top hLm hL0 hlam)

/-- Cross-regularization identity at the Type-II solution `type2Optimal Q L alpha` for
`lam > 0` and `alpha > lambdaStar Q L`. -/
theorem inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type2Optimal
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q)
    (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ} (hlam : 0 < lam) (halpha : lambdaStar Q L < alpha) :
    lam⁻¹ * expectedEmpiricalRisk L (type2Optimal Q L alpha) -
        expectedLogEmpiricalRisk Q L alpha (type2Optimal Q L alpha) =
      (InformationTheory.klDiv (type2Optimal Q L alpha) (type1GibbsOf Q L lam)).toReal -
        Real.log alpha - cumulantGenFun Q L (-lam⁻¹) := by
  have halpha_mem : alpha ∈ type2LambdaSet Q L :=
    Ioi_lambdaStar_subset_type2LambdaSet hLm hL0 halpha
  have hP2_mem : type2Optimal Q L alpha ∈ triangleUpSet Q :=
    circleSet_subset_triangleUpSet Q (type2Optimal_mem_circleSet halpha_mem)
  have hLP2 : Integrable L (type2Optimal Q L alpha) := by
    rw [type2Optimal_def]
    exact integrable_type2Measure (isType2Param_normFun halpha_mem)
  have hklP2 : InformationTheory.klDiv (type2Optimal Q L alpha) Q ≠ ⊤ :=
    klDiv_type2Optimal_Q_ne_top hLm hL0 halpha
  have hS1 := sensitivityType1_eq_klDiv hP2_mem hLm hL0 hLP2 hlam hklP2
  have hS1_mul := congrArg (lam⁻¹ * ·) hS1
  rw [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul, sensitivityType1_def] at hS1_mul
  linarith [klDiv_type1GibbsOf_eq hLm hL0 hlam,
    log_eq_expectedLogEmpiricalRisk_add_klDiv hLm hL0 halpha]

/-- Cross-regularization identity at the Type-I solution `type1GibbsOf Q L lam` for `lam > 0`
and `alpha > lambdaStar Q L`. -/
theorem inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type1GibbsOf
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} (hLm : AEMeasurable L Q)
    (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ} (hlam : 0 < lam) (halpha : lambdaStar Q L < alpha) :
    lam⁻¹ * expectedEmpiricalRisk L (type1GibbsOf Q L lam) -
        expectedLogEmpiricalRisk Q L alpha (type1GibbsOf Q L lam) =
      -(InformationTheory.klDiv (type1GibbsOf Q L lam) (type2Optimal Q L alpha)).toReal -
        (Real.log alpha + cumulantGenFun Q L (-lam⁻¹)) := by
  have hP1_mem : type1GibbsOf Q L lam ∈ circleSet Q := type1GibbsOf_mem_circleSet hLm hL0 hlam
  have hVP1 : Integrable (logEmpiricalRiskFn Q L alpha) (type1GibbsOf Q L lam) :=
    integrable_logEmpiricalRiskFn_type1GibbsOf hLm hL0 hlam halpha
  have hklP1_ne : InformationTheory.klDiv (type1GibbsOf Q L lam) Q ≠ ⊤ :=
    klDiv_type1GibbsOf_ne_top hLm hL0 hlam
  have hS2 := sensitivityType2_eq_klDiv hLm hL0 halpha hP1_mem hVP1 hklP1_ne
  rw [sensitivityType2_def] at hS2
  linarith [klDiv_type1GibbsOf_eq hLm hL0 hlam,
    log_eq_expectedLogEmpiricalRisk_add_klDiv hLm hL0 halpha]

/-- Exact difference of KL divergences to `Q` between the Type-I solution `type1GibbsOf Q L lam`
and the Type-II solution `type2Optimal Q L alpha` for `lam > 0` and `alpha > lambdaStar Q L`. -/
theorem klDiv_type1GibbsOf_sub_klDiv_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ}
    (hlam : 0 < lam) (halpha : lambdaStar Q L < alpha) :
    (InformationTheory.klDiv (type1GibbsOf Q L lam) Q).toReal -
        (InformationTheory.klDiv (type2Optimal Q L alpha) Q).toReal =
      -(Real.log alpha + cumulantGenFun Q L (-lam⁻¹)) +
        (expectedLogEmpiricalRisk Q L alpha (type2Optimal Q L alpha) -
          lam⁻¹ * expectedEmpiricalRisk L (type1GibbsOf Q L lam)) := by
  linarith [klDiv_type1GibbsOf_eq hLm hL0 hlam,
    log_eq_expectedLogEmpiricalRisk_add_klDiv hLm hL0 halpha]

/-- Jeffreys divergence identity equating the sum of the rescaled Type-I sensitivity at
`type2Optimal Q L alpha` and the Type-II sensitivity at `type1GibbsOf Q L lam` to the
symmetrized KL divergence between `type2Optimal Q L alpha` and `type1GibbsOf Q L lam`. -/
theorem inv_mul_sensitivityType1_add_sensitivityType2 {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ}
    (hlam : 0 < lam) (halpha : lambdaStar Q L < alpha) :
    lam⁻¹ * sensitivityType1 Q L lam (type2Optimal Q L alpha) +
        sensitivityType2 Q L alpha (type1GibbsOf Q L lam) =
      (InformationTheory.klDiv (type2Optimal Q L alpha) (type1GibbsOf Q L lam)).toReal +
        (InformationTheory.klDiv (type1GibbsOf Q L lam) (type2Optimal Q L alpha)).toReal := by
  have h1 := inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type2Optimal
    hLm hL0 hlam halpha
  have h2 := inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type1GibbsOf
    hLm hL0 hlam halpha
  rw [sensitivityType1_def, sensitivityType2_def]
  linarith

/-- Exact Type-II sensitivity of `type1GibbsOf Q L lam` relative to `type2Optimal Q L alpha`
for `lam > 0` and `alpha > lambdaStar Q L`. -/
theorem sensitivityType2_type1GibbsOf {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ}
    (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ} (hlam : 0 < lam)
    (halpha : lambdaStar Q L < alpha) :
    sensitivityType2 Q L alpha (type1GibbsOf Q L lam) =
      (InformationTheory.klDiv (type1GibbsOf Q L lam) (type2Optimal Q L alpha)).toReal +
        (Real.log alpha + cumulantGenFun Q L (-lam⁻¹)) -
        (expectedLogEmpiricalRisk Q L alpha (type2Optimal Q L alpha) -
          lam⁻¹ * expectedEmpiricalRisk L (type1GibbsOf Q L lam)) := by
  have h := inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type1GibbsOf
    hLm hL0 hlam halpha
  rw [sensitivityType2_def]
  linarith

/-- Exact rescaled Type-I sensitivity of `type2Optimal Q L alpha` relative to
`type1GibbsOf Q L lam` for `lam > 0` and `alpha > lambdaStar Q L`. -/
theorem inv_mul_sensitivityType1_type2Optimal {Q : Measure M} [IsProbabilityMeasure Q]
    {L : M → ℝ} (hLm : AEMeasurable L Q) (hL0 : 0 ≤ᵐ[Q] L) {lam alpha : ℝ}
    (hlam : 0 < lam) (halpha : lambdaStar Q L < alpha) :
    lam⁻¹ * sensitivityType1 Q L lam (type2Optimal Q L alpha) =
      (InformationTheory.klDiv (type2Optimal Q L alpha) (type1GibbsOf Q L lam)).toReal -
        (Real.log alpha + cumulantGenFun Q L (-lam⁻¹)) +
        (expectedLogEmpiricalRisk Q L alpha (type2Optimal Q L alpha) -
          lam⁻¹ * expectedEmpiricalRisk L (type1GibbsOf Q L lam)) := by
  have h := inv_mul_expectedEmpiricalRisk_sub_expectedLogEmpiricalRisk_type2Optimal
    hLm hL0 hlam halpha
  rw [sensitivityType1_def]
  linarith

end CrossRegularizationConnections

end Papers.arxiv_2410_02833
