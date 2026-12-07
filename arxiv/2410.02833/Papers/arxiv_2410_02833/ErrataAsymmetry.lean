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

public import Papers.arxiv_2410_02833.Asymmetry

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Formal Counterexamples to Source Asymmetry Errata (Daunas, Esnaola, Perlaza, and Poor 2024)

This module formalizes explicit mathematical counterexamples demonstrating Errata 6 and 7 of Daunas,
Esnaola, Perlaza, and Poor (2024), *On the Asymmetry of Relative Entropy Regularization in
Empirical Risk Minimization* (`arXiv:2410.02833v3`), explaining why the repaired Type-I / Type-II
equivalence and cross-regularization identities in `Asymmetry.lean` are sharp. Errata 1–5 are
formalized in `Papers/arxiv-2410.02833/Errata.lean`, and Erratum 8 is formalized in
`Papers/arxiv-2410.02833/AppALeibniz.lean`.

## Main declarations

* `Papers.arxiv_2410_02833.erratum6_missing_lambda_and_type2ToType1_value_mismatch`: counterexample
  on `Bool` showing that omitting `λ` before `D_KL(Q ‖ P)` breaks optimality of `type1GibbsOf` and
  that the claimed Type-II / Type-I optimal-value equality in Theorem 7.1 fails.
* `Papers.arxiv_2410_02833.erratum6_type1ToType2_value_mismatch`: counterexample on `Bool` showing
  that the claimed Type-I / Type-II optimal-value equality in Theorem 7.1 fails both without and
  with the missing factor `λ`.
* `Papers.arxiv_2410_02833.erratum7_cross_regularization_identities_fail`: counterexample on `Bool`
  falsifying the signed cross-regularization KL difference identity, both sensitivity identities,
  and the Appendix S sign-flipped difference equation.

## Source correspondence

* Erratum 6 (`\label{Theo_ERMlogType1To2}`, `\label{EqOpERMLinkT2_T1}`,
  `\label{EqOpType2ToType1}`, `\label{EqOpType1ToType2}`):
  `Papers.arxiv_2410_02833.erratum6_missing_lambda_and_type2ToType1_value_mismatch`,
  `Papers.arxiv_2410_02833.erratum6_type1ToType2_value_mismatch`.
* Erratum 7 (`\label{lemm_connectType1vsType2}`, `\label{EqLemmTp1Tp2ConnKl}`,
  `\label{EqconnT1vsT2DiffT2}`, `\label{EqconnT1vsT2DiffT1}`, `\label{EqDiffST1ST2}`):
  `Papers.arxiv_2410_02833.erratum7_cross_regularization_identities_fail`.
-/

@[expose] public section

open MeasureTheory Filter Set InformationTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_02833

section BoolHelpers

private lemma discrete_ae_eq_pointwise {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → β} (h : f =ᵐ[μ] g)
    {x : α} (hx : μ {x} ≠ 0) : f x = g x := by
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h))

private lemma discrete_ae_pos_of_ae {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (h : ∀ᵐ x ∂μ, 0 < f x)
    {x : α} (hx : μ {x} ≠ 0) : 0 < f x := by
  by_contra hle
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hle) (ae_iff.mp h))

private lemma discrete_ae_le_pointwise {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (h : f ≤ᵐ[μ] g)
    {x : α} (hx : μ {x} ≠ 0) : f x ≤ g x := by
  by_contra hlt; exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hlt) (ae_iff.mp h))

private lemma real_log_two_lt_one : Real.log 2 < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr Real.exp_one_gt_two

private noncomputable def fairBoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac false + Measure.dirac true)

private lemma isProbabilityMeasure_fairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  refine ⟨?_⟩; rw [fairBoolMeasure]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairBoolMeasure]; cases b <;> simp

private lemma fairBoolMeasure_singleton_ne_zero (b : Bool) : fairBoolMeasure {b} ≠ 0 := by
  rw [fairBoolMeasure_singleton]; simp

private lemma fairBoolMeasure_real_singleton (b : Bool) :
    fairBoolMeasure.real {b} = (2 : ℝ)⁻¹ := by
  rw [Measure.real, fairBoolMeasure_singleton, ENNReal.toReal_inv]; norm_num

private lemma integral_fairBoolMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂fairBoolMeasure = (2 : ℝ)⁻¹ * f false + (2 : ℝ)⁻¹ * f true := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, fairBoolMeasure_real_singleton]
  ring

private lemma mem_triangleDownSet_fairBool_klDiv_ne_top {σ : Measure Bool}
    (hσ : σ ∈ triangleDownSet fairBoolMeasure) :
    InformationTheory.klDiv fairBoolMeasure σ ≠ ⊤ := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have _ : IsProbabilityMeasure σ := hσ.1
  rw [klDiv_ne_top_iff]
  exact ⟨hσ.2, Integrable.of_finite⟩

end BoolHelpers

section Erratum6And7

private def boolRisk (c : ℝ) (b : Bool) : ℝ := if b then c else 0

private lemma measurable_boolRisk (c : ℝ) : Measurable (boolRisk c) := Measurable.of_discrete

private lemma boolRisk_nonneg {c : ℝ} (hc : 0 ≤ c) (b : Bool) : 0 ≤ boolRisk c b := by
  cases b <;> simp [boolRisk, hc]

private lemma bool_type2Obj_invExpEmpiricalRiskFn_eq {c lam : ℝ}
    {σ : Measure Bool} (hσ : σ ∈ triangleDownSet fairBoolMeasure) (α : ℝ) :
    type2Obj fairBoolMeasure (invExpEmpiricalRiskFn fairBoolMeasure (boolRisk c) lam) α σ =
      type2Obj fairBoolMeasure (invExpShiftedRiskFn fairBoolMeasure (boolRisk c) lam) α σ -
        normFun fairBoolMeasure (boolRisk c) lam := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have _ : IsProbabilityMeasure σ := hσ.1
  rw [type2Obj_def, type2Obj_def, expectedEmpiricalRisk_def, expectedEmpiricalRisk_def]
  have hfn : invExpEmpiricalRiskFn fairBoolMeasure (boolRisk c) lam =
      fun b ↦ invExpShiftedRiskFn fairBoolMeasure (boolRisk c) lam b -
        normFun fairBoolMeasure (boolRisk c) lam := by
    ext b
    rw [invExpShiftedRiskFn_def]
    ring
  rw [hfn, integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
    smul_eq_mul, one_mul]
  ring

private lemma fairBool_wpos_setup (c : ℝ) :
    let Wpos := invExpShiftedRiskFn fairBoolMeasure (boolRisk c) 2
    Measurable Wpos ∧ (∀ b, 0 ≤ Wpos b) ∧ (1 : ℝ) ∈ type2LambdaSet fairBoolMeasure Wpos ∧
      (∀ b, 0 ≤ normFun fairBoolMeasure Wpos 1 + Wpos b) := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  intro Wpos
  have hWm : Measurable Wpos :=
    measurable_invExpShiftedRiskFn fairBoolMeasure (measurable_boolRisk c) 2
  have hW0 : ∀ b, 0 ≤ Wpos b :=
    fun b ↦ invExpShiftedRiskFn_nonneg fairBoolMeasure (boolRisk c) (by norm_num) b
  have h1 : (1 : ℝ) ∈ type2LambdaSet fairBoolMeasure Wpos := by
    rw [type2LambdaSet_eq_Ioi_of_finite hWm.aemeasurable (ae_of_all _ hW0)]
    norm_num
  have hbeta0 : ∀ b, 0 ≤ normFun fairBoolMeasure Wpos 1 + Wpos b := by
    have hdelta_lt : -deltaStar fairBoolMeasure Wpos < normFun fairBoolMeasure Wpos 1 :=
      neg_deltaStar_lt_normFun_of_lambdaStar_lt hWm.aemeasurable (ae_of_all _ hW0)
        (by rw [lambdaStar_eq_zero_of_finite hWm.aemeasurable (ae_of_all _ hW0)]; norm_num)
    intro b
    have hdb : deltaStar fairBoolMeasure Wpos ≤ Wpos b :=
      discrete_ae_le_pointwise (ae_deltaStar_le (ae_of_all _ hW0))
        (fairBoolMeasure_singleton_ne_zero b)
    linarith
  exact ⟨hWm, hW0, h1, hbeta0⟩

private lemma err6_normFun_boolRisk_one_two_gt_one :
    1 < normFun fairBoolMeasure (boolRisk 1) 2 := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  have hpos1 : ∀ᵐ b ∂fairBoolMeasure, 0 < 1 + boolRisk 1 b :=
    ae_of_all _ fun b ↦ by cases b <;> norm_num [boolRisk]
  have h43 : normFunInv fairBoolMeasure (boolRisk 1) 1 = 4 / 3 := by
    rw [normFunInv_def, integral_fairBoolMeasure]
    norm_num [boolRisk]
  have h1_mem : (4 / 3 : ℝ) ∈ type2LambdaSet fairBoolMeasure (boolRisk 1) := by
    rw [← h43]
    exact normFunInv_mem_type2LambdaSet (measurable_boolRisk 1).aemeasurable
      hpos1 Integrable.of_finite
  have h2_mem : (2 : ℝ) ∈ type2LambdaSet fairBoolMeasure (boolRisk 1) := by
    rw [type2LambdaSet_eq_Ioi_of_finite (measurable_boolRisk 1).aemeasurable
      (ae_of_all _ (boolRisk_nonneg zero_le_one))]
    norm_num
  have hnorm_43 : normFun fairBoolMeasure (boolRisk 1) (4 / 3) = 1 := by
    rw [← h43]
    exact normFun_normFunInv ((mem_type2BetaSet_iff_integrable
      (measurable_boolRisk 1).aemeasurable).mpr ⟨hpos1, Integrable.of_finite⟩)
  have hlt := strictMonoOn_normFun (boolRisk 1) h1_mem h2_mem (by norm_num)
  rwa [hnorm_43] at hlt

private lemma err6_sigma_ne_type1Gibbs :
    type2Optimal fairBoolMeasure (invExpShiftedRiskFn fairBoolMeasure (boolRisk 1) 2) 1 ≠
      type1GibbsOf fairBoolMeasure (boolRisk 1) 2 := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let L := boolRisk 1
  let Wpos := invExpShiftedRiskFn fairBoolMeasure L 2
  intro heq
  obtain ⟨hWm, _, h1, _⟩ := fairBool_wpos_setup 1
  have hrn := congrArg (fun m : Measure Bool ↦ m.rnDeriv fairBoolMeasure) heq
  have hae : type2Density Wpos 1 (normFun fairBoolMeasure Wpos 1) =ᵐ[fairBoolMeasure]
      fun b ↦ ENNReal.ofReal (Real.exp (-((2 : ℝ)⁻¹ * L b) -
        cumulantGenFun fairBoolMeasure L (-2⁻¹))) := by
    have h1rn := rnDeriv_type2Optimal (Q := fairBoolMeasure) hWm.aemeasurable 1
    have h2rn := rnDeriv_type1GibbsOf (Q := fairBoolMeasure) (measurable_boolRisk 1).aemeasurable
      (ae_of_all _ (boolRisk_nonneg zero_le_one)) (by norm_num : (0 : ℝ) < 2)
    rw [hrn] at h1rn
    filter_upwards [h1rn, h2rn] with b hb1 hb2
    rw [← hb1, hb2]
    congr 2
    ring
  have hae_pos := (isType2Param_normFun h1).2.2.1
  have hposF := discrete_ae_pos_of_ae hae_pos (fairBoolMeasure_singleton_ne_zero false)
  have hposT := discrete_ae_pos_of_ae hae_pos (fairBoolMeasure_singleton_ne_zero true)
  have hF := discrete_ae_eq_pointwise hae (fairBoolMeasure_singleton_ne_zero false)
  have hT := discrete_ae_eq_pointwise hae (fairBoolMeasure_singleton_ne_zero true)
  dsimp only [type2Density_def] at hF hT
  have hF' := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg zero_le_one hposF.le)
    (Real.exp_pos _).le).mp hF
  have hT' := (ENNReal.ofReal_eq_ofReal_iff (div_nonneg zero_le_one hposT.le)
    (Real.exp_pos _).le).mp hT
  have hW_F : Wpos false = 2 * Real.exp (cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
    dsimp only [Wpos]
    rw [invExpShiftedRiskFn_eq fairBoolMeasure L 2 false, div_eq_mul_inv, ← Real.exp_neg]
    simp [L, boolRisk]
  have hW_T : Wpos true = 2 * Real.exp ((2 : ℝ)⁻¹ + cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
    dsimp only [Wpos]
    rw [invExpShiftedRiskFn_eq fairBoolMeasure L 2 true, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; simp [L, boolRisk]; ring
  have hinvF : normFun fairBoolMeasure Wpos 1 + Wpos false =
      Real.exp (cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
    rw [one_div, inv_eq_iff_eq_inv] at hF'
    have hneg : (Real.exp (-(2⁻¹ * L false) - cumulantGenFun fairBoolMeasure L (-2⁻¹)))⁻¹ =
        Real.exp (cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
      rw [← Real.exp_neg]; congr 1; simp [L, boolRisk]
    linarith
  have hinvT : normFun fairBoolMeasure Wpos 1 + Wpos true =
      Real.exp ((2 : ℝ)⁻¹ + cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
    rw [one_div, inv_eq_iff_eq_inv] at hT'
    have hneg : (Real.exp (-(2⁻¹ * L true) - cumulantGenFun fairBoolMeasure L (-2⁻¹)))⁻¹ =
        Real.exp ((2 : ℝ)⁻¹ + cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
      rw [← Real.exp_neg]; congr 1; simp [L, boolRisk]; ring
    linarith
  have hK_eq : Real.exp (cumulantGenFun fairBoolMeasure L (-2⁻¹)) =
      Real.exp ((2 : ℝ)⁻¹ + cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by linarith
  have hL_eq := Real.exp_injective hK_eq
  linarith

/-- **Erratum 6 (Part 1)** (`\label{Theo_ERMlogType1To2}`, `\label{EqOpERMLinkT2_T1}`, and
`\label{EqOpType2ToType1}`): on `Bool` with `fairBoolMeasure`, `L b = if b then 1 else 0`, and
`lam = 2`, omitting `λ` before `D_KL(Q ‖ P)` breaks optimality of `type1GibbsOf Q L 2`, and the
claimed minimum-value equality in `\label{EqOpType2ToType1}` fails in both `ℝ≥0∞` and `ℝ`. -/
theorem erratum6_missing_lambda_and_type2ToType1_value_mismatch :
    ∃ (Q : Measure Bool) (_ : IsProbabilityMeasure Q) (L : Bool → ℝ) (lam : ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧ Integrable L Q ∧ lam ∈ type2LambdaSet Q L ∧
        (∀ θ, 0 ≤ normFun Q L lam + L θ) ∧
        ¬ IsType2Minimizer Q (invExpShiftedRiskFn Q L lam) 1 (type1GibbsOf Q L lam) ∧
        (∃ σ ∈ triangleDownSet Q,
          type2Obj Q (invExpEmpiricalRiskFn Q L lam) 1 σ <
            type2Obj Q (invExpEmpiricalRiskFn Q L lam) 1 (type1GibbsOf Q L lam)) ∧
        sInf ((lintegralType2Obj Q L lam) '' triangleDownSet Q) <
          sInf ((lintegralType1Obj Q (logEmpiricalRiskFn Q L lam) 1) '' triangleUpSet Q) ∧
        type2Obj Q L lam (type2Optimal Q L lam) <
          type1Obj Q (logEmpiricalRiskFn Q L lam) 1 (type2Optimal Q L lam) := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let L : Bool → ℝ := boolRisk 1
  have hLm : Measurable L := measurable_boolRisk 1
  have hL0 : ∀ b, 0 ≤ L b := boolRisk_nonneg zero_le_one
  have hLQ : Integrable L fairBoolMeasure := Integrable.of_finite
  have hlam2 : (2 : ℝ) ∈ type2LambdaSet fairBoolMeasure L := by
    rw [type2LambdaSet_eq_Ioi_of_finite hLm.aemeasurable (ae_of_all _ hL0)]
    norm_num
  have hnorm_gt1 : 1 < normFun fairBoolMeasure L 2 := err6_normFun_boolRisk_one_two_gt_one
  have hbeta0 : ∀ b, 0 ≤ normFun fairBoolMeasure L 2 + L b := fun b ↦ by linarith [hL0 b]
  let Wpos : Bool → ℝ := invExpShiftedRiskFn fairBoolMeasure L 2
  obtain ⟨hWpos_m, hWpos_0, h1_Wpos, hbeta_Wpos_0⟩ := fairBool_wpos_setup 1
  let σ : Measure Bool := type2Optimal fairBoolMeasure Wpos 1
  have _ : IsProbabilityMeasure σ := isProbabilityMeasure_type2Optimal h1_Wpos
  have _ : IsProbabilityMeasure (type1GibbsOf fairBoolMeasure L 2) :=
    isProbabilityMeasure_type1GibbsOf hLm.aemeasurable (ae_of_all _ hL0) (by norm_num)
  have hσ_min : IsType2Minimizer fairBoolMeasure Wpos 1 σ :=
    isType2Minimizer_type2Optimal hWpos_m hWpos_0 h1_Wpos hbeta_Wpos_0
  have hnot_min : ¬ IsType2Minimizer fairBoolMeasure Wpos 1 (type1GibbsOf fairBoolMeasure L 2) := by
    rw [isType2Minimizer_iff_eq_type2Measure_of_integrable hWpos_m hWpos_0 Integrable.of_finite
      (isType2Param_normFun h1_Wpos) hbeta_Wpos_0,
      (isType2Param_normFun h1_Wpos).type2Measure_eq_type2Optimal]
    exact err6_sigma_ne_type1Gibbs.symm
  have hσ_mem : σ ∈ triangleDownSet fairBoolMeasure := type2Optimal_mem_triangleDownSet h1_Wpos
  have hP1_mem : type1GibbsOf fairBoolMeasure L 2 ∈ triangleDownSet fairBoolMeasure :=
    circleSet_subset_triangleDownSet _ (type1GibbsOf_mem_circleSet hLm.aemeasurable
      (ae_of_all _ hL0) (by norm_num))
  have hkl_σ := mem_triangleDownSet_fairBool_klDiv_ne_top hσ_mem
  have hkl_P1 := mem_triangleDownSet_fairBool_klDiv_ne_top hP1_mem
  have hlt_obj : type2Obj fairBoolMeasure (invExpEmpiricalRiskFn fairBoolMeasure L 2) 1 σ <
      type2Obj fairBoolMeasure (invExpEmpiricalRiskFn fairBoolMeasure L 2) 1
        (type1GibbsOf fairBoolMeasure L 2) := by
    rw [bool_type2Obj_invExpEmpiricalRiskFn_eq hσ_mem 1,
      bool_type2Obj_invExpEmpiricalRiskFn_eq hP1_mem 1]
    have hle := hσ_min.2 (type1GibbsOf fairBoolMeasure L 2) hP1_mem
    have hne_lint : lintegralType2Obj fairBoolMeasure Wpos 1 σ ≠
        lintegralType2Obj fairBoolMeasure Wpos 1 (type1GibbsOf fairBoolMeasure L 2) := by
      intro heq
      exact hnot_min ⟨hP1_mem, fun τ hτ ↦ heq ▸ hσ_min.2 τ hτ⟩
    have hP1_ne_top : lintegralType2Obj fairBoolMeasure Wpos 1
        (type1GibbsOf fairBoolMeasure L 2) ≠ ⊤ := by
      rw [lintegralType2Obj_def]
      refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl_P1⟩
      rw [← ofReal_expectedEmpiricalRisk_eq_lintegral Integrable.of_finite (ae_of_all _ hWpos_0)]
      exact ENNReal.ofReal_ne_top
    rw [type2Obj_eq_toReal_lintegralType2Obj (ae_of_all _ hWpos_0) Integrable.of_finite
        (by norm_num : (0 : ℝ) < 1) hkl_σ,
      type2Obj_eq_toReal_lintegralType2Obj (ae_of_all _ hWpos_0) Integrable.of_finite
        (by norm_num : (0 : ℝ) < 1) hkl_P1]
    linarith [ENNReal.toReal_strict_mono hP1_ne_top (lt_of_le_of_ne hle hne_lint)]
  have hV_pos : ∀ b, 0 < logEmpiricalRiskFn fairBoolMeasure L 2 b := fun b ↦ by
    rw [logEmpiricalRiskFn_def]
    exact Real.log_pos (by linarith [hL0 b])
  have htype2_le_half :
      type2Obj fairBoolMeasure L 2 (type2Optimal fairBoolMeasure L 2) ≤ 1 / 2 := by
    have hle := type2Obj_type2Measure_le_of_mem_triangleDownSet hLm hL0
      (isType2Param_normFun hlam2) hbeta0
      (klDiv_Q_type2Measure_ne_top_of_integrable (isType2Param_normFun hlam2) hLQ)
      (circleSet_subset_triangleDownSet _ (self_mem_circleSet fairBoolMeasure)) hLQ (by simp)
    rw [(isType2Param_normFun hlam2).type2Measure_eq_type2Optimal] at hle
    have hQobj : type2Obj fairBoolMeasure L 2 fairBoolMeasure = 1 / 2 := by
      rw [type2Obj_def, expectedEmpiricalRisk_def, integral_fairBoolMeasure, klDiv_self]
      norm_num [L, boolRisk]
    linarith
  have htype1_eq_log2 : type1Obj fairBoolMeasure (logEmpiricalRiskFn fairBoolMeasure L 2) 1
      (type2Optimal fairBoolMeasure L 2) = Real.log 2 := by
    have _ : IsProbabilityMeasure (type2Optimal fairBoolMeasure L 2) :=
      isProbabilityMeasure_type2Optimal hlam2
    rw [type1Obj_def, one_mul, expectedEmpiricalRisk_def, ← expectedLogEmpiricalRisk_def]
    have hkl_eq := log_eq_expectedLogEmpiricalRisk_add_klDiv (Q := fairBoolMeasure)
      hLm.aemeasurable (ae_of_all _ hL0) (lam := 2)
      (by rw [lambdaStar_eq_zero_of_finite hLm.aemeasurable (ae_of_all _ hL0)]; norm_num)
    linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hinf_2 : sInf ((lintegralType2Obj fairBoolMeasure L 2) '' triangleDownSet fairBoolMeasure) ≤
      ENNReal.ofReal (1 / 2) := by
    have hQ_lint :
        lintegralType2Obj fairBoolMeasure L 2 fairBoolMeasure = ENNReal.ofReal (1 / 2) := by
      rw [lintegralType2Obj_def, klDiv_self, mul_zero, add_zero,
        ← ofReal_expectedEmpiricalRisk_eq_lintegral hLQ (ae_of_all _ hL0),
        expectedEmpiricalRisk_def, integral_fairBoolMeasure]
      norm_num [L, boolRisk]
    have hmem_inf : lintegralType2Obj fairBoolMeasure L 2 fairBoolMeasure ∈
        (lintegralType2Obj fairBoolMeasure L 2) '' triangleDownSet fairBoolMeasure :=
      ⟨fairBoolMeasure,
        circleSet_subset_triangleDownSet _ (self_mem_circleSet fairBoolMeasure), rfl⟩
    exact (csInf_le (OrderBot.bddBelow _) hmem_inf).trans_eq hQ_lint
  have hinf_1 : ENNReal.ofReal (Real.log 2) ≤
      sInf ((lintegralType1Obj fairBoolMeasure (logEmpiricalRiskFn fairBoolMeasure L 2) 1) ''
        triangleUpSet fairBoolMeasure) := by
    have hleast := isLeast_lintegralType1Obj (Q := fairBoolMeasure)
      (measurable_logEmpiricalRiskFn fairBoolMeasure hLm 2).aemeasurable
      (ae_of_all _ fun b ↦ (hV_pos b).le) (by norm_num : (0 : ℝ) < 1)
    have hval : ENNReal.ofReal (-1 * cumulantGenFun fairBoolMeasure
        (logEmpiricalRiskFn fairBoolMeasure L 2) (-1⁻¹)) = ENNReal.ofReal (Real.log 2) := by
      rw [cumulantGenFun_neg_inv_eq_logPartition, inv_one, logPartition_logEmpiricalRiskFn hlam2]
      simp
    rw [hleast.csInf_eq, hval]
  refine ⟨fairBoolMeasure, inferInstance, L, 2, hLm, hL0, hLQ, hlam2, hbeta0, hnot_min,
    ⟨σ, hσ_mem, hlt_obj⟩, ?_, by linarith⟩
  exact hinf_2.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))).mpr
    hlog2_gt |>.trans_le hinf_1)

private lemma err6_bool40_type1Obj_lt :
    type1Obj fairBoolMeasure (boolRisk 40) 2
      (type1GibbsOf fairBoolMeasure (boolRisk 40) 2) < 2 := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let L := boolRisk 40
  have hLm : Measurable L := measurable_boolRisk 40
  have hL0 : ∀ b, 0 ≤ L b := boolRisk_nonneg (by norm_num)
  have hZ_gt : (1 / 2 : ℝ) < ∫ b, Real.exp (-(1 / 2 : ℝ) * L b) ∂fairBoolMeasure := by
    rw [integral_fairBoolMeasure]
    have h0 : Real.exp (-(1 / 2 : ℝ) * L false) = 1 := by simp [L, boolRisk]
    rw [h0]
    linarith [Real.exp_pos (-(1 / 2 : ℝ) * L true)]
  have hK_gt : -Real.log 2 < cumulantGenFun fairBoolMeasure L (-2⁻¹) := by
    rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, cumulantGenFun_def]
    simpa only [neg_div, one_div] using Real.log_lt_log (by norm_num) hZ_gt
  have hkl := klDiv_type1GibbsOf_ne_top (Q := fairBoolMeasure) hLm.aemeasurable
    (ae_of_all _ hL0) (by norm_num : (0 : ℝ) < 2)
  have hle := type1Obj_eq_toReal_lintegralType1Obj
    (type1GibbsOf_mem_triangleUpSet (Q := fairBoolMeasure) hLm.aemeasurable
      (ae_of_all _ hL0) (by norm_num : (0 : ℝ) < 2))
    (ae_of_all _ hL0)
    (integrable_type1GibbsOf (Q := fairBoolMeasure) hLm.aemeasurable (ae_of_all _ hL0)
      (by norm_num : (0 : ℝ) < 2))
    (by norm_num : (0 : ℝ) < 2) hkl
  have hV := lintegralType1Obj_type1GibbsOf (Q := fairBoolMeasure) hLm.aemeasurable
    (ae_of_all _ hL0) (by norm_num : (0 : ℝ) < 2)
  have hK_le0 : cumulantGenFun fairBoolMeasure L (-2⁻¹) ≤ 0 := by
    rw [cumulantGenFun_def]
    refine Real.log_nonpos (integral_exp_pos Integrable.of_finite).le ?_
    calc
      ∫ b, Real.exp (-2⁻¹ * L b) ∂fairBoolMeasure ≤ ∫ _, (1 : ℝ) ∂fairBoolMeasure :=
        integral_mono Integrable.of_finite (integrable_const 1) fun b ↦
          Real.exp_le_one_iff.mpr (by nlinarith [hL0 b])
      _ = 1 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hval : type1Obj fairBoolMeasure L 2 (type1GibbsOf fairBoolMeasure L 2) =
      -2 * cumulantGenFun fairBoolMeasure L (-2⁻¹) := by
    rw [hle, hV, ENNReal.toReal_ofReal (by linarith)]
  linarith [real_log_two_lt_one]

private lemma err6_bool40_sigma1_gt
    (hbeta_lt2 : normFun fairBoolMeasure (boolRisk 40) 2 < 2) :
    2 < type2Obj fairBoolMeasure (invExpEmpiricalRiskFn fairBoolMeasure (boolRisk 40) 2) 1
      (type2Optimal fairBoolMeasure (invExpShiftedRiskFn fairBoolMeasure (boolRisk 40) 2) 1) := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let L := boolRisk 40
  let Wpos := invExpShiftedRiskFn fairBoolMeasure L 2
  obtain ⟨_, hW0, h1, _⟩ := fairBool_wpos_setup 40
  let σ₁ := type2Optimal fairBoolMeasure Wpos 1
  have _ : IsProbabilityMeasure σ₁ := isProbabilityMeasure_type2Optimal h1
  have hparam1 : IsType2Param fairBoolMeasure Wpos 1 (normFun fairBoolMeasure Wpos 1) :=
    isType2Param_normFun h1
  have hae_pos := hparam1.2.2.1
  have hposF := discrete_ae_pos_of_ae hae_pos (fairBoolMeasure_singleton_ne_zero false)
  have hposT := discrete_ae_pos_of_ae hae_pos (fairBoolMeasure_singleton_ne_zero true)
  have hsum1 : (2 : ℝ)⁻¹ * (normFun fairBoolMeasure Wpos 1 + Wpos false)⁻¹ +
      (2 : ℝ)⁻¹ * (normFun fairBoolMeasure Wpos 1 + Wpos true)⁻¹ = 1 := by
    have hint := hparam1.2.2.2.2
    rw [integral_fairBoolMeasure] at hint
    simpa only [one_div] using hint
  have hF_gt_half : 1 / 2 < normFun fairBoolMeasure Wpos 1 + Wpos false := by
    have hterm1 : (2 : ℝ)⁻¹ * (normFun fairBoolMeasure Wpos 1 + Wpos false)⁻¹ < 1 := by
      linarith [mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) (inv_pos.mpr hposT)]
    rw [show (2 : ℝ)⁻¹ * (normFun fairBoolMeasure Wpos 1 + Wpos false)⁻¹ =
      (2 * (normFun fairBoolMeasure Wpos 1 + Wpos false))⁻¹ by rw [mul_inv],
      inv_lt_one_iff₀] at hterm1
    rcases hterm1 with hlt0 | hgt1
    · exfalso; linarith
    · linarith
  have hZ_gt : (1 / 2 : ℝ) < Real.exp (cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
    rw [cumulantGenFun_def, Real.exp_log (integral_exp_pos Integrable.of_finite),
      integral_fairBoolMeasure]
    have h0 : Real.exp (-2⁻¹ * L false) = 1 := by simp [L, boolRisk]
    rw [h0]
    linarith [Real.exp_pos (-2⁻¹ * L true)]
  have hW_F : Wpos false = 2 * Real.exp (cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
    dsimp only [Wpos]
    rw [invExpShiftedRiskFn_eq fairBoolMeasure L 2 false, div_eq_mul_inv, ← Real.exp_neg]
    simp [L, boolRisk]
  have hW_T : Wpos true = 2 * Real.exp (20 + cumulantGenFun fairBoolMeasure L (-2⁻¹)) := by
    dsimp only [Wpos]
    rw [invExpShiftedRiskFn_eq fairBoolMeasure L 2 true, div_eq_mul_inv, ← Real.exp_neg]
    congr 2; simp [L, boolRisk]; ring
  have hexp20_gt : (2 : ℝ) ^ 20 < Real.exp 20 := by
    have hpow : (2 : ℝ) ^ 20 < (Real.exp 1) ^ 20 :=
      pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by norm_num)
    rwa [← Real.exp_nat_mul, mul_one] at hpow
  have hT_gt : (2 : ℝ) ^ 19 < normFun fairBoolMeasure Wpos 1 + Wpos true := by
    have hW_T_sub : Wpos true - Wpos false =
        2 * Real.exp (cumulantGenFun fairBoolMeasure L (-2⁻¹)) * (Real.exp 20 - 1) := by
      rw [hW_F, hW_T, Real.exp_add]; ring
    have hexp20_sub : 0 < Real.exp 20 - 1 := by linarith [show (1 : ℝ) < 2 ^ 20 by norm_num]
    have hmul : 2 * (1 / 2 : ℝ) * (Real.exp 20 - 1) <
        2 * Real.exp (cumulantGenFun fairBoolMeasure L (-2⁻¹)) * (Real.exp 20 - 1) := by
      nlinarith [hZ_gt]
    linarith [show (2 : ℝ) ^ 19 ≤ (2 : ℝ) ^ 20 - 1 by norm_num]
  have hkl_val : (InformationTheory.klDiv fairBoolMeasure σ₁).toReal =
      (2 : ℝ)⁻¹ * Real.log (normFun fairBoolMeasure Wpos 1 + Wpos false) +
        (2 : ℝ)⁻¹ * Real.log (normFun fairBoolMeasure Wpos 1 + Wpos true) := by
    have hσ₁_eq : σ₁ = type2Measure fairBoolMeasure Wpos 1 (normFun fairBoolMeasure Wpos 1) :=
      hparam1.type2Measure_eq_type2Optimal.symm
    rw [hσ₁_eq, toReal_klDiv_Q_type2Measure hparam1
      (klDiv_Q_type2Measure_ne_top_of_integrable hparam1 Integrable.of_finite),
      integral_fairBoolMeasure]
    simp only [div_one]
  have hlog_F : -Real.log 2 < Real.log (normFun fairBoolMeasure Wpos 1 + Wpos false) := by
    rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.log_lt_log (by norm_num) hF_gt_half
  have hlog_T : (19 : ℝ) * Real.log 2 < Real.log (normFun fairBoolMeasure Wpos 1 + Wpos true) := by
    rw [show (19 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (19 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) hT_gt
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hER_pos : 0 ≤ expectedEmpiricalRisk Wpos σ₁ := by
    rw [expectedEmpiricalRisk_def]
    exact integral_nonneg hW0
  rw [bool_type2Obj_invExpEmpiricalRiskFn_eq (type2Optimal_mem_triangleDownSet h1) 1,
    type2Obj_def, one_mul]
  linarith

/-- **Erratum 6 (Part 2)** (`\label{Theo_ERMlogType1To2}`, `\label{EqOpType1ToType2}`): on `Bool`
with `fairBoolMeasure`, `L b = if b then 40 else 0`, and `lam = 2`, the claimed minimum-value
equality in `\label{EqOpType1ToType2}` fails both without and with the missing factor `λ`. -/
theorem erratum6_type1ToType2_value_mismatch :
    ∃ (Q : Measure Bool) (_ : IsProbabilityMeasure Q) (L : Bool → ℝ) (lam : ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧ Integrable L Q ∧ lam ∈ type2LambdaSet Q L ∧
        (∀ σ ∈ triangleDownSet Q,
          type1Obj Q L lam (type1GibbsOf Q L lam) <
            type2Obj Q (invExpEmpiricalRiskFn Q L lam) 1 σ) ∧
        (∀ σ ∈ triangleDownSet Q,
          type1Obj Q L lam (type1GibbsOf Q L lam) <
            type2Obj Q (invExpEmpiricalRiskFn Q L lam) lam σ) := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let L : Bool → ℝ := boolRisk 40
  have hLm : Measurable L := measurable_boolRisk 40
  have hL0 : ∀ b, 0 ≤ L b := boolRisk_nonneg (by norm_num)
  have hLQ : Integrable L fairBoolMeasure := Integrable.of_finite
  have hlam2 : (2 : ℝ) ∈ type2LambdaSet fairBoolMeasure L := by
    rw [type2LambdaSet_eq_Ioi_of_finite hLm.aemeasurable (ae_of_all _ hL0)]
    norm_num
  have hbeta_lt2 : normFun fairBoolMeasure L 2 < 2 := by
    have hpos2 : ∀ᵐ b ∂fairBoolMeasure, 0 < 2 + L b :=
      ae_of_all _ fun b ↦ by cases b <;> norm_num [L, boolRisk]
    have hinv_gt : 2 < normFunInv fairBoolMeasure L 2 := by
      rw [normFunInv_def, integral_fairBoolMeasure]
      norm_num [L, boolRisk]
    have hlam_inv_mem := normFunInv_mem_type2LambdaSet hLm.aemeasurable hpos2 Integrable.of_finite
    have hnorm_eq : normFun fairBoolMeasure L (normFunInv fairBoolMeasure L 2) = 2 :=
      normFun_normFunInv ((mem_type2BetaSet_iff_integrable hLm.aemeasurable).mpr
        ⟨hpos2, Integrable.of_finite⟩)
    calc
      normFun fairBoolMeasure L 2 < normFun fairBoolMeasure L (normFunInv fairBoolMeasure L 2) :=
        strictMonoOn_normFun L hlam2 hlam_inv_mem hinv_gt
      _ = 2 := hnorm_eq
  obtain ⟨hWpos_m, hWpos_0, h1_Wpos, hbeta_Wpos_0⟩ := fairBool_wpos_setup 40
  let Wpos : Bool → ℝ := invExpShiftedRiskFn fairBoolMeasure L 2
  let σ₁ : Measure Bool := type2Optimal fairBoolMeasure Wpos 1
  have hP1_type2_gt : 2 < type2Obj fairBoolMeasure (invExpEmpiricalRiskFn fairBoolMeasure L 2) 2
      (type1GibbsOf fairBoolMeasure L 2) := by
    have _ : IsProbabilityMeasure (type1GibbsOf fairBoolMeasure L 2) :=
      isProbabilityMeasure_type1GibbsOf hLm.aemeasurable (ae_of_all _ hL0) (by norm_num)
    have hP1_mem : type1GibbsOf fairBoolMeasure L 2 ∈ triangleDownSet fairBoolMeasure :=
      circleSet_subset_triangleDownSet _ (type1GibbsOf_mem_circleSet hLm.aemeasurable
        (ae_of_all _ hL0) (by norm_num))
    have hparam_W := isType2Param_invExpEmpiricalRiskFn (Q := fairBoolMeasure) hLm.aemeasurable
      (ae_of_all _ hL0) (by norm_num : (0 : ℝ) < 2)
    have hR_P1 : expectedEmpiricalRisk (invExpEmpiricalRiskFn fairBoolMeasure L 2)
        (type1GibbsOf fairBoolMeasure L 2) = 2 - normFun fairBoolMeasure L 2 := by
      rw [← type2Measure_invExpEmpiricalRiskFn_eq_type1GibbsOf hLm.aemeasurable
        (ae_of_all _ hL0) (by norm_num : (0 : ℝ) < 2)]
      exact expectedEmpiricalRisk_type2Measure hparam_W
    have hkl_P1_eq : (InformationTheory.klDiv fairBoolMeasure
        (type1GibbsOf fairBoolMeasure L 2)).toReal =
        cumulantGenFun fairBoolMeasure L (-2⁻¹) +
          2⁻¹ * expectedEmpiricalRisk L fairBoolMeasure := by
      have hac : fairBoolMeasure ≪ type1GibbsOf fairBoolMeasure L 2 :=
        absolutelyContinuous_type1GibbsOf hLm.aemeasurable (ae_of_all _ hL0) (by norm_num)
      have hrn_Q := rnDeriv_type1GibbsOf (Q := fairBoolMeasure) hLm.aemeasurable (ae_of_all _ hL0)
        (by norm_num : (0 : ℝ) < 2)
      have hkl_ne := mem_triangleDownSet_fairBool_klDiv_ne_top hP1_mem
      rw [klDiv_ne_top_iff] at hkl_ne
      rw [toReal_klDiv hkl_ne.1 hkl_ne.2, probReal_univ, probReal_univ, add_sub_cancel_right]
      have hllr : llr fairBoolMeasure (type1GibbsOf fairBoolMeasure L 2) =ᵐ[fairBoolMeasure]
          fun b ↦ 2⁻¹ * L b + cumulantGenFun fairBoolMeasure L (-2⁻¹) := by
        have hinv := Measure.inv_rnDeriv (μ := type1GibbsOf fairBoolMeasure L 2)
          (ν := fairBoolMeasure) (type1GibbsOf_absolutelyContinuous fairBoolMeasure L 2)
        filter_upwards [hrn_Q, hac.ae_le hinv] with b hb hinvb
        rw [Pi.inv_apply] at hinvb
        rw [llr_def]
        dsimp only
        rw [← hinvb, ENNReal.toReal_inv, hb, ENNReal.toReal_ofReal (Real.exp_pos _).le,
          Real.log_inv, Real.log_exp]
        ring
      rw [integral_congr_ae hllr, integral_add (hLQ.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
        ← expectedEmpiricalRisk_def]
      ring
    have hR_Q : expectedEmpiricalRisk L fairBoolMeasure = 20 := by
      rw [expectedEmpiricalRisk_def, integral_fairBoolMeasure]
      norm_num [L, boolRisk]
    have hK_gt : -Real.log 2 < cumulantGenFun fairBoolMeasure L (-2⁻¹) := by
      have hZ_gt : (1 / 2 : ℝ) < ∫ b, Real.exp (-(1 / 2 : ℝ) * L b) ∂fairBoolMeasure := by
        rw [integral_fairBoolMeasure]
        have h0 : Real.exp (-(1 / 2 : ℝ) * L false) = 1 := by simp [L, boolRisk]
        rw [h0]
        linarith [Real.exp_pos (-(1 / 2 : ℝ) * L true)]
      rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, cumulantGenFun_def]
      simpa only [neg_div, one_div] using Real.log_lt_log (by norm_num) hZ_gt
    rw [type2Obj_def, hR_P1, hkl_P1_eq, hR_Q]
    linarith [real_log_two_lt_one]
  refine ⟨fairBoolMeasure, inferInstance, L, 2, hLm, hL0, hLQ, hlam2, ?_, ?_⟩
  · intro σ hσ
    have _ : IsProbabilityMeasure σ := hσ.1
    have hle := type2Obj_type2Measure_le_of_mem_triangleDownSet hWpos_m hWpos_0
      (isType2Param_normFun h1_Wpos) hbeta_Wpos_0
      (mem_triangleDownSet_fairBool_klDiv_ne_top (type2Optimal_mem_triangleDownSet h1_Wpos))
      hσ Integrable.of_finite (mem_triangleDownSet_fairBool_klDiv_ne_top hσ)
    rw [(isType2Param_normFun h1_Wpos).type2Measure_eq_type2Optimal] at hle
    have hle' : type2Obj fairBoolMeasure (invExpEmpiricalRiskFn fairBoolMeasure L 2) 1 σ₁ ≤
        type2Obj fairBoolMeasure (invExpEmpiricalRiskFn fairBoolMeasure L 2) 1 σ := by
      rw [bool_type2Obj_invExpEmpiricalRiskFn_eq (type2Optimal_mem_triangleDownSet h1_Wpos) 1,
        bool_type2Obj_invExpEmpiricalRiskFn_eq hσ 1]
      linarith
    linarith [err6_bool40_type1Obj_lt, err6_bool40_sigma1_gt hbeta_lt2]
  · intro σ hσ
    have _ : IsProbabilityMeasure σ := hσ.1
    have hle := type2Obj_invExpEmpiricalRiskFn_le hLm.aemeasurable (ae_of_all _ hL0) hLQ
      (by norm_num : (0 : ℝ) < 2) hσ Integrable.of_finite
      (mem_triangleDownSet_fairBool_klDiv_ne_top hσ)
    linarith [err6_bool40_type1Obj_lt]

/-- **Erratum 7** (`\label{lemm_connectType1vsType2}`, `\label{EqLemmTp1Tp2ConnKl}`,
Eqs. `\label{EqconnT1vsT2DiffT2}`–`\label{EqconnT1vsT2DiffT1}`, and Appendix S
`\label{EqDiffST1ST2}`): on `Bool` (`fairBoolMeasure`, `boolRisk 1`, `lam = 1`, `alpha = 8`), all
four claimed identities fail simultaneously. -/
theorem erratum7_cross_regularization_identities_fail :
    ∃ (Q : Measure Bool) (_ : IsProbabilityMeasure Q) (L : Bool → ℝ) (lam alpha : ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧ 0 < lam ∧ lambdaStar Q L < alpha ∧
        (InformationTheory.klDiv (type1GibbsOf Q L lam) Q).toReal -
          (InformationTheory.klDiv (type2Optimal Q L alpha) Q).toReal ≠
          Real.log alpha + cumulantGenFun Q L (-lam⁻¹) ∧
        sensitivityType2 Q L alpha (type1GibbsOf Q L lam) ≠
          (InformationTheory.klDiv (type1GibbsOf Q L lam) (type2Optimal Q L alpha)).toReal -
            (Real.log alpha + cumulantGenFun Q L (-lam⁻¹)) ∧
        lam⁻¹ * sensitivityType1 Q L lam (type2Optimal Q L alpha) ≠
          (InformationTheory.klDiv (type2Optimal Q L alpha) (type1GibbsOf Q L lam)).toReal +
            (Real.log alpha + cumulantGenFun Q L (-lam⁻¹)) ∧
        lam⁻¹ * sensitivityType1 Q L lam (type2Optimal Q L alpha) -
          sensitivityType2 Q L alpha (type1GibbsOf Q L lam) ≠
          (InformationTheory.klDiv (type2Optimal Q L alpha) (type1GibbsOf Q L lam)).toReal -
            (InformationTheory.klDiv (type1GibbsOf Q L lam) (type2Optimal Q L alpha)).toReal +
            2 * (Real.log alpha + cumulantGenFun Q L (-lam⁻¹)) := by
  have _ : IsProbabilityMeasure fairBoolMeasure := isProbabilityMeasure_fairBoolMeasure
  let L : Bool → ℝ := boolRisk 1
  have hLm : Measurable L := measurable_boolRisk 1
  have hL0 : ∀ b, 0 ≤ L b := boolRisk_nonneg zero_le_one
  have halpha : lambdaStar fairBoolMeasure L < 8 := by
    rw [lambdaStar_eq_zero_of_finite hLm.aemeasurable (ae_of_all _ hL0)]; norm_num
  have hZ_gt : (1 / 2 : ℝ) < ∫ b, Real.exp (-(1 : ℝ)⁻¹ * L b) ∂fairBoolMeasure := by
    rw [integral_fairBoolMeasure]
    have h0 : Real.exp (-(1 : ℝ)⁻¹ * L false) = 1 := by simp [L, boolRisk]
    rw [h0]
    linarith [Real.exp_pos (-(1 : ℝ)⁻¹ * L true)]
  have hK_gt : -Real.log 2 < cumulantGenFun fairBoolMeasure L (-(1 : ℝ)⁻¹) := by
    rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, cumulantGenFun_def]
    exact Real.log_lt_log (by norm_num) hZ_gt
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
  have hRbar_le : expectedLogEmpiricalRisk fairBoolMeasure L 8
      (type2Optimal fairBoolMeasure L 8) ≤ Real.log 8 := by
    have hlog := log_eq_expectedLogEmpiricalRisk_add_klDiv hLm.aemeasurable (ae_of_all _ hL0) halpha
    linarith [show (0 : ℝ) ≤ (InformationTheory.klDiv
      (type2Optimal fairBoolMeasure L 8) fairBoolMeasure).toReal from ENNReal.toReal_nonneg]
  have hR_P1_nn : 0 ≤ (1 : ℝ)⁻¹ * expectedEmpiricalRisk L (type1GibbsOf fairBoolMeasure L 1) := by
    rw [expectedEmpiricalRisk_def]; exact mul_nonneg (by positivity) (integral_nonneg hL0)
  let A : ℝ := Real.log 8 + cumulantGenFun fairBoolMeasure L (-(1 : ℝ)⁻¹)
  let B : ℝ := expectedLogEmpiricalRisk fairBoolMeasure L 8 (type2Optimal fairBoolMeasure L 8) -
    (1 : ℝ)⁻¹ * expectedEmpiricalRisk L (type1GibbsOf fairBoolMeasure L 1)
  have hB_lt_2A : B < 2 * A := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hB_le : B ≤ 3 * Real.log 2 := by dsimp only [B]; linarith
    have h2A_gt : 4 * Real.log 2 < 2 * A := by dsimp only [A]; linarith
    linarith
  have h1 := klDiv_type1GibbsOf_sub_klDiv_type2Optimal hLm.aemeasurable (ae_of_all _ hL0)
    zero_lt_one halpha
  have h2 := sensitivityType2_type1GibbsOf hLm.aemeasurable (ae_of_all _ hL0) zero_lt_one halpha
  have h3 := inv_mul_sensitivityType1_type2Optimal hLm.aemeasurable (ae_of_all _ hL0)
    zero_lt_one halpha
  refine ⟨fairBoolMeasure, inferInstance, L, 1, 8, hLm, hL0, zero_lt_one, halpha, ?_, ?_, ?_, ?_⟩
  all_goals intro heq; exact hB_lt_2A.ne (by dsimp only [A, B] at *; linarith)

end Erratum6And7

end Papers.arxiv_2410_02833
