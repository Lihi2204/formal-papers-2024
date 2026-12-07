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
public import Papers.arxiv_2410_02833.ExpectedRisk

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Support
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Formal Counterexamples to Source Discrepancies 1–5 (Daunas, Esnaola, Perlaza, and Poor 2024)

This module formalizes explicit mathematical counterexamples demonstrating Errata 1–5 of Daunas,
Esnaola, Perlaza, and Poor (2024), *On the Asymmetry of Relative Entropy Regularization in
Empirical Risk Minimization* (`arXiv:2410.02833v3`), explaining why the repaired hypotheses and
statements in `Type2Variational.lean`, `Normalization.lean`, `Asymptotics.lean`, and
`ExpectedRisk.lean` are sharp. Errata 6–7 are formalized in
`Papers/arxiv-2410.02833/ErrataAsymmetry.lean`, and Erratum 8 (Appendix A
`\label{lemm_ERM_fDR_DiffZero}`) is formalized in `Papers/arxiv-2410.02833/AppALeibniz.lean`.

## Main declarations

* `Papers.arxiv_2410_02833.erratum1_type2Minimizer_fails_without_global_nonneg`: counterexample on
  `Fin 3` with separable risk showing that restricting `0 < beta + L` to `Q.support` allows
  `type2Measure Q L lam beta` to fail to minimize over `triangleDownSet Q` and makes the infimal
  objective over `triangleDownSet Q` strictly smaller than over `circleSet Q`.
* `Papers.arxiv_2410_02833.erratum2_nonuniqueness_of_klDiv_eq_top`: counterexample on `ℕ` with
  geometric reference measure where `klDiv Q (type2Measure Q L lam beta) = ⊤` and both `Q` and
  `type2Measure Q L lam beta` are distinct minimizers in `circleSet Q` and `triangleDownSet Q`.
* `Papers.arxiv_2410_02833.erratum3_boundary_example1_gamma`: the paper's Gamma boundary example
  (`gammaMeasure 3 2` with `L θ = θ ^ 2`) at `lam = 1 / 2 = lambdaStar Q L`, showing
  `deltaStar Q L = 0`, `normFun Q L (1 / 2) = 0`,
  `expectedEmpiricalRisk L (type2Optimal Q L (1 / 2)) = 1 / 2`, and unboundedness of the
  Radon-Nikodym derivative.
* `Papers.arxiv_2410_02833.erratum4_concentration_on_minRiskLevelSet_fails`: counterexample on
  `uniformMeasure 0 1` with `L θ = max θ 0`, where `lambdaStar Q L = 0` yet
  `type2Optimal Q L lam (minRiskLevelSet Q L) = 0` for all `lam`, so concentration on
  `minRiskLevelSet Q L` with limit `1` fails.
* `Papers.arxiv_2410_02833.erratum5_risk_inequalities_fail_without_integrable`: counterexample on
  `ℕ` where `klDiv Q (type2Optimal Q L lam) ≠ ⊤` yet `¬ Integrable L Q`, falsifying the unguarded
  inequalities `R_z(Pbar) ≤ R_z(Q)` and `R_z(Q) - R_z(Pbar) ≥ λ (exp(D_KL(Q ‖ Pbar)) - 1)`.
* `Papers.arxiv_2410_02833.erratum5_log_risk_identities_fail_without_klDiv_ne_top`: counterexample
  on `ℕ` where `¬ Integrable (logEmpiricalRiskFn Q L lam) Q` (`klDiv Q (type2Optimal Q L lam) = ⊤`),
  falsifying the unguarded log-risk identity at `Q`, `Rbar(Pbar) ≤ Rbar(Q)`, and Jeffreys
  sensitivity identity at `Q`.

## Source correspondence

* Erratum 1 (`\label{Theo_ERMType2RadNikMutualAbs}`, `\label{lemm_RadNikDevMutualIneq}`,
  `\label{Eq_ProofT2IneOpSophiaMakesItBig}`):
  `Papers.arxiv_2410_02833.erratum1_type2Minimizer_fails_without_global_nonneg`.
* Erratum 2 (`\label{Theo_ERMType2RadNikMutualAbs}`, `\label{lemm_Type2RNDbigcirc}`):
  `Papers.arxiv_2410_02833.erratum2_nonuniqueness_of_klDiv_eq_top`.
* Erratum 3 (Corollary 4.5, line 695,
  `\label{lemm_ERM_RER_Type2_RNdBounds}`, `\label{lemm_Type2BoundDeltaStar}`):
  `Papers.arxiv_2410_02833.erratum3_boundary_example1_gamma`.
* Erratum 4 (`\label{lemm_T2AsymptLamb2ZeroPggibs}`, `\label{EqLemm15Pis1}`,
  `\label{EqProofT2DltEpslnOptGamma}`):
  `Papers.arxiv_2410_02833.erratum4_concentration_on_minRiskLevelSet_fails`.
* Erratum 5 (`\label{lemm_LowBoundGenGap}`, `\label{lemm_Type2InewRzPvsRzQ}`,
  `\label{EqLemm23_s2}`, `\label{coro_Gen_Gap_T2}`):
  `Papers.arxiv_2410_02833.erratum5_risk_inequalities_fail_without_integrable`,
  `Papers.arxiv_2410_02833.erratum5_log_risk_identities_fail_without_klDiv_ne_top`.
-/

@[expose] public section

open MeasureTheory Filter Set InformationTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_02833

section CommonHelpers

private lemma discrete_ae_eq_pointwise {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → β} (h : f =ᵐ[μ] g)
    {x : α} (hx : μ {x} ≠ 0) : f x = g x := by
  by_contra hne
  exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp h))

private noncomputable def geomHalfMeasure : Measure ℕ :=
  Measure.sum (fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n)

private lemma geomHalfMeasure_univ : geomHalfMeasure Set.univ = 1 := by
  rw [geomHalfMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have h1 : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
    rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by simp, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  rw [h1, inv_inv, ENNReal.inv_mul_cancel (by simp) (by simp)]

private lemma isProbabilityMeasure_geomHalfMeasure : IsProbabilityMeasure geomHalfMeasure :=
  ⟨geomHalfMeasure_univ⟩

private lemma geomHalfMeasure_singleton (n : ℕ) :
    geomHalfMeasure {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
  rw [geomHalfMeasure, Measure.sum_apply _ (MeasurableSet.singleton n)]
  simp only [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton n),
    Set.indicator_singleton, smul_eq_mul]
  rw [tsum_eq_single n]; · simp
  · intro m hm; simp [hm.symm]

private lemma geomHalfMeasure_singleton_ne_zero (n : ℕ) : geomHalfMeasure {n} ≠ 0 := by
  rw [geomHalfMeasure_singleton]; exact pow_ne_zero _ (by simp)

private lemma integrable_geomHalfMeasure_iff {f : ℕ → ℝ} :
    Integrable f geomHalfMeasure ↔ Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ‖f n‖) := by
  rw [geomHalfMeasure, integrable_sum_dirac_iff]
  · simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  · intro n; exact ENNReal.pow_ne_top (by simp)

private lemma integral_geomHalfMeasure (f : ℕ → ℝ) :
    ∫ n, f n ∂geomHalfMeasure = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * f n := by
  rw [geomHalfMeasure, integral_sum_dirac]
  · simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  · intro n; exact ENNReal.pow_ne_top (by simp)

private lemma summable_geomHalf_bound {C : ℝ} {g : ℕ → ℝ} (hg : ∀ n, ‖g n‖ ≤ C) :
    Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ‖g n‖) := by
  have hgeom : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * C) := by
    have h2 : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) := by
      simpa only [one_div] using summable_geometric_two
    simpa only [pow_succ'] using (h2.mul_left (2 : ℝ)⁻¹).mul_right C
  exact Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (norm_nonneg _))
    (fun n ↦ mul_le_mul_of_nonneg_left (hg n) (by positivity)) hgeom

end CommonHelpers

section Erratum1

private noncomputable def err1Q : Measure (Fin 3) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

private noncomputable def err1Sigma : Measure (Fin 3) :=
  (4 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac 1 +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2

private def err1L (i : Fin 3) : ℝ :=
  if i = 0 then 20 else if i = 1 then 40 else 0

private lemma err1Q_univ : err1Q Set.univ = 1 := by
  rw [err1Q]
  simp only [smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma err1Sigma_univ : err1Sigma Set.univ = 1 := by
  rw [err1Sigma]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4) by simp,
    show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by simp,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma err1Q_singleton (i : Fin 3) :
    err1Q {i} = if i = 2 then 0 else (2 : ℝ≥0∞)⁻¹ := by
  fin_cases i <;> simp [err1Q]

private lemma err1Q_real_singleton (i : Fin 3) :
    err1Q.real {i} = if i = 2 then 0 else (2 : ℝ)⁻¹ := by
  rw [Measure.real, err1Q_singleton]
  fin_cases i <;> norm_num

private lemma err1Sigma_singleton (i : Fin 3) :
    err1Sigma {i} = if i = 2 then (2 : ℝ≥0∞)⁻¹ else (4 : ℝ≥0∞)⁻¹ := by
  fin_cases i <;> simp [err1Sigma]

private lemma err1Sigma_real_singleton (i : Fin 3) :
    err1Sigma.real {i} = if i = 2 then (2 : ℝ)⁻¹ else (4 : ℝ)⁻¹ := by
  rw [Measure.real, err1Sigma_singleton]
  fin_cases i <;> norm_num

private lemma err1Q_ac_err1Sigma : err1Q ≪ err1Sigma := by
  refine TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero fun i ↦ ?_
  rw [err1Sigma_singleton]
  fin_cases i <;> simp

private lemma err1_isType2Param : IsType2Param err1Q err1L (21 / 11) (-19) := by
  have _ : IsProbabilityMeasure err1Q := ⟨err1Q_univ⟩
  refine isType2Param_iff.mpr ⟨by norm_num, Measurable.of_discrete.aemeasurable, ?_, ?_⟩
  · refine ae_iff.mpr ?_
    rw [show {i : Fin 3 | ¬ 0 < (-19 : ℝ) + err1L i} = {2} by
      ext i; fin_cases i <;> norm_num [err1L]]
    rw [err1Q_singleton]
    simp
  · rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    simp only [smul_eq_mul, err1Q_real_singleton]
    norm_num [err1L]

private lemma err1_sigma_obj_lt :
    lintegralType2Obj err1Q err1L (21 / 11) err1Sigma < 20 := by
  have _ : IsProbabilityMeasure err1Q := ⟨err1Q_univ⟩
  have _ : IsProbabilityMeasure err1Sigma := ⟨err1Sigma_univ⟩
  have hkl : InformationTheory.klDiv err1Q err1Sigma = ENNReal.ofReal (Real.log 2) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun i ↦ by
      rw [err1Sigma_singleton]; fin_cases i <;> simp)]
    simp only [probReal_univ, add_sub_cancel_right, Fin.sum_univ_three,
      err1Q_real_singleton, err1Sigma_real_singleton]
    norm_num
    ring_nf
  have hL0σ : 0 ≤ᵐ[err1Sigma] err1L := ae_of_all _ fun i ↦ by fin_cases i <;> simp [err1L]
  have hRσ : expectedEmpiricalRisk err1L err1Sigma = 15 := by
    rw [expectedEmpiricalRisk_def, integral_fintype Integrable.of_finite, Fin.sum_univ_three]
    simp only [smul_eq_mul, err1Sigma_real_singleton]
    norm_num [err1L]
  rw [lintegralType2Obj_def, ← ofReal_expectedEmpiricalRisk_eq_lintegral Integrable.of_finite hL0σ,
    hRσ, hkl, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))),
    show (20 : ℝ≥0∞) = ENNReal.ofReal 20 by norm_num]
  have hlog2 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr Real.exp_one_gt_two
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by nlinarith)

/-- **Erratum 1** (`\label{Theo_ERMType2RadNikMutualAbs}`, `\label{lemm_RadNikDevMutualIneq}`, and
Eq. `\label{Eq_ProofT2IneOpSophiaMakesItBig}`): restricting `0 < beta + L` to `Q.support` allows
`beta < 0` even for a nonnegative, measurable, separable risk `L` on `Fin 3`, causing
`type2Measure Q L lam beta` to fail to minimize over `triangleDownSet Q` and yielding
`sInf ((lintegralType2Obj Q L lam) '' triangleDownSet Q) < ... circleSet Q`. -/
theorem erratum1_type2Minimizer_fails_without_global_nonneg :
    ∃ (Q : Measure (Fin 3)) (_ : IsProbabilityMeasure Q) (L : Fin 3 → ℝ) (lam beta : ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧ IsSeparableRisk Q L ∧
        IsType2Param Q L lam beta ∧ (∀ θ ∈ Q.support, 0 < beta + L θ) ∧
        ¬ IsType2Minimizer Q L lam (type2Measure Q L lam beta) ∧
        sInf ((lintegralType2Obj Q L lam) '' triangleDownSet Q) <
          sInf ((lintegralType2Obj Q L lam) '' circleSet Q) := by
  have _ : IsProbabilityMeasure err1Q := ⟨err1Q_univ⟩
  have _ : IsProbabilityMeasure err1Sigma := ⟨err1Sigma_univ⟩
  refine ⟨err1Q, inferInstance, err1L, 21 / 11, -19, Measurable.of_discrete,
    fun i ↦ by fin_cases i <;> simp [err1L], ?_, err1_isType2Param, ?_, ?_, ?_⟩
  · refine ⟨30, by norm_num, {0}, {1}, ?_, ?_, fun i hi j hj ↦ ?_⟩
    · rw [err1Q_singleton]; simp
    · rw [err1Q_singleton]; simp
    · rw [Set.mem_singleton_iff] at hi hj
      subst hi; subst hj
      norm_num [err1L]
  · intro i hi
    rw [Measure.mem_support_iff_measure_singleton_pos, err1Q_singleton] at hi
    fin_cases i
    · norm_num [err1L] at hi ⊢
    · norm_num [err1L] at hi ⊢
    · simp at hi
  · intro hmin
    have hle := hmin.2 err1Sigma (mem_triangleDownSet_iff.mpr ⟨inferInstance, err1Q_ac_err1Sigma⟩)
    have hPbar_obj : (20 : ℝ≥0∞) ≤ lintegralType2Obj err1Q err1L (21 / 11)
        (type2Measure err1Q err1L (21 / 11) (-19)) := by
      have _ : IsProbabilityMeasure (type2Measure err1Q err1L (21 / 11) (-19)) :=
        isProbabilityMeasure_type2Measure err1_isType2Param
      have hge20 : (20 : ℝ) ≤ expectedEmpiricalRisk err1L
          (type2Measure err1Q err1L (21 / 11) (-19)) := by
        linarith [expectedEmpiricalRisk_type2Measure err1_isType2Param]
      have hL0 : 0 ≤ᵐ[type2Measure err1Q err1L (21 / 11) (-19)] err1L :=
        ae_of_all _ fun i ↦ by fin_cases i <;> simp [err1L]
      rw [lintegralType2Obj_def]
      calc
        (20 : ℝ≥0∞) = ENNReal.ofReal 20 := by norm_num
        _ ≤ ENNReal.ofReal (expectedEmpiricalRisk err1L
            (type2Measure err1Q err1L (21 / 11) (-19))) := ENNReal.ofReal_le_ofReal hge20
        _ = lintegralEmpiricalRisk err1L (type2Measure err1Q err1L (21 / 11) (-19)) :=
          ofReal_expectedEmpiricalRisk_eq_lintegral (integrable_type2Measure err1_isType2Param) hL0
        _ ≤ _ := le_self_add
    exact not_lt_of_ge (hPbar_obj.trans hle) err1_sigma_obj_lt
  · have hbdd : BddBelow ((lintegralType2Obj err1Q err1L (21 / 11)) '' triangleDownSet err1Q) :=
      ⟨0, fun _ _ ↦ bot_le⟩
    have htri_lt : sInf ((lintegralType2Obj err1Q err1L (21 / 11)) '' triangleDownSet err1Q) < 20 :=
      (csInf_le hbdd
        ⟨err1Sigma, mem_triangleDownSet_iff.mpr ⟨inferInstance, err1Q_ac_err1Sigma⟩, rfl⟩).trans_lt
        err1_sigma_obj_lt
    have hcirc_ge : (20 : ℝ≥0∞) ≤
        sInf ((lintegralType2Obj err1Q err1L (21 / 11)) '' circleSet err1Q) := by
      refine le_csInf ⟨_, err1Q, self_mem_circleSet err1Q, rfl⟩ ?_
      rintro _ ⟨τ, hτ, rfl⟩
      obtain ⟨hτprob, _, hτQ⟩ := mem_circleSet_iff.mp hτ
      have hτ2 : τ {2} = 0 := hτQ (by rw [err1Q_singleton]; simp)
      have hae_ge20 : ∀ᵐ i ∂τ, (20 : ℝ) ≤ err1L i := by
        refine ae_iff.mpr ?_
        have hsub : {i : Fin 3 | ¬ (20 : ℝ) ≤ err1L i} ⊆ {2} := by
          intro i hi
          fin_cases i
          · norm_num [err1L] at hi
          · norm_num [err1L] at hi
          · simp
        exact measure_mono_null hsub hτ2
      have hL0τ : 0 ≤ᵐ[τ] err1L := ae_of_all _ fun i ↦ by fin_cases i <;> simp [err1L]
      have hRτ : (20 : ℝ) ≤ expectedEmpiricalRisk err1L τ := by
        rw [expectedEmpiricalRisk_def]
        calc
          (20 : ℝ) = ∫ _, (20 : ℝ) ∂τ := by simp
          _ ≤ ∫ i, err1L i ∂τ :=
            integral_mono_ae (integrable_const 20) Integrable.of_finite hae_ge20
      rw [lintegralType2Obj_def,
        ← ofReal_expectedEmpiricalRisk_eq_lintegral Integrable.of_finite hL0τ]
      calc
        (20 : ℝ≥0∞) = ENNReal.ofReal 20 := by norm_num
        _ ≤ ENNReal.ofReal (expectedEmpiricalRisk err1L τ) := ENNReal.ofReal_le_ofReal hRτ
        _ ≤ _ := le_self_add
    exact htri_lt.trans_le hcirc_ge

end Erratum1

section Erratum2And5Log

private noncomputable def expGeomL (n : ℕ) : ℝ := Real.exp ((2 : ℝ) ^ (n + 1))

private lemma expGeomL_pos (n : ℕ) : 0 < expGeomL n := Real.exp_pos _

private lemma expGeomL_nonneg (n : ℕ) : 0 ≤ expGeomL n := (expGeomL_pos n).le

private lemma measurable_expGeomL : Measurable expGeomL := Measurable.of_discrete

private lemma integrable_inv_expGeomL :
    Integrable (fun n ↦ (0 + expGeomL n)⁻¹) geomHalfMeasure := by
  rw [integrable_geomHalfMeasure_iff]
  refine summable_geomHalf_bound (C := 1) fun n ↦ ?_
  have hpos : 0 < 0 + expGeomL n := by simpa only [zero_add] using expGeomL_pos n
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), zero_add, expGeomL, inv_le_one_iff₀]
  exact Or.inr (Real.one_le_exp (by positivity))

private lemma isType2Param_expGeomL :
    IsType2Param geomHalfMeasure expGeomL (normFunInv geomHalfMeasure expGeomL 0) 0 := by
  have _ : IsProbabilityMeasure geomHalfMeasure := isProbabilityMeasure_geomHalfMeasure
  exact isType2Param_normFunInv measurable_expGeomL.aemeasurable
    (ae_of_all _ fun n ↦ by simpa only [zero_add] using expGeomL_pos n)
    integrable_inv_expGeomL

private lemma normFunInv_zero_expGeomL_gt_one :
    1 < normFunInv geomHalfMeasure expGeomL 0 := by
  have _ : IsProbabilityMeasure geomHalfMeasure := isProbabilityMeasure_geomHalfMeasure
  have hint := integrable_inv_expGeomL
  have hlt : ∫ n, (0 + expGeomL n)⁻¹ ∂geomHalfMeasure < 1 := by
    rw [integral_geomHalfMeasure]
    have hsumm1 : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * (0 + expGeomL n)⁻¹) := by
      refine (integrable_geomHalfMeasure_iff.mp hint).congr fun n ↦ ?_
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [expGeomL_pos n]))]
    have hsumm2 : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * (1 : ℝ)) := by
      simpa using summable_geomHalf_bound (C := 1) (g := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
    have hbound : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (0 + expGeomL n)⁻¹ <
        ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (1 : ℝ) := by
      refine Summable.tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_ hsumm1 hsumm2
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [zero_add, expGeomL, inv_le_one_iff₀]
        exact Or.inr (Real.one_le_exp (by positivity))
      · refine mul_lt_mul_of_pos_left ?_ (by positivity)
        rw [zero_add, expGeomL]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr (by positivity))
    have hsum1 : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (1 : ℝ) = 1 := by
      simp only [mul_one, pow_succ', tsum_mul_left]
      rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, tsum_geometric_two]
      norm_num
    linarith
  have hlam_pos : 0 < normFunInv geomHalfMeasure expGeomL 0 :=
    (isType2Param_iff.mp isType2Param_expGeomL).1
  rw [normFunInv_def] at hlam_pos ⊢
  exact (one_lt_inv₀ (inv_pos.mp hlam_pos)).mpr hlt

private lemma not_integrable_log_expGeomL :
    ¬ Integrable (fun n ↦ Real.log (0 + expGeomL n)) geomHalfMeasure := by
  rw [integrable_geomHalfMeasure_iff]
  intro hsum
  have hconst : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ‖Real.log (0 + expGeomL n)‖) =
      fun _ ↦ (1 : ℝ) := by
    ext n
    rw [zero_add, expGeomL, Real.log_exp, Real.norm_of_nonneg (by positivity), pow_succ', pow_succ]
    have hpow : ((2 : ℝ)⁻¹ ^ n) * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    calc
      (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * 2) =
          ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) * ((2 : ℝ)⁻¹ * 2) := by ring
      _ = 1 := by rw [hpow]; norm_num
  rw [hconst] at hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

/-- **Erratum 2** (`\label{Theo_ERMType2RadNikMutualAbs}` and `\label{lemm_Type2RNDbigcirc}`):
uniqueness of the minimizer over both `circleSet Q` and `triangleDownSet Q` fails when
`klDiv Q (type2Measure Q L lam beta) = ⊤`, even under global positivity `∀ θ, 0 < beta + L θ`. -/
theorem erratum2_nonuniqueness_of_klDiv_eq_top :
    ∃ (Q : Measure ℕ) (_ : IsProbabilityMeasure Q) (L : ℕ → ℝ) (lam beta : ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧ (∀ θ, 0 < beta + L θ) ∧
        IsType2Param Q L lam beta ∧
        InformationTheory.klDiv Q (type2Measure Q L lam beta) = ⊤ ∧
        ∃ P₁ P₂ : Measure ℕ, P₁ ≠ P₂ ∧
          IsType2CircleMinimizer Q L lam P₁ ∧ IsType2CircleMinimizer Q L lam P₂ ∧
          IsType2Minimizer Q L lam P₁ ∧ IsType2Minimizer Q L lam P₂ := by
  have _ : IsProbabilityMeasure geomHalfMeasure := isProbabilityMeasure_geomHalfMeasure
  let lam : ℝ := normFunInv geomHalfMeasure expGeomL 0
  have hparam : IsType2Param geomHalfMeasure expGeomL lam 0 := isType2Param_expGeomL
  have hkl_top : InformationTheory.klDiv geomHalfMeasure
      (type2Measure geomHalfMeasure expGeomL lam 0) = ⊤ := by
    by_contra hne
    exact not_integrable_log_expGeomL ((klDiv_Q_type2Measure_ne_top_iff hparam).mp hne)
  have hP1_circ : IsType2CircleMinimizer geomHalfMeasure expGeomL lam
      (type2Measure geomHalfMeasure expGeomL lam 0) :=
    isType2CircleMinimizer_type2Measure (ae_of_all _ expGeomL_nonneg) hparam
  have hP1_min : IsType2Minimizer geomHalfMeasure expGeomL lam
      (type2Measure geomHalfMeasure expGeomL lam 0) :=
    isType2Minimizer_type2Measure measurable_expGeomL expGeomL_nonneg hparam
      (fun n ↦ by simpa only [zero_add] using expGeomL_nonneg n)
  have hQ_min : IsType2Minimizer geomHalfMeasure expGeomL lam geomHalfMeasure := by
    refine ⟨circleSet_subset_triangleDownSet _ (self_mem_circleSet geomHalfMeasure), fun σ hσ ↦ ?_⟩
    rw [lintegralType2Obj_eq_top_of_klDiv_eq_top measurable_expGeomL expGeomL_nonneg hparam
      (fun n ↦ by simpa only [zero_add] using expGeomL_nonneg n) hkl_top hσ]
    exact le_top
  have hQ_circ : IsType2CircleMinimizer geomHalfMeasure expGeomL lam geomHalfMeasure :=
    ⟨self_mem_circleSet geomHalfMeasure, fun σ hσ ↦
      hQ_min.2 σ (circleSet_subset_triangleDownSet _ hσ)⟩
  have hne : type2Measure geomHalfMeasure expGeomL lam 0 ≠ geomHalfMeasure := by
    intro heq
    have hrn := congrArg (fun m : Measure ℕ ↦ m.rnDeriv geomHalfMeasure) heq
    have hae : type2Density expGeomL lam 0 =ᵐ[geomHalfMeasure] 1 := by
      have h1 := rnDeriv_type2Measure (Q := geomHalfMeasure) measurable_expGeomL.aemeasurable lam 0
      rw [hrn] at h1
      exact h1.symm.trans (Measure.rnDeriv_self geomHalfMeasure)
    have h0 := discrete_ae_eq_pointwise hae (geomHalfMeasure_singleton_ne_zero 0)
    have h1 := discrete_ae_eq_pointwise hae (geomHalfMeasure_singleton_ne_zero 1)
    simp only [type2Density_def, Pi.one_apply, zero_add] at h0 h1
    have h0' : lam / expGeomL 0 = 1 := ENNReal.ofReal_eq_one.mp h0
    have h1' : lam / expGeomL 1 = 1 := ENNReal.ofReal_eq_one.mp h1
    have h01 : expGeomL 0 = expGeomL 1 := by
      rw [div_eq_one_iff_eq (expGeomL_pos 0).ne'] at h0'
      rw [div_eq_one_iff_eq (expGeomL_pos 1).ne'] at h1'
      linarith
    simp only [expGeomL, Real.exp_eq_exp] at h01
    norm_num at h01
  exact ⟨geomHalfMeasure, inferInstance, expGeomL, lam, 0, measurable_expGeomL, expGeomL_nonneg,
    fun n ↦ by simpa only [zero_add] using expGeomL_pos n, hparam, hkl_top,
    type2Measure geomHalfMeasure expGeomL lam 0, geomHalfMeasure, hne, hP1_circ, hQ_circ,
    hP1_min, hQ_min⟩

/-- **Erratum 5 (Part 2)** (`\label{EqLemm23_s2}`, `\label{coro_Gen_Gap_T2}`, and Jeffreys identity
at `Q`): without `Integrable (logEmpiricalRiskFn Q L lam) Q` (equivalently
`klDiv Q (type2Optimal Q L lam) ≠ ⊤`), `\label{EqLemm23_s2}`, `Rbar(Pbar) ≤ Rbar(Q)`, and the
Jeffreys identity for `sensitivityType2 Q L lam Q` all fail. -/
theorem erratum5_log_risk_identities_fail_without_klDiv_ne_top :
    ∃ (Q : Measure ℕ) (_ : IsProbabilityMeasure Q) (L : ℕ → ℝ) (lam : ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧ lam ∈ type2LambdaSet Q L ∧
        lambdaStar Q L < lam ∧
        InformationTheory.klDiv Q (type2Optimal Q L lam) = ⊤ ∧
        ¬ Integrable (logEmpiricalRiskFn Q L lam) Q ∧
        Real.log lam ≠ expectedLogEmpiricalRisk Q L lam Q -
          (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal ∧
        expectedLogEmpiricalRisk Q L lam Q <
          expectedLogEmpiricalRisk Q L lam (type2Optimal Q L lam) ∧
        sensitivityType2 Q L lam Q <
          (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal +
            (InformationTheory.klDiv (type2Optimal Q L lam) Q).toReal := by
  have _ : IsProbabilityMeasure geomHalfMeasure := isProbabilityMeasure_geomHalfMeasure
  let lam : ℝ := normFunInv geomHalfMeasure expGeomL 0
  have hparam : IsType2Param geomHalfMeasure expGeomL lam 0 := isType2Param_expGeomL
  have hlam_mem : lam ∈ type2LambdaSet geomHalfMeasure expGeomL := ⟨0, hparam⟩
  have hbeta0 : normFun geomHalfMeasure expGeomL lam = 0 := hparam.eq_normFun.symm
  have hopt : type2Optimal geomHalfMeasure expGeomL lam =
      type2Measure geomHalfMeasure expGeomL lam 0 :=
    hparam.type2Measure_eq_type2Optimal.symm
  have hstar : lambdaStar geomHalfMeasure expGeomL = 0 :=
    lambdaStar_eq_zero_of_measure_minRiskLevelSet_ne_zero measurable_expGeomL.aemeasurable
      (ae_of_all _ expGeomL_nonneg) (by
        have hdelta0 : deltaStar geomHalfMeasure expGeomL = Real.exp 2 := by
          refine (deltaStar_eq_iff (ae_of_all _ expGeomL_nonneg)).mpr ⟨by positivity, ?_, ?_⟩
          · refine ae_of_all _ fun n ↦ ?_
            simp only [expGeomL]
            exact Real.exp_le_exp.mpr (by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos n))
          · intro eps heps
            have hmem : (0 : ℕ) ∈ sublevelRiskSet expGeomL (Real.exp 2 + eps) := by
              rw [mem_sublevelRiskSet_iff]
              simp only [expGeomL, zero_add, pow_one]
              linarith
            intro hnull
            exact geomHalfMeasure_singleton_ne_zero 0
              (measure_mono_null (Set.singleton_subset_iff.mpr hmem) hnull)
        have h0_mem : (0 : ℕ) ∈ minRiskLevelSet geomHalfMeasure expGeomL := by
          rw [mem_minRiskLevelSet_iff, hdelta0]
          simp [expGeomL]
        intro hnull
        exact geomHalfMeasure_singleton_ne_zero 0
          (measure_mono_null (Set.singleton_subset_iff.mpr h0_mem) hnull))
  have hlam_gt_star : lambdaStar geomHalfMeasure expGeomL < lam := by
    rw [hstar]
    exact type2LambdaSet_subset_Ioi_zero _ _ hlam_mem
  have hkl_top : InformationTheory.klDiv geomHalfMeasure
      (type2Optimal geomHalfMeasure expGeomL lam) = ⊤ := by
    rw [hopt]
    by_contra hne
    exact not_integrable_log_expGeomL ((klDiv_Q_type2Measure_ne_top_iff hparam).mp hne)
  have hnot_int : ¬ Integrable (logEmpiricalRiskFn geomHalfMeasure expGeomL lam)
      geomHalfMeasure := by
    intro hint
    apply not_integrable_log_expGeomL
    refine hint.congr (ae_of_all _ fun n ↦ ?_)
    rw [logEmpiricalRiskFn_def, hbeta0]
  have hR_Q : expectedLogEmpiricalRisk geomHalfMeasure expGeomL lam geomHalfMeasure = 0 := by
    rw [expectedLogEmpiricalRisk_def, integral_undef hnot_int]
  have hR_Pbar_ge : (2 : ℝ) ≤ expectedLogEmpiricalRisk geomHalfMeasure expGeomL lam
      (type2Optimal geomHalfMeasure expGeomL lam) := by
    have _ : IsProbabilityMeasure (type2Optimal geomHalfMeasure expGeomL lam) :=
      isProbabilityMeasure_type2Optimal hlam_mem
    have hVP := integrable_logEmpiricalRiskFn_type2Optimal measurable_expGeomL.aemeasurable
      (ae_of_all _ expGeomL_nonneg) hlam_gt_star
    rw [expectedLogEmpiricalRisk_def]
    calc
      (2 : ℝ) = ∫ _, (2 : ℝ) ∂type2Optimal geomHalfMeasure expGeomL lam := by simp
      _ ≤ ∫ n, logEmpiricalRiskFn geomHalfMeasure expGeomL lam n
          ∂type2Optimal geomHalfMeasure expGeomL lam := by
        refine integral_mono (integrable_const 2) hVP fun n ↦ ?_
        rw [logEmpiricalRiskFn_def, hbeta0, zero_add, expGeomL, Real.log_exp]
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos n)
  have hlog_pos : 0 < Real.log lam := Real.log_pos normFunInv_zero_expGeomL_gt_one
  refine ⟨geomHalfMeasure, inferInstance, expGeomL, lam, measurable_expGeomL, expGeomL_nonneg,
    hlam_mem, hlam_gt_star, hkl_top, hnot_int, ?_, by linarith, ?_⟩
  · rw [hR_Q, hkl_top, ENNReal.toReal_top, sub_zero]; exact hlog_pos.ne'
  · rw [sensitivityType2_def, hR_Q, hkl_top, ENNReal.toReal_top, zero_add]
    have hnn : 0 ≤ (InformationTheory.klDiv (type2Optimal geomHalfMeasure expGeomL lam)
        geomHalfMeasure).toReal := ENNReal.toReal_nonneg
    linarith

end Erratum2And5Log

section Erratum5Risk

private def twoPowL (n : ℕ) : ℝ := (2 : ℝ) ^ (n + 1)

private lemma twoPowL_nonneg (n : ℕ) : 0 ≤ twoPowL n := by
  rw [twoPowL]
  positivity

private lemma measurable_twoPowL : Measurable twoPowL := Measurable.of_discrete

private lemma not_integrable_twoPowL : ¬ Integrable twoPowL geomHalfMeasure := by
  rw [integrable_geomHalfMeasure_iff]
  intro hsum
  have hconst : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ‖twoPowL n‖) = fun _ ↦ (1 : ℝ) := by
    ext n
    rw [twoPowL, Real.norm_of_nonneg (by positivity), ← mul_pow, inv_mul_cancel₀ (by norm_num),
      one_pow]
  rw [hconst] at hsum
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)

private lemma integral_inv_twoPowL :
    ∫ n, (0 + twoPowL n)⁻¹ ∂geomHalfMeasure = (3 : ℝ)⁻¹ := by
  rw [integral_geomHalfMeasure]
  have hterm : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * (0 + twoPowL n)⁻¹) =
      fun n : ℕ ↦ (4 : ℝ)⁻¹ * (4 : ℝ)⁻¹ ^ n := by
    ext n
    rw [zero_add, twoPowL, ← inv_pow, ← mul_pow,
      show (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ = (4 : ℝ)⁻¹ by norm_num, pow_succ']
  rw [hterm, tsum_mul_left, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num, tsum_geometric_of_lt_one
    (by norm_num) (by norm_num)]
  norm_num

private lemma integrable_log_twoPowL :
    Integrable (fun n ↦ Real.log (0 + twoPowL n)) geomHalfMeasure := by
  rw [integrable_geomHalfMeasure_iff]
  have heq : (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * ‖Real.log (0 + twoPowL n)‖) =
      fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * (((n : ℝ) + 1) * Real.log 2) := by
    ext n
    rw [zero_add, twoPowL, Real.log_pow, Nat.cast_add, Nat.cast_one,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num)))]
  rw [heq]
  have hbound : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (((n : ℝ) + 1) * Real.log 2) ≤
      ((3 / 4 : ℝ) ^ (n + 1)) * (2 * Real.log 2) := by
    intro n
    have hpow : ((n : ℝ) + 1) ≤ 2 * (3 / 2 : ℝ) ^ (n + 1) := by
      have h1 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) (n + 1)
      norm_num at h1; linarith
    have hmul : (2 : ℝ)⁻¹ ^ (n + 1) * ((n : ℝ) + 1) ≤ (3 / 4 : ℝ) ^ (n + 1) * 2 := by
      have hle := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (n + 1))
      calc
        (2 : ℝ)⁻¹ ^ (n + 1) * ((n : ℝ) + 1) ≤
            (2 : ℝ)⁻¹ ^ (n + 1) * (2 * (3 / 2 : ℝ) ^ (n + 1)) := hle
        _ = (3 / 4 : ℝ) ^ (n + 1) * 2 := by rw [mul_comm 2, ← mul_assoc, ← mul_pow]; norm_num
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  have hgeom : Summable (fun n : ℕ ↦ ((3 / 4 : ℝ) ^ (n + 1)) * (2 * Real.log 2)) := by
    have h34 : Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa only [pow_succ'] using (h34.mul_left (3 / 4 : ℝ)).mul_right (2 * Real.log 2)
  exact Summable.of_nonneg_of_le (fun n ↦ by positivity) hbound hgeom

/-- **Erratum 5 (Part 1)** (`\label{lemm_LowBoundGenGap}` and `\label{lemm_Type2InewRzPvsRzQ}`):
even when `klDiv Q (type2Optimal Q L lam) ≠ ⊤`, omitting `Integrable L Q` allows
`expectedEmpiricalRisk L Q < expectedEmpiricalRisk L (type2Optimal Q L lam)` and violates
`R_z(Q) - R_z(Pbar) ≥ λ (exp(D_KL(Q ‖ Pbar)) - 1)`. -/
theorem erratum5_risk_inequalities_fail_without_integrable :
    ∃ (Q : Measure ℕ) (_ : IsProbabilityMeasure Q) (L : ℕ → ℝ) (lam : ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧ lam ∈ type2LambdaSet Q L ∧
        InformationTheory.klDiv Q (type2Optimal Q L lam) ≠ ⊤ ∧
        ¬ Integrable L Q ∧
        lintegralEmpiricalRisk L Q = ⊤ ∧
        expectedEmpiricalRisk L Q < expectedEmpiricalRisk L (type2Optimal Q L lam) ∧
        expectedEmpiricalRisk L Q - expectedEmpiricalRisk L (type2Optimal Q L lam) <
          lam * (Real.exp (InformationTheory.klDiv Q (type2Optimal Q L lam)).toReal - 1) := by
  have _ : IsProbabilityMeasure geomHalfMeasure := isProbabilityMeasure_geomHalfMeasure
  have hint_inv : Integrable (fun θ ↦ 3 / (0 + twoPowL θ)) geomHalfMeasure := by
    rw [integrable_geomHalfMeasure_iff]
    refine summable_geomHalf_bound (C := 3) fun n ↦ ?_
    have hpos : 0 < 0 + twoPowL n := by rw [zero_add, twoPowL]; positivity
    rw [Real.norm_of_nonneg (div_nonneg (by norm_num) hpos.le), zero_add, twoPowL]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le (n + 1))
    exact div_le_self (by norm_num) h1
  have hparam : IsType2Param geomHalfMeasure twoPowL 3 0 := by
    refine isType2Param_iff.mpr ⟨by norm_num, measurable_twoPowL.aemeasurable,
      ae_of_all _ fun n ↦ by rw [zero_add, twoPowL]; positivity, hint_inv, ?_⟩
    simp_rw [div_eq_mul_inv]
    rw [integral_const_mul, integral_inv_twoPowL]
    norm_num
  have hlam_mem : (3 : ℝ) ∈ type2LambdaSet geomHalfMeasure twoPowL := ⟨0, hparam⟩
  have hbeta0 : normFun geomHalfMeasure twoPowL 3 = 0 := hparam.eq_normFun.symm
  have hopt : type2Optimal geomHalfMeasure twoPowL 3 =
      type2Measure geomHalfMeasure twoPowL 3 0 :=
    hparam.type2Measure_eq_type2Optimal.symm
  have hkl_ne : InformationTheory.klDiv geomHalfMeasure
      (type2Optimal geomHalfMeasure twoPowL 3) ≠ ⊤ := by
    rw [hopt]
    exact (klDiv_Q_type2Measure_ne_top_iff hparam).mpr integrable_log_twoPowL
  have hlin_top : lintegralEmpiricalRisk twoPowL geomHalfMeasure = ⊤ := by
    by_contra hne
    exact not_integrable_twoPowL ((lintegral_ofReal_ne_top_iff_integrable
      measurable_twoPowL.aestronglyMeasurable (ae_of_all _ twoPowL_nonneg)).mp
      (by simpa only [lintegralEmpiricalRisk_def] using hne))
  have hR_Q : expectedEmpiricalRisk twoPowL geomHalfMeasure = 0 := by
    rw [expectedEmpiricalRisk_def, integral_undef not_integrable_twoPowL]
  have hR_Pbar : expectedEmpiricalRisk twoPowL (type2Optimal geomHalfMeasure twoPowL 3) = 3 := by
    rw [expectedEmpiricalRisk_type2Optimal hlam_mem, hbeta0, sub_zero]
  have hexp_ge : 0 ≤ 3 * (Real.exp (InformationTheory.klDiv geomHalfMeasure
      (type2Optimal geomHalfMeasure twoPowL 3)).toReal - 1) := by
    have : 1 ≤ Real.exp (InformationTheory.klDiv geomHalfMeasure
        (type2Optimal geomHalfMeasure twoPowL 3)).toReal := Real.one_le_exp ENNReal.toReal_nonneg
    linarith
  refine ⟨geomHalfMeasure, inferInstance, twoPowL, 3, measurable_twoPowL, twoPowL_nonneg,
    hlam_mem, hkl_ne, not_integrable_twoPowL, hlin_top, by linarith, by linarith⟩

end Erratum5Risk

section Erratum3

private def sqRisk (θ : ℝ) : ℝ := θ ^ 2

private lemma measurable_sqRisk : Measurable sqRisk := measurable_id.pow_const 2

private lemma sqRisk_nonneg (θ : ℝ) : 0 ≤ sqRisk θ := sq_nonneg θ

private lemma err3_gamma_Ioo_pos {delta : ℝ} (hdelta : 0 < delta) :
    gammaMeasure 3 2 (Set.Ioo (-Real.sqrt delta) (Real.sqrt delta)) ≠ 0 := by
  have hsup : (0 : ℝ) ∈ (gammaMeasure 3 2).support := by
    rw [TauCeti.Probability.support_gammaMeasure (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (0 : ℝ) < 2)]
    exact Set.mem_Ici.mpr le_rfl
  exact ((Measure.mem_support_iff_forall (0 : ℝ)).mp hsup
    (Set.Ioo (-Real.sqrt delta) (Real.sqrt delta))
    (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr (Real.sqrt_pos.mpr hdelta),
      Real.sqrt_pos.mpr hdelta⟩)).ne'

private lemma err3_deltaStar : deltaStar (gammaMeasure 3 2) sqRisk = 0 := by
  have _ : IsProbabilityMeasure (gammaMeasure 3 2) :=
    isProbabilityMeasure_gammaMeasure (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 2)
  refine (deltaStar_eq_iff (ae_of_all _ sqRisk_nonneg)).mpr ⟨le_rfl, ae_of_all _ sqRisk_nonneg, ?_⟩
  intro eps heps
  have hsub : Set.Ioo (-Real.sqrt eps) (Real.sqrt eps) ⊆ sublevelRiskSet sqRisk (0 + eps) := by
    intro θ hθ
    rw [mem_sublevelRiskSet_iff, zero_add, sqRisk]
    have habs : |θ| < Real.sqrt eps := abs_lt.mpr hθ
    have hsq : θ ^ 2 < (Real.sqrt eps) ^ 2 := by
      simpa only [sq_abs] using sq_lt_sq' (abs_lt.mp habs).1 (abs_lt.mp habs).2
    linarith [Real.sq_sqrt heps.le]
  exact fun h0 ↦ err3_gamma_Ioo_pos heps (measure_mono_null hsub h0)

private lemma err3_integral_inv_sqRisk :
    ∫ θ, (sqRisk θ - 0)⁻¹ ∂(gammaMeasure 3 2) = 2 := by
  have h2 := TauCeti.Probability.integral_inv_pow_gammaMeasure
    (a := (3 : ℝ)) (r := 2) (by norm_num : (0 : ℝ) < 2) 2 (by norm_num : (2 : ℝ) < 3)
  have hg1 : Real.Gamma ((3 : ℝ) - (2 : ℕ)) = 1 := by norm_num
  have hg3 : Real.Gamma (3 : ℝ) = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hg1, hg3] at h2
  have h2' : ∫ x : ℝ, (x ^ 2)⁻¹ ∂gammaMeasure 3 2 = 2 := h2.trans (by norm_num)
  simpa only [sub_zero, sqRisk] using h2'

private lemma err3_invBoundaryLIntegral :
    invBoundaryLIntegral (gammaMeasure 3 2) sqRisk = ENNReal.ofReal 2 := by
  have ha : (0 : ℝ) < 3 := by norm_num
  have hr : (0 : ℝ) < 2 := by norm_num
  have _ : IsProbabilityMeasure (gammaMeasure 3 2) := isProbabilityMeasure_gammaMeasure ha hr
  have hint : Integrable (fun θ ↦ (sqRisk θ - 0)⁻¹) (gammaMeasure 3 2) := by
    have h2 : Integrable (fun θ : ℝ ↦ (θ ^ 2)⁻¹) (gammaMeasure 3 2) :=
      (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff ha hr 2).mpr (by norm_num)
    simpa only [sub_zero, sqRisk] using h2
  have hae : ∀ᵐ θ ∂gammaMeasure 3 2, 0 < sqRisk θ - 0 := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 3 2] with θ hθ
    rw [sub_zero, sqRisk]
    exact sq_pos_of_pos hθ
  rw [invBoundaryLIntegral_def, err3_deltaStar]
  calc
    ∫⁻ θ, (ENNReal.ofReal (sqRisk θ - 0))⁻¹ ∂gammaMeasure 3 2
        = ∫⁻ θ, ENNReal.ofReal ((sqRisk θ - 0)⁻¹) ∂gammaMeasure 3 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with θ hθ
      exact (ENNReal.ofReal_inv_of_pos hθ).symm
    _ = ENNReal.ofReal (∫ θ, (sqRisk θ - 0)⁻¹ ∂gammaMeasure 3 2) :=
      (ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun _ h ↦ inv_nonneg.mpr h.le)).symm
    _ = ENNReal.ofReal 2 := by rw [err3_integral_inv_sqRisk]

/-- **Erratum 3** (section IV boundary-integral corollary at line 695,
`\label{lemm_ERM_RER_Type2_RNdBounds}`, and `\label{lemm_Type2BoundDeltaStar}`): in the paper's
Gamma boundary example (`gammaMeasure 3 2` with `L θ = θ ^ 2`), `deltaStar Q L = 0` and
`lambdaStar Q L = 1 / 2 ∈ type2LambdaSet Q L`, yet `normFun Q L (1 / 2) = 0`,
`expectedEmpiricalRisk L (type2Optimal Q L (1 / 2)) = 1 / 2 + deltaStar`, and the Radon-Nikodym
derivative is unbounded. -/
theorem erratum3_boundary_example1_gamma :
    ∃ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (L : ℝ → ℝ) (lam : ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧
        deltaStar Q L = 0 ∧ invBoundaryLIntegral Q L < ⊤ ∧
        lambdaStar Q L = lam ∧ lam ∈ type2LambdaSet Q L ∧
        normFun Q L lam = 0 ∧
        expectedEmpiricalRisk L (type2Optimal Q L lam) = lam + deltaStar Q L ∧
        deltaStar Q L + normFun Q L lam = 0 ∧
        ∀ C : ℝ, ¬ (∀ᵐ θ ∂Q, (type2Optimal Q L lam).rnDeriv Q θ ≤ ENNReal.ofReal C) := by
  have ha : (0 : ℝ) < 3 := by norm_num
  have hr : (0 : ℝ) < 2 := by norm_num
  have _ : IsProbabilityMeasure (gammaMeasure 3 2) := isProbabilityMeasure_gammaMeasure ha hr
  have hfin : invBoundaryLIntegral (gammaMeasure 3 2) sqRisk < ⊤ := by
    rw [err3_invBoundaryLIntegral]
    exact ENNReal.ofReal_lt_top
  have hlam : lambdaStar (gammaMeasure 3 2) sqRisk = 1 / 2 := by
    rw [lambdaStar_eq_normFunInv_of_lt_top measurable_sqRisk.aemeasurable
      (ae_of_all _ sqRisk_nonneg) hfin, normFunInv_def, err3_deltaStar, neg_zero]
    have hval : ∫ θ, (0 + sqRisk θ)⁻¹ ∂gammaMeasure 3 2 = 2 := by
      simpa only [zero_add, sub_zero] using err3_integral_inv_sqRisk
    rw [hval, one_div]
  have hmem : (1 / 2 : ℝ) ∈ type2LambdaSet (gammaMeasure 3 2) sqRisk := by
    rw [type2LambdaSet_eq_Ici_of_lt_top measurable_sqRisk.aemeasurable
      (ae_of_all _ sqRisk_nonneg) hfin, hlam]
    exact Set.mem_Ici.mpr le_rfl
  have hnorm : normFun (gammaMeasure 3 2) sqRisk (1 / 2) = 0 := by
    rw [← hlam, normFun_lambdaStar_of_lt_top measurable_sqRisk.aemeasurable
      (ae_of_all _ sqRisk_nonneg) hfin, err3_deltaStar, neg_zero]
  have hR : expectedEmpiricalRisk sqRisk (type2Optimal (gammaMeasure 3 2) sqRisk (1 / 2)) =
      1 / 2 + deltaStar (gammaMeasure 3 2) sqRisk := by
    rw [expectedEmpiricalRisk_type2Optimal hmem, hnorm, err3_deltaStar, sub_zero, add_zero]
  refine ⟨gammaMeasure 3 2, inferInstance, sqRisk, 1 / 2, measurable_sqRisk, sqRisk_nonneg,
    err3_deltaStar, hfin, hlam, hmem, hnorm, hR, by rw [err3_deltaStar, hnorm, add_zero], ?_⟩
  intro C hbound
  let Mbound : ℝ := max C 1
  have hMpos : 0 < Mbound := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let delta : ℝ := (2 * Mbound)⁻¹
  have hdelta_pos : 0 < delta := by positivity
  have hIic_zero : (gammaMeasure 3 2) (Set.Iic 0) = 0 := by
    rw [show Set.Iic (0 : ℝ) = {θ | ¬ 0 < θ} by ext; simp]
    refine ae_iff.mp ?_
    exact TauCeti.Probability.ae_pos_gammaMeasure 3 2
  have hIoo_pos : (gammaMeasure 3 2) (Set.Ioo 0 (Real.sqrt delta)) ≠ 0 := by
    intro hnull
    have hsub : Set.Ioo (-Real.sqrt delta) (Real.sqrt delta) ⊆
        Set.Iic 0 ∪ Set.Ioo 0 (Real.sqrt delta) := by
      intro θ hθ
      rcases le_or_gt θ 0 with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, hθ.2⟩
    have hle := (measure_mono (μ := gammaMeasure 3 2) hsub).trans
      (measure_union_le (Set.Iic 0) (Set.Ioo 0 (Real.sqrt delta)))
    rw [hIic_zero, hnull, add_zero] at hle
    exact err3_gamma_Ioo_pos hdelta_pos (le_antisymm hle bot_le)
  have hnot : ∀ᵐ θ ∂gammaMeasure 3 2, θ ∉ Set.Ioo (0 : ℝ) (Real.sqrt delta) := by
    filter_upwards [hbound, rnDeriv_type2Optimal measurable_sqRisk.aemeasurable (1 / 2)] with
      θ hle hrn hθ
    rw [hrn, type2Density_def, hnorm, zero_add, sqRisk] at hle
    have hsq_lt : θ ^ 2 < delta := by
      have := sq_lt_sq' (by linarith [hθ.1, hθ.2]) hθ.2
      linarith [Real.sq_sqrt hdelta_pos.le]
    have hsq_pos : 0 < θ ^ 2 := sq_pos_of_pos hθ.1
    have hgt : Mbound < (1 / 2 : ℝ) / θ ^ 2 := by
      rw [lt_div_iff₀ hsq_pos]
      have hM_eq : Mbound * delta = 1 / 2 := by dsimp only [delta]; field_simp
      nlinarith [hMpos]
    have hlt_C : C < (1 / 2 : ℝ) / θ ^ 2 := (le_max_left C 1).trans_lt hgt
    have hlt_enn : ENNReal.ofReal C < ENNReal.ofReal ((1 / 2 : ℝ) / θ ^ 2) :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_trans hMpos hgt)).mpr hlt_C
    exact not_le_of_gt hlt_enn hle
  have hnull : gammaMeasure 3 2 {θ | ¬ θ ∉ Set.Ioo (0 : ℝ) (Real.sqrt delta)} = 0 := ae_iff.mp hnot
  exact hIoo_pos (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)

end Erratum3

section Erratum4

private def maxZeroRisk (θ : ℝ) : ℝ := max θ 0

private lemma measurable_maxZeroRisk : Measurable maxZeroRisk :=
  measurable_id.max measurable_const

private lemma maxZeroRisk_nonneg (θ : ℝ) : 0 ≤ maxZeroRisk θ := le_max_right θ 0

private lemma err4_deltaStar :
    deltaStar (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk = 0 := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  refine (deltaStar_eq_iff (ae_of_all _ maxZeroRisk_nonneg)).mpr
    ⟨le_rfl, ae_of_all _ maxZeroRisk_nonneg, ?_⟩
  intro eps heps
  have hsup : (0 : ℝ) ∈ (TauCeti.Probability.uniformMeasure 0 1).support := by
    rw [TauCeti.Probability.support_uniformMeasure zero_lt_one]
    exact Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩
  have hpos_open : (TauCeti.Probability.uniformMeasure 0 1) (Set.Ioo (-eps) eps) ≠ 0 :=
    ((Measure.mem_support_iff_forall (0 : ℝ)).mp hsup (Set.Ioo (-eps) eps)
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr heps, heps⟩)).ne'
  have hsub : Set.Ioo (-eps) eps ⊆ sublevelRiskSet maxZeroRisk (0 + eps) := by
    intro θ hθ
    rw [mem_sublevelRiskSet_iff, zero_add, maxZeroRisk]
    exact max_le hθ.2.le heps.le
  exact fun h0 ↦ hpos_open (measure_mono_null hsub h0)

private lemma err4_measure_minRiskLevelSet :
    TauCeti.Probability.uniformMeasure 0 1
      (minRiskLevelSet (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk) = 0 := by
  have hset : minRiskLevelSet (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk = Set.Iic 0 := by
    ext θ
    rw [mem_minRiskLevelSet_iff, err4_deltaStar, maxZeroRisk]
    simp
  rw [hset, TauCeti.Probability.uniformMeasure_apply]
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ioc 0 1 = ∅ := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, h2, -⟩
    linarith
  rw [hinter, measure_empty, mul_zero]

private lemma err4_invBoundaryLIntegral :
    invBoundaryLIntegral (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk = ⊤ := by
  by_contra hne
  have hlt : invBoundaryLIntegral (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  have hint := ((invBoundaryLIntegral_lt_top_iff_measure_zero
    measurable_maxZeroRisk.aemeasurable (ae_of_all _ maxZeroRisk_nonneg)).mp hlt).2
  rw [err4_deltaStar] at hint
  have hint_on : IntegrableOn (fun θ : ℝ ↦ (maxZeroRisk θ - 0)⁻¹) (Set.Ioc 0 1) volume := by
    have hsm := TauCeti.Probability.uniformMeasure_eq_smul (a := (0 : ℝ)) (b := 1)
    have hne_sm : ((ENNReal.ofReal (1 - 0))⁻¹ : ℝ≥0∞) ≠ 0 := by simp
    have htop_sm : ((ENNReal.ofReal (1 - 0))⁻¹ : ℝ≥0∞) ≠ ⊤ := by simp
    rw [hsm, integrable_smul_measure hne_sm htop_sm] at hint
    exact hint
  have hrpow : IntegrableOn (fun θ : ℝ ↦ θ ^ (-1 : ℝ)) (Set.Ioo 0 1) volume := by
    refine (hint_on.mono_set Set.Ioo_subset_Ioc_self).congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [sub_zero, maxZeroRisk, max_eq_left hθ.1.le, Real.rpow_neg_one]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hrpow
  linarith

/-- **Erratum 4** (`\label{lemm_T2AsymptLamb2ZeroPggibs}`, `\label{EqLemm15Pis1}`, and
`\label{EqProofT2DltEpslnOptGamma}` in the proof of `\label{theo_DeltaEpsilonOp}`): when
`lambdaStar Q L = 0` and `Q (minRiskLevelSet Q L) = 0`,
`type2Optimal Q L lam (minRiskLevelSet Q L) = 0` for all `lam`, so concentration on
`minRiskLevelSet Q L` with limit `1` fails. -/
theorem erratum4_concentration_on_minRiskLevelSet_fails :
    ∃ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (L : ℝ → ℝ),
      Measurable L ∧ (∀ θ, 0 ≤ L θ) ∧
        deltaStar Q L = 0 ∧ Q (minRiskLevelSet Q L) = 0 ∧
        invBoundaryLIntegral Q L = ⊤ ∧ lambdaStar Q L = 0 ∧
        (∀ lam : ℝ, type2Optimal Q L lam (minRiskLevelSet Q L) = 0) ∧
        Tendsto (fun lam ↦ type2Optimal Q L lam (minRiskLevelSet Q L)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        ¬ Tendsto (fun lam ↦ type2Optimal Q L lam (minRiskLevelSet Q L)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
        ∀ eps : ℝ, 0 < eps → eps < 1 → ∀ lam : ℝ,
          ¬ (ENNReal.ofReal (1 - eps) < type2Optimal Q L lam (minRiskLevelSet Q L)) := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hstar : lambdaStar (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk = 0 :=
    lambdaStar_eq_zero_of_eq_top measurable_maxZeroRisk.aemeasurable
      (ae_of_all _ maxZeroRisk_nonneg) err4_invBoundaryLIntegral
  have hzero : ∀ lam : ℝ, type2Optimal (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk lam
      (minRiskLevelSet (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk) = 0 := fun lam ↦
    type2Optimal_minRiskLevelSet_eq_zero_of_measure_eq_zero err4_measure_minRiskLevelSet lam
  have htend0 : Tendsto (fun lam ↦ type2Optimal (TauCeti.Probability.uniformMeasure 0 1)
      maxZeroRisk lam (minRiskLevelSet (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simp_rw [hzero]
    exact tendsto_const_nhds
  have hnot_tend1 : ¬ Tendsto (fun lam ↦ type2Optimal (TauCeti.Probability.uniformMeasure 0 1)
      maxZeroRisk lam (minRiskLevelSet (TauCeti.Probability.uniformMeasure 0 1) maxZeroRisk))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    intro h1
    exact zero_ne_one (tendsto_nhds_unique htend0 h1)
  refine ⟨TauCeti.Probability.uniformMeasure 0 1, inferInstance, maxZeroRisk,
    measurable_maxZeroRisk, maxZeroRisk_nonneg, err4_deltaStar, err4_measure_minRiskLevelSet,
    err4_invBoundaryLIntegral, hstar, hzero, htend0, hnot_tend1, ?_⟩
  intro eps _ _ lam
  rw [hzero]
  simp

end Erratum4

end Papers.arxiv_2410_02833
