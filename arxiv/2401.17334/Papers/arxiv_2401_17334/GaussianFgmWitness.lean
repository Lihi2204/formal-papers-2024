module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Medovikov, Valentyn Panchenko, Artem
   Prokhorov, "Efficient estimation of parameters in marginals in semiparametric multivariate
   models", arXiv:2401.17334 (v1), https://arxiv.org/abs/2401.17334. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2401_17334.GaussianWitnessBase
public import Papers.arxiv_2401_17334.RieszEfficiency

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Dependent FGM (`θ = 1 / 2`) Non-Vacuity Witness (Assumptions A1–A3)

Verifies `AssumptionA1 ∧ AssumptionA2 ∧ AssumptionA3` on a non-constant, strictly dependent copula
density `fgmHalfCopula` (`θ = 1 / 2`) paired with bivariate unit-variance Gaussian location
marginals `gaussLocPDF`, establishing non-vacuity of the semiparametric efficiency framework beyond
independence.

## Main declarations

* `Papers.«arxiv-2401.17334».fgmHalfCopula_nonconstant`,
  `Papers.«arxiv-2401.17334».copulaScoreFun_fgmHalf_sub_indep_ne_zero`: non-degeneracy of the FGM
  (`θ = 1 / 2`) copula and its score discrepancy from independence.
* `Papers.«arxiv-2401.17334».gaussLoc_fgm_memLp`,
  `Papers.«arxiv-2401.17334».gaussLoc_fgm_assumptionA1`,
  `Papers.«arxiv-2401.17334».gaussLoc_fgm_assumptionA2`,
  `Papers.«arxiv-2401.17334».gaussLoc_fgm_assumptionA3`,
  `Papers.«arxiv-2401.17334».efficientFisherInfo_fgm_diag_pos`,
  `Papers.«arxiv-2401.17334».gaussLoc_fgm_satisfies_A1_to_A3`: joint satisfaction of Assumptions
  A1–A3 and positive definiteness of `efficientFisherInfo`.

## Source correspondence

* Verifies joint satisfiability of Assumptions A1–A3 (`sieve_v2.tex`, `arXiv:2401.17334v1`,
  Section 2.2, lines 319–335, 434–440) on a dependent FGM copula.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

section FgmWitness

private lemma integral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} {μ : Measure α} {ν : Measure β} (h : MeasurePreserving f μ ν)
    (g : β → ℝ) (hg : AEStronglyMeasurable g ν) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable (h.map_eq ▸ hg)]

private lemma integrable_mul_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * g x) μ :=
  (hf.integrable_sq.add hg.integrable_sq).mono'
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; change |f x| * |g x| ≤ f x ^ 2 + g x ^ 2
      nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)])

private lemma abs_sub_half_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |x - 1 / 2| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_one_sub_two_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : |1 - 2 * x| ≤ 1 :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- `fgmHalfCopula` is genuinely non-constant on `[0, 1]^2` (`3 / 2 ≠ 1 / 2`). -/
theorem fgmHalfCopula_nonconstant :
    fgmHalfCopula (fun _ ↦ 0) ≠ fgmHalfCopula (fun i ↦ if i = 0 then 0 else 1) := by
  simp only [fgmHalfCopula_apply]; norm_num

/-- `copulaScoreFun` of `fgmHalfCopula - gaussLocIndepCopula` is nonzero at `(1, 1)`. -/
theorem copulaScoreFun_fgmHalf_sub_indep_ne_zero :
    copulaScoreFun gaussLocPDF 0 fgmHalfCopula
      (fun u ↦ fgmHalfCopula u - gaussLocIndepCopula u) (fun _ ↦ 1) ≠ 0 := by
  have hgt : (1 / 2 : ℝ) < cdf (gaussianReal 0 1) 1 := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one
  rw [copulaScoreFun_apply, fgmHalfCopula_apply, gaussLocIndepCopula_apply]
  simp only [cdfTransform_apply, marginalCDF_gaussLocPDF, PiLp.zero_apply, sub_zero]
  have h1 : 1 - 2 * cdf (gaussianReal 0 1) 1 < 0 := by linarith
  have hsq : 0 < (1 - 2 * cdf (gaussianReal 0 1) 1) ^ 2 := sq_pos_of_ne_zero h1.ne
  exact mul_ne_zero (inv_ne_zero (by nlinarith)) (by nlinarith)

private lemma hasFDerivAt_fgmHalfCopula (u : Fin 2 → ℝ) :
    HasFDerivAt fgmHalfCopula
      ((-(1 - 2 * u 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        (-(1 - 2 * u 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) u := by
  have heq : fgmHalfCopula = fun v : Fin 2 → ℝ ↦ 1 + (1 / 2 : ℝ) *
      ((1 - 2 * (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 v)) *
        (1 - 2 * (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 v))) := by
    ext v; rw [fgmHalfCopula_apply]; rfl
  rw [heq]
  have hf : ∀ j : Fin 2, HasFDerivAt (fun v : Fin 2 → ℝ ↦
      1 - 2 * ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j v)
      ((-2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) u := fun j ↦ by
    convert ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
      (x := u)).const_mul (2 : ℝ) |>.const_sub (1 : ℝ) using 1
    ext h; simp
  convert (((hf 0).mul (hf 1)).const_mul (1 / 2 : ℝ)).const_add (1 : ℝ) using 1
  ext h; simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring

/-- Assumption A1 holds on the dependent FGM (`θ = 1 / 2`) Gaussian location witness. -/
theorem gaussLoc_fgm_assumptionA1 :
    AssumptionA1 gaussLocPDF gaussLocParamBall (boundedHolderCopulaSpace 2 1) 0 fgmHalfCopula :=
  gaussLoc_assumptionA1_of_mem fgmHalfCopula_mem_boundedHolderCopulaSpace

/-- Assumption A2 holds on the dependent FGM (`θ = 1 / 2`) Gaussian location witness. -/
theorem gaussLoc_fgm_assumptionA2 :
    AssumptionA2 gaussLocPDF gaussLocParamBall 1 0 fgmHalfCopula := by
  refine gaussLoc_assumptionA2_of_bound fgmHalfCopula_mem_boundedHolderCopulaSpace
    (fun u _ ↦ (hasFDerivAt_fgmHalfCopula u).differentiableAt) zero_le_one fun u hu j ↦ ?_
  rw [(hasFDerivAt_fgmHalfCopula u).fderiv]
  have hcu := mem_copulaUnitCube_iff.mp (copulaOpenCube_subset_copulaUnitCube _ hu)
  fin_cases j
  · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_apply]; norm_num
    rw [abs_sub_comm]; exact abs_one_sub_two_le_one (hcu 1).1 (hcu 1).2
  · simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_apply]; norm_num
    rw [abs_sub_comm]; exact abs_one_sub_two_le_one (hcu 0).1 (hcu 0).2

private lemma componentScoreFun_gaussLoc_fgm (q : Fin 2) (y : Fin 2 → ℝ) :
    componentScoreFun gaussLocPDF 0 fgmHalfCopula q y =
      y q + (fgmHalfCopula (cdfTransform gaussLocPDF 0 y))⁻¹ *
        (1 - 2 * cdf (gaussianReal 0 1) (y (if q = 0 then 1 else 0))) *
        gaussLocPDF q 0 (y q) := by
  rw [componentScoreFun_apply, Fin.sum_univ_two]
  have ht : ∀ j : Fin 2, fderiv ℝ (fun b ↦ Real.log (gaussLocPDF j b (y j))) 0
      (EuclideanSpace.single q 1) = if j = q then y j else 0 := fun j ↦ by
    rw [(hasFDerivAt_log_gaussLocPDF j 0 (y j)).fderiv]
    change (y j - 0) * (EuclideanSpace.single q (1 : ℝ)).ofLp j = _
    rw [PiLp.single_apply, sub_zero]; split_ifs <;> ring
  have hc : ∀ j : Fin 2, fderiv ℝ (fun b ↦ marginalCDF gaussLocPDF b j (y j)) 0
      (EuclideanSpace.single q 1) = if j = q then -gaussLocPDF j 0 (y j) else 0 := fun j ↦ by
    rw [(hasFDerivAt_marginalCDF_gaussLocPDF j 0 (y j)).fderiv]
    change (-gaussLocPDF j 0 (y j)) * (EuclideanSpace.single q (1 : ℝ)).ofLp j = _
    rw [PiLp.single_apply]; split_ifs <;> ring
  have hfd : ∀ k : Fin 2, fderiv ℝ fgmHalfCopula (cdfTransform gaussLocPDF 0 y) (Pi.single k 1) =
      -(1 - 2 * cdf (gaussianReal 0 1) (y (if k = 0 then 1 else 0))) := fun k ↦ by
    rw [(hasFDerivAt_fgmHalfCopula _).fderiv]
    fin_cases k <;> simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.single_apply, cdfTransform_apply, marginalCDF_gaussLocPDF, PiLp.zero_apply, sub_zero] <;>
      norm_num
  rw [ht 0, ht 1, hc 0, hc 1, hfd 0, hfd 1]; fin_cases q <;> simp <;> ring

/-- Square-integrability of `componentScoreFun` under `jointMeasure gaussLocPDF 0 fgmHalfCopula`. -/
theorem gaussLoc_fgm_memLp (q : Fin 2) :
    MemLp (componentScoreFun gaussLocPDF 0 fgmHalfCopula q) 2
      (jointMeasure gaussLocPDF 0 fgmHalfCopula) := by
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    MeasureTheory.Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  have hΦ_cont : Continuous (cdfTransform gaussLocPDF 0) := continuous_pi fun j ↦ by
    simp only [cdfTransform_apply, marginalCDF_gaussLocPDF, PiLp.zero_apply, sub_zero]
    exact hcdf_cont.comp (continuous_apply j : Continuous fun y : Fin 2 → ℝ ↦ y j)
  have hfgm_bd : ∀ y, 1 / 2 ≤ fgmHalfCopula (cdfTransform gaussLocPDF 0 y) ∧
      fgmHalfCopula (cdfTransform gaussLocPDF 0 y) ≤ 3 / 2 := fun y ↦
    fgmHalfCopula_bounds (copulaOpenCube_subset_copulaUnitCube _
      (cdfTransform_gaussLocPDF_mem_openCube 0 y))
  have hpdf_cont : Continuous (fun y : Fin 2 → ℝ ↦ gaussLocPDF q 0 (y q)) := by
    simp_rw [gaussLocPDF_apply, ProbabilityTheory.gaussianPDFReal_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_apply q).sub continuous_const).pow 2 |>.neg.div_const _))
  have h_ae_meas : AEStronglyMeasurable (componentScoreFun gaussLocPDF 0 fgmHalfCopula q)
      (jointMeasure gaussLocPDF 0 fgmHalfCopula) := by
    rw [funext (componentScoreFun_gaussLoc_fgm q)]
    have hfgm_cont : Continuous fgmHalfCopula := by
      rw [fgmHalfCopula_def]
      exact MultivariateCopulaDensity.continuous_fgm (d := 2) (1 / 2) ⟨by norm_num, by norm_num⟩
    exact ((continuous_apply q).add (((hfgm_cont.comp hΦ_cont).inv₀ fun y ↦ by
      dsimp only [Function.comp_apply]; linarith [(hfgm_bd y).1]).mul
      (continuous_const.sub (continuous_const.mul
      (hcdf_cont.comp (continuous_apply _)))) |>.mul hpdf_cont)).measurable.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq h_ae_meas).mpr
    (integrable_gaussLoc_of_quad fgmHalfCopula_mem_boundedHolderCopulaSpace
      (h_ae_meas.pow 2) (A := 8) (B := 2) fun y ↦ ?_)
  rw [abs_of_nonneg (sq_nonneg _), componentScoreFun_gaussLoc_fgm]
  have hinv : |(fgmHalfCopula (cdfTransform gaussLocPDF 0 y))⁻¹| ≤ 2 := by
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [(hfgm_bd y).1]))]
    exact (inv_anti₀ (by norm_num) (hfgm_bd y).1).trans_eq (by norm_num)
  have hdiff_le : |1 - 2 * cdf (gaussianReal 0 1) (y (if q = 0 then 1 else 0))| ≤ 1 :=
    abs_one_sub_two_le_one (cdf_nonneg _ _) (cdf_le_one _ _)
  have hpdf_le : |gaussLocPDF q 0 (y q)| ≤ 1 := by
    rw [gaussLocPDF_apply, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    simpa [gaussLocPDF_apply] using gaussLocPDF_le_one q 0 (y q)
  have hm1 : |(fgmHalfCopula (cdfTransform gaussLocPDF 0 y))⁻¹ *
      (1 - 2 * cdf (gaussianReal 0 1) (y (if q = 0 then 1 else 0))) *
      gaussLocPDF q 0 (y q)| ≤ 2 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hinv hdiff_le (abs_nonneg _) (by norm_num)) hpdf_le
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  set T := (fgmHalfCopula (cdfTransform gaussLocPDF 0 y))⁻¹ *
      (1 - 2 * cdf (gaussianReal 0 1) (y (if q = 0 then 1 else 0))) * gaussLocPDF q 0 (y q)
  have hbd_val : |y q + T| ≤ |y q| + 2 := (abs_add_le (y q) T).trans (add_le_add_right hm1 _)
  have hq2 : (|y q| + 2) ^ 2 ≤ 2 * (y q) ^ 2 + 8 := by
    nlinarith [sq_nonneg (|y q| - 2), sq_abs (y q)]
  have hq_sum : (y q) ^ 2 ≤ ∑ j : Fin 2, (y j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ q)
  calc (y q + T) ^ 2
      ≤ (|y q| + 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbd_val 2
    _ ≤ 8 + 2 * ∑ j : Fin 2, (y j) ^ 2 := by linarith [hq2, hq_sum]

private lemma gauss_cdf_moments :
    let N₀ := gaussianReal 0 1; let Φ : ℝ → ℝ := cdf N₀
    let H : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (1 - 2 * Φ x) * x + gaussianPDFReal 0 1 x
    (∫ x, (Φ x - 1 / 2) ∂N₀ = 0) ∧ (0 < ∫ x, x * (Φ x - 1 / 2) ∂N₀) ∧
    (∫ x, (Φ x - 1 / 2) ^ 2 ∂N₀ = 1 / 12) ∧ Integrable H N₀ ∧ (∫ x, H x ∂N₀ = 0) := by
  intro N₀ Φ H
  have _ : NullSingletonClass N₀ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hΦ_meas : Measurable Φ := (monotone_cdf N₀).measurable
  have hΦ_cont : Continuous Φ := MeasureTheory.Measure.continuous_cdf_of_noAtoms N₀
  have hΦ_zero : Φ 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hmap : N₀.map Φ = unitUniformMeasure := ProbabilityTheory.map_cdf_eq_unitUniformMeasure N₀
  have hm1 : ∫ x, (Φ x - 1 / 2) ∂N₀ = 0 := by
    have hcont : Continuous fun u : ℝ ↦ u - 1 / 2 := continuous_id.sub continuous_const
    rw [integral_comp_mp ⟨hΦ_meas, hmap⟩ (fun u : ℝ ↦ u - 1 / 2)
        hcont.measurable.aestronglyMeasurable, ProbabilityTheory.integral_unitUniformMeasure,
      intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ (1 / 2 : ℝ))
        (continuous_id.intervalIntegrable 0 1) intervalIntegrable_const,
      integral_id, intervalIntegral.integral_const]; norm_num
  have hm2 : ∫ x, (Φ x - 1 / 2) ^ 2 ∂N₀ = 1 / 12 := by
    have hcont : Continuous fun u : ℝ ↦ (u - 1 / 2) ^ 2 :=
      (continuous_id.sub continuous_const).pow 2
    rw [integral_comp_mp ⟨hΦ_meas, hmap⟩ (fun u : ℝ ↦ (u - 1 / 2) ^ 2)
        hcont.measurable.aestronglyMeasurable, ProbabilityTheory.integral_unitUniformMeasure]
    have heq : (fun x : ℝ ↦ (x - 1 / 2) ^ 2) = fun x ↦ x ^ 2 - x + 1 / 4 := funext fun _ ↦ by ring
    rw [heq, intervalIntegral.integral_add (f := fun x : ℝ ↦ x ^ 2 - x) (g := fun _ ↦ (1 / 4 : ℝ))
        (((continuous_pow 2).intervalIntegrable 0 1).sub (continuous_id.intervalIntegrable 0 1))
        intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ x)
        ((continuous_pow 2).intervalIntegrable 0 1) (continuous_id.intervalIntegrable 0 1),
      integral_pow, integral_id, intervalIntegral.integral_const]; norm_num
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    simp_rw [ProbabilityTheory.gaussianPDFReal_def]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((continuous_sub_right 0).pow 2 |>.neg.div_const _))
  have hκ_pos : 0 < ∫ x, x * (Φ x - 1 / 2) ∂N₀ := by
    have hg_int_N0 : Integrable (fun x ↦ x * (Φ x - 1 / 2)) N₀ :=
      ((ProbabilityTheory.memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl).norm.mono'
        (continuous_id.mul (hΦ_cont.sub continuous_const)).measurable.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          simpa using mul_le_mul_of_nonneg_left
            (abs_sub_half_le_one (cdf_nonneg N₀ x) (cdf_le_one N₀ x)) (abs_nonneg x))
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero
      (hpdf_cont.mul (continuous_id.mul (hΦ_cont.sub continuous_const)))
      ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp hg_int_N0) (fun x ↦ mul_nonneg (gaussianPDFReal_nonneg _ _ _) <| by
          rcases le_total 0 x with hx | hx
          · exact mul_nonneg hx (sub_nonneg.mpr (hΦ_zero ▸ monotone_cdf N₀ hx))
          · exact mul_nonneg_of_nonpos_of_nonpos hx (sub_nonpos.mpr (hΦ_zero ▸ monotone_cdf N₀ hx)))
      (mul_ne_zero (gaussianPDFReal_pos _ _ _ one_ne_zero).ne' (mul_ne_zero one_ne_zero
        (sub_ne_zero.mpr (by
          rw [← hΦ_zero]
          exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_one).ne'))))
  have hH_int : Integrable H N₀ := by
    have hcont1 : Continuous fun x : ℝ ↦ (1 / 2 : ℝ) * (1 - 2 * Φ x) * x :=
      (continuous_const.mul (continuous_const.sub (continuous_const.mul hΦ_cont))).mul continuous_id
    refine (((ProbabilityTheory.memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable
        le_rfl).norm.mono' hcont1.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by
      have h12 := abs_one_sub_two_le_one (cdf_nonneg N₀ x) (cdf_le_one N₀ x)
      change |(1 / 2 : ℝ) * (1 - 2 * Φ x) * x| ≤ ‖id x‖
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.norm_eq_abs]
      simp only [id_eq]; nlinarith [abs_nonneg x])).add
      ((integrable_const (1 : ℝ)).mono' (measurable_gaussianPDFReal 0 1).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
          simpa [gaussLocPDF_apply] using gaussLocPDF_le_one 0 0 x))
  have hcross : ∫ x, H x ∂N₀ = 0 := by
    let F : ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * gaussianPDFReal 0 1 x * (1 - 2 * Φ x)
    have hderiv : ∀ x, HasDerivAt F (gaussianPDFReal 0 1 x * H x) x := fun x ↦ by
      convert ((TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x).const_mul
        (-(1 / 2 : ℝ))).mul (((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
        ).const_mul (2 : ℝ)).const_sub (1 : ℝ)) using 1
      simp only [H, Φ, NNReal.coe_one, sub_zero, div_one]; ring
    have hpdf_top : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
      simpa [ProbabilityTheory.gaussianPDFReal_def, neg_div] using
        (tendsto_const_nhds (x := (Real.sqrt (2 * Real.pi))⁻¹)).mul
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)))
    have hpdf_bot : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
      rw [show gaussianPDFReal 0 1 = fun x ↦ gaussianPDFReal 0 1 (-x) from
        funext fun x ↦ (TauCeti.Probability.gaussianPDFReal_zero_neg 1 x).symm]
      exact hpdf_top.comp tendsto_neg_atBot_atTop
    have hF_bd : ∀ x, ‖F x‖ ≤ (1 / 2 : ℝ) * gaussianPDFReal 0 1 x := fun x ↦ by
      have h12 := abs_one_sub_two_le_one (cdf_nonneg N₀ x) (cdf_le_one N₀ x)
      change |-(1 / 2 : ℝ) * gaussianPDFReal 0 1 x * (1 - 2 * Φ x)| ≤ _
      rw [abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
      nlinarith [gaussianPDFReal_nonneg 0 1 x]
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact (MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv
      ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).mp hH_int)
      (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hF_bd
        (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hpdf_bot)))
      (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hF_bd
        (by simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hpdf_top)))).trans (sub_self 0)
  exact ⟨hm1, hκ_pos, hm2, hH_int, hcross⟩

private lemma integral_pi_prod_eq {N₀ : Measure ℝ} [IsProbabilityMeasure N₀]
    {A B : ℝ → ℝ} (q r : Fin 2) (hqr : q ≠ r) {C : ℝ} (hB_bd : ∀ x, |B x| ≤ C)
    (hA_int : Integrable A N₀) (hB_cont : Continuous B) :
    Integrable (fun y : Fin 2 → ℝ ↦ A (y q) * B (y r)) (Measure.pi fun _ ↦ N₀) ∧
      ∫ y, A (y q) * B (y r) ∂(Measure.pi fun _ ↦ N₀) = (∫ x, A x ∂N₀) * ∫ x, B x ∂N₀ := by
  have hAq_int : Integrable (fun y : Fin 2 → ℝ ↦ A (y q)) (Measure.pi fun _ ↦ N₀) :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ N₀) q).integrable_comp_of_integrable
      hA_int
  have hint : Integrable (fun y : Fin 2 → ℝ ↦ A (y q) * B (y r)) (Measure.pi fun _ ↦ N₀) :=
    (hAq_int.norm.const_mul C).mono' (hAq_int.aestronglyMeasurable.mul
      (hB_cont.comp (continuous_apply r)).measurable.aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hB_bd (y r)) (abs_nonneg _))
  refine ⟨hint, ?_⟩
  rw [← TauCeti.integral_integral_update_pi (fun _ : Fin 2 ↦ N₀) q hint]
  have h_in : ∀ y : Fin 2 → ℝ, ∫ a, A (Function.update y q a q) * B (Function.update y q a r) ∂N₀ =
      (∫ a, A a ∂N₀) * B (y r) := fun y ↦ by
    simp_rw [Function.update_self, Function.update_of_ne hqr.symm, integral_mul_const]
  simp_rw [h_in, integral_const_mul]
  rw [integral_comp_mp (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ N₀) r) B
    hB_cont.measurable.aestronglyMeasurable]

private lemma fgm_to_indep_integral (h : (Fin 2 → ℝ) → ℝ) :
    (Integrable h (jointMeasure gaussLocPDF 0 fgmHalfCopula) ↔
      Integrable (fun y ↦ fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * h y)
        (jointMeasure gaussLocPDF 0 gaussLocIndepCopula)) ∧
    (∫ y, h y ∂jointMeasure gaussLocPDF 0 fgmHalfCopula =
      ∫ y, fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * h y
        ∂jointMeasure gaussLocPDF 0 gaussLocIndepCopula) := by
  have hfgm_cop := (isHolderLogCopulaDensity_iff.mp
    (mem_boundedHolderCopulaSpace_iff.mp fgmHalfCopula_mem_boundedHolderCopulaSpace).1).1
  have hci_cop := (isHolderLogCopulaDensity_iff.mp
    (mem_boundedHolderCopulaSpace_iff.mp gaussLocIndepCopula_mem_boundedHolderCopulaSpace).1).1
  have heq_pdf : ∀ y, jointPDF gaussLocPDF 0 fgmHalfCopula y =
      jointPDF gaussLocPDF 0 gaussLocIndepCopula y *
        fgmHalfCopula (cdfTransform gaussLocPDF 0 y) := fun y ↦ by
    rw [jointPDF_apply, jointPDF_apply, gaussLocIndepCopula_apply, mul_one]
  refine ⟨?_, ?_⟩
  · rw [jointMeasure_eq_withDensity, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (integrable_jointPDF (isMarginalDensityAt_gaussLocPDF 0) hfgm_cop).aemeasurable
        (ae_nonneg_jointPDF (isMarginalDensityAt_gaussLocPDF 0) hfgm_cop),
      jointMeasure_eq_withDensity, TauCeti.Probability.integrable_withDensity_ofReal_iff
        (integrable_jointPDF (isMarginalDensityAt_gaussLocPDF 0) hci_cop).aemeasurable
        (ae_nonneg_jointPDF (isMarginalDensityAt_gaussLocPDF 0) hci_cop)]
    simp_rw [smul_eq_mul, heq_pdf, mul_assoc]
  · rw [jointMeasure_eq_withDensity, TauCeti.Probability.integral_withDensity_ofReal
        (integrable_jointPDF (isMarginalDensityAt_gaussLocPDF 0) hfgm_cop).aemeasurable
        (ae_nonneg_jointPDF (isMarginalDensityAt_gaussLocPDF 0) hfgm_cop),
      jointMeasure_eq_withDensity, TauCeti.Probability.integral_withDensity_ofReal
        (integrable_jointPDF (isMarginalDensityAt_gaussLocPDF 0) hci_cop).aemeasurable
        (ae_nonneg_jointPDF (isMarginalDensityAt_gaussLocPDF 0) hci_cop)]
    simp_rw [smul_eq_mul, heq_pdf, mul_assoc]

private lemma fgm_psi_sq_integral (v : EuclideanSpace ℝ (Fin 2)) :
    let P_indep := jointMeasure gaussLocPDF 0 gaussLocIndepCopula
    let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
    let ψ : (Fin 2 → ℝ) → ℝ := fun y ↦ ∑ r : Fin 2, v.ofLp r * (Φ (y r) - 1 / 2)
    MemLp ψ 2 P_indep ∧ ∫ y, ψ y ^ 2 ∂P_indep = ‖v‖ ^ 2 / 12 := by
  intro P_indep Φ ψ
  let N₀ := gaussianReal 0 1
  have _ : NullSingletonClass N₀ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ N₀) := inferInstance
  have hP_indep_eq : P_indep = Measure.pi fun _ : Fin 2 ↦ N₀ := jointMeasure_gaussLocPDF_indep 0
  have hΦ_cont : Continuous Φ := MeasureTheory.Measure.continuous_cdf_of_noAtoms N₀
  obtain ⟨h_cdf_mean, _, h_cdf_sq, _, _⟩ := gauss_cdf_moments
  have hnorm_sq : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; simp [sq]
  have hψ_cont : Continuous ψ := by
    rw [show ψ = fun y ↦ v.ofLp 0 * (Φ (y 0) - 1 / 2) + v.ofLp 1 * (Φ (y 1) - 1 / 2) from
      funext fun y ↦ by simp [ψ, Fin.sum_univ_two]]
    exact (continuous_const.mul ((hΦ_cont.comp (continuous_apply 0)).sub continuous_const)).add
      (continuous_const.mul ((hΦ_cont.comp (continuous_apply 1)).sub continuous_const))
  have _ : IsProbabilityMeasure P_indep := hP_indep_eq ▸ inferInstance
  have hψ_memLp : MemLp ψ 2 P_indep :=
    MemLp.of_bound hψ_cont.measurable.aestronglyMeasurable (|v.ofLp 0| + |v.ofLp 1|)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]; dsimp [ψ]; rw [Fin.sum_univ_two]
        have h0 := abs_sub_half_le_one (cdf_nonneg N₀ (y 0)) (cdf_le_one N₀ (y 0))
        have h1 := abs_sub_half_le_one (cdf_nonneg N₀ (y 1)) (cdf_le_one N₀ (y 1))
        have h01 : |v.ofLp 0 * (Φ (y 0) - 1 / 2)| ≤ |v.ofLp 0| := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans_eq (mul_one _)
        have h11 : |v.ofLp 1 * (Φ (y 1) - 1 / 2)| ≤ |v.ofLp 1| := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (mul_one _)
        exact (abs_add_le _ _).trans (add_le_add h01 h11))
  refine ⟨hψ_memLp, ?_⟩
  have hbd_phi : ∀ x : ℝ, |Φ x - 1 / 2| ≤ 1 := fun x ↦
    abs_sub_half_le_one (cdf_nonneg N₀ x) (cdf_le_one N₀ x)
  have h1 : Integrable (fun x : ℝ ↦ (Φ x - 1 / 2) ^ 2) N₀ :=
    (integrable_const (1 : ℝ)).mono' (((hΦ_cont.sub continuous_const).pow 2).measurable
      |>.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hbd_phi x, abs_nonneg (Φ x - 1 / 2), sq_abs (Φ x - 1 / 2)])
  have hdiag : ∀ q : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ (Φ (y q) - 1 / 2) ^ 2) P_indep ∧
      ∫ y, (Φ (y q) - 1 / 2) ^ 2 ∂P_indep = 1 / 12 := fun q ↦ by
    rw [hP_indep_eq]
    exact ⟨(MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ N₀) q
        ).integrable_comp_of_integrable h1,
      (integral_comp_mp (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ N₀) q)
        (fun x ↦ (Φ x - 1 / 2) ^ 2)
        (((hΦ_cont.sub continuous_const).pow 2).measurable.aestronglyMeasurable)).trans h_cdf_sq⟩
  have hcross := integral_pi_prod_eq (N₀ := N₀) (A := fun x ↦ Φ x - 1 / 2)
    (B := fun x ↦ Φ x - 1 / 2) 0 1 (by decide : (0 : Fin 2) ≠ 1) (C := 1) hbd_phi
    ((integrable_const (1 : ℝ)).mono'
      (hΦ_cont.sub continuous_const).measurable.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hbd_phi x))
    (hΦ_cont.sub continuous_const)
  have hcross' : Integrable (fun y : Fin 2 → ℝ ↦ (Φ (y 0) - 1 / 2) * (Φ (y 1) - 1 / 2)) P_indep ∧
      ∫ y, (Φ (y 0) - 1 / 2) * (Φ (y 1) - 1 / 2) ∂P_indep = 0 := by
    rw [hP_indep_eq]; refine ⟨hcross.1, by rw [hcross.2, h_cdf_mean, zero_mul]⟩
  have hi0 : Integrable (fun y : Fin 2 → ℝ ↦ v.ofLp 0 ^ 2 * (Φ (y 0) - 1 / 2) ^ 2) P_indep :=
    (hdiag 0).1.const_mul _
  have hi1 : Integrable (fun y : Fin 2 → ℝ ↦ v.ofLp 1 ^ 2 * (Φ (y 1) - 1 / 2) ^ 2) P_indep :=
    (hdiag 1).1.const_mul _
  have hi0_1 : Integrable (fun y : Fin 2 → ℝ ↦
      v.ofLp 0 ^ 2 * (Φ (y 0) - 1 / 2) ^ 2 + v.ofLp 1 ^ 2 * (Φ (y 1) - 1 / 2) ^ 2) P_indep :=
    hi0.add hi1
  have hi01 : Integrable (fun y : Fin 2 → ℝ ↦
      2 * v.ofLp 0 * v.ofLp 1 * ((Φ (y 0) - 1 / 2) * (Φ (y 1) - 1 / 2))) P_indep :=
    hcross'.1.const_mul _
  have heq : (fun y ↦ ψ y ^ 2) = fun y ↦ (v.ofLp 0 ^ 2 * (Φ (y 0) - 1 / 2) ^ 2 +
      v.ofLp 1 ^ 2 * (Φ (y 1) - 1 / 2) ^ 2) +
      (2 * v.ofLp 0 * v.ofLp 1) * ((Φ (y 0) - 1 / 2) * (Φ (y 1) - 1 / 2)) := by
    ext y; dsimp [ψ]; rw [Fin.sum_univ_two]; ring
  rw [heq, integral_add hi0_1 hi01, integral_add hi0 hi1,
    integral_const_mul, integral_const_mul, integral_const_mul, (hdiag 0).2, (hdiag 1).2,
    hcross'.2, hnorm_sq]; ring

private lemma fgm_pair_cross_integral (q r : Fin 2) :
    let N₀ := gaussianReal 0 1; let Φ : ℝ → ℝ := cdf N₀
    let P_indep := jointMeasure gaussLocPDF 0 gaussLocIndepCopula
    let H : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (1 - 2 * Φ x) * x + gaussianPDFReal 0 1 x
    let c₀_κ := ∫ x, x * (Φ x - 1 / 2) ∂N₀
    Integrable (fun y : Fin 2 → ℝ ↦
      (y q + (1 - 2 * Φ (y (if q = 0 then 1 else 0))) * H (y q)) * (Φ (y r) - 1 / 2)) P_indep ∧
      ∫ y, (y q + (1 - 2 * Φ (y (if q = 0 then 1 else 0))) * H (y q)) * (Φ (y r) - 1 / 2)
        ∂P_indep = if q = r then c₀_κ else 0 := by
  intro N₀ Φ P_indep H c₀_κ
  have _ : NullSingletonClass N₀ := ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
  have hP_indep_eq : P_indep = Measure.pi fun _ : Fin 2 ↦ N₀ := jointMeasure_gaussLocPDF_indep 0
  have hΦ_cont : Continuous Φ := MeasureTheory.Measure.continuous_cdf_of_noAtoms N₀
  obtain ⟨h_cdf_mean, _, _, hH_int, h_cross_zero⟩ := gauss_cdf_moments
  have hbd_12 : ∀ x : ℝ, |1 - 2 * Φ x| ≤ 1 := fun x ↦
    abs_one_sub_two_le_one (cdf_nonneg N₀ x) (cdf_le_one N₀ x)
  have hbd_phi : ∀ x : ℝ, |Φ x - 1 / 2| ≤ 1 := fun x ↦
    abs_sub_half_le_one (cdf_nonneg N₀ x) (cdf_le_one N₀ x)
  have hHΦ_int : Integrable (fun x : ℝ ↦ H x * (Φ x - 1 / 2)) N₀ :=
    hH_int.norm.mono' (hH_int.aestronglyMeasurable.mul
      (hΦ_cont.sub continuous_const).measurable.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hbd_phi x) (abs_nonneg (H x))).trans_eq (mul_one _))
  have hid_int : Integrable (fun x : ℝ ↦ x) N₀ :=
    (ProbabilityTheory.memLp_id_gaussianReal 1 (μ := 0) (v := 1)).integrable le_rfl
  have h12_zero : ∫ x : ℝ, (1 - 2 * Φ x) ∂N₀ = 0 := by
    rw [show (fun x ↦ 1 - 2 * Φ x) = fun x ↦ (-2 : ℝ) * (Φ x - 1 / 2) from funext fun _ ↦ by
      ring, integral_const_mul, h_cdf_mean, mul_zero]
  rcases eq_or_ne q r with rfl | hqr
  · let q' : Fin 2 := if q = 0 then 1 else 0
    have h1 : Integrable (fun y : Fin 2 → ℝ ↦ y q * (Φ (y q) - 1 / 2)) P_indep ∧
        ∫ y, y q * (Φ (y q) - 1 / 2) ∂P_indep = c₀_κ := by
      have hi : Integrable (fun x : ℝ ↦ x * (Φ x - 1 / 2)) N₀ :=
        hid_int.norm.mono' (continuous_id.mul (hΦ_cont.sub continuous_const)
          ).measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left (hbd_phi x) (abs_nonneg x)).trans_eq (mul_one _))
      rw [hP_indep_eq]
      exact ⟨(MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ N₀) q
          ).integrable_comp_of_integrable hi,
        integral_comp_mp (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ N₀) q)
          (fun x ↦ x * (Φ x - 1 / 2)) (continuous_id.mul (hΦ_cont.sub continuous_const)
          ).measurable.aestronglyMeasurable⟩
    have h2 := integral_pi_prod_eq q q' (by fin_cases q <;> decide) (C := 1) hbd_12 hHΦ_int
      (continuous_const.sub (continuous_const.mul hΦ_cont))
    rw [← hP_indep_eq] at h2
    have heq_f : (fun y : Fin 2 → ℝ ↦
        (y q + (1 - 2 * Φ (y (if q = 0 then 1 else 0))) * H (y q)) * (Φ (y q) - 1 / 2)) =
        fun y ↦ y q * (Φ (y q) - 1 / 2) + (H (y q) * (Φ (y q) - 1 / 2)) *
          (1 - 2 * Φ (y q')) := funext fun y ↦ by dsimp [q']; ring
    rw [heq_f]; simp only [ite_true]
    exact ⟨h1.1.add h2.1, by
      rw [integral_add h1.1 h2.1, h1.2, h2.2, h12_zero, mul_zero, add_zero]⟩
  · have hq'_eq : (if q = 0 then (1 : Fin 2) else 0) = r := by
      fin_cases q <;> fin_cases r <;> simp_all
    let g2 : ℝ → ℝ := fun x ↦ (1 - 2 * Φ x) * (Φ x - 1 / 2)
    have h1 := integral_pi_prod_eq q r hqr (C := 1) hbd_phi hid_int
      (hΦ_cont.sub continuous_const)
    have h2 := integral_pi_prod_eq q r hqr (A := H) (B := g2) (C := 1) (fun x ↦ by
      dsimp [g2]; rw [abs_mul]
      nlinarith [hbd_12 x, hbd_phi x, abs_nonneg (1 - 2 * Φ x),
        abs_nonneg (Φ x - 1 / 2)])
      hH_int ((continuous_const.sub (continuous_const.mul hΦ_cont)).mul
        (hΦ_cont.sub continuous_const))
    rw [← hP_indep_eq] at h1 h2
    have heq_f : (fun y : Fin 2 → ℝ ↦
        (y q + (1 - 2 * Φ (y (if q = 0 then 1 else 0))) * H (y q)) * (Φ (y r) - 1 / 2)) =
        fun y ↦ y q * (Φ (y r) - 1 / 2) + H (y q) * g2 (y r) := funext fun y ↦ by
      rw [hq'_eq]; dsimp [g2]; ring
    have hzero_x : ∫ x : ℝ, x ∂N₀ = 0 := ProbabilityTheory.integral_id_gaussianReal
    rw [heq_f, ite_eq_right_iff.mpr fun h ↦ absurd h hqr]
    exact ⟨h1.1.add h2.1, by
      rw [integral_add h1.1 h2.1, h1.2, h2.2, hzero_x, h_cross_zero, zero_mul, zero_mul,
        add_zero]⟩

private lemma fgm_T_inner_psi (v : EuclideanSpace ℝ (Fin 2)) (g : (Fin 2 → ℝ) → ℝ)
    (hg : IsCopulaTangentDensity 2 g)
    (hm_g : MemLp (copulaScoreFun gaussLocPDF 0 fgmHalfCopula g) 2
      (jointMeasure gaussLocPDF 0 fgmHalfCopula)) :
    let P₀ := jointMeasure gaussLocPDF 0 fgmHalfCopula
    let P_indep := jointMeasure gaussLocPDF 0 gaussLocIndepCopula
    let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
    let ψ : (Fin 2 → ℝ) → ℝ := fun y ↦ ∑ r : Fin 2, v.ofLp r * (Φ (y r) - 1 / 2)
    let S_v : (Fin 2 → ℝ) → ℝ := fun y ↦
      (∑ q : Fin 2, v.ofLp q * componentScoreFun gaussLocPDF 0 fgmHalfCopula q y) +
        copulaScoreFun gaussLocPDF 0 fgmHalfCopula g y
    let T_v : (Fin 2 → ℝ) → ℝ := fun y ↦ fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * S_v y
    let c₀_κ := ∫ x, x * (Φ x - 1 / 2) ∂gaussianReal 0 1
    AEStronglyMeasurable T_v P_indep ∧ Integrable (fun y ↦ T_v y ^ 2) P_indep ∧
      ∫ y, T_v y ^ 2 ∂P_indep ≤ (3 / 2 : ℝ) * ∫ y, S_v y ^ 2 ∂P₀ ∧
      ∫ y, T_v y * ψ y ∂P_indep = c₀_κ * ‖v‖ ^ 2 := by
  intro P₀ P_indep Φ ψ S_v T_v c₀_κ
  let N₀ := gaussianReal 0 1
  let H : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (1 - 2 * Φ x) * x + gaussianPDFReal 0 1 x
  have hnorm_sq : ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]; simp [sq]
  have hS_memLp : MemLp S_v 2 P₀ := by
    have hsum : MemLp (fun y ↦ ∑ q : Fin 2,
        v.ofLp q * componentScoreFun gaussLocPDF 0 fgmHalfCopula q y) 2 P₀ := by
      simp_rw [Fin.sum_univ_two]
      exact ((gaussLoc_fgm_memLp 0).const_mul _).add ((gaussLoc_fgm_memLp 1).const_mul _)
    exact hsum.add hm_g
  have hfgm_bd : ∀ y, 1 / 2 ≤ fgmHalfCopula (cdfTransform gaussLocPDF 0 y) ∧
      fgmHalfCopula (cdfTransform gaussLocPDF 0 y) ≤ 3 / 2 := fun y ↦
    fgmHalfCopula_bounds (copulaOpenCube_subset_copulaUnitCube _
      (cdfTransform_gaussLocPDF_mem_openCube 0 y))
  have hT_meas : AEStronglyMeasurable T_v P_indep := by
    have hfc : Continuous fgmHalfCopula := by
      rw [fgmHalfCopula_def]
      exact MultivariateCopulaDensity.continuous_fgm (d := 2) (1 / 2) ⟨by norm_num, by norm_num⟩
    exact ((hfc.measurable.comp (measurable_cdfTransform gaussLocPDF 0)).aestronglyMeasurable).mul
      (hS_memLp.aestronglyMeasurable.mono_ac
        ((jointMeasure_absolutelyContinuous_volume _ _ _).trans
        (volume_ac_jointMeasure_of_mem fgmHalfCopula_mem_boundedHolderCopulaSpace 0)))
  have hT_sq_bd : ∀ y, T_v y ^ 2 ≤ (3 / 2 : ℝ) * (fgmHalfCopula (cdfTransform gaussLocPDF 0 y) *
      S_v y ^ 2) := fun y ↦ by
    have hsq : T_v y ^ 2 = fgmHalfCopula (cdfTransform gaussLocPDF 0 y) *
        (fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * S_v y ^ 2) := by dsimp [T_v]; ring
    rw [hsq]; exact mul_le_mul_of_nonneg_right (hfgm_bd y).2
      (mul_nonneg (by linarith [(hfgm_bd y).1]) (sq_nonneg _))
  have hT_sq_int : Integrable (fun y ↦ T_v y ^ 2) P_indep :=
    (((fgm_to_indep_integral (fun y ↦ S_v y ^ 2)).1.mp hS_memLp.integrable_sq).const_mul _).mono'
      (hT_meas.pow 2) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hT_sq_bd y)
  have hT_sq_le : ∫ y, T_v y ^ 2 ∂P_indep ≤ (3 / 2 : ℝ) * ∫ y, S_v y ^ 2 ∂P₀ := by
    calc ∫ y, T_v y ^ 2 ∂P_indep
        ≤ ∫ y, (3 / 2 : ℝ) * (fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * S_v y ^ 2)
            ∂P_indep := integral_mono hT_sq_int (((fgm_to_indep_integral (fun y ↦ S_v y ^ 2)).1.mp
              hS_memLp.integrable_sq).const_mul _) hT_sq_bd
      _ = (3 / 2 : ℝ) * ∫ y, S_v y ^ 2 ∂P₀ := by
          rw [integral_const_mul, ← (fgm_to_indep_integral (fun y ↦ S_v y ^ 2)).2]
  have hg_term : ∀ r : Fin 2, Integrable (fun u : Fin 2 → ℝ ↦ g u * (u r - 1 / 2))
      (unitCubeMeasure (Fin 2)) := fun r ↦ (isCopulaTangentDensity_iff.mp hg).1.norm.mono'
    ((isCopulaTangentDensity_iff.mp hg).1.aestronglyMeasurable.mul
      ((continuous_apply r).sub continuous_const).measurable.aestronglyMeasurable) (by
      filter_upwards [ae_mem_copulaUnitCube (Fin 2)] with u hu
      have hr := mem_copulaUnitCube_iff.mp hu r
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (abs_sub_half_le_one hr.1 hr.2)
        (abs_nonneg (g u))).trans_eq (mul_one _))
  have hg_u_int : Integrable (fun u : Fin 2 → ℝ ↦
      g u * ∑ r : Fin 2, v.ofLp r * (u r - 1 / 2)) (unitCubeMeasure (Fin 2)) := by
    simp_rw [Fin.sum_univ_two, mul_add, ← mul_assoc, mul_comm (g _) (v.ofLp _), mul_assoc]
    exact ((hg_term 0).const_mul _).add ((hg_term 1).const_mul _)
  have hg_comp_eq : (fun y ↦ g (cdfTransform gaussLocPDF 0 y) * ψ y) =
      fun y ↦ (fun u ↦ g u * ∑ r : Fin 2, v.ofLp r * (u r - 1 / 2))
        (cdfTransform gaussLocPDF 0 y) := funext fun y ↦ by
    dsimp [ψ]; congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
      rw [cdfTransform_apply, marginalCDF_gaussLocPDF, PiLp.zero_apply, sub_zero]
  have hg_psi_int : Integrable (fun y ↦ g (cdfTransform gaussLocPDF 0 y) * ψ y) P_indep := by
    rw [hg_comp_eq]
    exact (integrable_map_measure ((map_cdfTransform_gaussLoc_indep 0).symm ▸
      hg_u_int.aestronglyMeasurable) (measurable_cdfTransform gaussLocPDF 0).aemeasurable).mp
      (by rwa [map_cdfTransform_gaussLoc_indep 0])
  have hg_psi_zero : ∫ y, g (cdfTransform gaussLocPDF 0 y) * ψ y ∂P_indep = 0 := by
    rw [hg_comp_eq, integral_comp_mp ⟨measurable_cdfTransform gaussLocPDF 0,
      map_cdfTransform_gaussLoc_indep 0⟩ _ hg_u_int.aestronglyMeasurable]
    simp_rw [Fin.sum_univ_two, mul_add, ← mul_assoc, mul_comm (g _) (v.ofLp _), mul_assoc]
    rw [integral_add ((hg_term 0).const_mul _) ((hg_term 1).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_copulaTangent_mul_coord hg 0 (φ := fun x ↦ x - 1 / 2) (hg_term 0),
      integral_copulaTangent_mul_coord hg 1 (φ := fun x ↦ x - 1 / 2) (hg_term 1),
      mul_zero, mul_zero, add_zero]
  have hT_eq : ∀ y, T_v y = (∑ q : Fin 2, v.ofLp q * (y q +
      (1 - 2 * Φ (y (if q = 0 then 1 else 0))) * H (y q))) +
      g (cdfTransform gaussLocPDF 0 y) := fun y ↦ by
    have hne : fgmHalfCopula (cdfTransform gaussLocPDF 0 y) ≠ 0 := by linarith [(hfgm_bd y).1]
    dsimp [T_v, S_v]; rw [mul_add, Finset.mul_sum, copulaScoreFun_apply, mul_inv_cancel_left₀ hne]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [componentScoreFun_gaussLoc_fgm]
    have hpdf : gaussLocPDF q 0 (y q) = gaussianPDFReal 0 1 (y q) := by
      simp [gaussLocPDF_apply, PiLp.zero_apply]
    have hfgm_val : fgmHalfCopula (cdfTransform gaussLocPDF 0 y) =
        1 + 1 / 2 * ((1 - 2 * Φ (y 0)) * (1 - 2 * Φ (y 1))) := by
      rw [fgmHalfCopula_apply, cdfTransform_apply, marginalCDF_gaussLocPDF,
        cdfTransform_apply, marginalCDF_gaussLocPDF, PiLp.zero_apply, sub_zero]
      dsimp [Φ, N₀]; simp
    have hq_alg : ∀ c_val a b x_val g_val : ℝ, c_val = 1 + 1 / 2 * (a * b) → c_val ≠ 0 →
        c_val * (x_val + c_val⁻¹ * a * g_val) = x_val + a * (1 / 2 * b * x_val + g_val) := by
      intro c_val a b x_val g_val hc hc_ne
      rw [mul_add, show c_val * (c_val⁻¹ * a * g_val) = (c_val * c_val⁻¹) * (a * g_val) by ring,
        mul_inv_cancel₀ hc_ne, one_mul, hc]; ring
    rw [hpdf]
    fin_cases q
    · have h0 := hq_alg (fgmHalfCopula (cdfTransform gaussLocPDF 0 y))
          (1 - 2 * Φ (y 1)) (1 - 2 * Φ (y 0)) (y 0) (gaussianPDFReal 0 1 (y 0))
          (by rw [hfgm_val]; ring) hne
      calc fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * (v.ofLp 0 * (y 0 +
              (fgmHalfCopula (cdfTransform gaussLocPDF 0 y))⁻¹ *
                (1 - 2 * Φ (y 1)) * gaussianPDFReal 0 1 (y 0)))
          = v.ofLp 0 * (fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * (y 0 +
              (fgmHalfCopula (cdfTransform gaussLocPDF 0 y))⁻¹ *
                (1 - 2 * Φ (y 1)) * gaussianPDFReal 0 1 (y 0))) := by ring
        _ = v.ofLp 0 * (y 0 + (1 - 2 * Φ (y 1)) * H (y 0)) := by rw [h0]
    · have h1 := hq_alg (fgmHalfCopula (cdfTransform gaussLocPDF 0 y))
          (1 - 2 * Φ (y 0)) (1 - 2 * Φ (y 1)) (y 1) (gaussianPDFReal 0 1 (y 1))
          hfgm_val hne
      calc fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * (v.ofLp 1 * (y 1 +
              (fgmHalfCopula (cdfTransform gaussLocPDF 0 y))⁻¹ *
                (1 - 2 * Φ (y 0)) * gaussianPDFReal 0 1 (y 1)))
          = v.ofLp 1 * (fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * (y 1 +
              (fgmHalfCopula (cdfTransform gaussLocPDF 0 y))⁻¹ *
                (1 - 2 * Φ (y 0)) * gaussianPDFReal 0 1 (y 1))) := by ring
        _ = v.ofLp 1 * (y 1 + (1 - 2 * Φ (y 0)) * H (y 1)) := by rw [h1]
  let F_qr : Fin 2 → Fin 2 → (Fin 2 → ℝ) → ℝ := fun q r y ↦
    (v.ofLp q * v.ofLp r) *
      ((y q + (1 - 2 * Φ (y (if q = 0 then 1 else 0))) * H (y q)) * (Φ (y r) - 1 / 2))
  have heq_prod : (fun y ↦ T_v y * ψ y) = fun y ↦
      (((F_qr 0 0 y + F_qr 0 1 y) + (F_qr 1 0 y + F_qr 1 1 y)) +
        g (cdfTransform gaussLocPDF 0 y) * ψ y) := funext fun y ↦ by
    rw [hT_eq y, add_mul]; congr 1
    dsimp [ψ, F_qr]; rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change (v.ofLp 0 * (y 0 + (1 - 2 * Φ (y 1)) * H (y 0)) +
        v.ofLp 1 * (y 1 + (1 - 2 * Φ (y 0)) * H (y 1))) *
        (v.ofLp 0 * (Φ (y 0) - 1 / 2) + v.ofLp 1 * (Φ (y 1) - 1 / 2)) =
        v.ofLp 0 * v.ofLp 0 * ((y 0 + (1 - 2 * Φ (y 1)) * H (y 0)) * (Φ (y 0) - 1 / 2)) +
        v.ofLp 0 * v.ofLp 1 * ((y 0 + (1 - 2 * Φ (y 1)) * H (y 0)) * (Φ (y 1) - 1 / 2)) +
        (v.ofLp 1 * v.ofLp 0 * ((y 1 + (1 - 2 * Φ (y 0)) * H (y 1)) * (Φ (y 0) - 1 / 2)) +
        v.ofLp 1 * v.ofLp 1 * ((y 1 + (1 - 2 * Φ (y 0)) * H (y 1)) * (Φ (y 1) - 1 / 2)))
    ring
  have hFi : ∀ q r, Integrable (F_qr q r) P_indep :=
    fun q r ↦ (fgm_pair_cross_integral q r).1.const_mul _
  have hFi0 : Integrable (fun y ↦ F_qr 0 0 y + F_qr 0 1 y) P_indep := (hFi 0 0).add (hFi 0 1)
  have hFi1 : Integrable (fun y ↦ F_qr 1 0 y + F_qr 1 1 y) P_indep := (hFi 1 0).add (hFi 1 1)
  have hFi01 : Integrable (fun y ↦ (F_qr 0 0 y + F_qr 0 1 y) + (F_qr 1 0 y + F_qr 1 1 y))
      P_indep := hFi0.add hFi1
  have hFv : ∀ q r, ∫ y, F_qr q r y ∂P_indep =
      (v.ofLp q * v.ofLp r) * (if q = r then c₀_κ else 0) := fun q r ↦ by
    rw [integral_const_mul, (fgm_pair_cross_integral q r).2]
  refine ⟨hT_meas, hT_sq_int, hT_sq_le, ?_⟩
  rw [heq_prod, integral_add hFi01 hg_psi_int, hg_psi_zero, add_zero, integral_add hFi0 hFi1,
    integral_add (hFi 0 0) (hFi 0 1), integral_add (hFi 1 0) (hFi 1 1),
    hFv 0 0, hFv 0 1, hFv 1 0, hFv 1 1]
  simp [hnorm_sq]; ring

private lemma fgm_tan_variance_lower_bound (v : EuclideanSpace ℝ (Fin 2)) (hv_ne : v ≠ 0)
    (g : (Fin 2 → ℝ) → ℝ) (hg : IsCopulaTangentDensity 2 g)
    (hm_g : MemLp (copulaScoreFun gaussLocPDF 0 fgmHalfCopula g) 2
      (jointMeasure gaussLocPDF 0 fgmHalfCopula)) :
    let P₀ := jointMeasure gaussLocPDF 0 fgmHalfCopula
    let c₀_κ := ∫ x, x * (cdf (gaussianReal 0 1) x - 1 / 2) ∂gaussianReal 0 1
    8 * c₀_κ ^ 2 * ‖v‖ ^ 2 ≤ ∫ y, ((∑ q : Fin 2,
        v.ofLp q * componentScoreFun gaussLocPDF 0 fgmHalfCopula q y) +
      copulaScoreFun gaussLocPDF 0 fgmHalfCopula g y) ^ 2 ∂P₀ := by
  intro P₀ c₀_κ
  let P_indep := jointMeasure gaussLocPDF 0 gaussLocIndepCopula
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  let ψ : (Fin 2 → ℝ) → ℝ := fun y ↦ ∑ r : Fin 2, v.ofLp r * (Φ (y r) - 1 / 2)
  let S_v : (Fin 2 → ℝ) → ℝ := fun y ↦
    (∑ q : Fin 2, v.ofLp q * componentScoreFun gaussLocPDF 0 fgmHalfCopula q y) +
      copulaScoreFun gaussLocPDF 0 fgmHalfCopula g y
  let T_v : (Fin 2 → ℝ) → ℝ := fun y ↦ fgmHalfCopula (cdfTransform gaussLocPDF 0 y) * S_v y
  obtain ⟨hψ_memLp, hψ_sq_val⟩ := fgm_psi_sq_integral v
  obtain ⟨hT_meas, hT_sq_int, hT_sq_le, hT_inner⟩ := fgm_T_inner_psi v g hg hm_g
  have hT_memLp : MemLp T_v 2 P_indep := (memLp_two_iff_integrable_sq hT_meas).mpr hT_sq_int
  have hcs : (c₀_κ * ‖v‖ ^ 2) ^ 2 ≤ (∫ y, T_v y ^ 2 ∂P_indep) * (‖v‖ ^ 2 / 12) := by
    let B : ℝ := ‖v‖ ^ 2 / 12; let C : ℝ := c₀_κ * ‖v‖ ^ 2
    have hB_pos : 0 < B := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv_ne)) (by norm_num)
    have hquad : (0 : ℝ) ≤ ∫ y, (B * T_v y - C * ψ y) ^ 2 ∂P_indep :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hi_sq : Integrable (fun y ↦ B ^ 2 * T_v y ^ 2) P_indep := hT_sq_int.const_mul _
    have hi_cr : Integrable (fun y ↦ 2 * B * C * (T_v y * ψ y)) P_indep :=
      (integrable_mul_of_memLp_two hT_memLp hψ_memLp).const_mul _
    have hi_sub : Integrable (fun y ↦ B ^ 2 * T_v y ^ 2 - 2 * B * C * (T_v y * ψ y)) P_indep :=
      hi_sq.sub hi_cr
    have hi_ps : Integrable (fun y ↦ C ^ 2 * ψ y ^ 2) P_indep :=
      hψ_memLp.integrable_sq.const_mul _
    have he : (fun y ↦ (B * T_v y - C * ψ y) ^ 2) = fun y ↦
        (B ^ 2 * T_v y ^ 2 - 2 * B * C * (T_v y * ψ y)) + C ^ 2 * ψ y ^ 2 :=
      funext fun _ ↦ by ring
    rw [he, integral_add hi_sub hi_ps, integral_sub hi_sq hi_cr,
      integral_const_mul, integral_const_mul, integral_const_mul, hT_inner, hψ_sq_val] at hquad
    change 0 ≤ B ^ 2 * ∫ y, T_v y ^ 2 ∂P_indep - 2 * B * C * C + C ^ 2 * B at hquad
    have hBA : C ^ 2 ≤ (∫ y, T_v y ^ 2 ∂P_indep) * B := by
      nlinarith [mul_le_mul_of_nonneg_left (show 0 ≤ B * (∫ y, T_v y ^ 2 ∂P_indep) - C ^ 2 by
        nlinarith) hB_pos.le]
    exact hBA
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
  have h1 : (c₀_κ * ‖v‖ ^ 2) ^ 2 / (‖v‖ ^ 2 / 12) ≤ ∫ y, T_v y ^ 2 ∂P_indep :=
    (div_le_iff₀ (by positivity)).mpr hcs
  have h2 : 8 * c₀_κ ^ 2 * ‖v‖ ^ 2 ≤ (2 / 3 : ℝ) * ((c₀_κ * ‖v‖ ^ 2) ^ 2 / (‖v‖ ^ 2 / 12)) := by
    field_simp [hv_sq.ne']; linarith
  linarith

/-- Assumption A3 holds on the dependent FGM (`θ = 1 / 2`) Gaussian location witness:
`efficientFisherInfo` is strictly positive definite. -/
theorem gaussLoc_fgm_assumptionA3 :
    AssumptionA3 gaussLocPDF 0 fgmHalfCopula gaussLoc_fgm_memLp := by
  let P₀ := jointMeasure gaussLocPDF 0 fgmHalfCopula
  have hfgm_cop := (isHolderLogCopulaDensity_iff.mp
    (mem_boundedHolderCopulaSpace_iff.mp fgmHalfCopula_mem_boundedHolderCopulaSpace).1).1
  have _ : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_jointMeasure (isMarginalDensityAt_gaussLocPDF 0) hfgm_cop
  obtain ⟨_, h_κ_pos, _, _, _⟩ := gauss_cdf_moments
  let c₀_κ := ∫ x, x * (cdf (gaussianReal 0 1) x - 1 / 2) ∂gaussianReal 0 1
  rw [assumptionA3_iff_efficientFisherInfo_posDef]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isSymm_efficientFisherInfo _ _ _ _, fun x hx ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun h ↦ hx (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp) h)
  let lb : ℝ := 8 * c₀_κ ^ 2 * ‖v‖ ^ 2
  have hlb_pos : 0 < lb := by have : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne; positivity
  let F : Lp ℝ 2 P₀ → ℝ := fun ξ ↦
    ‖(∑ q : Fin 2, v.ofLp q • targetScoreLp gaussLocPDF 0 fgmHalfCopula gaussLoc_fgm_memLp q) +
      ξ‖ ^ 2
  have hF_sub : ∀ ξ ∈ (copulaTangentSubmodule gaussLocPDF 0 fgmHalfCopula : Set (Lp ℝ 2 P₀)),
      ξ ∈ {ξ | lb ≤ F ξ} := by
    rintro ξ hξ; obtain ⟨g, hg, hm, rfl⟩ := mem_copulaTangentSubmodule_iff.mp hξ
    have hF_eq : F (hm.toLp (copulaScoreFun gaussLocPDF 0 fgmHalfCopula g)) =
        ∫ y, ((∑ q : Fin 2, v.ofLp q * componentScoreFun gaussLocPDF 0 fgmHalfCopula q y) +
          copulaScoreFun gaussLocPDF 0 fgmHalfCopula g y) ^ 2 ∂P₀ := by
      dsimp only [F]; rw [← combinedScoreLp_apply, ← fisherNorm_apply, fisherNorm_sq_eq]
      refine integral_congr_ae ?_
      filter_upwards [combinedScoreLp_ae_eq_directionalScoreFun gaussLoc_fgm_memLp v hm] with y hy
      rw [hy, directionalScoreFun_apply, parametricScoreFun_eq_sum_componentScoreFun]
    rw [Set.mem_ofPred_eq, hF_eq]; exact fgm_tan_variance_lower_bound v hv_ne g hg hm
  let ξ₀ : Lp ℝ 2 P₀ := - ∑ q : Fin 2, v.ofLp q •
    (copulaNuisanceSpace gaussLocPDF 0 fgmHalfCopula).starProjection
      (targetScoreLp gaussLocPDF 0 fgmHalfCopula gaussLoc_fgm_memLp q)
  have hξ₀_mem : ξ₀ ∈ copulaNuisanceSpace gaussLocPDF 0 fgmHalfCopula :=
    (copulaNuisanceSpace gaussLocPDF 0 fgmHalfCopula).neg_mem
      (Submodule.sum_mem _ fun _ _ ↦
        Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
  have hξ₀_cl : ξ₀ ∈
      closure (copulaTangentSubmodule gaussLocPDF 0 fgmHalfCopula : Set (Lp ℝ 2 P₀)) := by
    rw [← Submodule.topologicalClosure_coe, ← copulaNuisanceSpace_def]; exact hξ₀_mem
  have hlb_le := closure_minimal hF_sub (isClosed_le continuous_const
    (((continuous_const.add continuous_id).norm).pow 2)) hξ₀_cl
  have hF_ξ₀ : F ξ₀ = ⟪v, (efficientFisherInfo gaussLocPDF 0 fgmHalfCopula
      gaussLoc_fgm_memLp).toEuclideanLin v⟫_ℝ := by
    dsimp only [F]
    rw [← combinedScoreLp_apply, ← fisherNorm_apply,
      fisherNorm_combinedScoreLp_sq gaussLoc_fgm_memLp v hξ₀_mem]
    simp [ξ₀]
  have hquad_pos : 0 < ⟪v, (efficientFisherInfo gaussLocPDF 0 fgmHalfCopula
      gaussLoc_fgm_memLp).toEuclideanLin v⟫_ℝ := hlb_pos.trans_le (hF_ξ₀ ▸ hlb_le)
  rwa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm,
    WithLp.toLp_ofLp, star_trivial] at hquad_pos

/-- Every diagonal entry of `efficientFisherInfo` on the FGM (`θ = 1 / 2`) witness is positive. -/
theorem efficientFisherInfo_fgm_diag_pos (q : Fin 2) :
    0 < efficientFisherInfo gaussLocPDF 0 fgmHalfCopula gaussLoc_fgm_memLp q q := by
  have hne : (Pi.single q (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := Function.ne_iff.mpr ⟨q, by simp⟩
  simpa using (assumptionA3_iff_efficientFisherInfo_posDef.mp gaussLoc_fgm_assumptionA3
    ).dotProduct_mulVec_pos hne

/-- Joint satisfiability of Assumptions A1–A3 on the dependent FGM (`θ = 1 / 2`) witness. -/
theorem gaussLoc_fgm_satisfies_A1_to_A3 :
    AssumptionA1 gaussLocPDF gaussLocParamBall (boundedHolderCopulaSpace 2 1) 0 fgmHalfCopula ∧
      AssumptionA2 gaussLocPDF gaussLocParamBall 1 0 fgmHalfCopula ∧
      AssumptionA3 gaussLocPDF 0 fgmHalfCopula gaussLoc_fgm_memLp :=
  ⟨gaussLoc_fgm_assumptionA1, gaussLoc_fgm_assumptionA2, gaussLoc_fgm_assumptionA3⟩

end FgmWitness

end Papers.arxiv_2401_17334

end
