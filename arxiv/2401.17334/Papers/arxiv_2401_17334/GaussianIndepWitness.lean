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

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.Quantile

/-!
# Joint Assumptions A1–A4 Witness (Gaussian Location + Independence)

Constructs a concrete intended-domain witness satisfying `AssumptionA1 ∧ AssumptionA2 ∧
AssumptionA3 ∧ AssumptionA4` jointly under standard Lean axioms (`m = 2, p = 2`, unit-variance
Gaussian location marginals `gaussLocPDF`, independence copula `gaussLocIndepCopula`, compact
ball `gaussLocParamBall`, sample mean `gaussLocSampleMean`), showing that Theorem 1 and Theorem 2
are non-vacuous and that `efficientFisherInfo = 1`.

## Main declarations

* `Papers.«arxiv-2401.17334».componentScoreFun_gaussLoc_indep`,
  `Papers.«arxiv-2401.17334».gaussLoc_indep_memLp`,
  `Papers.«arxiv-2401.17334».efficientScoreVec_gaussLoc_indep`,
  `Papers.«arxiv-2401.17334».efficientFisherInfo_gaussLoc_indep`,
  `Papers.«arxiv-2401.17334».rieszScoreRep_gaussLoc_indep`: explicit scores, orthogonal
  projection onto `copulaNuisanceSpace`, `efficientFisherInfo = 1`, and Riesz representer.
* `Papers.«arxiv-2401.17334».gaussLoc_indep_assumptionA1`,
  `Papers.«arxiv-2401.17334».gaussLoc_indep_assumptionA2`,
  `Papers.«arxiv-2401.17334».gaussLoc_indep_assumptionA3`,
  `Papers.«arxiv-2401.17334».gaussLoc_indep_assumptionA4`,
  `Papers.«arxiv-2401.17334».gaussLoc_indep_satisfies_A1_to_A4`: joint satisfaction of
  Assumptions A1–A4 on i.i.d. product spaces.

## Source correspondence

* Verifies joint satisfiability of Assumptions A1–A4 (`sieve_v2.tex`, `arXiv:2401.17334v1`,
  Section 2.2, lines 319–335, 434–435, 481–486).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_17334

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

section IndepWitness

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

/-- Component score under `gaussLocIndepCopula` at `β₀ = 0` equals `y q`. -/
theorem componentScoreFun_gaussLoc_indep (q : Fin 2) (y : Fin 2 → ℝ) :
    componentScoreFun gaussLocPDF 0 gaussLocIndepCopula q y = y q := by
  rw [gaussLocIndepCopula_def, componentScoreFun_indep]
  have hterm : ∀ j : Fin 2, fderiv ℝ (fun b ↦ Real.log (gaussLocPDF j b (y j))) 0
      (EuclideanSpace.single q 1) = if j = q then y j else 0 := fun j ↦ by
    rw [(hasFDerivAt_log_gaussLocPDF j 0 (y j)).fderiv]
    change (y j - 0) * (EuclideanSpace.single q (1 : ℝ)).ofLp j = _
    rw [PiLp.single_apply, sub_zero]; split_ifs <;> ring
  simp_rw [hterm, Fin.sum_univ_two]; fin_cases q <;> simp

/-- Square-integrability of `componentScoreFun` under
`jointMeasure gaussLocPDF 0 gaussLocIndepCopula`. -/
theorem gaussLoc_indep_memLp (q : Fin 2) :
    MemLp (componentScoreFun gaussLocPDF 0 gaussLocIndepCopula q) 2
      (jointMeasure gaussLocPDF 0 gaussLocIndepCopula) := by
  rw [funext (componentScoreFun_gaussLoc_indep q), jointMeasure_gaussLocPDF_indep]
  exact (ProbabilityTheory.memLp_id_gaussianReal 2 (μ := 0) (v := 1)).comp_measurePreserving
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) q)

/-- Assumption A1 holds on the Gaussian location + independence witness. -/
theorem gaussLoc_indep_assumptionA1 :
    AssumptionA1 gaussLocPDF gaussLocParamBall (boundedHolderCopulaSpace 2 1) 0
      gaussLocIndepCopula :=
  gaussLoc_assumptionA1_of_mem gaussLocIndepCopula_mem_boundedHolderCopulaSpace

/-- Assumption A2 holds on the Gaussian location + independence witness. -/
theorem gaussLoc_indep_assumptionA2 :
    AssumptionA2 gaussLocPDF gaussLocParamBall 1 0 gaussLocIndepCopula :=
  gaussLoc_assumptionA2_of_bound gaussLocIndepCopula_mem_boundedHolderCopulaSpace
    (fun _ _ ↦ by
      rw [show gaussLocIndepCopula = fun _ ↦ (1 : ℝ) from funext gaussLocIndepCopula_apply]
      exact differentiableAt_const 1)
    le_rfl fun _ _ _ ↦ by
      have hconst : gaussLocIndepCopula = fun _ ↦ (1 : ℝ) := funext gaussLocIndepCopula_apply
      simp [hconst]

/-- Each parametric score `targetScoreLp q` is already orthogonal to `copulaNuisanceSpace` under
`gaussLocIndepCopula`, so `efficientScoreVec q = targetScoreLp q`. -/
theorem efficientScoreVec_gaussLoc_indep (q : Fin 2) :
    efficientScoreVec gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp q =
      targetScoreLp gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp q := by
  let P₀ := jointMeasure gaussLocPDF 0 gaussLocIndepCopula
  let s_q := targetScoreLp gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp q
  have horth : s_q ∈ (copulaNuisanceSpace gaussLocPDF 0 gaussLocIndepCopula)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro ξ hξ
    have hclosed : IsClosed {η : Lp ℝ 2 P₀ | ⟪η, s_q⟫_ℝ = 0} :=
      isClosed_eq (continuous_id.inner continuous_const) continuous_const
    have horth_sub : ∀ η ∈ (copulaTangentSubmodule gaussLocPDF 0 gaussLocIndepCopula :
        Set (Lp ℝ 2 P₀)), η ∈ {η : Lp ℝ 2 P₀ | ⟪η, s_q⟫_ℝ = 0} := by
      rintro η hη; obtain ⟨g, hg, hm, rfl⟩ := mem_copulaTangentSubmodule_iff.mp hη
      rw [Set.mem_ofPred_eq, ← fisherInner_apply gaussLocPDF 0 gaussLocIndepCopula,
        fisherInner_eq_integral]
      have hmp : MeasurePreserving (fun y : Fin 2 → ℝ ↦ y q) P₀ (gaussianReal 0 1) := by
        dsimp [P₀]; rw [jointMeasure_gaussLocPDF_indep 0]
        simpa using MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) q
      have hq_ae : ∀ᵐ y ∂P₀,
          y q = (gaussianReal 0 1).quantile (cdfTransform gaussLocPDF 0 y q) := by
        filter_upwards [hmp.quasiMeasurePreserving.ae
          (MeasureTheory.Measure.quantile_cdf_ae (gaussianReal 0 1))] with y hy
        rw [cdfTransform_apply, marginalCDF_gaussLocPDF]; simpa using hy.symm
      have h_ae : (fun y ↦ (hm.toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g)) y *
            s_q y) =ᵐ[P₀] fun y ↦ g (cdfTransform gaussLocPDF 0 y) *
            (gaussianReal 0 1).quantile (cdfTransform gaussLocPDF 0 y q) := by
        filter_upwards [hm.coeFn_toLp, targetScoreLp_coeFn gaussLocPDF 0 gaussLocIndepCopula
          gaussLoc_indep_memLp q, hq_ae] with y hg_y hs_y hyq
        rw [hg_y, hs_y, copulaScoreFun_apply, gaussLocIndepCopula_apply, inv_one, one_mul,
          componentScoreFun_gaussLoc_indep, hyq]
      have hmeas_u : AEStronglyMeasurable (fun u : Fin 2 → ℝ ↦
            g u * (gaussianReal 0 1).quantile (u q)) (unitCubeMeasure (Fin 2)) :=
        (isCopulaTangentDensity_iff.mp hg).1.aestronglyMeasurable.mul
          ((MeasureTheory.Measure.measurable_quantile (gaussianReal 0 1)).comp
            (measurable_pi_apply q)).aestronglyMeasurable
      have hint_u : Integrable (fun u : Fin 2 → ℝ ↦
            g u * (gaussianReal 0 1).quantile (u q)) (unitCubeMeasure (Fin 2)) := by
        rw [← map_cdfTransform_gaussLoc_indep 0, integrable_map_measure
          ((map_cdfTransform_gaussLoc_indep 0).symm ▸ hmeas_u)
          (measurable_cdfTransform gaussLocPDF 0).aemeasurable]
        exact (integrable_mul_of_memLp_two (Lp.memLp _) (Lp.memLp _)).congr h_ae
      rw [integral_congr_ae h_ae, integral_comp_mp ⟨measurable_cdfTransform gaussLocPDF 0,
        map_cdfTransform_gaussLoc_indep 0⟩ _ hmeas_u]
      exact integral_copulaTangent_mul_coord hg q hint_u
    rw [← SetLike.mem_coe, copulaNuisanceSpace_def, Submodule.topologicalClosure_coe] at hξ
    exact closure_minimal horth_sub hclosed hξ
  rw [efficientScoreVec_apply, (Submodule.starProjection_apply_eq_zero_iff
    (copulaNuisanceSpace gaussLocPDF 0 gaussLocIndepCopula)).mpr horth, sub_zero]

/-- The efficient Fisher information matrix on the independence Gaussian witness is `1`. -/
theorem efficientFisherInfo_gaussLoc_indep :
    efficientFisherInfo gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp = 1 := by
  let P₀ := jointMeasure gaussLocPDF 0 gaussLocIndepCopula
  have hP0 : P₀ = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
    simpa [P₀] using jointMeasure_gaussLocPDF_indep 0
  ext i j
  rw [efficientFisherInfo_eq_integral, efficientScoreVec_gaussLoc_indep i,
    efficientScoreVec_gaussLoc_indep j]
  have hae : (fun y ↦ targetScoreLp gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp i y *
        targetScoreLp gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp j y) =ᵐ[P₀]
      fun y ↦ y i * y j := by
    filter_upwards [targetScoreLp_coeFn gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp i,
      targetScoreLp_coeFn gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp j] with y hi hj
    rw [hi, hj, componentScoreFun_gaussLoc_indep, componentScoreFun_gaussLoc_indep]
  rw [integral_congr_ae hae, hP0]
  have hmean : ∫ x, x ∂gaussianReal 0 1 = 0 := ProbabilityTheory.integral_id_gaussianReal
  rcases eq_or_ne i j with rfl | hij
  · rw [Matrix.one_apply_eq]
    have hcomp : ∫ y : Fin 2 → ℝ, y i * y i ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) =
        ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 := by
      simp_rw [← sq]
      exact integral_comp_mp (MeasureTheory.measurePreserving_eval
        (fun _ : Fin 2 ↦ gaussianReal 0 1) i) (fun x : ℝ ↦ x ^ 2)
        (continuous_pow 2).measurable.aestronglyMeasurable
    have hvar : Var[id; gaussianReal 0 1] = 1 := by simp
    rw [ProbabilityTheory.variance_eq_integral aemeasurable_id] at hvar
    simpa [hmean, hcomp] using hvar
  · rw [Matrix.one_apply_ne hij]
    have hint : Integrable (fun y : Fin 2 → ℝ ↦ y i * y j)
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) :=
      integrable_mul_of_memLp_two
        ((ProbabilityTheory.memLp_id_gaussianReal 2 (μ := 0) (v := 1)).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i))
        ((ProbabilityTheory.memLp_id_gaussianReal 2 (μ := 0) (v := 1)).comp_measurePreserving
          (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) j))
    rw [← TauCeti.integral_integral_update_pi (fun _ : Fin 2 ↦ gaussianReal 0 1) i hint]
    have hzero : ∀ y : Fin 2 → ℝ, ∫ a, (Function.update y i a) i * (Function.update y i a) j
        ∂gaussianReal 0 1 = 0 := fun y ↦ by
      simp_rw [Function.update_self, Function.update_of_ne hij.symm, integral_mul_const, hmean,
        zero_mul]
    simp_rw [hzero, integral_zero]

/-- Assumption A3 holds on the Gaussian location + independence witness. -/
theorem gaussLoc_indep_assumptionA3 :
    AssumptionA3 gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp := by
  rw [assumptionA3_iff_efficientFisherInfo_posDef, efficientFisherInfo_gaussLoc_indep]
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun x hx ↦ ?_⟩
  rw [Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two]
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  rcases hx01 with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0)]

/-- The Riesz representer on the independence Gaussian witness is `∑ q, lam_q • targetScoreLp q`. -/
theorem rieszScoreRep_gaussLoc_indep (lam : EuclideanSpace ℝ (Fin 2)) :
    rieszScoreRep gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp lam =
      ∑ q : Fin 2, lam.ofLp q •
        targetScoreLp gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp q := by
  rw [rieszScoreRep_eq_sum_efficientScoreVec]
  have hinv : (1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  simp only [efficientFisherInfo_gaussLoc_indep, hinv, efficientScoreVec_gaussLoc_indep]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.toLpLin_apply, Matrix.one_mulVec, PiLp.toLp_apply]

private lemma empLogLik_gaussLoc_indep_sub {n : ℕ} (ω : Fin (n + 1) → Fin 2 → ℝ)
    {s ε : ℝ} (hs : s ∈ ({1, -1} : Set ℝ)) (v : EuclideanSpace ℝ (Fin 2)) :
    empLogLik gaussLocPDF (n + 1) (fun i ↦ ω i) (gaussLocSampleMean (n + 1) ω)
        gaussLocIndepCopula -
      empLogLik gaussLocPDF (n + 1) (fun i ↦ ω i)
        (gaussLocSampleMean (n + 1) ω + (s * ε) • v) gaussLocIndepCopula =
      (1 / 2 : ℝ) * ε ^ 2 * ‖v‖ ^ 2 := by
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hpos : ∀ (β : EuclideanSpace ℝ (Fin 2)) (i : Fin (n + 1)) (j : Fin 2),
      0 < gaussLocPDF j β (ω i j) := fun _ _ _ ↦ by
    rw [gaussLocPDF_apply]; exact gaussianPDFReal_pos _ _ _ one_ne_zero
  rw [gaussLocIndepCopula_def, empLogLik_indep _ _ _ _ (hpos _),
    empLogLik_indep _ _ _ _ (hpos _)]
  simp only [log_gaussLocPDF_eq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hof_sum : ∀ j : Fin 2,
      (∑ i : Fin (n + 1), WithLp.toLp 2 (ω i)).ofLp j = ∑ i : Fin (n + 1), ω i j := fun j ↦ by
    change (EuclideanSpace.proj (𝕜 := ℝ) j) (∑ i : Fin (n + 1), WithLp.toLp 2 (ω i)) = _
    rw [map_sum]; rfl
  have hsum_zero : ∀ j : Fin 2, ∑ i : Fin (n + 1),
      (ω i j - (gaussLocSampleMean (n + 1) ω).ofLp j) = 0 := fun j ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, gaussLocSampleMean_apply, PiLp.smul_apply, smul_eq_mul, hof_sum]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]; ring
  have hexp : ∀ i : Fin (n + 1), ∀ j : Fin 2,
      (ω i j - (gaussLocSampleMean (n + 1) ω + (s * ε) • v).ofLp j) ^ 2 / 2 -
        (ω i j - (gaussLocSampleMean (n + 1) ω).ofLp j) ^ 2 / 2 =
      -(s * ε) * v.ofLp j * (ω i j - (gaussLocSampleMean (n + 1) ω).ofLp j) +
        (1 / 2 : ℝ) * ε ^ 2 * (v.ofLp j) ^ 2 := fun i j ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc (ω i j - ((gaussLocSampleMean (n + 1) ω).ofLp j + s * ε * v.ofLp j)) ^ 2 / 2 -
          (ω i j - (gaussLocSampleMean (n + 1) ω).ofLp j) ^ 2 / 2
        = -(s * ε) * v.ofLp j * (ω i j - (gaussLocSampleMean (n + 1) ω).ofLp j) +
          (1 / 2 : ℝ) * s ^ 2 * ε ^ 2 * (v.ofLp j) ^ 2 := by ring
      _ = _ := by rw [hs_sq]; ring
  have hnorm_sq : ‖v‖ ^ 2 = ∑ j : Fin 2, (v.ofLp j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  have hcancel : ∀ A B C : ℝ, (A - B) - (A - C) = C - B := fun _ _ _ ↦ by ring
  rw [← mul_sub, hcancel, ← Finset.sum_sub_distrib]
  have hlin : ∑ i : Fin (n + 1), (∑ j : Fin 2,
        (ω i j - (gaussLocSampleMean (n + 1) ω + (s * ε) • v).ofLp j) ^ 2 / 2 -
      ∑ j : Fin 2, (ω i j - (gaussLocSampleMean (n + 1) ω).ofLp j) ^ 2 / 2) =
      ((n + 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * ε ^ 2 * ‖v‖ ^ 2) := by
    simp_rw [← Finset.sum_sub_distrib, hexp, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [← Finset.mul_sum, hsum_zero, mul_zero, Finset.sum_const_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hnorm_sq]; ring
  rw [hlin, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Assumption A4 holds on the Gaussian location + independence witness with the sample mean
estimator and `cHat = gaussLocIndepCopula`. -/
theorem gaussLoc_indep_assumptionA4 :
    AssumptionA4 (Ω := fun N ↦ Fin N → Fin 2 → ℝ) gaussLocPDF 0 gaussLocIndepCopula
      gaussLoc_indep_memLp
      (fun N ↦ Measure.pi fun _ : Fin N ↦ jointMeasure gaussLocPDF 0 gaussLocIndepCopula)
      (fun _ i ω ↦ ω i) gaussLocSampleMean (fun _ _ ↦ gaussLocIndepCopula) gaussLocRate := by
  let P₀ := jointMeasure gaussLocPDF 0 gaussLocIndepCopula
  let P : ∀ N, Measure (Fin N → Fin 2 → ℝ) := fun N ↦ Measure.pi fun _ : Fin N ↦ P₀
  let s_t := targetScoreLp gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp
  have hci_cop := (isHolderLogCopulaDensity_iff.mp
    (mem_boundedHolderCopulaSpace_iff.mp gaussLocIndepCopula_mem_boundedHolderCopulaSpace).1).1
  have _ : IsProbabilityMeasure P₀ :=
    isProbabilityMeasure_jointMeasure (isMarginalDensityAt_gaussLocPDF 0) hci_cop
  have hP0_eq : P₀ = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1 := by
    simpa [P₀] using jointMeasure_gaussLocPDF_indep 0
  have hst_inner : ∀ q r : Fin 2, ⟪s_t q, s_t r⟫_ℝ = if q = r then 1 else 0 := fun q r ↦ by
    have h := congrFun (congrFun efficientFisherInfo_gaussLoc_indep q) r
    rw [efficientFisherInfo_apply, efficientScoreVec_gaussLoc_indep,
      efficientScoreVec_gaussLoc_indep] at h
    simpa [Matrix.one_apply] using h
  have hst_norm : ∀ q : Fin 2, ‖s_t q‖ = 1 := fun q ↦ by
    have h := hst_inner q q; simp only [ite_true, real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (s_t q)]
  have hst_dot : ∀ u w : EuclideanSpace ℝ (Fin 2),
      ⟪∑ q : Fin 2, u.ofLp q • s_t q, ∑ r : Fin 2, w.ofLp r • s_t r⟫_ℝ = ⟪u, w⟫_ℝ := fun u w ↦ by
    rw [sum_inner]; simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, hst_inner]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [mul_comm]
  have hcs_zero : ∀ g : (Fin 2 → ℝ) → ℝ, (∀ u, g u = 0) →
      ∃ h : MemLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g) 2 P₀,
        h.toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g) = 0 := fun g hg ↦ by
    have h0 : copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula g = 0 :=
      funext fun _ ↦ by simp [copulaScoreFun_apply, hg]
    refine ⟨h0 ▸ MemLp.zero, Lp.ext ?_⟩
    filter_upwards [(h0 ▸ MemLp.zero).coeFn_toLp, Lp.coeFn_zero ℝ 2 P₀] with y h1 h2
    rw [h1, h2, h0]
  have hcHat_mem : ∀ (N : ℕ) (ω : Fin N → Fin 2 → ℝ),
      MemLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula
        (fun u ↦ gaussLocIndepCopula u - gaussLocIndepCopula u)) 2 P₀ :=
    fun _ _ ↦ (hcs_zero _ fun _ ↦ sub_self _).1
  have hzero_lp : ∀ (N : ℕ) (ω : Fin N → Fin 2 → ℝ),
      (hcHat_mem N ω).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula
        (fun u ↦ gaussLocIndepCopula u - gaussLocIndepCopula u)) = 0 := fun N ω ↦
    Subsingleton.elim (hcHat_mem N ω) _ ▸ (hcs_zero _ fun _ ↦ sub_self _).2
  have hmean_meas : ∀ N, Measurable (gaussLocSampleMean N) := fun N ↦ by
    rw [gaussLocSampleMean_def]
    exact Measurable.const_smul (Finset.measurable_sum _ fun i _ ↦
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_apply i))
      ((N : ℝ)⁻¹ : ℝ)
  have h_rate_tend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) + 1)⁻¹)
      atTop (𝓝 0) := by
    have h_half : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) h_half
    calc (N : ℝ) ^ (1 / 2 : ℝ) * ((N : ℝ) + 1)⁻¹
        ≤ ((N : ℝ) + 1) ^ (1 / 2 : ℝ) * ((N : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by positivity)) (by positivity)
      _ = ((N : ℝ) + 1) ^ (1 / 2 : ℝ) * ((N : ℝ) + 1) ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by rw [← Real.rpow_add (by positivity)]; norm_num
  have h_rate_sq : ∀ N : ℕ, gaussLocRate N ^ (2 : ℝ) = ((N : ℝ) + 1)⁻¹ := fun N ↦ by
    rw [gaussLocRate_apply, ← Real.rpow_mul (by positivity)]; norm_num; exact Real.rpow_neg_one _
  refine assumptionA4_iff.mpr ⟨fun N ↦ ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id),
    fun N i ↦ ⟨(measurable_pi_apply i).aemeasurable,
      by simpa using (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ P₀) i).map_eq⟩,
    fun N ↦ (hmean_meas N).aemeasurable, fun _ _ ↦ hci_cop, hcHat_mem, ?_,
    ⟨2, by norm_num, fun N ↦ by
        rw [gaussLocRate_apply]; exact Real.rpow_pos_of_pos (by positivity) _,
      by simpa only [h_rate_sq] using h_rate_tend, ?_⟩,
    ⟨fun N ↦ ((N : ℝ) + 1)⁻¹, fun N ↦ inv_pos.mpr (by positivity), h_rate_tend, ?_⟩⟩
  · intro N
    rw [show (fun ω : Fin N → Fin 2 → ℝ ↦
        ‖(∑ q : Fin 2, (gaussLocSampleMean N ω - 0).ofLp q • s_t q) +
          (hcHat_mem N ω).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula
            (fun u ↦ gaussLocIndepCopula u - gaussLocIndepCopula u))‖) =
        fun ω ↦ ‖∑ q : Fin 2, (gaussLocSampleMean N ω).ofLp q • s_t q‖ from
        funext fun ω ↦ by rw [hzero_lp N ω, add_zero, sub_zero]]
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
        ‖x.ofLp 0 • s_t 0 + x.ofLp 1 • s_t 1‖ :=
      continuous_norm.comp
        ((((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).smul continuous_const).add
        (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).smul continuous_const))
    simp_rw [Fin.sum_univ_two]
    exact (hcont.measurable.comp (hmean_meas N)).aemeasurable
  · intro ε hε
    let M : ℝ := Real.sqrt (32 / ε) + 1
    have hM_pos : 0 < M := by positivity
    have hM_sq : 16 / M ^ 2 < ε := by
      have h1 : 32 / ε ≤ M ^ 2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 32 / ε), Real.sqrt_nonneg (32 / ε)]
      linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 16) (by positivity) h1,
        show (16 : ℝ) / (32 / ε) = ε / 2 by field_simp; norm_num]
    refine ⟨M, hM_pos, eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩⟩
    have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hcoord_prob : ∀ q : Fin 2, (P N).real {ω | (M / 2) * gaussLocRate N ≤
        |(gaussLocSampleMean N ω).ofLp q|} ≤ 8 / M ^ 2 := fun q ↦ by
      let f_q : (Fin 2 → ℝ) → ℝ := fun y ↦ y q
      have hmp : MeasurePreserving (fun y : Fin 2 → ℝ ↦ y q) P₀ (gaussianReal 0 1) := by
        rw [hP0_eq]; simpa using MeasureTheory.measurePreserving_eval _ q
      have hf_mem : MemLp f_q 2 P₀ :=
        (ProbabilityTheory.memLp_id_gaussianReal 2 (μ := 0) (v := 1)).comp_measurePreserving hmp
      have hf_mean : ∫ y, f_q y ∂P₀ = 0 := by
        have hid : (fun y : Fin 2 → ℝ ↦ id (y q)) = f_q := rfl
        rw [← hid, integral_comp_mp hmp id measurable_id.aestronglyMeasurable]
        exact ProbabilityTheory.integral_id_gaussianReal
      have hf_var : Var[f_q; P₀] = 1 := by
        have hid : (fun y : Fin 2 → ℝ ↦ id (y q)) = f_q := rfl
        rw [← hid, hmp.variance_fun_comp aemeasurable_id]; simp
      have ht_pos : 0 < (M / 2) * gaussLocRate N := by
        rw [gaussLocRate_apply]
        exact mul_pos (half_pos hM_pos) (Real.rpow_pos_of_pos (by positivity) _)
      have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin N) hf_mem ht_pos
      have hev : {ω : Fin N → Fin 2 → ℝ | (M / 2) * gaussLocRate N ≤
            |(gaussLocSampleMean N ω).ofLp q|} =
          {x : Fin N → Fin 2 → ℝ | (M / 2) * gaussLocRate N ≤
            |(∑ j : Fin N, f_q (x j)) / Fintype.card (Fin N) - ∫ a, f_q a ∂P₀|} := by
        ext ω; simp only [Set.mem_ofPred_eq, gaussLocSampleMean_apply, hf_mean, sub_zero,
          Fintype.card_fin, f_q]
        rw [PiLp.smul_apply, smul_eq_mul, inv_mul_eq_div]
        simp [Finset.sum_apply]
      rw [hev, Measure.real]
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rw [ENNReal.toReal_ofReal (by positivity), hf_var] at hreal
      have hr2 : gaussLocRate N ^ 2 = ((N : ℝ) + 1)⁻¹ := by
        simpa [Real.rpow_two] using h_rate_sq N
      have hdiv : ((N : ℝ) + 1) / (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr hN)]
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      refine hreal.trans ?_
      rw [Fintype.card_fin, mul_pow, hr2]
      calc 1 / ((N : ℝ) * ((M / 2) ^ 2 * ((N : ℝ) + 1)⁻¹))
          = (4 / M ^ 2) * (((N : ℝ) + 1) / (N : ℝ)) := by field_simp; ring
        _ ≤ (4 / M ^ 2) * 2 := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 8 / M ^ 2 := by ring
    have hsub : {ω : Fin N → Fin 2 → ℝ | M * gaussLocRate N ≤
        ‖(∑ q : Fin 2, (gaussLocSampleMean N ω - 0).ofLp q • s_t q) +
          (hcHat_mem N ω).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula
            (fun u ↦ gaussLocIndepCopula u - gaussLocIndepCopula u))‖} ⊆
        {ω | (M / 2) * gaussLocRate N ≤ |(gaussLocSampleMean N ω).ofLp 0|} ∪
        {ω | (M / 2) * gaussLocRate N ≤ |(gaussLocSampleMean N ω).ofLp 1|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rw [hzero_lp N ω, add_zero, sub_zero, Fin.sum_univ_two] at hω
      have htri : ‖(gaussLocSampleMean N ω).ofLp 0 • s_t 0 +
            (gaussLocSampleMean N ω).ofLp 1 • s_t 1‖ ≤
          |(gaussLocSampleMean N ω).ofLp 0| + |(gaussLocSampleMean N ω).ofLp 1| :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, hst_norm 0, hst_norm 1, mul_one, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs])
      by_contra hnot; push Not at hnot; linarith [hω, htri]
    have hprob : (P N).real {ω | M * gaussLocRate N ≤
        ‖(∑ q : Fin 2, (gaussLocSampleMean N ω - 0).ofLp q • s_t q) +
          (hcHat_mem N ω).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula
            (fun u ↦ gaussLocIndepCopula u - gaussLocIndepCopula u))‖} ≤
        (P N).real {ω | (M / 2) * gaussLocRate N ≤ |(gaussLocSampleMean N ω).ofLp 0|} +
        (P N).real {ω | (M / 2) * gaussLocRate N ≤ |(gaussLocSampleMean N ω).ofLp 1|} :=
      (measureReal_mono hsub (measure_ne_top (P N) _)).trans (measureReal_union_le _ _)
    exact hprob.trans_lt (calc
      (P N).real {ω | (M / 2) * gaussLocRate N ≤ |(gaussLocSampleMean N ω).ofLp 0|} +
          (P N).real {ω | (M / 2) * gaussLocRate N ≤ |(gaussLocSampleMean N ω).ofLp 1|}
        ≤ 8 / M ^ 2 + 8 / M ^ 2 := add_le_add (hcoord_prob 0) (hcoord_prob 1)
      _ = 16 / M ^ 2 := by ring
      _ < ε := hM_sq)
  · intro v
    let ε : ℕ → ℝ := fun N ↦ ((N : ℝ) + 1)⁻¹
    let projβ : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ v
    let projγ : ℕ → (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    have hproj_mem : ∀ N, MemLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula (projγ N)) 2 P₀ :=
      fun _ ↦ (hcs_zero _ fun _ ↦ rfl).1
    have hproj_zero : ∀ N, (hproj_mem N).toLp
        (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula (projγ N)) = 0 := fun N ↦
      Subsingleton.elim (hproj_mem N) _ ▸ (hcs_zero _ fun _ ↦ rfl).2
    have hproj_eq : ∀ N, (∑ q : Fin 2, (projβ N).ofLp q • s_t q) + (hproj_mem N).toLp
        (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula (projγ N)) =
        rieszScoreRep gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp v := fun N ↦ by
      rw [hproj_zero N, add_zero, rieszScoreRep_gaussLoc_indep]
    let remOpt : ∀ N, (Fin N → Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
    let remTaylor : ∀ N, ℝ → (Fin N → Fin 2 → ℝ) → ℝ := fun N _ _ ↦ match N with
      | 0 => -((1 / 2 : ℝ) * (ε 0) ^ 2 *
            ‖rieszScoreRep gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp v‖ ^ 2)
      | _ + 1 => 0
    have ht1 : Tendsto (fun N : ℕ ↦ ‖(∑ q : Fin 2, (projβ N).ofLp q • s_t q) +
        (hproj_mem N).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula (projγ N)) -
        rieszScoreRep gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp v‖) atTop (𝓝 0) := by
      simp_rw [hproj_eq, sub_self, norm_zero]; exact tendsto_const_nhds
    have ht2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * gaussLocRate N *
        ‖(∑ q : Fin 2, (projβ N).ofLp q • s_t q) +
        (hproj_mem N).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula (projγ N)) -
        rieszScoreRep gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp v‖) atTop (𝓝 0) := by
      simp_rw [hproj_eq, sub_self, norm_zero, mul_zero]; exact tendsto_const_nhds
    refine ⟨projβ, projγ, fun _ ↦ isCopulaTangentDensity_zero 2, hproj_mem, ht1, ht2,
      remOpt, remTaylor, fun _ ↦ aemeasurable_const,
      fun N s _ ↦ by cases N <;> exact aemeasurable_const, ?_, ?_, ?_, ?_⟩
    · intro N ω s hs; cases N with
      | zero => simp [empLogLik_apply, remOpt]
      | succ n =>
        have hc_eq : (fun u ↦ gaussLocIndepCopula u + s * ε (n + 1) * projγ (n + 1) u) =
            gaussLocIndepCopula := funext fun u ↦ by simp [projγ]
        have hp_eq : projβ (n + 1) = v := rfl
        have hdiff_ge : 0 ≤ empLogLik gaussLocPDF (n + 1) (fun i ↦ ω i)
            (gaussLocSampleMean (n + 1) ω) gaussLocIndepCopula -
            (empLogLik gaussLocPDF (n + 1) (fun i ↦ ω i)
              (gaussLocSampleMean (n + 1) ω + (s * ε (n + 1)) • projβ (n + 1))
              (fun u ↦ gaussLocIndepCopula u + s * ε (n + 1) * projγ (n + 1) u) -
              remOpt (n + 1) ω) := by
          rw [hc_eq, hp_eq, show remOpt (n + 1) ω = 0 from rfl, sub_zero,
            empLogLik_gaussLoc_indep_sub ω hs v]
          positivity
        exact sub_nonneg.mp hdiff_ge
    · intro η hη; simp [remOpt, abs_zero, hη.not_ge]
    · intro N ω s hs; cases N with
      | zero =>
        have hm0 : gaussLocSampleMean 0 ω = 0 := by
          rw [gaussLocSampleMean_apply, Nat.cast_zero, inv_zero, zero_smul]
        have h1 : (hcHat_mem 0 ω).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula
            (fun u ↦ gaussLocIndepCopula u - gaussLocIndepCopula u)) = 0 := hzero_lp 0 ω
        have h0_inner : ⟪(∑ x : Fin 2, (gaussLocSampleMean 0 ω - 0).ofLp x • s_t x) +
              (hcHat_mem 0 ω).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula
                (fun u ↦ gaussLocIndepCopula u - gaussLocIndepCopula u)),
            ∑ x : Fin 2, (projβ 0).ofLp x • s_t x +
              (hproj_mem 0).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula (projγ 0))⟫_ℝ =
            0 := by
          rw [hm0, sub_zero, h1, add_zero, Fin.sum_univ_two]; simp
        have h_lhs0 : empLogLik gaussLocPDF 0 (fun i ↦ ω i) (gaussLocSampleMean 0 ω)
              gaussLocIndepCopula -
            empLogLik gaussLocPDF 0 (fun i ↦ ω i)
              (gaussLocSampleMean 0 ω + (s * ε 0) • projβ 0)
              (fun u ↦ gaussLocIndepCopula u + s * ε 0 * projγ 0 u) = 0 := by
          rw [empLogLik_apply, empLogLik_apply, Nat.cast_zero, inv_zero, zero_mul, zero_mul,
            sub_zero]
        have h_sc0 : ((0 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 0,
            directionalScoreFun gaussLocPDF 0 gaussLocIndepCopula
              (projβ 0) (projγ 0) (ω i) = 0 := by rw [Nat.cast_zero, inv_zero, zero_mul]
        dsimp only [remTaylor]
        rw [h_lhs0, h_sc0, h0_inner, hproj_eq 0]; ring
      | succ n =>
        have hscore : ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            directionalScoreFun gaussLocPDF 0 gaussLocIndepCopula (projβ (n + 1))
              (projγ (n + 1)) (ω i) = ⟪gaussLocSampleMean (n + 1) ω, v⟫_ℝ := by
          have hdir : ∀ i : Fin (n + 1),
              directionalScoreFun gaussLocPDF 0 gaussLocIndepCopula v 0 (ω i) =
              ∑ q : Fin 2, v.ofLp q * ω i q := fun i ↦ by
            rw [directionalScoreFun_apply, parametricScoreFun_eq_sum_componentScoreFun,
              copulaScoreFun_apply, Pi.zero_apply, mul_zero, add_zero]
            exact Finset.sum_congr rfl fun q _ ↦ by rw [componentScoreFun_gaussLoc_indep]
          simp_rw [projβ, projγ, hdir]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by
            simp [← Finset.mul_sum, gaussLocSampleMean_apply]; ring
        have hinner_lp : ⟪(∑ q : Fin 2, (gaussLocSampleMean (n + 1) ω - 0).ofLp q • s_t q) +
              (hcHat_mem (n + 1) ω).toLp (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula
                (fun u ↦ gaussLocIndepCopula u - gaussLocIndepCopula u)),
            (∑ q : Fin 2, (projβ (n + 1)).ofLp q • s_t q) + (hproj_mem (n + 1)).toLp
              (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula (projγ (n + 1)))⟫_ℝ =
            ⟪gaussLocSampleMean (n + 1) ω, v⟫_ℝ := by
          rw [hzero_lp (n + 1) ω, hproj_zero (n + 1), add_zero, add_zero, sub_zero, hst_dot]
        have hnorm_lp : ‖(∑ q : Fin 2, (projβ (n + 1)).ofLp q • s_t q) +
            (hproj_mem (n + 1)).toLp
              (copulaScoreFun gaussLocPDF 0 gaussLocIndepCopula (projγ (n + 1)))‖ ^ 2 =
            ‖v‖ ^ 2 := by
          rw [hproj_zero (n + 1), add_zero, ← real_inner_self_eq_norm_sq, hst_dot,
            real_inner_self_eq_norm_sq]
        have hc_eq : (fun u ↦ gaussLocIndepCopula u + s * ε (n + 1) * projγ (n + 1) u) =
            gaussLocIndepCopula := funext fun u ↦ by simp [projγ]
        have hp_eq : projβ (n + 1) = v := rfl
        dsimp only [remTaylor]
        rw [hc_eq, hp_eq, empLogLik_gaussLoc_indep_sub ω hs v, hscore, hinner_lp, hnorm_lp]; ring
    · intro s _ η hη
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
      cases N with | zero => omega | succ _ => simp [remTaylor, abs_zero, hη.not_ge]

/-- Joint satisfiability of Assumptions A1–A4 on the bivariate Gaussian location + independence
witness. -/
theorem gaussLoc_indep_satisfies_A1_to_A4 :
    AssumptionA1 gaussLocPDF gaussLocParamBall (boundedHolderCopulaSpace 2 1) 0
        gaussLocIndepCopula ∧
      AssumptionA2 gaussLocPDF gaussLocParamBall 1 0 gaussLocIndepCopula ∧
      AssumptionA3 gaussLocPDF 0 gaussLocIndepCopula gaussLoc_indep_memLp ∧
      AssumptionA4 (Ω := fun N ↦ Fin N → Fin 2 → ℝ) gaussLocPDF 0 gaussLocIndepCopula
        gaussLoc_indep_memLp
        (fun N ↦ Measure.pi fun _ : Fin N ↦ jointMeasure gaussLocPDF 0 gaussLocIndepCopula)
        (fun _ i ω ↦ ω i) gaussLocSampleMean (fun _ _ ↦ gaussLocIndepCopula) gaussLocRate :=
  ⟨gaussLoc_indep_assumptionA1, gaussLoc_indep_assumptionA2, gaussLoc_indep_assumptionA3,
    gaussLoc_indep_assumptionA4⟩

end IndepWitness

end Papers.arxiv_2401_17334

end
