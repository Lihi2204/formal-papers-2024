module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Obuchi, Toshiyuki Tanaka, "When
   resampling/reweighting improves feature learning in imbalanced classification?: A toy-model
   study", arXiv:2409.05598 (v2), https://arxiv.org/abs/2409.05598v2. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05598.Defs
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Bayesian Posterior Invariance, Finite-`n` Gaussian Reduction, and Appendices A–B

Formalizes §2.2 (Bayesian posterior invariance, Eq. 9, and marginal posterior invariance under
independent priors on `w` and `r`), §3.2 (finite-`n` replicated partition average, Gaussian
reduction of projected features, `singleSampleL = rsReplicaL`, Eqs. 15–23), Appendix A (Gaussian
integral evaluation Eq. 54, `n → 0` replica limit Eq. 55, and Eq. 56 -> Eq. 27 gauge shift), and
Appendix B (Hubbard–Stratonovich, Gaussian-channel factorization Eqs. 57–59, posterior moments
Eqs. 60–62, and `β → ∞` scaling Eqs. 63–65) for `arxiv-2409.05598`. In Appendix B Eq. (59)
(line 1485), `appendixB_line1485_printed_counterexample` records why the printed
`+\hat{m} w_0^T z` intermediate term requires the corrected factor `+(\hat{m} / \hat{q}) w_0^T z`
used in `replicaExponent_eq_repaired_intermediate`; see `Papers/arxiv_2409_05598/README.md` for
notes on source conventions.

## Source correspondence
- `paper_ver1_submitarXiv_finalver_20250423.tex`: §2.2 (lines 304–333, Eq. 9), §3.2
  (lines 409–602, Eqs. 15–23), Appendix A (lines 1384–1448, Eqs. 54–56), Appendix B
  (lines 1451–1566, Eqs. 57–65).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2409_05598

/-! ### Section 2.2: Bayesian Posterior Invariance -/

/-- Bayesian posterior density `P(w | D^M)` with prior `π`, class prior `r`,
and `σPos`, `σNeg` (Eq. 9). -/
noncomputable def bayesianPosteriorDensity {N M : ℕ} (π : Measure (EuclideanSpace ℝ (Fin N)))
    (r σPos σNeg : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool)
    (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  datasetLikelihood w r σPos σNeg D / ∫ w', datasetLikelihood w' r σPos σNeg D ∂π
lemma bayesianPosteriorDensity_def {N M : ℕ} (π : Measure (EuclideanSpace ℝ (Fin N)))
    (r σPos σNeg : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool)
    (w : EuclideanSpace ℝ (Fin N)) : bayesianPosteriorDensity π r σPos σNeg D w =
      datasetLikelihood w r σPos σNeg D / ∫ w', datasetLikelihood w' r σPos σNeg D ∂π := by rfl

/-- Conditional Bayesian posterior density with class-prior factor `∏ μ, r_{y_μ}` cancelled. -/
noncomputable def bayesianConditionalPosteriorDensity {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) (σPos σNeg : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  datasetConditionalLikelihood w σPos σNeg D /
    ∫ w', datasetConditionalLikelihood w' σPos σNeg D ∂π
lemma bayesianConditionalPosteriorDensity_def {N M : ℕ} (π : Measure (EuclideanSpace ℝ (Fin N)))
    (σPos σNeg : ℝ) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) (w : EuclideanSpace ℝ (Fin N)) :
    bayesianConditionalPosteriorDensity π σPos σNeg D w =
      datasetConditionalLikelihood w σPos σNeg D /
        ∫ w', datasetConditionalLikelihood w' σPos σNeg D ∂π := by rfl

/-- For `r ∈ (0, 1)`, `∏ μ, r_{y_μ} > 0` cancels in `bayesianPosteriorDensity`. -/
theorem bayesianPosteriorDensity_eq_conditional {N M : ℕ} (π : Measure (EuclideanSpace ℝ (Fin N)))
    {r σPos σNeg : ℝ} (hr : r ∈ Set.Ioo 0 1) (_hPos : 0 < σPos) (_hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) (w : EuclideanSpace ℝ (Fin N)) :
    bayesianPosteriorDensity π r σPos σNeg D w =
      bayesianConditionalPosteriorDensity π σPos σNeg D w := by
  have hmul (w') : datasetLikelihood w' r σPos σNeg D =
      (∏ μ : Fin M, classPriorProb r (D μ).2) * datasetConditionalLikelihood w' σPos σNeg D := by
    rw [datasetLikelihood_def, datasetConditionalLikelihood_def, Finset.prod_mul_distrib]
  simp only [bayesianPosteriorDensity_def, bayesianConditionalPosteriorDensity_def, hmul,
    integral_const_mul, mul_div_mul_left _ _
      (Finset.prod_pos fun μ _ ↦ classPriorProb_pos hr (D μ).2).ne']

/-- For `r₁, r₂ ∈ (0, 1)`, `bayesianPosteriorDensity` is independent of `r`. -/
theorem bayesianPosteriorDensity_independent_of_r {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) {r₁ r₂ σPos σNeg : ℝ} (hr₁ : r₁ ∈ Set.Ioo 0 1)
    (hr₂ : r₂ ∈ Set.Ioo 0 1) (hPos : 0 < σPos) (hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) (w : EuclideanSpace ℝ (Fin N)) :
    bayesianPosteriorDensity π r₁ σPos σNeg D w =
      bayesianPosteriorDensity π r₂ σPos σNeg D w := by
  rw [bayesianPosteriorDensity_eq_conditional π hr₁ hPos hNeg,
    bayesianPosteriorDensity_eq_conditional π hr₂ hPos hNeg]

private lemma integrable_datasetConditionalLikelihood {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure π]
    {σPos σNeg : ℝ} (hPos : 0 < σPos) (hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    Integrable (fun w ↦ datasetConditionalLikelihood w σPos σNeg D) π := by
  have hcont : Continuous fun w ↦ datasetConditionalLikelihood w σPos σNeg D := by
    simp_rw [datasetConditionalLikelihood_def, gaussianNoiseDensity_def]; fun_prop
  have hσ (μ) : 0 < classStd σPos σNeg (D μ).2 := by cases (D μ).2 <;> simp [hPos, hNeg]
  exact Integrable.of_bound (hcont.aestronglyMeasurable (μ := π))
    (∏ μ : Fin M, (2 * Real.pi * classStd σPos σNeg (D μ).2 ^ 2) ^ (-(N : ℝ) / 2))
    (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_of_nonneg (datasetConditionalLikelihood_pos w hPos hNeg D).le,
        datasetConditionalLikelihood_def]
      refine Finset.prod_le_prod₀ (fun μ _ ↦ (gaussianNoiseDensity_pos (hσ μ) _).le) fun μ _ ↦ ?_
      have := hσ μ; rw [gaussianNoiseDensity_def]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos (by positivity) _).le
        (Real.exp_le_one_iff.mpr <| div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma integral_datasetConditionalLikelihood_pos {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure π] (hπ : π ≠ 0)
    {σPos σNeg : ℝ} (hPos : 0 < σPos) (hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    0 < ∫ w', datasetConditionalLikelihood w' σPos σNeg D ∂π :=
  (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun w ↦
    (datasetConditionalLikelihood_pos w hPos hNeg D).le)
    (integrable_datasetConditionalLikelihood π hPos hNeg D)).2 <| by
    simp [Function.support, (datasetConditionalLikelihood_pos _ hPos hNeg D).ne', hπ]

private lemma integral_prod_classPriorProb_pos {N M : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1)ᶜ = 0) (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    0 < ∫ r, (∏ μ : Fin M, classPriorProb r (D μ).2) ∂ν := by
  have hmeas : Measurable (fun r : ℝ ↦ ∏ μ : Fin M, classPriorProb r (D μ).2) := by
    refine Finset.measurable_prod _ fun μ _ ↦ ?_
    cases (D μ).2 <;> simp only [classPriorProb_true, classPriorProb_false]
    · exact measurable_const.sub measurable_id
    · exact measurable_id
  have hbound : ∀ᵐ r ∂ν, ‖∏ μ : Fin M, classPriorProb r (D μ).2‖ ≤ 1 := by
    filter_upwards [ae_iff.mpr hν] with r hr
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun μ _ ↦ (classPriorProb_pos hr (D μ).2).le)]
    refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ))
      (fun μ _ ↦ (classPriorProb_pos hr (D μ).2).le) fun μ _ ↦ ?_).trans_eq
        Finset.prod_const_one
    cases (D μ).2 <;> simp only [classPriorProb_true, classPriorProb_false]
    · exact sub_le_self 1 hr.1.le
    · exact hr.2.le
  have hint : Integrable (fun r : ℝ ↦ ∏ μ : Fin M, classPriorProb r (D μ).2) ν :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 hbound
  have hnonneg : 0 ≤ᵐ[ν] fun r : ℝ ↦ ∏ μ : Fin M, classPriorProb r (D μ).2 :=
    (ae_iff.mpr hν).mono fun r hr ↦ Finset.prod_nonneg fun μ _ ↦ (classPriorProb_pos hr (D μ).2).le
  refine (integral_pos_iff_support_of_nonneg_ae hnonneg hint).2 ?_
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (fun r ↦ ∏ μ : Fin M,
    classPriorProb r (D μ).2) :=
    fun r hr ↦ (Finset.prod_pos fun μ _ ↦ classPriorProb_pos hr (D μ).2).ne'
  have hIoo_pos : 0 < ν (Set.Ioo 0 1) := by
    have hcompl := measure_compl (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)) (measure_ne_top ν _)
    rw [measure_univ, hν] at hcompl
    have huniv : ν (Set.Ioo 0 1) = 1 :=
      (prob_le_one (μ := ν) (s := Set.Ioo (0 : ℝ) 1)).antisymm
        (tsub_eq_zero_iff_le.mp hcompl.symm)
    rw [huniv]
    exact zero_lt_one
  exact lt_of_lt_of_le hIoo_pos (measure_mono hsub)

/-- On any nonzero finite prior `π`, `bayesianPosteriorDensity` integrates to `1`. -/
theorem integral_bayesianPosteriorDensity_eq_one {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure π] (hπ : π ≠ 0)
    {r σPos σNeg : ℝ} (hr : r ∈ Set.Ioo 0 1) (hPos : 0 < σPos) (hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    ∫ w, bayesianPosteriorDensity π r σPos σNeg D w ∂π = 1 := by
  have hZpos := integral_datasetConditionalLikelihood_pos π hπ hPos hNeg D
  simp_rw [bayesianPosteriorDensity_eq_conditional π hr hPos hNeg,
    bayesianConditionalPosteriorDensity_def, integral_div, div_self hZpos.ne']

/-- Joint Bayesian posterior density `P(w, r | D^M)` with respect to the independent product prior
`π ⊗ ν` on `ℝ^N × ℝ` (§2.2, line 333). -/
noncomputable def bayesianJointPosteriorDensity {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) (ν : Measure ℝ) (σPos σNeg : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool)
    (w : EuclideanSpace ℝ (Fin N)) (r : ℝ) : ℝ :=
  datasetLikelihood w r σPos σNeg D /
    ∫ p : EuclideanSpace ℝ (Fin N) × ℝ, datasetLikelihood p.1 p.2 σPos σNeg D ∂(π.prod ν)

lemma bayesianJointPosteriorDensity_def {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) (ν : Measure ℝ) (σPos σNeg : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool)
    (w : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    bayesianJointPosteriorDensity π ν σPos σNeg D w r =
      datasetLikelihood w r σPos σNeg D /
        ∫ p : EuclideanSpace ℝ (Fin N) × ℝ, datasetLikelihood p.1 p.2 σPos σNeg D ∂(π.prod ν) := by
  rfl

/-- Marginal Bayesian posterior density `P(w | D^M) = ∫ P(w, r | D^M) dν(r)` obtained by
marginalizing `bayesianJointPosteriorDensity` over the class-prior measure `ν` (§2.2, line 333). -/
noncomputable def bayesianMarginalPosteriorDensity {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) (ν : Measure ℝ) (σPos σNeg : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) (w : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ r, bayesianJointPosteriorDensity π ν σPos σNeg D w r ∂ν

lemma bayesianMarginalPosteriorDensity_def {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) (ν : Measure ℝ) (σPos σNeg : ℝ)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) (w : EuclideanSpace ℝ (Fin N)) :
    bayesianMarginalPosteriorDensity π ν σPos σNeg D w =
      ∫ r, bayesianJointPosteriorDensity π ν σPos σNeg D w r ∂ν := by rfl

/-- On any nonzero finite prior `π` and probability prior `ν` supported on `(0, 1)`, the joint
posterior density `bayesianJointPosteriorDensity` integrates to `1` under `π ⊗ ν`. -/
theorem integral_bayesianJointPosteriorDensity_eq_one {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) [IsFiniteMeasure π] (hπ : π ≠ 0)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν (Set.Ioo 0 1)ᶜ = 0)
    {σPos σNeg : ℝ} (hPos : 0 < σPos) (hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) :
    ∫ p : EuclideanSpace ℝ (Fin N) × ℝ,
        bayesianJointPosteriorDensity π ν σPos σNeg D p.1 p.2 ∂(π.prod ν) = 1 := by
  have hmul (p : EuclideanSpace ℝ (Fin N) × ℝ) :
      datasetLikelihood p.1 p.2 σPos σNeg D =
        datasetConditionalLikelihood p.1 σPos σNeg D * ∏ μ : Fin M, classPriorProb p.2 (D μ).2 := by
    rw [datasetLikelihood_def, datasetConditionalLikelihood_def, Finset.prod_mul_distrib, mul_comm]
  have hZ : ∫ p : EuclideanSpace ℝ (Fin N) × ℝ, datasetLikelihood p.1 p.2 σPos σNeg D ∂(π.prod ν) =
      (∫ w', datasetConditionalLikelihood w' σPos σNeg D ∂π) *
        ∫ r', (∏ μ : Fin M, classPriorProb r' (D μ).2) ∂ν := by
    simp_rw [hmul]
    exact MeasureTheory.integral_prod_mul
      (fun w' ↦ datasetConditionalLikelihood w' σPos σNeg D)
      (fun r' ↦ ∏ μ : Fin M, classPriorProb r' (D μ).2)
  have hZpos :
      0 < ∫ p : EuclideanSpace ℝ (Fin N) × ℝ,
        datasetLikelihood p.1 p.2 σPos σNeg D ∂(π.prod ν) := by
    rw [hZ]
    exact mul_pos (integral_datasetConditionalLikelihood_pos π hπ hPos hNeg D)
      (integral_prod_classPriorProb_pos ν hν D)
  simp_rw [bayesianJointPosteriorDensity_def, integral_div]
  exact div_self hZpos.ne'

/-- Marginalizing the joint posterior `P(w, r | D^M)` under independent priors `π ⊗ ν` over any
probability prior `ν` supported on `(0, 1)` recovers `bayesianConditionalPosteriorDensity`,
independent of the choice of `ν` (§2.2, line 333). -/
theorem bayesianMarginalPosterior_independent_of_prior {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) [SFinite π] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Ioo 0 1)ᶜ = 0) {σPos σNeg : ℝ} (_hPos : 0 < σPos) (_hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) (w : EuclideanSpace ℝ (Fin N)) :
    bayesianMarginalPosteriorDensity π ν σPos σNeg D w =
      bayesianConditionalPosteriorDensity π σPos σNeg D w := by
  have hmul (w' : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
      datasetLikelihood w' r σPos σNeg D =
        datasetConditionalLikelihood w' σPos σNeg D * ∏ μ : Fin M, classPriorProb r (D μ).2 := by
    rw [datasetLikelihood_def, datasetConditionalLikelihood_def, Finset.prod_mul_distrib, mul_comm]
  have hZ : ∫ p : EuclideanSpace ℝ (Fin N) × ℝ, datasetLikelihood p.1 p.2 σPos σNeg D ∂(π.prod ν) =
      (∫ w', datasetConditionalLikelihood w' σPos σNeg D ∂π) *
        ∫ r', (∏ μ : Fin M, classPriorProb r' (D μ).2) ∂ν := by
    simp_rw [hmul]
    exact MeasureTheory.integral_prod_mul
      (fun w' ↦ datasetConditionalLikelihood w' σPos σNeg D)
      (fun r' ↦ ∏ μ : Fin M, classPriorProb r' (D μ).2)
  have hRpos : 0 < ∫ r', (∏ μ : Fin M, classPriorProb r' (D μ).2) ∂ν :=
    integral_prod_classPriorProb_pos ν hν D
  rw [bayesianMarginalPosteriorDensity_def, bayesianConditionalPosteriorDensity_def]
  simp_rw [bayesianJointPosteriorDensity_def, hZ, hmul w]
  rw [integral_div, integral_const_mul, mul_div_mul_right _ _ hRpos.ne']

/-- For any two probability priors `ν₁, ν₂` supported on `(0, 1)`, the marginal posterior
`bayesianMarginalPosteriorDensity` is identical (§2.2, line 333). -/
theorem bayesianMarginalPosteriorDensity_independent_of_ν {N M : ℕ}
    (π : Measure (EuclideanSpace ℝ (Fin N))) [SFinite π] (ν₁ ν₂ : Measure ℝ)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : ν₁ (Set.Ioo 0 1)ᶜ = 0) (hν₂ : ν₂ (Set.Ioo 0 1)ᶜ = 0)
    {σPos σNeg : ℝ} (hPos : 0 < σPos) (hNeg : 0 < σNeg)
    (D : Fin M → EuclideanSpace ℝ (Fin N) × Bool) (w : EuclideanSpace ℝ (Fin N)) :
    bayesianMarginalPosteriorDensity π ν₁ σPos σNeg D w =
      bayesianMarginalPosteriorDensity π ν₂ σPos σNeg D w := by
  rw [bayesianMarginalPosterior_independent_of_prior π ν₁ hν₁ hPos hNeg,
    bayesianMarginalPosterior_independent_of_prior π ν₂ hν₂ hPos hNeg]

/-! ### Section 3.2: Replicated Partition Average and Gaussian Reduction -/

private lemma mul_min_le_reweight_mul {s C c x : ℝ} (hs : s ∈ Set.Icc 0 1) (hc : 0 ≤ c)
    (hx : c * min C 0 ≤ x) (y : Bool) : c * min C 0 ≤ reweightFactor s y * x := by
  have hrw : reweightFactor s y ∈ Set.Icc 0 1 := by
    cases y <;> simp only [reweightFactor_false, reweightFactor_true, Set.mem_Icc]
    exacts [⟨by linarith [hs.2], by linarith [hs.1]⟩, hs]
  have h1 : c * min C 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc (min_le_right C 0)
  nlinarith [hrw.1, hrw.2, mul_le_mul_of_nonneg_left hx hrw.1]

/-- Replica trick average (Eqs. 15–17): `𝔼_{D^M}[Z(D^M; b, s)^n]` equals the replicated
spherical trace integral of `L^M`. -/
theorem replicatedPartition_avg_eq_trace_pow {N : ℕ} (_hN : 0 < N) (n M : ℕ)
    {ℓ : ℝ → Bool → ℝ} (hℓ : ∀ y, Measurable fun h ↦ ℓ h y) {C : ℝ} (hC : ∀ h y, C ≤ ℓ h y)
    {β b s r σPos σNeg : ℝ} (hβ : 0 ≤ β) (hs : s ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (_hPos : 0 < σPos) (_hNeg : 0 < σNeg) (w₀ : EuclideanSpace ℝ (Fin N)) :
    ∫ D : Fin M → EuclideanSpace ℝ (Fin N) × Bool,
        (partitionFunction ℓ β b s D) ^ n ∂gccmDatasetMeasure M w₀ r σPos σNeg =
      ∫ w : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N),
        (singleSampleL ℓ β b s r σPos σNeg w₀ (fun a ↦ (w a : EuclideanSpace ℝ (Fin N)))) ^ M
        ∂(Measure.pi fun _ ↦ sphereTrace N) := by
  have := isProbabilityMeasure_gccmSampleMeasure w₀ hr σPos σNeg
  have := isProbabilityMeasure_gccmDatasetMeasure M w₀ hr σPos σNeg
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) (Real.sqrt N)
  let μD := gccmDatasetMeasure M w₀ r σPos σNeg
  let μw : Measure (Fin n → S) := Measure.pi fun _ ↦ sphereTrace N
  let G : (Fin n → S) → (EuclideanSpace ℝ (Fin N) × Bool) → ℝ := fun w p ↦ Real.exp (-β *
    reweightFactor s p.2 * ∑ a : Fin n, ℓ (linearFeature (w a : _) p.1 + b) p.2)
  have hℓp : Measurable (fun p : ℝ × Bool ↦ ℓ p.1 p.2) := (show (fun p : ℝ × Bool ↦ ℓ p.1 p.2) =
      fun p ↦ if p.2 = true then ℓ p.1 true else ℓ p.1 false from funext fun ⟨_, y⟩ ↦ by cases y
      <;> rfl) ▸ Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      ((hℓ true).comp measurable_fst) ((hℓ false).comp measurable_fst)
  have hG_pair : Measurable (fun q : (_ × Bool) × (Fin n → S) ↦ G q.2 q.1) := by
    simp only [G, linearFeature_def]
    exact Real.measurable_exp.comp ((measurable_const.mul ((measurable_of_finite _).comp
      (by fun_prop))).mul (Finset.measurable_sum _ fun a _ ↦ hℓp.comp (f := fun q : (_ × Bool) ×
        (Fin n → S) ↦ (⟪(q.2 a : EuclideanSpace ℝ (Fin N)), q.1.1⟫_ℝ / Real.sqrt N + b, q.1.2))
      ((Continuous.measurable (by fun_prop)).prodMk (measurable_snd.comp measurable_fst))))
  have hG_meas : Measurable (fun q : (Fin M → _ × Bool) × (Fin n → S) ↦ ∏ μ, G q.2 (q.1 μ)) :=
    Finset.measurable_prod _ fun μ _ ↦ show Measurable ((fun q : (_ × Bool) × (Fin n → S) ↦
      G q.2 q.1) ∘ fun q : (Fin M → _) × _ ↦ (q.1 μ, q.2)) from hG_pair.comp (by fun_prop)
  have hG_bound (w p) : G w p ≤ Real.exp (-β * (n : ℝ) * min C 0) := Real.exp_le_exp.mpr <| by
    have h1 : (n : ℝ) * min C 0 ≤ ∑ a : Fin n, ℓ (linearFeature (w a : _) p.1 + b) p.2 :=
      (Finset.sum_le_sum fun a _ ↦ (min_le_left C 0).trans (hC _ _)).trans_eq' (by simp)
    nlinarith [mul_min_le_reweight_mul hs (Nat.cast_nonneg n) h1 p.2, hβ]
  have hint : Integrable (fun q : (Fin M → _ × Bool) × (Fin n → S) ↦ ∏ μ, G q.2 (q.1 μ))
      (μD.prod μw) := Integrable.of_bound hG_meas.aestronglyMeasurable
    ((Real.exp (-β * (n : ℝ) * min C 0)) ^ M) (Filter.Eventually.of_forall fun q ↦
      (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)).trans_le
        ((Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun μ _ ↦
          hG_bound q.2 (q.1 μ)).trans_eq (by simp)))
  have hlhs (D) :
      (partitionFunction ℓ β b s D) ^ n = ∫ w : Fin n → S, ∏ μ : Fin M, G w (D μ) ∂μw := by
    have hpow := (integral_fintype_prod_eq_pow (fun w : S ↦ Real.exp (-β * reweightedEmpiricalLoss
      ℓ b s (w : EuclideanSpace ℝ (Fin N)) D)) (ι := Fin n) (μ := sphereTrace N)).symm
    simp only [Fintype.card_fin] at hpow; rw [partitionFunction_def, hpow]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by
      simp_rw [reweightedEmpiricalLoss_def, ← Real.exp_sum, G, Finset.mul_sum]
      rw [Finset.sum_comm, Real.exp_sum]
      exact Finset.prod_congr rfl fun μ _ ↦ by simp [mul_assoc])
  simp_rw [hlhs]; change ∫ D, (∫ w, ∏ μ : Fin M, G w (D μ) ∂μw) ∂μD = _
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ Eq.symm ?_); dsimp only
  have hGw : Measurable (G w) := hG_pair.comp (measurable_id.prodMk measurable_const)
  have hint_c (y' σ') : Integrable (G w) ((gccmConditionalSampleMeasure w₀ σ' y').map
      (fun x ↦ (x, y'))) := Integrable.of_bound hGw.aestronglyMeasurable
    (Real.exp (-β * (n : ℝ) * min C 0)) (Filter.Eventually.of_forall fun p ↦
      (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (hG_bound w p))
  rw [show singleSampleL ℓ β b s r σPos σNeg w₀ (fun a ↦ (w a : EuclideanSpace ℝ (Fin N))) =
      ∫ p, G w p ∂gccmSampleMeasure w₀ r σPos σNeg by rw [gccmSampleMeasure_def,
        integral_add_measure ((hint_c true σPos).smul_measure ENNReal.ofReal_lt_top.ne)
        ((hint_c false σNeg).smul_measure ENNReal.ofReal_lt_top.ne), integral_smul_measure,
        integral_smul_measure, ENNReal.toReal_ofReal hr.1, ENNReal.toReal_ofReal (sub_nonneg.mpr
        hr.2), integral_map (by fun_prop) hGw.aestronglyMeasurable, integral_map (by fun_prop)
        hGw.aestronglyMeasurable, singleSampleL_def, Fintype.sum_bool]; simp [G, smul_eq_mul]]
  dsimp only [μD]; rw [gccmDatasetMeasure_def]; simpa only [Fintype.card_fin] using
    (integral_fintype_prod_eq_pow (G w) (ι := Fin M) (μ := _)).symm

/-- Projected feature `u_a = w_a^T x / √N` (Section 3.2, line 480). -/
noncomputable def projFeature {N n : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin N))
    (a : Fin n) (x : EuclideanSpace ℝ (Fin N)) : ℝ := linearFeature (w a) x
lemma projFeature_def {N n : ℕ} (w : Fin n → EuclideanSpace ℝ (Fin N)) (a : Fin n)
    (x : EuclideanSpace ℝ (Fin N)) : projFeature w a x = linearFeature (w a) x := by rfl

private lemma gaussianNoiseMeasure_eq_map_clm (N : ℕ) (σ : ℝ) : gaussianNoiseMeasure N σ =
    (stdGaussian _).map (σ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) := by
  rw [gaussianNoiseMeasure_def]; rfl
private lemma isGaussian_gaussianNoiseMeasure (N : ℕ) (σ : ℝ) :
    IsGaussian (gaussianNoiseMeasure N σ) := gaussianNoiseMeasure_eq_map_clm N σ ▸ inferInstance
private lemma isGaussian_gccmConditionalSampleMeasure {N : ℕ} (w₀ : EuclideanSpace ℝ (Fin N))
    (σ : ℝ) (y : Bool) : IsGaussian (gccmConditionalSampleMeasure w₀ σ y) :=
  let _ := isGaussian_gaussianNoiseMeasure N σ
  gccmConditionalSampleMeasure_def w₀ σ y ▸ inferInstance
private lemma adjoint_smul_id {N : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin N)) :
    (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))).adjoint u = c • u :=
  ext_inner_right ℝ fun v ↦ by rw [ContinuousLinearMap.adjoint_inner_left, smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_right, real_inner_smul_left]

/-- Conditional mean of the projected feature `u_a = w_a^T x / √N` (Eq. 18). -/
theorem mean_projFeature {N n : ℕ} (_hN : 0 < N) (w : Fin n → EuclideanSpace ℝ (Fin N))
    (w₀ : EuclideanSpace ℝ (Fin N)) (σ : ℝ) (y : Bool) (a : Fin n) :
    ∫ x, projFeature w a x ∂gccmConditionalSampleMeasure w₀ σ y =
      labelSign y * featureOverlap (w a) w₀ := by
  have hmap : gccmConditionalSampleMeasure w₀ σ y = (stdGaussian _).map (fun ξ ↦
      (labelSign y / Real.sqrt N) • w₀ + σ • ξ) := by rw [gccmConditionalSampleMeasure_def,
    gaussianNoiseMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  simp_rw [projFeature_def, linearFeature_def, hmap]
  rw [integral_map (by fun_prop) (by fun_prop), show (fun ξ : EuclideanSpace ℝ (Fin N) ↦
        ⟪w a, (labelSign y / Real.sqrt N) • w₀ + σ • ξ⟫_ℝ / Real.sqrt N) = fun ξ ↦ labelSign y *
      featureOverlap (w a) w₀ + (σ / Real.sqrt N) * innerSL ℝ (w a) ξ from funext fun ξ ↦ by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, innerSL_apply_apply,
        featureOverlap_def]
      calc ((labelSign y / Real.sqrt N) * ⟪w a, w₀⟫_ℝ + σ * ⟪w a, ξ⟫_ℝ) / Real.sqrt N
          = labelSign y * (⟪w a, w₀⟫_ℝ / (Real.sqrt N * Real.sqrt N)) +
              (σ / Real.sqrt N) * ⟪w a, ξ⟫_ℝ := by ring
        _ = _ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg N)],
    integral_add (integrable_const _) ((IsGaussian.integrable_dual (stdGaussian _)
      (innerSL ℝ (w a))).const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_strongDual_stdGaussian]; ring

/-- Conditional covariance of `u_a` and `u_b` given `y` (Eq. 19). -/
theorem covariance_projFeature {N n : ℕ} (_hN : 0 < N) (w : Fin n → EuclideanSpace ℝ (Fin N))
    (w₀ : EuclideanSpace ℝ (Fin N)) (σ : ℝ) (y : Bool) (a b : Fin n) :
    cov[projFeature w a, projFeature w b; gccmConditionalSampleMeasure w₀ σ y] =
      (⟪w a, w b⟫_ℝ / N) * σ ^ 2 := by
  have := isGaussian_gccmConditionalSampleMeasure w₀ σ y
  have hpf (c) : projFeature w c = fun x ↦ ⟪w c, x⟫_ℝ / Real.sqrt N :=
    funext fun x ↦ linearFeature_def _ _
  rw [hpf a, hpf b, covariance_fun_div_left, covariance_fun_div_right,
    ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, gccmConditionalSampleMeasure_def,
    covarianceBilin_map_const_add, gaussianNoiseMeasure_eq_map_clm, covarianceBilin_map
    IsGaussian.memLp_two_id, covarianceBilin_stdGaussian, innerSL_apply_apply, adjoint_smul_id,
    adjoint_smul_id, real_inner_smul_left, real_inner_smul_right, div_div,
    Real.mul_self_sqrt (Nat.cast_nonneg N)]; ring

private lemma isGaussian_pi_std (n : ℕ) :
    IsGaussian (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
  (isGaussian_map_equiv_iff (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm).1
    (map_pi_eq_stdGaussian (ι := Fin n) ▸ inferInstance)
private lemma memLp_Qmeas_coords (n : ℕ) :
    let Qm := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    MemLp (fun p : ℝ × (Fin n → ℝ) ↦ p.1) 2 Qm ∧
      ∀ i : Fin n, MemLp (fun p : ℝ × (Fin n → ℝ) ↦ p.2 i) 2 Qm := by
  have := isGaussian_pi_std n
  exact ⟨IsGaussian.memLp_dual _ (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) 2 (by simp), fun i ↦
    IsGaussian.memLp_dual _ ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))) 2 (by simp)⟩
private lemma cov_rsGaussianProd {n : ℕ} (σ Q q : ℝ) (hq : 0 ≤ q) (hqQ : q ≤ Q) (a b : Fin n) :
    let Qm := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
    cov[fun p : ℝ × (Fin n → ℝ) ↦ σ * (Real.sqrt (Q - q) * p.2 a + Real.sqrt q * p.1),
        fun p ↦ σ * (Real.sqrt (Q - q) * p.2 b + Real.sqrt q * p.1); Qm] =
      (if a = b then Q else q) * σ ^ 2 := by
  intro Qm; have := isGaussian_pi_std n; obtain ⟨h1, h2⟩ := memLp_Qmeas_coords n
  have h11 : cov[fun p : ℝ × (Fin n → ℝ) ↦ p.1, fun p ↦ p.1; Qm] = 1 := by
    rw [covariance_self (by fun_prop), show (fun p : ℝ × (Fin n → ℝ) ↦ p.1) = id ∘ Prod.fst from
      rfl, ← variance_map aemeasurable_id measurable_fst.aemeasurable]
    simp [Qm, variance_id_gaussianReal]
  have h12 (i) : cov[fun p : ℝ × (Fin n → ℝ) ↦ p.1, fun p ↦ p.2 i; Qm] = 0 :=
    covariance_fst_snd_prod (IsGaussian.memLp_two_id (μ := gaussianReal 0 1))
      (IsGaussian.memLp_dual (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
        (ContinuousLinearMap.proj (R := ℝ) i) 2 (by simp))
  have h22 (i j) : cov[fun p : ℝ × (Fin n → ℝ) ↦ p.2 i, fun p ↦ p.2 j; Qm] =
      if i = j then 1 else 0 := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm
    have hev (k : Fin n) : (fun p : ℝ × (Fin n → ℝ) ↦ p.2 k) = (fun x : EuclideanSpace ℝ
        (Fin n) ↦ ⟪EuclideanSpace.single k 1, x⟫_ℝ) ∘ (e ∘ Prod.snd) := funext fun p ↦ by
      simp [e, EuclideanSpace.inner_single_left]
    have hmap : Qm.map (e ∘ Prod.snd) = stdGaussian (EuclideanSpace ℝ (Fin n)) := by
      rw [← Measure.map_map e.continuous.measurable measurable_snd, show Qm.map Prod.snd =
        Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 by simp [Qm]]; exact map_pi_eq_stdGaussian
    rw [hev i, hev j, ← covariance_map (by fun_prop) (by fun_prop) (by fun_prop), hmap,
      ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp [PiLp.single_apply]
  dsimp only [Qm] at h11 h12 h22; rw [covariance_const_mul_left, covariance_const_mul_right]
  change σ * (σ * cov[(fun p : ℝ × (Fin n → ℝ) ↦ Real.sqrt (Q - q) * p.2 a) +
      (fun p ↦ Real.sqrt q * p.1), (fun p ↦ Real.sqrt (Q - q) * p.2 b) +
      (fun p ↦ Real.sqrt q * p.1); Qm]) = _
  rw [covariance_add_left ((h2 a).const_mul _) (h1.const_mul _) (((h2 b).const_mul _).add
      (h1.const_mul _)), covariance_add_right ((h2 a).const_mul _) ((h2 b).const_mul _)
    (h1.const_mul _), covariance_add_right (h1.const_mul _) ((h2 b).const_mul _) (h1.const_mul _)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, h22 a b,
    (covariance_comm _ _).trans (h12 a), h12 b, h11]
  have hq_sq := Real.sq_sqrt hq; have hQq_sq := Real.sq_sqrt (sub_nonneg.mpr hqQ)
  split_ifs <;> [linear_combination (σ ^ 2) * (hq_sq + hQq_sq);
    linear_combination (σ ^ 2) * hq_sq]

/-- Joint Gaussian law and RS parameterization (Eq. 21). -/
theorem hasGaussianLaw_projFeature_and_law_eq {N n : ℕ} (hN : 0 < N)
    (w : Fin n → EuclideanSpace ℝ (Fin N)) (w₀ : EuclideanSpace ℝ (Fin N)) (σ : ℝ) (y : Bool)
    {Q q m : ℝ} (hq : 0 ≤ q) (hqQ : q ≤ Q) (hm : ∀ a, featureOverlap (w a) w₀ = m)
    (hQ : ∀ a b, ⟪w a, w b⟫_ℝ / N = if a = b then Q else q) :
    HasGaussianLaw (fun x ↦ WithLp.toLp 2 (fun a ↦ projFeature w a x))
        (gccmConditionalSampleMeasure w₀ σ y) ∧
      (gccmConditionalSampleMeasure w₀ σ y).map
          (fun x ↦ WithLp.toLp 2 (fun a ↦ projFeature w a x)) =
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).map
          (fun p ↦ WithLp.toLp 2 (fun a ↦
            σ * (Real.sqrt (Q - q) * p.2 a + Real.sqrt q * p.1) + labelSign y * m)) := by
  let P := gccmConditionalSampleMeasure w₀ σ y
  have := isGaussian_gccmConditionalSampleMeasure w₀ σ y
  let toLp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap
  let T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    toLp.comp (ContinuousLinearMap.pi fun a ↦ (Real.sqrt N)⁻¹ • innerSL ℝ (w a))
  have hT_eq : (fun x ↦ WithLp.toLp 2 (fun a ↦ projFeature w a x)) = ⇑T := by
    ext x a; simp [T, toLp, projFeature_def, linearFeature_def, div_eq_inv_mul]
  have hLawX : HasGaussianLaw (fun x ↦ WithLp.toLp 2 (fun a ↦ projFeature w a x)) P :=
    hT_eq ▸ IsGaussian.hasGaussianLaw (by fun_prop)
  refine ⟨hLawX, ?_⟩
  let Qmeas := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  have := isGaussian_pi_std n; obtain ⟨h1, h2⟩ := memLp_Qmeas_coords n
  let L : (ℝ × (Fin n → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin n) := toLp.comp (ContinuousLinearMap.pi
    fun a ↦ (σ * Real.sqrt (Q - q)) • ((ContinuousLinearMap.proj a).comp
      (ContinuousLinearMap.snd ℝ ℝ _)) + (σ * Real.sqrt q) • ContinuousLinearMap.fst ℝ ℝ _)
  let c : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ : Fin n ↦ labelSign y * m)
  let Y : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦ WithLp.toLp 2
    (fun a ↦ σ * (Real.sqrt (Q - q) * p.2 a + Real.sqrt q * p.1) + labelSign y * m)
  have hY_eq : Y = fun p ↦ c + L p := by ext p a; simp [Y, c, L, toLp]; ring
  have hY_map : Qmeas.map Y = (Qmeas.map L).map (fun x ↦ c + x) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), hY_eq]; rfl
  have hY_gauss : IsGaussian (Qmeas.map Y) := hY_map ▸ inferInstance
  have := hLawX.isGaussian_map; refine IsGaussian.ext ?_ ?_
  · ext a
    have hproj {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsGaussian μ] :
        (μ[id]).ofLp a = ∫ x, x a ∂μ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) a).integral_comp_id_comm' IsGaussian.integrable_id).symm
    have hm1 : ((P.map (fun x ↦ WithLp.toLp 2 (fun a ↦ projFeature w a x)))[id]).ofLp a =
        labelSign y * m := by
      rw [hproj, integral_map hLawX.aemeasurable (by fun_prop)]
      simpa [P] using (mean_projFeature hN w w₀ σ y a).trans (by rw [hm a])
    have hm2 : ((Qmeas.map Y)[id]).ofLp a = labelSign y * m := by
      have hi1 := h1.integrable (by simp); have hi2 := (h2 a).integrable (by simp)
      have hi_add : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ σ * (Real.sqrt (Q - q) * p.2 a +
          Real.sqrt q * p.1)) Qmeas := ((hi2.const_mul _).add (hi1.const_mul _)).const_mul _
      rw [hproj, integral_map (by fun_prop) (by fun_prop)]; simp only [Y]
      rw [integral_add hi_add (integrable_const _), integral_const_mul, integral_add
          (hi2.const_mul _) (hi1.const_mul _), integral_const_mul, integral_const_mul,
        integral_const, probReal_univ, one_smul]
      simp [integral_fun_fst (fun x : ℝ ↦ x), integral_fun_snd (fun t : Fin n → ℝ ↦ t a),
        MeasureTheory.integral_eval, integral_id_gaussianReal]
    exact hm1.trans hm2.symm
  · ext u v
    have hX_lp (a) : MemLp (fun x ↦ projFeature w a x) 2 P := (show (fun x ↦ projFeature w a x) =
      ⇑((EuclideanSpace.proj (𝕜 := ℝ) a).comp T) from funext fun x ↦ by simp [hT_eq.symm]) ▸
      IsGaussian.memLp_dual P _ 2 (by simp)
    have hL_lp (a) : MemLp (fun p ↦ (L p) a) 2 Qmeas :=
      IsGaussian.memLp_dual Qmeas ((EuclideanSpace.proj (𝕜 := ℝ) a).comp L) 2 (by simp)
    have hLa (k : Fin n) : (fun p : ℝ × (Fin n → ℝ) ↦ (L p) k) = fun p ↦ σ * (Real.sqrt (Q - q) *
        p.2 k + Real.sqrt q * p.1) := funext fun p ↦ by simp [L, toLp]; ring
    change covarianceBilin (P.map (fun x ↦ WithLp.toLp 2 (fun a ↦ projFeature w a x))) u v =
      covarianceBilin (Qmeas.map Y) u v
    rw [hY_map, covarianceBilin_map_const_add, show (Qmeas.map L) = Qmeas.map (fun p ↦
        WithLp.toLp 2 (fun a ↦ (L p) a)) from rfl, covarianceBilin_apply_pi hX_lp,
      covarianceBilin_apply_pi hL_lp]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      congr 1; rw [covariance_projFeature hN, hQ a b, hLa a, hLa b,
        cov_rsGaussianProd σ Q q hq hqQ a b]

/-- Equivalence of `singleSampleL` with `rsReplicaL` (Eq. 23) for symmetric losses. -/
theorem singleSampleL_eq_rsReplicaL {N n : ℕ} (hN : 0 < N) {ℓ : ℝ → Bool → ℝ}
    (hℓ_sym : IsSymmetricLoss ℓ) (hℓ_meas : ∀ y, Measurable fun h ↦ ℓ h y) {C : ℝ}
    (hC : ∀ h y, C ≤ ℓ h y) {β b s r σPos σNeg Q q m : ℝ} (hβ : 0 ≤ β) (hs : s ∈ Set.Icc 0 1)
    (hq : 0 ≤ q) (hqQ : q ≤ Q) (w₀ : EuclideanSpace ℝ (Fin N))
    (w : Fin n → EuclideanSpace ℝ (Fin N)) (hm : ∀ a, featureOverlap (w a) w₀ = m)
    (hQ : ∀ a b, ⟪w a, w b⟫_ℝ / N = if a = b then Q else q) :
    singleSampleL ℓ β b s r σPos σNeg w₀ w =
      rsReplicaL (singleArgLoss ℓ) β b s r σPos σNeg Q q m n := by
  rw [singleSampleL_def, rsReplicaL_def]; refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
  obtain ⟨hLaw, hlaw⟩ := hasGaussianLaw_projFeature_and_law_eq hN w w₀
    (classStd σPos σNeg y) y hq hqQ hm hQ
  let Qmeas := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  let Fy : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun u ↦ Real.exp (-β * reweightFactor s y * ∑ a : Fin n, ℓ (u a + b) y)
  have hFy_meas : Measurable Fy := Real.measurable_exp.comp (measurable_const.mul
    (Finset.measurable_sum _ fun a _ ↦ (hℓ_meas y).comp (by fun_prop)))
  let Y : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin n) := fun p ↦ WithLp.toLp 2 (fun a ↦
    classStd σPos σNeg y * (Real.sqrt (Q - q) * p.2 a + Real.sqrt q * p.1) + labelSign y * m)
  have hY_aemeas : AEMeasurable Y Qmeas := ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin n ↦ ℝ)).symm.continuous.comp (by fun_prop)).aemeasurable
  rw [show (fun x ↦ Real.exp (-β * reweightFactor s y * ∑ a : Fin n, ℓ (linearFeature (w a) x +
        b) y)) = fun x ↦ Fy (WithLp.toLp 2 (fun a ↦ projFeature w a x)) from funext fun x ↦ by
      simp [Fy, projFeature_def], ← integral_map hLaw.aemeasurable hFy_meas.aestronglyMeasurable,
    hlaw, integral_map hY_aemeas hFy_meas.aestronglyMeasurable]
  let g : ℝ → ℝ → ℝ := fun z t ↦ Real.exp (-β * reweightFactor s y *
    singleArgLoss ℓ (rsField t z Q q m (classStd σPos σNeg y) (labelSign y * b)))
  have hg_meas : Measurable (fun q : ℝ × ℝ ↦ g q.1 q.2) := by
    simp only [g, singleArgLoss_def, rsField_def]
    exact Real.measurable_exp.comp (measurable_const.mul ((hℓ_meas true).comp (by fun_prop)))
  have hg_bound (z t) : g z t ≤ Real.exp (-β * min C 0) := Real.exp_le_exp.mpr <| by
    have h1 : 1 * min C 0 ≤ singleArgLoss ℓ
        (rsField t z Q q m (classStd σPos σNeg y) (labelSign y * b)) := by
      rw [one_mul, singleArgLoss_def]; exact (min_le_left C 0).trans (hC _ true)
    nlinarith [mul_min_le_reweight_mul hs zero_le_one h1 y, hβ]
  have hprod_eq : (fun p : ℝ × (Fin n → ℝ) ↦ Fy (Y p)) =
      fun p ↦ ∏ a : Fin n, g (labelSign y * p.1) (labelSign y * p.2 a) := by
    ext p; simp only [Fy, Y, g]; rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ ↦ ?_; congr 2; cases y
    · simp only [labelSign_false, neg_one_mul]
      rw [show classStd σPos σNeg false * (Real.sqrt (Q - q) * p.2 a + Real.sqrt q * p.1) + -m +
          b = -(rsField (-p.2 a) (-p.1) Q q m (classStd σPos σNeg false) (-b)) by
        simp [rsField_def]; ring, ← (isSymmetricLoss_iff ℓ).1 hℓ_sym _ false]
      simp [singleArgLoss_def]
    · simp only [labelSign_true, one_mul, rsField_def, singleArgLoss_def]
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ ∏ a : Fin n, g (labelSign y * p.1)
      (labelSign y * p.2 a)) Qmeas := Integrable.of_bound (Finset.measurable_prod _ fun a _ ↦
    hg_meas.comp (f := fun p : ℝ × (Fin n → ℝ) ↦ (labelSign y * p.1, labelSign y * p.2 a))
      (by fun_prop)).aestronglyMeasurable ((Real.exp (-β * min C 0)) ^ n)
    (Filter.Eventually.of_forall fun p ↦ (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦
      (Real.exp_pos _).le)).trans_le ((Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le)
        fun _ _ ↦ hg_bound _ _).trans_eq (by simp)))
  change ∫ p, _ ∂Qmeas = _; rw [hprod_eq, integral_prod _ hint_prod]
  simp_rw [fun z ↦ show ∫ t : Fin n → ℝ, (∏ a, g (labelSign y * z) (labelSign y * t a))
      ∂(Measure.pi fun _ ↦ gaussianReal 0 1) = (∫ t, g (labelSign y * z) (labelSign y * t)
      ∂gaussianReal 0 1) ^ n by simpa only [Fintype.card_fin] using
      integral_fintype_prod_eq_pow (fun t ↦ g (labelSign y * z) (labelSign y * t)) (ι := Fin n)]
  cases y
  · simp only [labelSign_false, neg_one_mul]
    have hneg (z : ℝ) : ∫ t : ℝ, g (-z) (-t) ∂gaussianReal 0 1 =
        ∫ t, g (-z) t ∂gaussianReal 0 1 := by
      have hgm : Measurable (g (-z)) := hg_meas.comp (measurable_const.prodMk measurable_id)
      rw [← integral_map (by fun_prop) hgm.aestronglyMeasurable, gaussianReal_map_neg, neg_zero]
    have houter : Measurable (fun z : ℝ ↦ (∫ t : ℝ, g z t ∂gaussianReal 0 1) ^ n) :=
      (show StronglyMeasurable (Function.uncurry fun t z ↦ g z t) from (hg_meas.comp
        measurable_swap).stronglyMeasurable).integral_prod_left.measurable.pow_const n
    simp_rw [hneg]; rw [← integral_map (by fun_prop) houter.aestronglyMeasurable,
      gaussianReal_map_neg, neg_zero]; simp only [g, labelSign_false, neg_one_mul]
  · simp only [labelSign_true, one_mul, g]

/-! ### Appendix A: Volume Computation and Gauge Shift (Eqs. 54–56) -/

/-- Exact 1D Gaussian integral evaluated in Appendix A, Eq. (54) (lines 1384–1409). -/
theorem volume_gaussian_integral_1d {A : ℝ} (hA : 0 < A) (B : ℝ) :
    ∫ w : ℝ, Real.exp (-(1 / 2 : ℝ) * A * w ^ 2 + B * w) =
      Real.sqrt (2 * Real.pi / A) * Real.exp (B ^ 2 / (2 * A)) := by
  have hcomp : (fun w : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * A * w ^ 2 + B * w)) =
      fun w : ℝ ↦ Real.exp (B ^ 2 / (2 * A)) * Real.exp (-(A / 2) * (w - B / A) ^ 2) := by
    ext w; rw [← Real.exp_add]; congr 1; field_simp [hA.ne']; ring
  rw [hcomp, integral_const_mul, integral_sub_right_eq_self
    (fun w : ℝ ↦ Real.exp (-(A / 2) * w ^ 2)) (B / A), integral_gaussian (A / 2),
    mul_comm (Real.exp _)]
  congr 1; rw [div_div_eq_mul_div, mul_comm Real.pi 2]

/-- Eq. (54) (lines 1384–1409): closed-form substitution of the inner `w`-integral inside the
per-coordinate replicated volume exponent. -/
theorem volume_inner_integral_eq54 {N n : ℕ} {Λstar Qhat qhat mhat : ℝ}
    (hA : 0 < Λstar + Qhat + qhat) (w₀ : EuclideanSpace ℝ (Fin N)) :
    (1 / 2 : ℝ) * n * Λstar + (1 / (N : ℝ)) * ∑ i : Fin N, Real.log
        (∫ z : ℝ, (∫ w : ℝ, Real.exp (-(1 / 2 : ℝ) * (Λstar + Qhat + qhat) * w ^ 2 +
          (mhat * w₀ i + Real.sqrt qhat * z) * w)) ^ n ∂gaussianReal 0 1) =
      (1 / 2 : ℝ) * n * Λstar + (1 / (N : ℝ)) * ∑ i : Fin N, Real.log
        (∫ z : ℝ, (Real.sqrt (2 * Real.pi / (Λstar + Qhat + qhat)) *
          Real.exp ((mhat * w₀ i + Real.sqrt qhat * z) ^ 2 /
            (2 * (Λstar + Qhat + qhat)))) ^ n ∂gaussianReal 0 1) := by
  simp_rw [volume_gaussian_integral_1d hA]

/-- Exact `Dz`-integral evaluation of the analytically continued `n`-th moment in Eq. (55)
for real `n` with `n * qhat < A` (`0 < A`, `0 ≤ qhat`). -/
theorem volume_z_integral_rpow_eq {A qhat B n : ℝ} (hA : 0 < A) (hq : 0 ≤ qhat)
    (hn : n * qhat < A) :
    ∫ z : ℝ, (Real.sqrt (2 * Real.pi / A) *
        Real.exp ((B + Real.sqrt qhat * z) ^ 2 / (2 * A))) ^ n ∂gaussianReal 0 1 =
      (Real.sqrt (2 * Real.pi / A)) ^ n * (A / (A - n * qhat)) ^ (1 / 2 : ℝ) *
        Real.exp (n * B ^ 2 / (2 * (A - n * qhat))) := by
  have hAn : 0 < A - n * qhat := sub_pos.mpr hn
  have hAp : 0 < (A - n * qhat) / A := div_pos hAn hA
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  let C : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi / A)) ^ n *
    Real.exp (n * B ^ 2 / (2 * A))
  have hrew : (fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
      (Real.sqrt (2 * Real.pi / A) *
        Real.exp ((B + Real.sqrt qhat * z) ^ 2 / (2 * A))) ^ n) = fun z : ℝ ↦ C *
      Real.exp (-(1 / 2 : ℝ) * ((A - n * qhat) / A) * z ^ 2 +
        (n * B * Real.sqrt qhat / A) * z) := funext fun z ↦ by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
          (Real.sqrt (2 * Real.pi / A) ^ n *
            Real.exp ((B + Real.sqrt qhat * z) ^ 2 / (2 * A) * n))
        = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi / A) ^ n *
            (Real.exp (-z ^ 2 / 2) * Real.exp ((B + Real.sqrt qhat * z) ^ 2 / (2 * A) * n)) := by
          ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (2 * Real.pi / A) ^ n *
            (Real.exp (n * B ^ 2 / (2 * A)) * Real.exp (-(1 / 2 : ℝ) * ((A - n * qhat) / A) *
              z ^ 2 + (n * B * Real.sqrt qhat / A) * z)) := by
          congr 1; rw [← Real.exp_add, ← Real.exp_add]; congr 1
          have hsq : Real.sqrt qhat ^ 2 = qhat := Real.sq_sqrt hq
          calc -z ^ 2 / 2 + (B + Real.sqrt qhat * z) ^ 2 / (2 * A) * n
              = -z ^ 2 / 2 + (B ^ 2 + 2 * B * Real.sqrt qhat * z +
                  Real.sqrt qhat ^ 2 * z ^ 2) / (2 * A) * n := by ring
            _ = -z ^ 2 / 2 + (B ^ 2 + 2 * B * Real.sqrt qhat * z + qhat * z ^ 2) /
                  (2 * A) * n := by rw [hsq]
            _ = n * B ^ 2 / (2 * A) + (-(1 / 2 : ℝ) * ((A - n * qhat) / A) * z ^ 2 +
                  (n * B * Real.sqrt qhat / A) * z) := by field_simp [hA.ne']; ring
      _ = C * Real.exp (-(1 / 2 : ℝ) * ((A - n * qhat) / A) * z ^ 2 +
            (n * B * Real.sqrt qhat / A) * z) := by simp only [C]; ring
  rw [hrew, integral_const_mul, volume_gaussian_integral_1d hAp (n * B * Real.sqrt qhat / A)]
  have hsqrt_id : (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.sqrt (2 * Real.pi / ((A - n * qhat) / A)) = (A / (A - n * qhat)) ^ (1 / 2 : ℝ) := by
    rw [div_div_eq_mul_div, mul_div_assoc, Real.sqrt_mul hpi.le, ← mul_assoc,
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hpi).ne', one_mul, Real.sqrt_eq_rpow]
  have hexp_id : Real.exp (n * B ^ 2 / (2 * A)) *
      Real.exp ((n * B * Real.sqrt qhat / A) ^ 2 / (2 * ((A - n * qhat) / A))) =
      Real.exp (n * B ^ 2 / (2 * (A - n * qhat))) := by
    rw [← Real.exp_add]; congr 1
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hq]
    field_simp [hA.ne', hAn.ne']; ring
  calc C * (Real.sqrt (2 * Real.pi / ((A - n * qhat) / A)) *
        Real.exp ((n * B * Real.sqrt qhat / A) ^ 2 / (2 * ((A - n * qhat) / A))))
      = (Real.sqrt (2 * Real.pi / A)) ^ n * ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.sqrt (2 * Real.pi / ((A - n * qhat) / A))) * (Real.exp (n * B ^ 2 / (2 * A)) *
          Real.exp ((n * B * Real.sqrt qhat / A) ^ 2 / (2 * ((A - n * qhat) / A)))) := by
        simp only [C]; ring
    _ = _ := by rw [hsqrt_id, hexp_id]

/-- Eq. (55) (lines 1411–1431): in the analytic continuation `n → 0`, the per-coordinate
log-moment average converges to `(log(2π) - log A) / 2 + (mhat^2 + qhat) / (2 A)` when
`‖w₀‖^2 = N`. -/
theorem volume_replica_limit_eq55 {N : ℕ} (hN : 0 < N) {A qhat mhat : ℝ}
    (hA : 0 < A) (hq : 0 ≤ qhat) (w₀ : EuclideanSpace ℝ (Fin N)) (hw₀ : ‖w₀‖ ^ 2 = N) :
    Tendsto (fun n : ℝ ↦ (1 / (n * (N : ℝ))) * ∑ i : Fin N, Real.log (∫ z : ℝ,
        (Real.sqrt (2 * Real.pi / A) *
          Real.exp ((mhat * w₀ i + Real.sqrt qhat * z) ^ 2 / (2 * A))) ^ n
        ∂gaussianReal 0 1))
      (𝓝[≠] 0)
      (𝓝 (Real.log (2 * Real.pi) / 2 - Real.log A / 2 + (mhat ^ 2 + qhat) / (2 * A))) := by
  let δ : ℝ := A / (qhat + 1)
  have hδ : 0 < δ := div_pos hA (by positivity)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hw₀_sum : ∑ i : Fin N, w₀ i ^ 2 = N := by
    simpa [EuclideanSpace.real_norm_sq_eq] using hw₀
  let L0 : ℝ := Real.log (2 * Real.pi) / 2 - Real.log A / 2
  have hev : (fun n : ℝ ↦ (1 / (n * (N : ℝ))) * ∑ i : Fin N, Real.log (∫ z : ℝ,
      (Real.sqrt (2 * Real.pi / A) *
        Real.exp ((mhat * w₀ i + Real.sqrt qhat * z) ^ 2 / (2 * A))) ^ n
      ∂gaussianReal 0 1)) =ᶠ[𝓝[≠] 0] fun n : ℝ ↦ L0 -
      (1 / 2 : ℝ) * (Real.log (1 - (qhat / A) * n) / n) + mhat ^ 2 / (2 * (A - n * qhat)) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
      self_mem_nhdsWithin] with n hball hn0
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hball
    have hnq : n * qhat < A := by
      have h1 : n * qhat ≤ |n| * qhat :=
        mul_le_mul_of_nonneg_right (le_abs_self n) hq
      have h2 : |n| * qhat ≤ |n| * (qhat + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg n)
      have h3 : |n| * (qhat + 1) < A := by rwa [← lt_div_iff₀ (by positivity)]
      linarith
    have hAn : 0 < A - n * qhat := sub_pos.mpr hnq
    have h1q : 0 < 1 - (qhat / A) * n := by
      rw [show 1 - (qhat / A) * n = (A - n * qhat) / A by field_simp [hA.ne']]
      exact div_pos hAn hA
    have hlog_i (i : Fin N) : Real.log (∫ z : ℝ, (Real.sqrt (2 * Real.pi / A) *
        Real.exp ((mhat * w₀ i + Real.sqrt qhat * z) ^ 2 / (2 * A))) ^ n ∂gaussianReal 0 1) =
        n * L0 - (1 / 2 : ℝ) * Real.log (1 - (qhat / A) * n) +
          n * mhat ^ 2 * w₀ i ^ 2 / (2 * (A - n * qhat)) := by
      rw [volume_z_integral_rpow_eq hA hq hnq]
      have hp1 : 0 < Real.sqrt (2 * Real.pi / A) ^ n :=
        Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (by positivity)) n
      have hp2 : 0 < (A / (A - n * qhat)) ^ (1 / 2 : ℝ) :=
        Real.rpow_pos_of_pos (div_pos hA hAn) _
      rw [Real.log_mul (mul_pos hp1 hp2).ne' (Real.exp_pos _).ne',
        Real.log_mul hp1.ne' hp2.ne', Real.log_rpow (Real.sqrt_pos.mpr (by positivity)),
        Real.log_rpow (div_pos hA hAn), Real.log_exp, Real.sqrt_eq_rpow,
        Real.log_rpow (div_pos (by positivity) hA), Real.log_div (by positivity) hA.ne',
        show A / (A - n * qhat) = (1 - (qhat / A) * n)⁻¹ by field_simp [hA.ne', hAn.ne'],
        Real.log_inv]
      dsimp only [L0]; ring
    simp_rw [hlog_i, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, show (fun i : Fin N ↦ n * mhat ^ 2 * w₀ i ^ 2 /
        (2 * (A - n * qhat))) = fun i : Fin N ↦ (n * mhat ^ 2 / (2 * (A - n * qhat))) *
        w₀ i ^ 2 from funext fun _ ↦ by ring, ← Finset.mul_sum, hw₀_sum]
    have hn0' : n ≠ 0 := hn0
    set Lq := Real.log (1 - (qhat / A) * n)
    field_simp [hn0', hN0, hAn.ne']
  have hslope : Tendsto (fun n : ℝ ↦ Real.log (1 - (qhat / A) * n) / n) (𝓝[≠] 0)
      (𝓝 (-(qhat / A))) := by
    have hd : HasDerivAt (fun n : ℝ ↦ Real.log (1 - (qhat / A) * n)) (-(qhat / A)) 0 := by
      have hlin : HasDerivAt (fun n : ℝ ↦ 1 - (qhat / A) * n) (-(qhat / A)) 0 := by
        simpa using (hasDerivAt_const 0 (1 : ℝ)).fun_sub ((hasDerivAt_id' (0 : ℝ)).const_mul
          (qhat / A))
      simpa using hlin.log (by norm_num)
    simpa [div_eq_inv_mul] using hd.tendsto_slope_zero
  have hcont : ContinuousAt (fun n : ℝ ↦ mhat ^ 2 / (2 * (A - n * qhat))) 0 :=
    continuousAt_const.div (continuousAt_const.mul (continuousAt_const.sub
      (continuousAt_id.mul continuousAt_const))) (by simp [hA.ne'])
  have hlim : Tendsto (fun n : ℝ ↦ L0 - (1 / 2 : ℝ) * (Real.log (1 - (qhat / A) * n) / n) +
      mhat ^ 2 / (2 * (A - n * qhat))) (𝓝[≠] 0)
      (𝓝 (L0 - (1 / 2 : ℝ) * (-(qhat / A)) + mhat ^ 2 / (2 * (A - 0 * qhat)))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul hslope)).add
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  refine (hlim.congr' hev.symm).trans_eq ?_; congr 1; dsimp only [L0]; field_simp [hA.ne']; ring

/-- Pre-gauge-shift replica volume exponent `Φ_V(Q, q, m; Λ*, Q̂, q̂, m̂)` from Eq. (56). -/
noncomputable def volumeExponentPreShift (Q q m Λstar Qhat qhat mhat : ℝ) : ℝ :=
  Qhat * Q / 2 + qhat * q / 2 - mhat * m + Λstar / 2 +
    Real.log (2 * Real.pi) / 2 - Real.log (Λstar + Qhat + qhat) / 2 +
    (mhat ^ 2 + qhat) / (2 * (Λstar + Qhat + qhat))

lemma volumeExponentPreShift_def (Q q m Λstar Qhat qhat mhat : ℝ) :
    volumeExponentPreShift Q q m Λstar Qhat qhat mhat =
      Qhat * Q / 2 + qhat * q / 2 - mhat * m + Λstar / 2 +
        Real.log (2 * Real.pi) / 2 - Real.log (Λstar + Qhat + qhat) / 2 +
        (mhat ^ 2 + qhat) / (2 * (Λstar + Qhat + qhat)) := by rfl

/-- Replica entropy functional `lim (1/(nN)) log V(1, q, m)` from Eq. (27). -/
noncomputable def rsEntropyFunctional (q m Qhat qhat mhat : ℝ) : ℝ :=
  Qhat / 2 + qhat * q / 2 - mhat * m + Real.log (2 * Real.pi) / 2 -
    Real.log (Qhat + qhat) / 2 + (mhat ^ 2 + qhat) / (2 * (Qhat + qhat))

lemma rsEntropyFunctional_def (q m Qhat qhat mhat : ℝ) :
    rsEntropyFunctional q m Qhat qhat mhat =
      Qhat / 2 + qhat * q / 2 - mhat * m + Real.log (2 * Real.pi) / 2 -
        Real.log (Qhat + qhat) / 2 + (mhat ^ 2 + qhat) / (2 * (Qhat + qhat)) := by rfl

/-- Gauge shift `Q̂ ↦ Q̂ - Λ*` in Eq. (56) (lines 1448–1449): separates the `Λ*`-dependence
into `(-(1/2) Q + 1/2) Λ*`. -/
theorem volumeExponentPreShift_gauge_shift (Q q m Λstar Qhat qhat mhat : ℝ) :
    volumeExponentPreShift Q q m Λstar (Qhat - Λstar) qhat mhat =
      (-(1 / 2 : ℝ) * Q + 1 / 2) * Λstar +
        (Qhat * Q / 2 + qhat * q / 2 - mhat * m + Real.log (2 * Real.pi) / 2 -
          Real.log (Qhat + qhat) / 2 + (mhat ^ 2 + qhat) / (2 * (Qhat + qhat))) := by
  simp only [volumeExponentPreShift_def, show Λstar + (Qhat - Λstar) + qhat = Qhat + qhat by ring]
  ring

/-- Stationarity w.r.t. `Λ*` after the gauge shift in Eq. (56) forces `Q = 1`. -/
theorem hasDerivAt_volumeExponentPreShift_gauge_shift (Q q m Λstar Qhat qhat mhat : ℝ) :
    HasDerivAt (fun x ↦ volumeExponentPreShift Q q m x (Qhat - x) qhat mhat)
        (-(1 / 2 : ℝ) * Q + 1 / 2) Λstar ∧
      (deriv (fun x ↦ volumeExponentPreShift Q q m x (Qhat - x) qhat mhat) Λstar = 0 ↔
        Q = 1) := by
  have hd : HasDerivAt (fun x ↦ volumeExponentPreShift Q q m x (Qhat - x) qhat mhat)
      (-(1 / 2 : ℝ) * Q + 1 / 2) Λstar := by
    simp_rw [volumeExponentPreShift_gauge_shift]
    simpa only [mul_one] using
      ((hasDerivAt_id' Λstar).const_mul (-(1 / 2 : ℝ) * Q + 1 / 2)).add_const
        (Qhat * Q / 2 + qhat * q / 2 - mhat * m + Real.log (2 * Real.pi) / 2 -
          Real.log (Qhat + qhat) / 2 + (mhat ^ 2 + qhat) / (2 * (Qhat + qhat)))
  exact ⟨hd, by rw [hd.deriv]; constructor <;> intro h <;> linarith⟩

/-- At `Q = 1`, the gauge-shifted Eq. (56) expression reduces identically to Eq. (27). -/
theorem volumeExponentPreShift_eq_rsEntropyFunctional (q m Λstar Qhat qhat mhat : ℝ) :
    volumeExponentPreShift 1 q m Λstar (Qhat - Λstar) qhat mhat =
      rsEntropyFunctional q m Qhat qhat mhat := by
  rw [volumeExponentPreShift_gauge_shift, rsEntropyFunctional_def]; ring

/-- Decomposition of `rsFreeEnergyFunctional` (Eq. 28) into Eq. (27) entropy plus Eq. (23)
log-moment term. -/
theorem rsFreeEnergyFunctional_eq_rsEntropyFunctional_add (ℓ : ℝ → ℝ)
    (β α b s r σPos σNeg Qhat qhat mhat q m : ℝ) :
    rsFreeEnergyFunctional ℓ β α b s r σPos σNeg Qhat qhat mhat q m =
      -β⁻¹ * (rsEntropyFunctional q m Qhat qhat mhat +
        α * ∑ y : Bool, classPriorProb r y * ∫ z : ℝ, Real.log
          (∫ t : ℝ, Real.exp (-β * reweightFactor s y *
            ℓ (rsField t z 1 q m (classStd σPos σNeg y) (labelSign y * b)))
            ∂gaussianReal 0 1) ∂gaussianReal 0 1) := by
  rw [rsFreeEnergyFunctional_def, rsEntropyFunctional_def]

/-! ### Appendix B: Finite-`n` Hubbard–Stratonovich and Gaussian Channel -/

private lemma sum_inner_eq_sum_norm_sq_add_two_mul_sum_lt {N n : ℕ}
    (w : Fin n → EuclideanSpace ℝ (Fin N)) : ∑ a : Fin n, ∑ b : Fin n, ⟪w a, w b⟫_ℝ =
      ∑ a : Fin n, ‖w a‖ ^ 2 + 2 * ∑ a : Fin n, ∑ b : Fin n with a < b, ⟪w a, w b⟫_ℝ := by
  have h1 (a b : Fin n) : ⟪w a, w b⟫_ℝ = (if a = b then ‖w a‖ ^ 2 else 0) +
      (if b < a then ⟪w a, w b⟫_ℝ else 0) + (if a < b then ⟪w a, w b⟫_ℝ else 0) := by
    rcases lt_trichotomy a b with h | rfl | h <;>
      [simp [h.ne, h.not_gt, h]; simp; simp [h.ne', not_lt.mpr h.le, h]]
  have hlt : ∑ a : Fin n, ∑ b : Fin n, (if b < a then ⟪w a, w b⟫_ℝ else 0) =
      ∑ a : Fin n, ∑ b : Fin n, (if a < b then ⟪w a, w b⟫_ℝ else 0) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦
      by split_ifs <;> [exact real_inner_comm _ _; rfl]
  have hdiag (a : Fin n) : (∑ b : Fin n, if a = b then ‖w a‖ ^ 2 else 0) = ‖w a‖ ^ 2 := by simp
  rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ h1 a b]
  simp only [Finset.sum_add_distrib, hdiag, Finset.sum_filter, hlt]; ring
private lemma norm_sq_sub_smul {N : ℕ} (z v : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    ‖z - c • v‖ ^ 2 = ‖z‖ ^ 2 - 2 * c * ⟪v, z⟫_ℝ + c ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
    real_inner_comm]; ring

/-- Exponent completion identity for the Appendix B Hubbard–Stratonovich step (Eq. 57). -/
theorem hubbardStratonovich_exponent_algebra {N n : ℕ} {Qhat qhat mhat : ℝ} (hq : 0 < qhat)
    (w₀ : EuclideanSpace ℝ (Fin N)) (w : Fin n → EuclideanSpace ℝ (Fin N)) :
    -(Qhat / 2) * ∑ a : Fin n, ‖w a‖ ^ 2 + mhat * ∑ a : Fin n, ⟪w₀, w a⟫_ℝ +
        qhat * ∑ a : Fin n, ∑ b : Fin n with a < b, ⟪w a, w b⟫_ℝ =
      (1 / 2 : ℝ) * ‖(mhat / Real.sqrt qhat) • w₀ + Real.sqrt qhat • ∑ a : Fin n, w a‖ ^ 2 -
        mhat ^ 2 / (2 * qhat) * ‖w₀‖ ^ 2 - ((Qhat + qhat) / 2) * ∑ a : Fin n, ‖w a‖ ^ 2 := by
  have hcross : ⟪(mhat / Real.sqrt qhat) • w₀, Real.sqrt qhat • ∑ a : Fin n, w a⟫_ℝ =
      mhat * ∑ a : Fin n, ⟪w₀, w a⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_sum]
    field_simp [(Real.sqrt_pos.mpr hq).ne']
  have hsum : ‖∑ a : Fin n, w a‖ ^ 2 = ∑ a : Fin n, ‖w a‖ ^ 2 +
      2 * ∑ a : Fin n, ∑ b : Fin n with a < b, ⟪w a, w b⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]
    exact sum_inner_eq_sum_norm_sq_add_two_mul_sum_lt w
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, hcross, hsum, div_pow, Real.sq_sqrt hq.le]; field_simp [hq.ne']; ring

/-- Lebesgue integral form of the Euclidean Hubbard–Stratonovich identity (Eq. 58). -/
theorem hubbardStratonovich_lebesgue {N : ℕ} {c : ℝ} (hc : 0 < c) (a : EuclideanSpace ℝ (Fin N)) :
    (c / (2 * Real.pi)) ^ ((N : ℝ) / 2) *
        ∫ z : EuclideanSpace ℝ (Fin N), Real.exp (-c * ‖z‖ ^ 2 / 2 + c * ⟪a, z⟫_ℝ) =
      Real.exp (c * ‖a‖ ^ 2 / 2) := by
  have hC := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (by simpa using half_pos hc : 0 < ((c / 2 : ℝ) : ℂ).re) (c : ℂ) a
  have h_re : (∫ z : EuclideanSpace ℝ (Fin N), Real.exp (-c * ‖z‖ ^ 2 / 2 + c * ⟪a, z⟫_ℝ)) =
      (2 * Real.pi / c) ^ ((N : ℝ) / 2) * Real.exp (c * ‖a‖ ^ 2 / 2) := by
    rw [← Complex.ofReal_inj]; change Complex.ofRealLI _ = _
    rw [← Complex.ofRealLI.integral_comp_comm]
    simp_rw [Complex.ofRealLI_apply, Complex.ofReal_exp,
      show ∀ z : EuclideanSpace ℝ (Fin N), ((-c * ‖z‖ ^ 2 / 2 + c * ⟪a, z⟫_ℝ : ℝ) : ℂ) =
        -((c / 2 : ℝ) : ℂ) * ‖z‖ ^ 2 + (c : ℂ) * ⟪a, z⟫_ℝ by intro z; push_cast; ring]
    rw [hC, show (Real.pi : ℂ) / ((c / 2 : ℝ) : ℂ) = ((2 * Real.pi / c : ℝ) : ℂ) by
        push_cast; field_simp [hc.ne'], show (c : ℂ) ^ 2 * (‖a‖ : ℂ) ^ 2 / (4 * ((c / 2 : ℝ) : ℂ))
        = ((c * ‖a‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; field_simp [hc.ne']; ring,
      show (Fintype.card (Fin N) : ℂ) / 2 = (((N : ℝ) / 2 : ℝ) : ℂ) by simp,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  rw [h_re, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), show c / (2 * Real.pi) *
    (2 * Real.pi / c) = 1 by field_simp [hc.ne', Real.pi_ne_zero], Real.one_rpow, one_mul]

/-- Gaussian noise measure form of the Euclidean Hubbard–Stratonovich identity (Eq. 58). -/
theorem hubbardStratonovich_euclidean {N : ℕ} {c : ℝ} (hc : 0 < c)
    (a : EuclideanSpace ℝ (Fin N)) : Real.exp (c * ‖a‖ ^ 2 / 2) =
      ∫ z, Real.exp (c * ⟪a, z⟫_ℝ) ∂(gaussianNoiseMeasure N (1 / Real.sqrt c)) := by
  symm; rw [gaussianNoiseMeasure_def, integral_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x ↦ (ENNReal.ofReal ((2 * Real.pi) ^ (-(Fintype.card (Fin N) : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / 2))).toReal • Real.exp (c * ⟪a, (1 / Real.sqrt c) • x⟫_ℝ)) =
      fun x ↦ (1 / (2 * Real.pi)) ^ ((N : ℝ) / 2) * Real.exp (-1 * ‖x‖ ^ 2 / 2 +
        1 * ⟪Real.sqrt c • a, x⟫_ℝ) from funext fun x ↦ by
        rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, real_inner_smul_right,
          real_inner_smul_left, Fintype.card_fin,
          show (2 * Real.pi) ^ (-(N : ℝ) / 2) = (1 / (2 * Real.pi)) ^ ((N : ℝ) / 2) by
            rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), one_div],
          mul_assoc, ← Real.exp_add, show c * ((1 / Real.sqrt c) * ⟪a, x⟫_ℝ) =
            1 * (Real.sqrt c * ⟪a, x⟫_ℝ) by
            calc c * ((1 / Real.sqrt c) * ⟪a, x⟫_ℝ) = (Real.sqrt c * Real.sqrt c) *
                    ((1 / Real.sqrt c) * ⟪a, x⟫_ℝ) := by rw [Real.mul_self_sqrt hc.le]
              _ = _ := by field_simp [(Real.sqrt_pos.mpr hc).ne']]; congr 2; ring,
    integral_const_mul, hubbardStratonovich_lebesgue zero_lt_one (Real.sqrt c • a)]
  simp only [one_mul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg c), mul_pow,
    Real.sq_sqrt hc.le]

/-- Repaired intermediate Gaussian integral form of the replica exponent (lines 1482–1488),
correcting the printed `+\hat{m}\bm{w}_0^\top\bm{z}` typo to
`+(\hat{m}/\hat{q})\bm{w}_0^\top\bm{z}`. -/
theorem replicaExponent_eq_repaired_intermediate {N n : ℕ} {Qhat qhat mhat : ℝ} (hq : 0 < qhat)
    (w₀ : EuclideanSpace ℝ (Fin N)) (w : Fin n → EuclideanSpace ℝ (Fin N)) :
    Real.exp (-(Qhat / 2) * ∑ a : Fin n, ‖w a‖ ^ 2 + mhat * ∑ a : Fin n, ⟪w₀, w a⟫_ℝ +
        qhat * ∑ a : Fin n, ∑ b : Fin n with a < b, ⟪w a, w b⟫_ℝ) =
      (1 / (2 * Real.pi * qhat)) ^ ((N : ℝ) / 2) * ∫ z : EuclideanSpace ℝ (Fin N),
        Real.exp (-1 / (2 * qhat) * ‖z‖ ^ 2 - mhat ^ 2 / (2 * qhat) * ‖w₀‖ ^ 2 +
          (mhat / qhat) * ⟪w₀, z⟫_ℝ + ∑ a : Fin n, ⟪w a, z⟫_ℝ -
          (Qhat + qhat) / 2 * ∑ a : Fin n, ‖w a‖ ^ 2) := by
  rw [hubbardStratonovich_exponent_algebra hq]
  let S := (mhat / Real.sqrt qhat) • w₀ + Real.sqrt qhat • ∑ a : Fin n, w a
  let aVec := mhat • w₀ + qhat • ∑ a : Fin n, w a
  have ha_eq : aVec = Real.sqrt qhat • S := by
    rw [smul_add, smul_smul, smul_smul, Real.mul_self_sqrt hq.le]
    simp [aVec, mul_div_cancel₀ _ (Real.sqrt_pos.mpr hq).ne']
  have hhs := hubbardStratonovich_lebesgue (one_div_pos.mpr hq) aVec
  rw [show (1 / qhat) * ‖aVec‖ ^ 2 / 2 = (1 / 2 : ℝ) * ‖S‖ ^ 2 by
      rw [ha_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg qhat), mul_pow,
        Real.sq_sqrt hq.le]; field_simp [hq.ne'], show (1 / qhat) / (2 * Real.pi) =
      1 / (2 * Real.pi * qhat) by field_simp [hq.ne', Real.pi_ne_zero]] at hhs
  rw [show (1 / 2 : ℝ) * ‖S‖ ^ 2 - mhat ^ 2 / (2 * qhat) * ‖w₀‖ ^ 2 - ((Qhat + qhat) / 2) *
        ∑ a : Fin n, ‖w a‖ ^ 2 = -(mhat ^ 2 / (2 * qhat) * ‖w₀‖ ^ 2 + ((Qhat + qhat) / 2) *
          ∑ a : Fin n, ‖w a‖ ^ 2) + (1 / 2 : ℝ) * ‖S‖ ^ 2 by ring, Real.exp_add, ← hhs,
    mul_left_comm, ← integral_const_mul]
  refine congr_arg _ (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_))
  dsimp only; rw [← Real.exp_add]; congr 1
  rw [show (1 / qhat) * ⟪aVec, z⟫_ℝ = (mhat / qhat) * ⟪w₀, z⟫_ℝ + ∑ a : Fin n, ⟪w a, z⟫_ℝ by
    simp only [aVec, inner_add_left, real_inner_smul_left, sum_inner]; field_simp [hq.ne']]; ring

/-- Gaussian-channel factorized replica exponent identity (Eq. 59, lines 1490–1495). -/
theorem replicaExponent_eq_gaussianChannelIntegral {N n : ℕ} {Qhat qhat mhat : ℝ} (hq : 0 < qhat)
    (w₀ : EuclideanSpace ℝ (Fin N)) (w : Fin n → EuclideanSpace ℝ (Fin N)) :
    Real.exp (-(Qhat / 2) * ∑ a : Fin n, ‖w a‖ ^ 2 + mhat * ∑ a : Fin n, ⟪w₀, w a⟫_ℝ +
        qhat * ∑ a : Fin n, ∑ b : Fin n with a < b, ⟪w a, w b⟫_ℝ) =
      (1 / (2 * Real.pi * qhat)) ^ ((N : ℝ) / 2) * ∫ z : EuclideanSpace ℝ (Fin N),
        Real.exp (-1 / (2 * qhat) * ‖z - mhat • w₀‖ ^ 2) * (∏ a : Fin n,
          Real.exp (-1 / (2 * qhat) * ‖z - qhat • w a‖ ^ 2 - Qhat / 2 * ‖w a‖ ^ 2)) *
          Real.exp ((n : ℝ) / (2 * qhat) * ‖z‖ ^ 2) := by
  rw [replicaExponent_eq_repaired_intermediate hq w₀ w]
  refine congr_arg _ (integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_))
  dsimp only; rw [← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]; congr 1
  simp_rw [fun a : Fin n ↦ show -1 / (2 * qhat) * ‖z - qhat • w a‖ ^ 2 - Qhat / 2 * ‖w a‖ ^ 2 =
      -1 / (2 * qhat) * ‖z‖ ^ 2 + ⟪w a, z⟫_ℝ - (Qhat + qhat) / 2 * ‖w a‖ ^ 2 by
    rw [norm_sq_sub_smul]; field_simp [hq.ne']; ring, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    norm_sq_sub_smul]; field_simp [hq.ne']; ring

/-- Counterexample showing the literal printed line 1485 expression fails under all standing
hypotheses (`N = 1, n = 1, Qhat = 1, qhat = 2, mhat = 1, w₀ = ![1], w = fun _ ↦ w₀`). -/
theorem appendixB_line1485_printed_counterexample :
    let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let w : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ w₀
    let Qhat : ℝ := 1; let qhat : ℝ := 2; let mhat : ℝ := 1
    0 < qhat ∧ ‖w₀‖ ^ 2 = (1 : ℝ) ∧ (∀ a : Fin 1, ‖w a‖ ^ 2 = (1 : ℝ)) ∧
      Real.exp (-(Qhat / 2) * ∑ a : Fin 1, ‖w a‖ ^ 2 + mhat * ∑ a : Fin 1, ⟪w₀, w a⟫_ℝ +
          qhat * ∑ a : Fin 1, ∑ b : Fin 1 with a < b, ⟪w a, w b⟫_ℝ) ≠
        (1 / (2 * Real.pi * qhat)) ^ ((1 : ℝ) / 2) * ∫ z : EuclideanSpace ℝ (Fin 1),
          Real.exp (-1 / (2 * qhat) * ‖z‖ ^ 2 - mhat ^ 2 / (2 * qhat) * ‖w₀‖ ^ 2 +
            mhat * ⟪w₀, z⟫_ℝ + ∑ a : Fin 1, ⟪w a, z⟫_ℝ -
            (Qhat + qhat) / 2 * ∑ a : Fin 1, ‖w a‖ ^ 2) := by
  intro w₀ w Qhat qhat mhat
  have hq : (0 : ℝ) < qhat := by norm_num [qhat]
  have hw₀ : ‖w₀‖ ^ 2 = (1 : ℝ) := by simp [w₀, EuclideanSpace.real_norm_sq_eq]
  have hw : ∀ a : Fin 1, ‖w a‖ ^ 2 = (1 : ℝ) := fun _ ↦ hw₀
  refine ⟨hq, hw₀, hw, ?_⟩
  have hinner : ⟪w₀, w₀⟫_ℝ = 1 := by simpa [real_inner_self_eq_norm_sq] using hw₀
  have hhs := hubbardStratonovich_lebesgue (by norm_num : (0 : ℝ) < 1 / 2) ((4 : ℝ) • w₀)
  simp only [Nat.cast_one, Fin.sum_univ_one, Qhat, qhat, mhat, w, hw₀, hinner] at hhs ⊢
  simp_rw [fun z : EuclideanSpace ℝ (Fin 1) ↦ show Real.exp (-1 / (2 * 2) * ‖z‖ ^ 2 -
      1 ^ 2 / (2 * 2) * 1 + 1 * ⟪w₀, z⟫_ℝ + ⟪w₀, z⟫_ℝ - (1 + 2) / 2 * 1) =
      Real.exp (-(7 / 4 : ℝ)) * Real.exp
        (-(1 / 2 : ℝ) * ‖z‖ ^ 2 / 2 + (1 / 2 : ℝ) * ⟪(4 : ℝ) • w₀, z⟫_ℝ) by
      rw [← Real.exp_add]; congr 1; rw [real_inner_smul_left]; ring, integral_const_mul]
  rw [show (1 / (2 * Real.pi * 2) : ℝ) ^ ((1 : ℝ) / 2) = ((1 / 2 : ℝ) / (2 * Real.pi)) ^
      ((1 : ℝ) / 2) by congr 1; ring, mul_left_comm, hhs, show ‖(4 : ℝ) • w₀‖ ^ 2 = 16 by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, hw₀]; norm_num, ← Real.exp_add]
  refine ne_of_lt (Real.exp_lt_exp.mpr ?_)
  rw [Finset.sum_eq_zero (s := Finset.filter (fun b : Fin 1 ↦ 0 < b) Finset.univ)
    (fun b hb ↦ absurd (Finset.mem_filter.mp hb).2 (Fin.not_lt.mpr (le_of_eq (Fin.eq_zero b))))]
  norm_num

/-- Posterior kernel `p(w | z) = N((Qhat + qhat)⁻¹ z, (Qhat + qhat)⁻¹ I_N)` from Appendix B. -/
noncomputable def gaussianChannelPosteriorKernel (N : ℕ) (Qhat qhat : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N)) :=
  ⟨fun z ↦ multivariateGaussian ((Qhat + qhat)⁻¹ • z)
      ((Qhat + qhat)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)),
    measurable_multivariateGaussian.comp ((measurable_const_smul _).prodMk measurable_const)⟩
lemma gaussianChannelPosteriorKernel_apply (N : ℕ) (Qhat qhat : ℝ)
    (z : EuclideanSpace ℝ (Fin N)) : gaussianChannelPosteriorKernel N Qhat qhat z =
      multivariateGaussian ((Qhat + qhat)⁻¹ • z)
        ((Qhat + qhat)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl

/-- Joint distribution of `(z, (w, w'))` in the Appendix B Gaussian channel. -/
noncomputable def gaussianChannelJointMeasure (N : ℕ) (Qhat qhat mhat : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) : Measure (EuclideanSpace ℝ (Fin N) ×
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :=
  ((gaussianNoiseMeasure N (Real.sqrt qhat)).map (fun n ↦ mhat • w₀ + n)) ⊗ₘ
    (gaussianChannelPosteriorKernel N Qhat qhat ×ₖ gaussianChannelPosteriorKernel N Qhat qhat)
lemma gaussianChannelJointMeasure_def (N : ℕ) (Qhat qhat mhat : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin N)) : gaussianChannelJointMeasure N Qhat qhat mhat w₀ =
      ((gaussianNoiseMeasure N (Real.sqrt qhat)).map (fun n ↦ mhat • w₀ + n)) ⊗ₘ
        (gaussianChannelPosteriorKernel N Qhat qhat ×ₖ
          gaussianChannelPosteriorKernel N Qhat qhat) := by rfl

private lemma integral_inner_multivariateGaussian {N : ℕ}
    (m w₀ : EuclideanSpace ℝ (Fin N)) (S : Matrix (Fin N) (Fin N) ℝ) :
    ∫ x, ⟪x, w₀⟫_ℝ ∂multivariateGaussian m S = ⟪m, w₀⟫_ℝ := by
  rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x, w₀⟫_ℝ) = fun x ↦ ⟪w₀, x⟫_ℝ from
      funext fun x ↦ (real_inner_comm x w₀).symm, real_inner_comm w₀ m]
  simpa [integral_id_multivariateGaussian, innerSL_apply_apply] using
    (innerSL ℝ w₀).integral_comp_id_comm
      (IsGaussian.integrable_id (μ := multivariateGaussian m S))
private lemma integral_norm_sq_multivariateGaussian_smul_one {N : ℕ}
    (m : EuclideanSpace ℝ (Fin N)) {v : ℝ} (hv : 0 ≤ v) :
    ∫ x, ‖x‖ ^ 2 ∂multivariateGaussian m (v • (1 : Matrix (Fin N) (Fin N) ℝ)) =
      ‖m‖ ^ 2 + (N : ℝ) * v := by
  have hmem (i : Fin N) : MemLp (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) 2
      (multivariateGaussian m (v • (1 : Matrix (Fin N) (Fin N) ℝ))) :=
    IsGaussian.memLp_dual _ (EuclideanSpace.proj (𝕜 := ℝ) i) 2 (by simp)
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ ↦ by simpa [pow_two] using (hmem i).integrable_sq]
  simp_rw [fun i : Fin N ↦ show ∫ x : EuclideanSpace ℝ (Fin N), x i ^ 2 ∂multivariateGaussian m
      (v • 1) = m i ^ 2 + v by
    have hvar := variance_eval_multivariateGaussian (μ := m) (Matrix.PosSemidef.one.smul hv) i
    rw [variance_eq_sub (hmem i), TauCeti.Probability.integral_eval_multivariateGaussian]
      at hvar; simp at hvar; linarith]
  simp [Finset.sum_add_distrib, nsmul_eq_mul]
private lemma gaussianNoise_add_eq_multivariateGaussian {N : ℕ} {qhat : ℝ} (hq : 0 ≤ qhat)
    (mhat : ℝ) (w₀ : EuclideanSpace ℝ (Fin N)) :
    (gaussianNoiseMeasure N (Real.sqrt qhat)).map (fun n ↦ mhat • w₀ + n) =
      multivariateGaussian (mhat • w₀) (qhat • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  have := isGaussian_gaussianNoiseMeasure N (Real.sqrt qhat); refine IsGaussian.ext ?_ ?_
  · have hi : Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt qhat • x)
        (stdGaussian _) := Integrable.smul (Real.sqrt qhat) IsGaussian.integrable_id
    rw [integral_id_multivariateGaussian', gaussianNoiseMeasure_eq_map_clm,
      Measure.map_map (by fun_prop) (by fun_prop)]
    change ∫ x, x ∂((stdGaussian _).map (fun x ↦ mhat • w₀ + Real.sqrt qhat • x)) = _
    rw [integral_map (by fun_prop) (by fun_prop), integral_add (integrable_const _) hi,
      integral_const, probReal_univ, one_smul, integral_smul, integral_id_stdGaussian]; simp
  · ext u v; rw [covarianceBilin_map_const_add, gaussianNoiseMeasure_eq_map_clm,
      covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
      covarianceBilin_multivariateGaussian (Matrix.PosSemidef.one.smul hq), adjoint_smul_id,
      adjoint_smul_id, innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right,
      ← mul_assoc, Real.mul_self_sqrt hq, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, PiLp.inner_apply, dotProduct]
    simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma integrable_inner_of_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N : ℕ} {f g : α → EuclideanSpace ℝ (Fin N)} (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun a ↦ ‖f a‖ ^ 2) μ) (hg2 : Integrable (fun a ↦ ‖g a‖ ^ 2) μ) :
    Integrable (fun a ↦ ⟪f a, g a⟫_ℝ) μ :=
  Integrable.mono' ((hf2.add hg2).div_const 2) (by fun_prop)
    (Filter.Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using
      (abs_real_inner_le_norm (f a) (g a)).trans (by nlinarith [sq_nonneg (‖f a‖ - ‖g a‖)]))

/-- Posterior moment identities in the Appendix B Gaussian channel (Eqs. 60–62,
lines 1511–1526). -/
theorem gaussianChannel_posterior_moments {N : ℕ} (hN : 0 < N) {Qhat qhat mhat : ℝ}
    (hq : 0 < qhat) (hQq : 0 < Qhat + qhat) {w₀ : EuclideanSpace ℝ (Fin N)} (hw₀ : ‖w₀‖ ^ 2 = N) :
    let P := gaussianChannelJointMeasure N Qhat qhat mhat w₀
    ((∫ p, ⟪p.2.1, w₀⟫_ℝ ∂P) / N = mhat / (Qhat + qhat)) ∧
      ((∫ p, ‖p.2.1‖ ^ 2 ∂P) / N = (Qhat + 2 * qhat + mhat ^ 2) / (Qhat + qhat) ^ 2) ∧
      ((∫ p, ⟪p.2.1, p.2.2⟫_ℝ ∂P) / N = (mhat ^ 2 + qhat) / (Qhat + qhat) ^ 2) := by
  intro P; let κ := gaussianChannelPosteriorKernel N Qhat qhat
  have : IsMarkovKernel κ :=
    ⟨fun z ↦ by rw [gaussianChannelPosteriorKernel_apply]; infer_instance⟩
  let μz := (gaussianNoiseMeasure N (Real.sqrt qhat)).map (fun n ↦ mhat • w₀ + n)
  have hP_def : P = μz ⊗ₘ (κ ×ₖ κ) := rfl; have hμz_eq : μz = multivariateGaussian (mhat • w₀)
    (qhat • 1) := gaussianNoise_add_eq_multivariateGaussian hq.le mhat w₀
  have : IsProbabilityMeasure μz := hμz_eq ▸ inferInstance
  have : IsProbabilityMeasure P := ⟨by rw [hP_def, Measure.compProd_apply_univ, measure_univ]⟩
  have hκ_sq (z) : ∫ w, ‖w‖ ^ 2 ∂κ z =
      (Qhat + qhat)⁻¹ ^ 2 * ‖z‖ ^ 2 + (N : ℝ) * (Qhat + qhat)⁻¹ := by
    rw [gaussianChannelPosteriorKernel_apply, integral_norm_sq_multivariateGaussian_smul_one _
      (inv_nonneg.mpr hQq.le), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hQq.le), mul_pow]
  have hμz_sq : ∫ z, ‖z‖ ^ 2 ∂μz = (mhat ^ 2 + qhat) * N := by
    rw [hμz_eq, integral_norm_sq_multivariateGaussian_smul_one _ hq.le, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hw₀]; ring
  have hμz_nsq : Integrable (fun z ↦ ‖z‖ ^ 2) μz :=
    (show MemLp id 2 μz from hμz_eq ▸ IsGaussian.memLp_two_id).norm.integrable_sq
  have hκ_int (z) : Integrable (fun w : EuclideanSpace ℝ (Fin N) ↦ ‖w‖ ^ 2) (κ z) :=
    (show MemLp id 2 (κ z) from gaussianChannelPosteriorKernel_apply N Qhat qhat z ▸
      IsGaussian.memLp_two_id).norm.integrable_sq
  have hP_sq (f : _ × _ → EuclideanSpace ℝ (Fin N)) (hf : Measurable f)
      (hf_law : ∀ z, ((κ z).prod (κ z)).map f = κ z) :
      Integrable (fun p : _ × (_ × _) ↦ ‖f p.2‖ ^ 2) P :=
    (hP_def ▸ Measure.integrable_compProd_iff ((hf.comp measurable_snd).norm.pow_const
      2).aestronglyMeasurable).2 ⟨Filter.Eventually.of_forall fun z ↦ (Kernel.prod_apply κ κ
      z).symm ▸ (integrable_map_measure (by fun_prop) hf.aemeasurable).mp (hf_law z ▸ hκ_int z),
      by have hint_eq (z) : ∫ p : _ × _, ‖‖f (z, p).2‖ ^ 2‖ ∂(κ ×ₖ κ) z =
            (Qhat + qhat)⁻¹ ^ 2 * ‖z‖ ^ 2 + (N : ℝ) * (Qhat + qhat)⁻¹ := by
           dsimp only; simp only [Real.norm_of_nonneg (sq_nonneg _), Kernel.prod_apply, ← hκ_sq z]
           conv_rhs => rw [← hf_law z, integral_map hf.aemeasurable (by fun_prop)]
         exact ((hμz_nsq.const_mul _).add (integrable_const _)).congr
           (Filter.Eventually.of_forall fun z ↦ (hint_eq z).symm)⟩
  have hP_sq1 := hP_sq Prod.fst measurable_fst fun _ ↦ Measure.fst_prod
  have hP_sq2 := hP_sq Prod.snd measurable_snd fun _ ↦ Measure.snd_prod
  have hP_w₀ := integrable_inner_of_norm_sq (g := fun _ ↦ w₀) (by fun_prop) measurable_const
    hP_sq1 (integrable_const _)
  have hP_ww' := integrable_inner_of_norm_sq (by fun_prop) (by fun_prop) hP_sq1 hP_sq2
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; have hQq0 : Qhat + qhat ≠ 0 := hQq.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [hP_def, Measure.integral_compProd (hP_def ▸ hP_w₀)]; dsimp only [κ]
    simp only [Kernel.prod_apply, integral_fun_fst (fun w ↦ ⟪w, w₀⟫_ℝ), probReal_univ, one_smul,
      gaussianChannelPosteriorKernel_apply, hμz_eq, integral_inner_multivariateGaussian,
      real_inner_smul_left, integral_const_mul, real_inner_self_eq_norm_sq, hw₀]
    field_simp [hN0, hQq0]
  · rw [hP_def, Measure.integral_compProd (hP_def ▸ hP_sq1)]
    simp only [Kernel.prod_apply, integral_fun_fst (fun w ↦ ‖w‖ ^ 2), probReal_univ, one_smul,
      hκ_sq]
    rw [integral_add (hμz_nsq.const_mul _) (integrable_const _), integral_const_mul, hμz_sq,
      integral_const, probReal_univ, one_smul]; field_simp [hN0, hQq0]; ring
  · rw [hP_def, Measure.integral_compProd (hP_def ▸ hP_ww')]
    have hinner (z) : ∫ p : _ × _, ⟪p.1, p.2⟫_ℝ ∂(κ ×ₖ κ) z = (Qhat + qhat)⁻¹ ^ 2 * ‖z‖ ^ 2 := by
      have h1 (w₁) : ∫ w₂, ⟪w₁, w₂⟫_ℝ ∂κ z = ⟪w₁, (Qhat + qhat)⁻¹ • z⟫_ℝ := by
        rw [show (fun w₂ ↦ ⟪w₁, w₂⟫_ℝ) = fun w₂ ↦ ⟪w₂, w₁⟫_ℝ from funext fun _ ↦
          real_inner_comm _ _, gaussianChannelPosteriorKernel_apply,
          integral_inner_multivariateGaussian, real_inner_comm]
      rw [Kernel.prod_apply, integral_prod _ (integrable_inner_of_norm_sq measurable_fst
          measurable_snd ((hκ_int z).comp_fst (κ z)) ((hκ_int z).comp_snd (κ z)))]
      simp_rw [h1]; rw [gaussianChannelPosteriorKernel_apply, integral_inner_multivariateGaussian,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    simp_rw [hinner, integral_const_mul, hμz_sq]; field_simp [hN0, hQq0]

/-- Zero-temperature scaling limit relations for the Appendix B Gaussian channel (Eqs. 63–65,
lines 1555–1565). -/
theorem gaussianChannel_zeroTemp_scaling (Qtilde chitilde mtilde : ℝ) (hQ : 0 < Qtilde)
    (Qhat qhat mhat : ℝ → ℝ)
    (hQhat : ∀ β, Qhat β = β * Qtilde - β ^ 2 * chitilde)
    (hqhat : ∀ β, qhat β = β ^ 2 * chitilde) (hmhat : ∀ β, mhat β = β * mtilde)
    (hEq : Tendsto (fun β : ℝ ↦
      (Qhat β + 2 * qhat β + mhat β ^ 2) / (Qhat β + qhat β) ^ 2) atTop (𝓝 1)) :
    chitilde + mtilde ^ 2 = Qtilde ^ 2 ∧
      (∀ {β : ℝ}, β ≠ 0 → mhat β / (Qhat β + qhat β) = mtilde / Qtilde) ∧
      (∀ {β : ℝ}, β ≠ 0 → 1 - (Qhat β + qhat β)⁻¹ = 1 - (β * Qtilde)⁻¹ ∧
        β * (1 - (1 - (Qhat β + qhat β)⁻¹)) = Qtilde⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · have hlim : Tendsto (fun β : ℝ ↦
        (Qhat β + 2 * qhat β + mhat β ^ 2) / (Qhat β + qhat β) ^ 2) atTop
          (𝓝 ((chitilde + mtilde ^ 2) / Qtilde ^ 2)) := by
      have hbase : Tendsto (fun β : ℝ ↦
          Qtilde⁻¹ * β⁻¹ + (chitilde + mtilde ^ 2) / Qtilde ^ 2) atTop
            (𝓝 ((chitilde + mtilde ^ 2) / Qtilde ^ 2)) := by
        simpa using (tendsto_inv_atTop_zero.const_mul Qtilde⁻¹).add_const
          ((chitilde + mtilde ^ 2) / Qtilde ^ 2)
      exact hbase.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ by
        dsimp only; rw [hQhat β, hqhat β, hmhat β]; field_simp [hβ.ne', hQ.ne']; ring)
    have hdiv : (chitilde + mtilde ^ 2) / Qtilde ^ 2 = 1 :=
      (tendsto_nhds_unique hEq hlim).symm
    exact (div_eq_one_iff_eq (sq_pos_of_pos hQ).ne').mp hdiv
  · intro β hβ; rw [show Qhat β + qhat β = β * Qtilde by rw [hQhat β, hqhat β]; ring, hmhat β,
      mul_div_mul_left _ _ hβ]
  · intro β hβ; rw [show Qhat β + qhat β = β * Qtilde by rw [hQhat β, hqhat β]; ring]
    refine ⟨rfl, by simp only [sub_sub_cancel]; field_simp [hβ, hQ.ne']⟩

/-- Non-vacuity witness for `gaussianChannel_zeroTemp_scaling` at
`Qtilde = 2, chitilde = 3, mtilde = 1`. -/
theorem gaussianChannel_zeroTemp_scaling_witness :
    let Qtilde : ℝ := 2; let chitilde : ℝ := 3; let mtilde : ℝ := 1
    let Qhat : ℝ → ℝ := fun β ↦ β * Qtilde - β ^ 2 * chitilde
    let qhat : ℝ → ℝ := fun β ↦ β ^ 2 * chitilde
    let mhat : ℝ → ℝ := fun β ↦ β * mtilde
    0 < Qtilde ∧
      Tendsto (fun β : ℝ ↦
        (Qhat β + 2 * qhat β + mhat β ^ 2) / (Qhat β + qhat β) ^ 2) atTop (𝓝 1) ∧
      chitilde + mtilde ^ 2 = Qtilde ^ 2 := by
  intro Qtilde chitilde mtilde Qhat qhat mhat
  refine ⟨by norm_num [Qtilde], ?_, by norm_num [Qtilde, chitilde, mtilde]⟩
  have hbase : Tendsto (fun β : ℝ ↦ (2 : ℝ)⁻¹ * β⁻¹ + 1) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.const_mul (2 : ℝ)⁻¹).add_const 1
  exact hbase.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun β hβ ↦ by
    dsimp only [Qhat, qhat, mhat, Qtilde, chitilde, mtilde]
    field_simp [hβ.ne']; ring)

end Papers.arxiv_2409_05598
