module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v2), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2404_00822.BetweenHostBetaApprox
public import Papers.arxiv_2404_00822.BetweenHostBetaRegimes
public import Papers.arxiv_2404_00822.HeterogeneousDoseAndWithinHost
public import Papers.arxiv_2404_00822.HomogeneousAndGeneralExpected
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Composite Between-Host Heterogeneous Infectivity and Dose Models (`C'`, `C₁'`, `C₂'`)

This module formalizes Section 4.5 (`subsec:ModelCprime`, `sec:Example_C1prime`, Example `C₂'`,
Corollaries `cor:Cprime2_reduces_to_Cprime1` and `pro:PCprime2_variance`, Proposition
`pro:Inequalities_PA_PC_PCp`, and the Figure 6 illustration) of Francisco J. Perez-Reche,
*Impact of heterogeneity on infection probability: Insights from single-hit dose-response models*
(`arXiv:2404.00822v2`), proved entirely under standard Lean axioms.

Because `expectedInfectionProb μX μN` models general `C'`, the small-infectivity asymptotic results
in `Papers.«arxiv-2404.00822».HomogeneousAndGeneralExpected` apply directly to `C'`, while the four
Beta regimes from `Papers.«arxiv-2404.00822».BetweenHostBetaRegimes` govern both `C₁'` and `C₂'`.

## Main declarations

* `Papers.«arxiv-2404.00822».expectedInfectionProb_triple_eq`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_eq_tsum_succ`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_eq_tsum_betweenHost_succ`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_eq_integral_heterogeneousDose`:
  Tonelli/Fubini triple equivalence (`eq:PCprime_0`, `eq:PCprime_1`, `eq:PCprime_2`) for general
  Model `C'` together with vanishing of the `n = 0` summand.
* `Papers.«arxiv-2404.00822».betaPoissonInfectionProb`,
  `Papers.«arxiv-2404.00822».betaPoissonInfectionProbMV`,
  `Papers.«arxiv-2404.00822».integral_poissonDoseInfectionProb_betaMeasure`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_betaMeasure_poissonMeasure`,
  `Papers.«arxiv-2404.00822».tsum_betaModelInfectionProb_mul_poissonMeasure`: exact Beta–Poisson
  Model `C₁'` in terms of `Real.kummerM`, `(0, 1)` bounds, Kummer transformation, and measure/series
  bridges.
* `Papers.«arxiv-2404.00822».betaPoissonApproxInfectionProb`,
  `Papers.«arxiv-2404.00822».betaPoissonApproxInfectionProbMV`,
  `Papers.«arxiv-2404.00822».tendsto_betaPoisson_div_betaPoissonApprox_atTop`,
  `Papers.«arxiv-2404.00822».betaPoissonApproxMedianSlopeMV_strictAntiOn_var`,
  `Papers.«arxiv-2404.00822».tsum_betaApprox_mul_poissonMeasure_lt`: approximate Beta–Poisson
  model `P^{(\tilde{C₁}')}`, large-`β` asymptotic justification, extension of Proposition
  `pro:slope_C1`, and strict Jensen separation proving `P^{(\tilde{C₁}')}` strictly exceeds the
  Poisson mixture of `P^{(\tilde{C₁})}`.
* `Papers.«arxiv-2404.00822».betaNegBinInfectionProb`,
  `Papers.«arxiv-2404.00822».betaNegBinInfectionProbMV`,
  `Papers.«arxiv-2404.00822».betaNegBinInfectionProbFullMV`,
  `Papers.«arxiv-2404.00822».integral_negBinDoseInfectionProb_betaMeasure`,
  `Papers.«arxiv-2404.00822».expectedInfectionProb_betaMeasure_negativeBinomialMeasure`: exact
  Beta–Negative Binomial Model `C₂'` via `ordinaryHypergeometric`, `(0, 1)` bounds, and bridges.
* `Papers.«arxiv-2404.00822».tendsto_betaNegBinInfectionProbMV_at_mean`,
  `Papers.«arxiv-2404.00822».betaNegBinInfectionProbMV_strictAntiOn_var`: Corollaries
  `cor:Cprime2_reduces_to_Cprime1` (`v_n ↘ μ_n`) and `pro:PCprime2_variance` (`StrictAntiOn` in
  `v_n`) in both `(α, β)` and `(μ_x, v_x)` coordinates.
* `Papers.«arxiv-2404.00822».inequalities_PA_PC_PCp`,
  `Papers.«arxiv-2404.00822».inequalities_PA_PC_PCp_strict`,
  `Papers.«arxiv-2404.00822».inequalities_PC_PCp_strict`,
  `Papers.«arxiv-2404.00822».homogeneous_lt_betaModelInfectionProbMV_of_lt_one`,
  `Papers.«arxiv-2404.00822».fig6_witness`: Proposition `pro:Inequalities_PA_PC_PCp` hierarchy
  (`1 ≤ μ_n` non-strict, `1 < μ_n` strict, `0 < μ_n` unconditional `C₁ > C₁' > C₂'`, and
  `0 < μ_n < 1` small-dose reversal `A < C₁`), plus the Figure 6 witness.

## Source correspondence

* Section 4.5 (`subsec:ModelCprime`, `sec:Example_C1prime`), Eqs. `eq:PCprime_0`,
  `eq:PCprime_1`, `eq:PCprime_2`, `eq:P_C1p`, `eq:Pinf_tildeC1prime`, `eq:C2prime_2`, and
  `eq:Inequalities_PA_PC_PCp`, Corollaries `cor:Cprime2_reduces_to_Cprime1` and
  `pro:PCprime2_variance`, Proposition `pro:Inequalities_PA_PC_PCp`, and Figure 6
  (`P_ModelsA_C1_Cp1_Cp2`) of `arXiv:2404.00822v2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped Topology NNReal

namespace Papers.arxiv_2404_00822

/-! ### Internal helpers -/

private lemma integral_lt_of_ae_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hlt : ∀ᵐ x ∂μ, f x < g x) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hsub : 0 < ∫ x, (g x - f x) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (hlt.mono fun _ h ↦ sub_nonneg.mpr h.le) (hg.sub hf),
      pos_iff_ne_zero]
    intro h0
    have hzero : ∀ᵐ x ∂μ, g x - f x = 0 := by simpa [Function.support] using ae_iff.mpr h0
    obtain ⟨x, hxlt, hxeq⟩ := (hlt.and hzero).exists
    linarith
  rw [integral_sub hg hf] at hsub
  linarith

private lemma summable_mul_measure_nat {f : ℕ → ℝ} (hf : ∃ C, ∀ n, |f n| ≤ C)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    Summable (fun n : ℕ ↦ f n * (μN {n}).toReal) ∧
      ∫ n : ℕ, f n ∂μN = ∑' n : ℕ, f n * (μN {n}).toReal := by
  obtain ⟨C, hC⟩ := hf
  have hne_top : ∀ n : ℕ, μN {n} ≠ ⊤ := fun n ↦ measure_ne_top μN {n}
  have hsum_measure : Measure.sum (fun n : ℕ ↦ μN {n} • Measure.dirac n) = μN :=
    Measure.sum_smul_dirac μN
  have hint : Integrable f μN :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable C
      (ae_of_all _ fun n ↦ by simpa [Real.norm_eq_abs] using hC n)
  have hint' := hint
  rw [← hsum_measure, integrable_sum_dirac_iff hne_top] at hint'
  have hsum : Summable (fun n : ℕ ↦ f n * (μN {n}).toReal) := by
    refine (Summable.of_norm ?_).congr fun n ↦ mul_comm _ _
    simpa [smul_eq_mul] using hint'
  have heq : ∫ n : ℕ, f n ∂μN = ∑' n : ℕ, f n * (μN {n}).toReal := by
    have hdir := integral_sum_dirac (x := (id : ℕ → ℕ)) (c := fun n : ℕ ↦ μN {n})
      (f := f) hne_top
    dsimp only [id_eq] at hdir
    rw [hsum_measure] at hdir
    rw [hdir]
    exact tsum_congr fun n ↦ by simp [smul_eq_mul, mul_comm]
  exact ⟨hsum, heq⟩

private lemma integrable_nat_Icc {f : ℕ → ℝ} (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (hf : ∀ n : ℕ, f n ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f μN := by
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ fun n ↦ ?_)
  rw [Real.norm_of_nonneg (hf n).1]
  exact (hf n).2

private lemma integrable_betaMeasure_Icc {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {f : ℝ → ℝ}
    (hm : Measurable f) (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f (betaMeasure α β) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
  have hmem := hf x hx
  rw [Real.norm_of_nonneg hmem.1]
  exact hmem.2

private lemma integrable_poissonDose_beta {α β μn : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμn : 0 ≤ μn) :
    Integrable (fun x : ℝ ↦ poissonDoseInfectionProb x μn) (betaMeasure α β) := by
  have hm : Measurable (fun x : ℝ ↦ poissonDoseInfectionProb x μn) := by
    simp_rw [funext fun x ↦ poissonDoseInfectionProb_def x μn]
    fun_prop
  exact integrable_betaMeasure_Icc hα hβ hm fun _ hx ↦ poissonDoseInfectionProb_mem_Icc hx.1 hμn

private lemma integrable_negBinDose_beta {α β r p : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    Integrable (fun x : ℝ ↦ negBinDoseInfectionProb x r p) (betaMeasure α β) := by
  have hm : Measurable (fun x : ℝ ↦ negBinDoseInfectionProb x r p) := by
    simp_rw [funext fun x ↦ negBinDoseInfectionProb_def x r p]
    fun_prop
  exact integrable_betaMeasure_Icc hα hβ hm fun _ hx ↦
    negBinDoseInfectionProb_mem_Icc hx.1 hr hp hp1

private lemma integrable_negBinDoseMV_beta {α β μn vn : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hμn : 0 < μn) (hvn : μn < vn) :
    Integrable (fun x : ℝ ↦ negBinDoseInfectionProbMV x μn vn) (betaMeasure α β) := by
  have hm : Measurable (fun x : ℝ ↦ negBinDoseInfectionProbMV x μn vn) := by
    simp_rw [funext fun x ↦ negBinDoseInfectionProbMV_def x μn vn,
      funext fun x ↦ negBinDoseInfectionProb_def x _ _]
    fun_prop
  exact integrable_betaMeasure_Icc hα hβ hm fun _ hx ↦
    negBinDoseInfectionProbMV_mem_Icc hx.1 hμn hvn

private lemma integrable_homogeneousReal_beta {α β μn : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hμn : 0 ≤ μn) :
    Integrable (fun x : ℝ ↦ homogeneousInfectionProbReal x μn) (betaMeasure α β) := by
  have hm : Measurable (fun x : ℝ ↦ homogeneousInfectionProbReal x μn) := by
    simp_rw [funext fun x ↦ homogeneousInfectionProbReal_def x μn]
    fun_prop
  exact integrable_betaMeasure_Icc hα hβ hm fun _ hx ↦ homogeneousInfectionProbReal_mem_Icc hx hμn

private lemma beta_moment_pos_params {μx vx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1)
    (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    0 < betaAlphaOfMoments μx vx ∧ 0 < betaBetaOfMoments μx vx :=
  ⟨betaAlphaOfMoments_pos hμ.1 hvx.1 hvx.2,
    betaBetaOfMoments_pos hμ.2 hvx.1 hvx.2⟩

private lemma not_ae_eq_const_betaMeasure {α β c : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ ((id : ℝ → ℝ) =ᵐ[betaMeasure α β] Function.const ℝ c) := by
  intro hconst
  have hconst' : (id : ℝ → ℝ) =ᵐ[betaMeasure α β] fun _ ↦ c := hconst
  have hv0 : variance id (betaMeasure α β) = 0 := by
    rw [variance_congr hconst']
    let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
    rw [variance_eq_integral aemeasurable_const]
    simp
  have hvpos : 0 < variance id (betaMeasure α β) := by
    rw [TauCeti.Probability.variance_id_betaMeasure hα hβ]
    positivity
  linarith

/-! ### General Model `C'` (`subsec:ModelCprime`, Eqs. `eq:PCprime_0`–`eq:PCprime_2`) -/

/-- The `n = 0` summand in the discrete-dose series vanishes identically because
`betweenHostInfectionProb μX 0 = 0`. -/
theorem betweenHostInfectionProb_zero_mul (μX : Measure ℝ) (μN : Measure ℕ) :
    betweenHostInfectionProb μX 0 * (μN {0}).toReal = 0 := by
  simp

private lemma one_sub_pow_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    (1 - x) ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (sub_nonneg.mpr hx.2) n, pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)⟩

private lemma integrable_homogeneousInfectionProb_prod (μX : Measure ℝ) [IsProbabilityMeasure μX]
    (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1) (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    Integrable (Function.uncurry fun (x : ℝ) (n : ℕ) ↦ homogeneousInfectionProb x n)
      (μX.prod μN) := by
  have hcont : Continuous
      (Function.uncurry fun (x : ℝ) (n : ℕ) ↦ homogeneousInfectionProb x n) := by
    refine continuous_prod_of_discrete_right.mpr fun n ↦ ?_
    dsimp only [Function.uncurry]
    have hfun : (fun x : ℝ ↦ homogeneousInfectionProb x n) = fun x : ℝ ↦ 1 - (1 - x) ^ n :=
      funext fun x ↦ homogeneousInfectionProb_def x n
    rw [hfun]
    fun_prop
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [hX] with x hx
    exact integrable_nat_Icc μN fun n ↦ homogeneousInfectionProb_mem_Icc hx n
  · refine Integrable.of_bound
      hcont.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable 1 ?_
    filter_upwards [hX] with x hx
    dsimp only [Function.uncurry]
    have hnn : 0 ≤ ∫ n : ℕ, ‖homogeneousInfectionProb x n‖ ∂μN :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have hintn := (integrable_nat_Icc μN fun m ↦ homogeneousInfectionProb_mem_Icc hx m).norm
    have hle : ∫ n : ℕ, ‖homogeneousInfectionProb x n‖ ∂μN ≤ ∫ _ : ℕ, (1 : ℝ) ∂μN := by
      refine integral_mono hintn (integrable_const 1) fun n ↦ ?_
      have hm := homogeneousInfectionProb_mem_Icc hx n
      rw [Real.norm_of_nonneg hm.1]
      exact hm.2
    rw [Real.norm_of_nonneg hnn]
    simpa using hle

/-- Integrating the heterogeneous-dose probability `heterogeneousDoseInfectionProb x μN` against
the between-host infectivity distribution `μX` equals `expectedInfectionProb μX μN`. -/
theorem expectedInfectionProb_eq_integral_heterogeneousDose
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    expectedInfectionProb μX μN = ∫ x, heterogeneousDoseInfectionProb x μN ∂μX := by
  have hcongr : (fun x : ℝ ↦ heterogeneousDoseInfectionProb x μN) =ᵐ[μX]
      fun x : ℝ ↦ 1 - ∫ n : ℕ, (1 - x) ^ n ∂μN := by
    filter_upwards [hX] with x hx
    exact heterogeneousDoseInfectionProb_eq_one_sub_integral x μN hx
  have hint_inner : Integrable (fun x : ℝ ↦ ∫ n : ℕ, (1 - x) ^ n ∂μN) μX := by
    have hcont : Continuous (Function.uncurry fun (x : ℝ) (n : ℕ) ↦ (1 - x) ^ n) :=
      continuous_prod_of_discrete_right.mpr fun n ↦ (continuous_const.sub continuous_id).pow n
    refine Integrable.of_bound
      hcont.stronglyMeasurable.integral_prod_right.aestronglyMeasurable 1 ?_
    filter_upwards [hX] with x hx
    have h0 : 0 ≤ ∫ n : ℕ, (1 - x) ^ n ∂μN := integral_nonneg fun n ↦ (one_sub_pow_mem_Icc hx n).1
    have hle : ∫ n : ℕ, (1 - x) ^ n ∂μN ≤ ∫ _ : ℕ, (1 : ℝ) ∂μN :=
      integral_mono (integrable_nat_Icc μN fun n ↦ one_sub_pow_mem_Icc hx n) (integrable_const 1)
        fun n ↦ (one_sub_pow_mem_Icc hx n).2
    rw [Real.norm_of_nonneg h0]
    simpa using hle
  rw [integral_congr_ae hcongr, integral_sub (integrable_const 1) hint_inner,
    expectedInfectionProb_def]
  simp

/-- Tonelli/Fubini integral form of composite between-host models: swapping the order of
integration yields `expectedInfectionProb μX μN = ∫ n, betweenHostInfectionProb μX n ∂μN`. -/
theorem expectedInfectionProb_eq_integral_betweenHost
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    expectedInfectionProb μX μN = ∫ n : ℕ, betweenHostInfectionProb μX n ∂μN := by
  have hint := integrable_homogeneousInfectionProb_prod μX hX μN
  have hswap := integral_integral_swap hint
  have hlhs : (∫ x, ∫ n : ℕ, homogeneousInfectionProb x n ∂μN ∂μX) =
      ∫ x, heterogeneousDoseInfectionProb x μN ∂μX := by
    refine integral_congr_ae ?_
    filter_upwards [hX] with x hx
    simp_rw [funext fun n ↦ homogeneousInfectionProb_def x n]
    rw [integral_sub (integrable_const 1) (integrable_nat_Icc μN fun n ↦ one_sub_pow_mem_Icc hx n),
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      heterogeneousDoseInfectionProb_eq_one_sub_integral x μN hx]
  have hrhs : (∫ n : ℕ, ∫ x, homogeneousInfectionProb x n ∂μX ∂μN) =
      ∫ n : ℕ, betweenHostInfectionProb μX n ∂μN :=
    integral_congr_ae (ae_of_all _ fun n ↦ (betweenHostInfectionProb_def μX n).symm)
  rw [expectedInfectionProb_eq_integral_heterogeneousDose μX hX μN, ← hlhs, hswap, hrhs]

/-- Series form of `expectedInfectionProb` over all `n : ℕ`:
`expectedInfectionProb μX μN = ∑' n : ℕ, betweenHostInfectionProb μX n * (μN {n}).toReal`. -/
theorem expectedInfectionProb_eq_tsum_betweenHost
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    expectedInfectionProb μX μN = ∑' n : ℕ, betweenHostInfectionProb μX n * (μN {n}).toReal := by
  have hbound : ∃ C, ∀ n : ℕ, |betweenHostInfectionProb μX n| ≤ C := by
    refine ⟨1, fun n ↦ ?_⟩
    have hm := betweenHostInfectionProb_mem_Icc μX hX n
    rw [abs_of_nonneg hm.1]
    exact hm.2
  rw [expectedInfectionProb_eq_integral_betweenHost μX hX μN,
    (summable_mul_measure_nat hbound μN).2]

/-- Positive-dose series representation of `expectedInfectionProb`: because the `n = 0` term
vanishes, the series starts at `n = 1` (`n + 1 : ℕ`). -/
theorem expectedInfectionProb_eq_tsum_betweenHost_succ
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    expectedInfectionProb μX μN =
      ∑' n : ℕ, betweenHostInfectionProb μX (n + 1) * (μN {n + 1}).toReal := by
  have hbound : ∃ C, ∀ n : ℕ, |betweenHostInfectionProb μX n| ≤ C := by
    refine ⟨1, fun n ↦ ?_⟩
    have hm := betweenHostInfectionProb_mem_Icc μX hX n
    rw [abs_of_nonneg hm.1]
    exact hm.2
  obtain ⟨hsum, hint⟩ := summable_mul_measure_nat hbound μN
  rw [expectedInfectionProb_eq_integral_betweenHost μX hX μN, hint, hsum.tsum_eq_zero_add,
    betweenHostInfectionProb_zero_mul, zero_add]

/-- Doubly-expanded sum-integral formula for `expectedInfectionProb` starting at `n = 1`. -/
theorem expectedInfectionProb_eq_tsum_succ
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    expectedInfectionProb μX μN =
      ∑' n : ℕ, (μN {n + 1}).toReal * ∫ x, homogeneousInfectionProb x (n + 1) ∂μX := by
  rw [expectedInfectionProb_eq_tsum_betweenHost_succ μX hX μN]
  exact tsum_congr fun n ↦ by rw [betweenHostInfectionProb_def, mul_comm]

/-- Triple equivalence of the sum-integral, dose-mixture, and infectivity-mixture representations
of `expectedInfectionProb μX μN`, together with `[0, 1]` bounds. -/
theorem expectedInfectionProb_triple_eq
    (μX : Measure ℝ) [IsProbabilityMeasure μX] (hX : ∀ᵐ x ∂μX, x ∈ Set.Icc (0 : ℝ) 1)
    (μN : Measure ℕ) [IsProbabilityMeasure μN] :
    expectedInfectionProb μX μN =
        ∑' n : ℕ, (μN {n + 1}).toReal * ∫ x, homogeneousInfectionProb x (n + 1) ∂μX ∧
      expectedInfectionProb μX μN =
        ∑' n : ℕ, betweenHostInfectionProb μX (n + 1) * (μN {n + 1}).toReal ∧
      expectedInfectionProb μX μN = ∫ x, heterogeneousDoseInfectionProb x μN ∂μX ∧
      expectedInfectionProb μX μN ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨expectedInfectionProb_eq_tsum_succ μX hX μN,
    expectedInfectionProb_eq_tsum_betweenHost_succ μX hX μN,
    expectedInfectionProb_eq_integral_heterogeneousDose μX hX μN,
    expectedInfectionProb_mem_Icc μX hX μN⟩

/-! ### Example `C₁'`: Beta-distributed infectivity and Poisson dose -/

/-- Exact Beta–Poisson expected infection probability
`P^{(C₁')}(α, β, μn) = 1 - Real.kummerM α (α + β) (-μn)`. -/
def betaPoissonInfectionProb (α β μn : ℝ) : ℝ :=
  1 - Real.kummerM α (α + β) (-μn)

/-- Unfolding lemma for `betaPoissonInfectionProb`. -/
theorem betaPoissonInfectionProb_def (α β μn : ℝ) :
    betaPoissonInfectionProb α β μn = 1 - Real.kummerM α (α + β) (-μn) := by
  rfl

/-- Mean-variance parameterization `P^{(C₁')}(μ_x, v_x, μ_n)`. -/
def betaPoissonInfectionProbMV (μx vx μn : ℝ) : ℝ :=
  betaPoissonInfectionProb (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) μn

/-- Unfolding lemma for `betaPoissonInfectionProbMV`. -/
theorem betaPoissonInfectionProbMV_def (μx vx μn : ℝ) :
    betaPoissonInfectionProbMV μx vx μn =
      betaPoissonInfectionProb (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) μn := by
  rfl

/-- Zero mean dose gives zero Beta–Poisson infection probability. -/
@[simp, grind =]
theorem betaPoissonInfectionProb_zero_right (α β : ℝ) :
    betaPoissonInfectionProb α β 0 = 0 := by
  simp [betaPoissonInfectionProb_def]

/-- Zero infectivity shape parameter `α = 0` gives zero Beta–Poisson infection probability. -/
@[simp, grind =]
theorem betaPoissonInfectionProb_zero_left (β μn : ℝ) :
    betaPoissonInfectionProb 0 β μn = 0 := by
  simp [betaPoissonInfectionProb_def]

/-- Kummer transformation form of `P^{(C₁')}`:
`1 - exp (-μn) * M(β, α + β, μn)` when `0 < α + β`. -/
theorem betaPoissonInfectionProb_eq_one_sub_exp_mul_kummerM {α β : ℝ} (hαβ : 0 < α + β)
    (μn : ℝ) :
    betaPoissonInfectionProb α β μn =
      1 - Real.exp (-μn) * Real.kummerM β (α + β) μn := by
  rw [betaPoissonInfectionProb_def,
    Real.kummerM_kummer_transform α (fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) (-μn)]
  simp [add_sub_cancel_left]

/-- Integrating `poissonDoseInfectionProb x μn` against `ProbabilityTheory.betaMeasure α β` equals
`betaPoissonInfectionProb α β μn`. -/
theorem integral_poissonDoseInfectionProb_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μn : ℝ) :
    ∫ x, poissonDoseInfectionProb x μn ∂betaMeasure α β = betaPoissonInfectionProb α β μn := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hae := TauCeti.Probability.ae_mem_Icc_betaMeasure α β
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (-x * μn)) (betaMeasure α β) := by
    have hm : Measurable (fun x : ℝ ↦ Real.exp (-x * μn)) := by fun_prop
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp |μn|) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have h1 : -x * μn ≤ |x * μn| := by rw [neg_mul]; exact neg_le_abs _
    have h2 : |x * μn| ≤ |μn| := by
      rw [abs_mul, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_left (abs_nonneg μn) hx.2
    exact h1.trans h2
  have hrew : (fun x : ℝ ↦ poissonDoseInfectionProb x μn) =
      fun x : ℝ ↦ (1 : ℝ) - Real.exp (-x * μn) :=
    funext fun x ↦ poissonDoseInfectionProb_def x μn
  rw [hrew, integral_sub (integrable_const 1) hint_exp, integral_const, probReal_univ, smul_eq_mul,
    mul_one, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ, smul_eq_mul]
  simp_rw [smul_eq_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    betaPoissonInfectionProb_def,
    Real.kummerM_eq_euler_integral hα (lt_add_of_pos_right α hβ) (-μn), add_sub_cancel_left]
  have hpref : 1 / beta α β = Real.Gamma (α + β) / (Real.Gamma α * Real.Gamma β) := by
    rw [beta]
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
    field_simp [hGα, hGβ, hGαβ]
  rw [hpref]
  congr 2
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_)
  rw [show -t * μn = -μn * t by ring]
  ring

/-- Measure-level bridge for Beta–Poisson infection probability:
`expectedInfectionProb (betaMeasure α β) (poissonMeasure μn) = betaPoissonInfectionProb α β μn`. -/
theorem expectedInfectionProb_betaMeasure_poissonMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μn : ℝ≥0) :
    expectedInfectionProb (betaMeasure α β) (poissonMeasure μn) =
      betaPoissonInfectionProb α β μn := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [expectedInfectionProb_eq_integral_heterogeneousDose (betaMeasure α β)
    (TauCeti.Probability.ae_mem_Icc_betaMeasure α β) (poissonMeasure μn)]
  have hcongr :
      (fun x : ℝ ↦ heterogeneousDoseInfectionProb x (poissonMeasure μn)) =ᵐ[betaMeasure α β]
        fun x : ℝ ↦ poissonDoseInfectionProb x μn := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
    exact heterogeneousDoseInfectionProb_poissonMeasure x μn hx
  rw [integral_congr_ae hcongr, integral_poissonDoseInfectionProb_betaMeasure hα hβ]

/-- Real-parameter measure bridge for Beta–Poisson infection probability when `0 ≤ μn`. -/
theorem expectedInfectionProb_betaMeasure_poissonMeasure_of_nonneg {α β μn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 ≤ μn) :
    expectedInfectionProb (betaMeasure α β) (poissonMeasure μn.toNNReal) =
      betaPoissonInfectionProb α β μn := by
  simpa [Real.coe_toNNReal μn hμn] using
    expectedInfectionProb_betaMeasure_poissonMeasure hα hβ μn.toNNReal

/-- Series representation of `betaPoissonInfectionProb` as the Poisson mixture of
`betaModelInfectionProb`. -/
theorem tsum_betaModelInfectionProb_mul_poissonMeasure {α β μn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 ≤ μn) :
    ∑' n : ℕ, betaModelInfectionProb α β (n : ℝ) * (poissonMeasure μn.toNNReal {n}).toReal =
      betaPoissonInfectionProb α β μn := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [← expectedInfectionProb_betaMeasure_poissonMeasure_of_nonneg hα hβ hμn,
    expectedInfectionProb_eq_tsum_betweenHost (betaMeasure α β)
      (TauCeti.Probability.ae_mem_Icc_betaMeasure α β) (poissonMeasure μn.toNNReal)]
  exact tsum_congr fun n ↦ by rw [betweenHostInfectionProb_betaMeasure hα hβ n]

/-- Strict `(0, 1)` bounds for `betaPoissonInfectionProb` when `0 < α, 0 < β, 0 < μn`. -/
theorem betaPoissonInfectionProb_mem_Ioo {α β μn : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) :
    betaPoissonInfectionProb α β μn ∈ Set.Ioo (0 : ℝ) 1 := by
  have hk_pos : 0 < Real.kummerM α (α + β) (-μn) :=
    Real.kummerM_pos hα (lt_add_of_pos_right α hβ) (-μn)
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hlt : 0 < ∫ x, poissonDoseInfectionProb x μn ∂betaMeasure α β := by
    simpa only [integral_const, smul_zero] using
      integral_lt_of_ae_lt (integrable_const (0 : ℝ))
        (integrable_poissonDose_beta hα hβ hμn.le) (by
        filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
        rw [poissonDoseInfectionProb_def, sub_pos, Real.exp_lt_one_iff]
        exact mul_neg_of_neg_of_pos (neg_neg_of_pos hx.1) hμn)
  rw [integral_poissonDoseInfectionProb_betaMeasure hα hβ] at hlt
  exact ⟨hlt, by rw [betaPoissonInfectionProb_def]; linarith⟩

/-- `[0, 1]` bounds for `betaPoissonInfectionProb` when `0 < α, 0 < β, 0 ≤ μn`. -/
theorem betaPoissonInfectionProb_mem_Icc {α β μn : ℝ} (hα : 0 < α) (hβ : 0 < β) (hμn : 0 ≤ μn) :
    betaPoissonInfectionProb α β μn ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hμn with rfl | hpos
  · simp
  · exact Set.Ioo_subset_Icc_self (betaPoissonInfectionProb_mem_Ioo hα hβ hpos)

/-- Strict `(0, 1)` bounds for `betaPoissonInfectionProbMV` on the admissible moment domain. -/
theorem betaPoissonInfectionProbMV_mem_Ioo {μx vx μn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) (hμn : 0 < μn) :
    betaPoissonInfectionProbMV μx vx μn ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  exact betaPoissonInfectionProb_mem_Ioo hα hβ hμn

/-! ### Approximate Beta–Poisson `P^{(\tilde{C₁}')}`, slope extension, and non-commutativity -/

/-- Approximate Beta–Poisson infection probability
`P^{(\tilde{C₁}')}(α, β, μn) = 1 - (1 + μn / β) ^ (-α)`. -/
def betaPoissonApproxInfectionProb (α β μn : ℝ) : ℝ :=
  1 - (1 + μn / β) ^ (-α)

/-- Unfolding lemma for `betaPoissonApproxInfectionProb`. -/
theorem betaPoissonApproxInfectionProb_def (α β μn : ℝ) :
    betaPoissonApproxInfectionProb α β μn = 1 - (1 + μn / β) ^ (-α) := by
  rfl

/-- Formal identification of `betaPoissonApproxInfectionProb` with `betaApproxInfectionProb`. -/
@[simp, grind =]
theorem betaPoissonApproxInfectionProb_eq_betaApprox (α β μn : ℝ) :
    betaPoissonApproxInfectionProb α β μn = betaApproxInfectionProb α β μn := by
  rw [betaPoissonApproxInfectionProb_def, betaApproxInfectionProb_def]

/-- Mean-variance parameterization `P^{(\tilde{C₁}')}(μ_x, v_x, μ_n)`. -/
def betaPoissonApproxInfectionProbMV (μx vx μn : ℝ) : ℝ :=
  betaPoissonApproxInfectionProb (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) μn

/-- Unfolding lemma for `betaPoissonApproxInfectionProbMV`. -/
theorem betaPoissonApproxInfectionProbMV_def (μx vx μn : ℝ) :
    betaPoissonApproxInfectionProbMV μx vx μn =
      betaPoissonApproxInfectionProb (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) μn := by
  rfl

/-- Identification of `betaPoissonApproxInfectionProbMV` with `betaApproxInfectionProbMV`. -/
@[simp, grind =]
theorem betaPoissonApproxInfectionProbMV_eq_betaApproxMV (μx vx μn : ℝ) :
    betaPoissonApproxInfectionProbMV μx vx μn = betaApproxInfectionProbMV μx vx μn := by
  rw [betaPoissonApproxInfectionProbMV_def, betaApproxInfectionProbMV_def,
    betaPoissonApproxInfectionProb_eq_betaApprox]

/-- Zero mean dose gives zero approximate Beta–Poisson infection probability. -/
theorem betaPoissonApproxInfectionProb_zero_right (α β : ℝ) :
    betaPoissonApproxInfectionProb α β 0 = 0 := by
  rw [betaPoissonApproxInfectionProb_def]
  simp

/-- Zero `α` gives zero approximate Beta–Poisson infection probability. -/
theorem betaPoissonApproxInfectionProb_zero_left (β μn : ℝ) :
    betaPoissonApproxInfectionProb 0 β μn = 0 := by
  rw [betaPoissonApproxInfectionProb_def]
  simp

/-- Strict `(0, 1)` bounds for `betaPoissonApproxInfectionProb` when `0 < α, 0 < β, 0 < μn`. -/
theorem betaPoissonApproxInfectionProb_mem_Ioo {α β μn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) :
    betaPoissonApproxInfectionProb α β μn ∈ Set.Ioo (0 : ℝ) 1 := by
  simpa only [betaPoissonApproxInfectionProb_eq_betaApprox] using
    betaApproxInfectionProb_mem_Ioo hα hβ hμn

/-- For fixed `α > 0` and `μn > 0`,
`betaPoissonInfectionProb α β μn / betaPoissonApproxInfectionProb α β μn → 1` as `β → +∞`. -/
theorem tendsto_betaPoisson_div_betaPoissonApprox_atTop {α μn : ℝ} (hα : 0 < α) (hμn : 0 < μn) :
    Tendsto (fun β : ℝ ↦
        betaPoissonInfectionProb α β μn / betaPoissonApproxInfectionProb α β μn)
      atTop (𝓝 1) := by
  have hdiv_ab : Tendsto (fun β : ℝ ↦ β / (α + β)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun β : ℝ ↦ (α / β + 1)⁻¹) atTop (𝓝 ((0 + 1)⁻¹ : ℝ)) :=
      Tendsto.inv₀ ((tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds) (by norm_num)
    have hinv1 : Tendsto (fun β : ℝ ↦ (α / β + 1)⁻¹) atTop (𝓝 1) := by simpa using hinv
    refine hinv1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    have hαβ : α + β ≠ 0 := by positivity
    field_simp [hβ.ne', hαβ]
  have hnum : Tendsto (fun β : ℝ ↦ β * betaPoissonInfectionProb α β μn) atTop (𝓝 (α * μn)) := by
    have h1 : Tendsto (fun β : ℝ ↦ μn * (α * (β / (α + β)))) atTop (𝓝 (α * μn)) := by
      simpa [mul_comm μn α] using
        (tendsto_const_nhds (x := μn)).mul ((tendsto_const_nhds (x := α)).mul hdiv_ab)
    have h2 : Tendsto (fun β : ℝ ↦
        μn ^ 2 / 2 * (α * (α + 1) * (β / (α + β)) / (α + β + 1))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun β : ℝ ↦ (α + β + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_const_nhds.add_atTop tendsto_id).atTop_add
          tendsto_const_nhds)
      have hdiv : Tendsto (fun β : ℝ ↦ (β / (α + β)) / (α + β + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hdiv_ab.mul hinv
      have hmul : Tendsto (fun β : ℝ ↦
          μn ^ 2 / 2 * (α * (α + 1) * ((β / (α + β)) / (α + β + 1)))) atTop (𝓝 0) := by
        simpa using (hdiv.const_mul (α * (α + 1))).const_mul (μn ^ 2 / 2)
      exact hmul.congr fun β ↦ by ring
    have hlo : Tendsto (fun β : ℝ ↦ β * (μn * (α / (α + β)) -
        μn ^ 2 / 2 * (α * (α + 1) / ((α + β) * (α + β + 1))))) atTop (𝓝 (α * μn)) := by
      have hsub : Tendsto (fun β : ℝ ↦ μn * (α * (β / (α + β))) -
          μn ^ 2 / 2 * (α * (α + 1) * (β / (α + β)) / (α + β + 1))) atTop (𝓝 (α * μn)) := by
        simpa using h1.sub h2
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with β hβ
      field_simp [hβ.ne', (by positivity : α + β ≠ 0), (by positivity : α + β + 1 ≠ 0)]
    have hhi : Tendsto (fun β : ℝ ↦ β * (μn * (α / (α + β)))) atTop (𝓝 (α * μn)) :=
      h1.congr fun β ↦ by ring
    have hquad : ∀ y : ℝ, 0 ≤ y → y - y ^ 2 / 2 ≤ 1 - Real.exp (-y) := by
      intro y hy
      let F : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2)
      have hmono : AntitoneOn F (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop)
          (fun t _ ↦ (by fun_prop : DifferentiableAt ℝ F t).differentiableWithinAt) fun t _ ↦ ?_
        have h1d : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa [mul_neg, mul_one] using (hasDerivAt_neg t).exp
        have h2d : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) (-1 + t) t := by
          refine (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
        have hd : HasDerivAt F (-Real.exp (-t) - (-1 + t)) t := h1d.sub h2d
        rw [hd.deriv]
        linarith [Real.add_one_le_exp (-t)]
      have hle := hmono Set.self_mem_Ici hy hy
      simp only [F, neg_zero, Real.exp_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, add_zero, sub_self] at hle
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with β hβ
      let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
      have hmean : ∫ x, x ∂betaMeasure α β = α / (α + β) :=
        TauCeti.Probability.integral_id_betaMeasure hα hβ
      have hsq : ∫ x, x ^ 2 ∂betaMeasure α β = α * (α + 1) / ((α + β) * (α + β + 1)) := by
        rw [TauCeti.Probability.integral_pow_betaMeasure_eq_prod hα hβ 2,
          Finset.prod_range_succ, Finset.prod_range_one]
        simp only [Nat.cast_zero, add_zero, Nat.cast_one]
        field_simp [(add_pos hα hβ).ne', (by positivity : α + β + 1 ≠ 0)]
      have hint1 : Integrable (fun x : ℝ ↦ x) (betaMeasure α β) := by
        simpa using TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
      have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) (betaMeasure α β) :=
        TauCeti.Probability.integrable_pow_betaMeasure hα hβ 2
      have hpt : ∀ᵐ x ∂betaMeasure α β,
          μn * x - μn ^ 2 / 2 * x ^ 2 ≤ poissonDoseInfectionProb x μn := by
        filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
        rw [poissonDoseInfectionProb_def]
        have h := hquad (x * μn) (mul_nonneg hx.1 hμn.le)
        rw [show -(x * μn) = -x * μn by ring,
          show (x * μn) ^ 2 / 2 = μn ^ 2 / 2 * x ^ 2 by ring] at h
        linarith
      have hInt := integral_mono_ae ((hint1.const_mul μn).sub (hint2.const_mul (μn ^ 2 / 2)))
        (integrable_poissonDose_beta hα hβ hμn.le) hpt
      dsimp only [Pi.sub_apply] at hInt
      rw [integral_sub (hint1.const_mul μn) (hint2.const_mul (μn ^ 2 / 2)), integral_const_mul,
        integral_const_mul, hmean, hsq, integral_poissonDoseInfectionProb_betaMeasure hα hβ] at hInt
      exact mul_le_mul_of_nonneg_left hInt hβ.le
    · filter_upwards [eventually_gt_atTop 0] with β hβ
      let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
      have hint1 : Integrable (fun x : ℝ ↦ x) (betaMeasure α β) := by
        simpa using TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
      have hpt : ∀ᵐ x ∂betaMeasure α β, poissonDoseInfectionProb x μn ≤ μn * x := by
        filter_upwards with x
        rw [poissonDoseInfectionProb_def]
        linarith [Real.add_one_le_exp (-x * μn)]
      have hInt := integral_mono_ae (integrable_poissonDose_beta hα hβ hμn.le)
        (hint1.const_mul μn) hpt
      rw [integral_const_mul, TauCeti.Probability.integral_id_betaMeasure hα hβ,
        integral_poissonDoseInfectionProb_betaMeasure hα hβ] at hInt
      exact mul_le_mul_of_nonneg_left hInt hβ.le
  have hden : Tendsto (fun β : ℝ ↦ β * betaPoissonApproxInfectionProb α β μn)
      atTop (𝓝 (α * μn)) := by
    have h0 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (-α)) (-α) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).rpow_const (p := -α) (Or.inl (by norm_num))
    have hslope' : Tendsto (fun u : ℝ ↦ (1 - (1 + u) ^ (-α)) / u) (𝓝[≠] 0) (𝓝 α) := by
      have hneg : Tendsto
          (fun u : ℝ ↦ -(u⁻¹ • ((1 + (0 + u)) ^ (-α) - (1 + 0) ^ (-α))))
          (𝓝[≠] 0) (𝓝 (-(-α))) := h0.tendsto_slope_zero.neg
      rw [neg_neg] at hneg
      refine hneg.congr fun u ↦ ?_
      simp [smul_eq_mul]
      ring
    have hu : Tendsto (fun β : ℝ ↦ μn / β) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with β hβ
      exact div_ne_zero hμn.ne' hβ.ne'
    have hcomp : Tendsto (fun β : ℝ ↦ μn * ((1 - (1 + μn / β) ^ (-α)) / (μn / β)))
        atTop (𝓝 (α * μn)) := by
      simpa [mul_comm μn α] using (hslope'.comp hu).const_mul μn
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    rw [betaPoissonApproxInfectionProb_def]
    field_simp [hμn.ne', hβ.ne']
  have hq := hnum.div hden (mul_pos hα hμn).ne'
  rw [div_self (mul_pos hα hμn).ne'] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with β hβ
  dsimp only [Pi.div_apply]
  field_simp [hβ.ne']

/-- Median mean dose `μ_{n,50} = β * (2 ^ (1 / α) - 1)` for `betaPoissonApproxInfectionProb`
(coinciding with `betaApproxMedianDose α β`). -/
def betaPoissonApproxMedianDose (α β : ℝ) : ℝ :=
  betaApproxMedianDose α β

/-- Unfolding lemma for `betaPoissonApproxMedianDose`. -/
theorem betaPoissonApproxMedianDose_def (α β : ℝ) :
    betaPoissonApproxMedianDose α β = β * ((2 : ℝ) ^ (1 / α) - 1) := by
  rw [betaPoissonApproxMedianDose, betaApproxMedianDose_def]

/-- Mean-variance parameterization of `betaPoissonApproxMedianDose`. -/
def betaPoissonApproxMedianDoseMV (μx vx : ℝ) : ℝ :=
  betaPoissonApproxMedianDose (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)

/-- Unfolding lemma for `betaPoissonApproxMedianDoseMV`. -/
theorem betaPoissonApproxMedianDoseMV_def (μx vx : ℝ) :
    betaPoissonApproxMedianDoseMV μx vx =
      betaPoissonApproxMedianDose (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) := by
  rfl

/-- Median-dose slope `(α / β) * 2 ^ (-1 - 1 / α)` of `betaPoissonApproxInfectionProb` at `μ_{n,50}`
(coinciding with `betaApproxMedianSlope α β`). -/
def betaPoissonApproxMedianSlope (α β : ℝ) : ℝ :=
  betaApproxMedianSlope α β

/-- Unfolding lemma for `betaPoissonApproxMedianSlope`. -/
theorem betaPoissonApproxMedianSlope_def (α β : ℝ) :
    betaPoissonApproxMedianSlope α β = (α / β) * (2 : ℝ) ^ (-1 - 1 / α) := by
  rw [betaPoissonApproxMedianSlope, betaApproxMedianSlope_def]

/-- Mean-variance parameterization of `betaPoissonApproxMedianSlope`. -/
def betaPoissonApproxMedianSlopeMV (μx vx : ℝ) : ℝ :=
  betaPoissonApproxMedianSlope (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)

/-- Unfolding lemma for `betaPoissonApproxMedianSlopeMV`. -/
theorem betaPoissonApproxMedianSlopeMV_def (μx vx : ℝ) :
    betaPoissonApproxMedianSlopeMV μx vx =
      betaPoissonApproxMedianSlope (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) := by
  rfl

/-- Exact median evaluation `betaPoissonApproxInfectionProb α β μ_{n,50} = 1 / 2` and derivative
`betaPoissonApproxMedianSlope α β` at `μ_{n,50}` for `0 < α, 0 < β`. -/
theorem betaPoissonApprox_medianDose_spec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaPoissonApproxInfectionProb α β (betaPoissonApproxMedianDose α β) = 1 / 2 ∧
    HasDerivAt (fun t ↦ betaPoissonApproxInfectionProb α β t)
      (betaPoissonApproxMedianSlope α β) (betaPoissonApproxMedianDose α β) := by
  refine ⟨?_, ?_⟩
  · simpa [betaPoissonApproxMedianDose] using betaApproxInfectionProb_medianDose hα hβ
  · exact (hasDerivAt_betaApproxInfectionProb_at_medianDose hα hβ).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ betaPoissonApproxInfectionProb_eq_betaApprox α β t)

/-- For every `μx ∈ (0, 1)`, the median-dose slope `betaPoissonApproxMedianSlopeMV μx v` is
strictly decreasing in the infectivity variance `v` on `(0, v_max(μx))`. -/
theorem betaPoissonApproxMedianSlopeMV_strictAntiOn_var {μx : ℝ} (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun v ↦ betaPoissonApproxMedianSlopeMV μx v) (Set.Ioo 0 (betaMaxVar μx)) := by
  have h := betaApproxMedianSlopeMV_strictAntiOn_var hμ
  intro v₁ hv₁ v₂ hv₂ hlt
  have h1 := h hv₁ hv₂ hlt
  simpa only [betaPoissonApproxMedianSlopeMV_def, betaPoissonApproxMedianSlope,
    betaApproxMedianSlopeMV_def] using h1

/-- Non-commutativity of Poisson averaging with the Furumoto–Mickey approximation:
`betaPoissonApproxInfectionProb α β μn` is strictly larger than the Poisson mixture of
`betaApproxInfectionProb α β (n : ℝ)` for all `0 < α, 0 < β, 0 < μn`. -/
theorem tsum_betaApprox_mul_poissonMeasure_lt {α β μn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) :
    ∑' n : ℕ, betaApproxInfectionProb α β (n : ℝ) * (poissonMeasure μn.toNNReal {n}).toReal <
        betaPoissonApproxInfectionProb α β μn ∧
      ∑' n : ℕ, betaApproxInfectionProb α β (n : ℝ) * (poissonMeasure μn.toNNReal {n}).toReal ≠
        betaPoissonApproxInfectionProb α β μn := by
  let μN := poissonMeasure μn.toNNReal
  let g : ℝ → ℝ := fun t ↦ (1 + t / β) ^ (-α)
  have hg_cont : ContinuousOn g (Set.Ici 0) := by
    refine ContinuousOn.rpow_const
      (continuous_const.add (continuous_id.div_const β)).continuousOn ?_
    intro t (ht : 0 ≤ t)
    exact Or.inl (by linarith [div_nonneg ht hβ.le])
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt g (-(α / β) * (1 + t / β) ^ (-α - 1)) t := by
    intro t ht
    have h1t : 0 < 1 + t / β := by linarith [div_pos ht hβ]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s / β) (1 / β) t := by
      simpa using ((hasDerivAt_id t).div_const β).const_add 1
    exact (hlin.rpow_const (Or.inl h1t.ne')).congr_deriv (by ring)
  have hg_sconv : StrictConvexOn ℝ (Set.Ici 0) g := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) hg_cont ?_
    rw [interior_Ici]
    intro t₁ ht₁ t₂ ht₂ hlt
    rw [(hg_deriv t₁ ht₁).deriv, (hg_deriv t₂ ht₂).deriv]
    have h1t₁ : 0 < 1 + t₁ / β := by linarith [div_pos (Set.mem_Ioi.mp ht₁) hβ]
    have h1t₂ : 1 + t₁ / β < 1 + t₂ / β := by gcongr
    have hrpow : (1 + t₁ / β) ^ (α + 1) < (1 + t₂ / β) ^ (α + 1) :=
      Real.rpow_lt_rpow h1t₁.le h1t₂ (by linarith)
    have hinv : (1 + t₂ / β) ^ (-α - 1) < (1 + t₁ / β) ^ (-α - 1) := by
      rw [show -α - 1 = -(α + 1) by ring, Real.rpow_neg h1t₁.le,
        Real.rpow_neg (h1t₁.trans h1t₂).le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1t₁ _) hrpow
    exact mul_lt_mul_of_neg_left hinv (neg_neg_of_pos (div_pos hα hβ))
  have hNat_int : Integrable (fun n : ℕ ↦ (n : ℝ)) μN := by
    simpa using TauCeti.Probability.integrable_natCast_rpow_poissonMeasure μn.toNNReal zero_le_one
  have hg_bound : ∀ n : ℕ, g (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro n
    have h1n : 1 ≤ 1 + (n : ℝ) / β := by linarith [div_nonneg (Nat.cast_nonneg n) hβ.le]
    refine ⟨Real.rpow_nonneg (by linarith) (-α), ?_⟩
    dsimp [g]
    rw [Real.rpow_neg (by linarith)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1n hα.le)
  have hg_int : Integrable (fun n : ℕ ↦ g (n : ℝ)) μN := integrable_nat_Icc μN hg_bound
  have hj := hg_sconv.ae_eq_const_or_map_average_lt hg_cont isClosed_Ici
    (ae_of_all μN fun n ↦ Nat.cast_nonneg n) hNat_int hg_int
  have hj_lt : g (⨍ n : ℕ, (n : ℝ) ∂μN) < ⨍ n : ℕ, g (n : ℝ) ∂μN := by
    refine hj.resolve_left ?_
    intro hconst
    have hvar0 : variance (Nat.cast : ℕ → ℝ) μN = 0 := by
      have hconst' : (Nat.cast : ℕ → ℝ) =ᵐ[μN] fun _ ↦ ⨍ x : ℕ, (x : ℝ) ∂μN := hconst
      rw [variance_congr hconst', variance_eq_integral aemeasurable_const]
      simp
    have hvar : variance (Nat.cast : ℕ → ℝ) μN = (μn.toNNReal : ℝ) :=
      TauCeti.Probability.variance_natCast_poissonMeasure μn.toNNReal
    rw [Real.coe_toNNReal μn hμn.le] at hvar
    linarith
  rw [average_eq_integral, average_eq_integral,
    TauCeti.Probability.integral_natCast_poissonMeasure, Real.coe_toNNReal μn hμn.le] at hj_lt
  have hsum_bound : ∃ C, ∀ n : ℕ, |1 - g (n : ℝ)| ≤ C := by
    refine ⟨1, fun n ↦ ?_⟩
    have hm := hg_bound n
    rw [abs_of_nonneg (sub_nonneg.mpr hm.2)]
    linarith [hm.1]
  have htsum_eq : ∑' n : ℕ, betaApproxInfectionProb α β (n : ℝ) * (μN {n}).toReal =
      1 - ∫ n : ℕ, g (n : ℝ) ∂μN := by
    simp_rw [betaApproxInfectionProb_def]
    rw [← (summable_mul_measure_nat hsum_bound μN).2,
      integral_sub (integrable_const 1) hg_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  have hlt : ∑' n : ℕ, betaApproxInfectionProb α β (n : ℝ) * (μN {n}).toReal <
      betaPoissonApproxInfectionProb α β μn := by
    rw [htsum_eq, betaPoissonApproxInfectionProb_def]
    exact sub_lt_sub_left hj_lt 1
  exact ⟨hlt, hlt.ne⟩

/-! ### Example `C₂'`: Beta infectivity and negative binomial dose -/

/-- Exact Beta–Negative Binomial Model `C₂'` expected infection probability (`Haas 2002`):
`P^{(C₂')}(α, β, r, p) = 1 - ₂F₁(r, β; α + β; 1 - p) * p ^ r`. -/
def betaNegBinInfectionProb (α β r p : ℝ) : ℝ :=
  1 - ordinaryHypergeometric r β (α + β) (1 - p) * p ^ r

/-- Unfolding lemma for `betaNegBinInfectionProb`. -/
theorem betaNegBinInfectionProb_def (α β r p : ℝ) :
    betaNegBinInfectionProb α β r p =
      1 - ordinaryHypergeometric r β (α + β) (1 - p) * p ^ r := by
  rfl

/-- Mean-variance parameterization of `betaNegBinInfectionProb` with respect to dose `(μn, vn)` at
fixed Beta shape parameters `(α, β)`. -/
def betaNegBinInfectionProbMV (α β μn vn : ℝ) : ℝ :=
  betaNegBinInfectionProb α β (μn ^ 2 / (vn - μn)) (μn / vn)

/-- Unfolding lemma for `betaNegBinInfectionProbMV`. -/
theorem betaNegBinInfectionProbMV_def (α β μn vn : ℝ) :
    betaNegBinInfectionProbMV α β μn vn =
      betaNegBinInfectionProb α β (μn ^ 2 / (vn - μn)) (μn / vn) := by
  rfl

/-- Full mean-variance parameterization `P^{(C₂')}(μ_x, v_x, μ_n, v_n)`. -/
def betaNegBinInfectionProbFullMV (μx vx μn vn : ℝ) : ℝ :=
  betaNegBinInfectionProbMV (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) μn vn

/-- Unfolding lemma for `betaNegBinInfectionProbFullMV`. -/
theorem betaNegBinInfectionProbFullMV_def (μx vx μn vn : ℝ) :
    betaNegBinInfectionProbFullMV μx vx μn vn =
      betaNegBinInfectionProbMV (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) μn vn := by
  rfl

/-- At `p = 1` (degenerate zero dose), `betaNegBinInfectionProb` vanishes. -/
@[simp, grind =]
theorem betaNegBinInfectionProb_one_right (α β r : ℝ) :
    betaNegBinInfectionProb α β r 1 = 0 := by
  simp [betaNegBinInfectionProb_def]

/-- Integrating `negBinDoseInfectionProb x r p` against `ProbabilityTheory.betaMeasure α β` equals
`betaNegBinInfectionProb α β r p`. -/
theorem integral_negBinDoseInfectionProb_betaMeasure {α β r p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ x, negBinDoseInfectionProb x r p ∂betaMeasure α β = betaNegBinInfectionProb α β r p := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have h1p_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p_abs : |1 - p| < 1 := by rw [abs_of_nonneg h1p_nn]; linarith
  have hint_surv : Integrable (fun x : ℝ ↦ (p / (p + x * (1 - p))) ^ r) (betaMeasure α β) := by
    have heq : (fun x : ℝ ↦ (p / (p + x * (1 - p))) ^ r) =
        fun x : ℝ ↦ 1 - negBinDoseInfectionProb x r p :=
      funext fun x ↦ by rw [negBinDoseInfectionProb_def]; ring
    rw [heq]
    exact (integrable_const 1).sub (integrable_negBinDose_beta hα hβ hr.le hp hp1)
  have hrew : (fun x : ℝ ↦ negBinDoseInfectionProb x r p) =
      fun x : ℝ ↦ (1 : ℝ) - (p / (p + x * (1 - p))) ^ r :=
    funext fun x ↦ negBinDoseInfectionProb_def x r p
  rw [hrew, integral_sub (integrable_const 1) hint_surv, integral_const, probReal_univ, smul_eq_mul,
    mul_one, TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hα hβ, smul_eq_mul]
  simp_rw [smul_eq_mul]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    betaNegBinInfectionProb_def, ordinaryHypergeometric_symm r β (α + β) (1 - p),
    Real.ordinaryHypergeometric_eq_euler_integral r hβ (lt_add_of_pos_left β hα) h1p_abs,
    add_sub_cancel_right]
  have hpref : 1 / beta α β = Real.Gamma (α + β) / (Real.Gamma β * Real.Gamma α) := by
    rw [beta]
    have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    have hGαβ : Real.Gamma (α + β) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
    field_simp [hGα, hGβ, hGαβ]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun x : ℝ ↦ x ^ (α - 1) * (1 - x) ^ (β - 1) * (p / (p + x * (1 - p))) ^ r) (1 : ℝ)
    (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [sub_zero, sub_self] at hsub
  rw [hpref, ← hsub, mul_assoc, ← intervalIntegral.integral_mul_const]
  congr 2
  refine intervalIntegral.integral_congr_ae ?_
  rw [Set.uIoc_of_le zero_le_one]
  filter_upwards with t ht
  have hden : 0 < 1 - (1 - p) * t := by linarith [mul_le_of_le_one_right h1p_nn ht.2]
  have hden_eq : p + (1 - t) * (1 - p) = 1 - (1 - p) * t := by ring
  rw [sub_sub_cancel, hden_eq, Real.div_rpow hp.le hden.le, div_eq_mul_inv,
    ← Real.rpow_neg hden.le]
  ring

/-- Measure-level bridge for Beta–Negative Binomial infection probability:
`expectedInfectionProb (betaMeasure α β) (negativeBinomialMeasure r p) =`
`betaNegBinInfectionProb α β r p`. -/
theorem expectedInfectionProb_betaMeasure_negativeBinomialMeasure {α β r p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    expectedInfectionProb (betaMeasure α β) (TauCeti.Probability.negativeBinomialMeasure r p) =
      betaNegBinInfectionProb α β r p := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp hp1
  rw [expectedInfectionProb_eq_integral_heterogeneousDose (betaMeasure α β)
    (TauCeti.Probability.ae_mem_Icc_betaMeasure α β)
    (TauCeti.Probability.negativeBinomialMeasure r p)]
  have hcongr :
      (fun x : ℝ ↦
        heterogeneousDoseInfectionProb x (TauCeti.Probability.negativeBinomialMeasure r p)) =ᵐ[
          betaMeasure α β]
      fun x : ℝ ↦ negBinDoseInfectionProb x r p := by
    filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
    exact heterogeneousDoseInfectionProb_negativeBinomialMeasure x r p hr hp hp1 hx
  rw [integral_congr_ae hcongr, integral_negBinDoseInfectionProb_betaMeasure hα hβ hr hp hp1]

/-- Series representation of `betaNegBinInfectionProb` as the negative-binomial mixture of
`betaModelInfectionProb`. -/
theorem tsum_betaModelInfectionProb_mul_negativeBinomialMeasure {α β r p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∑' n : ℕ, betaModelInfectionProb α β (n : ℝ) *
        ((TauCeti.Probability.negativeBinomialMeasure r p) {n}).toReal =
      betaNegBinInfectionProb α β r p := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  let _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp hp1
  rw [← expectedInfectionProb_betaMeasure_negativeBinomialMeasure hα hβ hr hp hp1,
    expectedInfectionProb_eq_tsum_betweenHost (betaMeasure α β)
      (TauCeti.Probability.ae_mem_Icc_betaMeasure α β)
      (TauCeti.Probability.negativeBinomialMeasure r p)]
  exact tsum_congr fun n ↦ by rw [betweenHostInfectionProb_betaMeasure hα hβ n]

/-- Strict `(0, 1)` bounds for `betaNegBinInfectionProb` when `0 < α, 0 < β, 0 < r, 0 < p < 1`. -/
theorem betaNegBinInfectionProb_mem_Ioo {α β r p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) :
    betaNegBinInfectionProb α β r p ∈ Set.Ioo (0 : ℝ) 1 := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have hint_nb := integrable_negBinDose_beta hα hβ hr.le hp hp1.le
  have h0_lt : 0 < ∫ x, negBinDoseInfectionProb x r p ∂betaMeasure α β := by
    simpa only [integral_const, smul_zero] using
      integral_lt_of_ae_lt (integrable_const (0 : ℝ)) hint_nb (by
      filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
      have hx0 : 0 < x := hx.1
      have h1p : 0 < 1 - p := sub_pos.mpr hp1
      have hden : 0 < p + x * (1 - p) := by positivity
      have hrat_lt : p / (p + x * (1 - p)) < 1 := by
        rw [div_lt_one hden]
        linarith [mul_pos hx0 h1p]
      rw [negBinDoseInfectionProb_def, sub_pos]
      exact Real.rpow_lt_one (div_pos hp hden).le hrat_lt hr)
  have hlt_1 : ∫ x, negBinDoseInfectionProb x r p ∂betaMeasure α β < 1 := by
    have hconst : ∫ _ : ℝ, (1 : ℝ) ∂betaMeasure α β = 1 := by simp
    rw [← hconst]
    refine integral_lt_of_ae_lt hint_nb (integrable_const 1) ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
    have hx0 : 0 < x := hx.1
    have h1p : 0 < 1 - p := sub_pos.mpr hp1
    have hden : 0 < p + x * (1 - p) := by positivity
    rw [negBinDoseInfectionProb_def, sub_lt_self_iff]
    exact Real.rpow_pos_of_pos (div_pos hp hden) r
  rw [integral_negBinDoseInfectionProb_betaMeasure hα hβ hr hp hp1.le] at h0_lt hlt_1
  exact ⟨h0_lt, hlt_1⟩

/-- `[0, 1]` bounds for `betaNegBinInfectionProb` when `0 < α, 0 < β, 0 < r, 0 < p ≤ 1`. -/
theorem betaNegBinInfectionProb_mem_Icc {α β r p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1) :
    betaNegBinInfectionProb α β r p ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hp1 with rfl | hlt
  · simp
  · exact Set.Ioo_subset_Icc_self (betaNegBinInfectionProb_mem_Ioo hα hβ hr hp hlt)

/-- Strict `(0, 1)` bounds for `betaNegBinInfectionProbMV` when `0 < α, 0 < β, 0 < μn < vn`. -/
theorem betaNegBinInfectionProbMV_mem_Ioo {α β μn vn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) (hvn : μn < vn) :
    betaNegBinInfectionProbMV α β μn vn ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr : 0 < μn ^ 2 / (vn - μn) := div_pos (sq_pos_of_pos hμn) (sub_pos.mpr hvn)
  have hvn0 : 0 < vn := hμn.trans hvn
  exact betaNegBinInfectionProb_mem_Ioo hα hβ hr (div_pos hμn hvn0) ((div_lt_one hvn0).mpr hvn)

/-- Strict `(0, 1)` bounds for `betaNegBinInfectionProbFullMV` on the admissible moment domain. -/
theorem betaNegBinInfectionProbFullMV_mem_Ioo {μx vx μn vn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx))
    (hμn : 0 < μn) (hvn : μn < vn) :
    betaNegBinInfectionProbFullMV μx vx μn vn ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  exact betaNegBinInfectionProbMV_mem_Ioo hα hβ hμn hvn

/-! ### Poisson limit (`cor:Cprime2_reduces_to_Cprime1`) and variance monotonicity
(`pro:PCprime2_variance`) -/

private lemma betaNegBinInfectionProbMV_eq_integral {α β μn vn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) (hvn : μn < vn) :
    betaNegBinInfectionProbMV α β μn vn =
      ∫ x, negBinDoseInfectionProbMV x μn vn ∂betaMeasure α β := by
  have hr : 0 < μn ^ 2 / (vn - μn) := div_pos (sq_pos_of_pos hμn) (sub_pos.mpr hvn)
  have hvn0 : 0 < vn := hμn.trans hvn
  have hp : 0 < μn / vn := div_pos hμn hvn0
  have hp1 : μn / vn ≤ 1 := (div_le_one hvn0).mpr hvn.le
  rw [betaNegBinInfectionProbMV_def, ← integral_negBinDoseInfectionProb_betaMeasure hα hβ hr hp hp1]
  simp_rw [funext fun x ↦ negBinDoseInfectionProbMV_def x μn vn]

/-- Poisson limit of the Beta–Negative Binomial model: for `0 < α, 0 < β, 0 < μn`,
`betaNegBinInfectionProbMV α β μn vn → betaPoissonInfectionProb α β μn` as `vn ↘ μn`. -/
theorem tendsto_betaNegBinInfectionProbMV_at_mean {α β μn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) :
    Tendsto (fun vn : ℝ ↦ betaNegBinInfectionProbMV α β μn vn) (𝓝[>] μn)
      (𝓝 (betaPoissonInfectionProb α β μn)) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have ht : Tendsto (fun vn : ℝ ↦ ∫ x, negBinDoseInfectionProbMV x μn vn ∂betaMeasure α β)
      (𝓝[>] μn) (𝓝 (∫ x, poissonDoseInfectionProb x μn ∂betaMeasure α β)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · refine Eventually.of_forall fun vn ↦ ?_
      have hm : Measurable (fun x : ℝ ↦ negBinDoseInfectionProbMV x μn vn) := by
        simp_rw [funext fun x ↦ negBinDoseInfectionProbMV_def x μn vn,
          funext fun x ↦ negBinDoseInfectionProb_def x _ _]
        fun_prop
      exact hm.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with vn hvn
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
      have hmem := negBinDoseInfectionProbMV_mem_Icc hx.1 hμn hvn
      rw [Real.norm_of_nonneg hmem.1]
      exact hmem.2
    · filter_upwards with x
      exact tendsto_negBinDoseInfectionProbMV_at_mean x hμn
  rw [integral_poissonDoseInfectionProb_betaMeasure hα hβ μn] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with vn hvn
  exact (betaNegBinInfectionProbMV_eq_integral hα hβ hμn hvn).symm

/-- Mean-variance `(μ_x, v_x)` Poisson limit of the Beta–Negative Binomial model:
for `μx ∈ (0, 1)`, `vx ∈ (0, v_max(μx))`, and `0 < μn`,
`betaNegBinInfectionProbFullMV μx vx μn vn → betaPoissonInfectionProbMV μx vx μn` as `vn ↘ μn`. -/
theorem tendsto_betaNegBinInfectionProbFullMV_at_mean {μx vx μn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) (hμn : 0 < μn) :
    Tendsto (fun vn : ℝ ↦ betaNegBinInfectionProbFullMV μx vx μn vn) (𝓝[>] μn)
      (𝓝 (betaPoissonInfectionProbMV μx vx μn)) := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  simpa [betaNegBinInfectionProbFullMV_def, betaPoissonInfectionProbMV_def] using
    tendsto_betaNegBinInfectionProbMV_at_mean hα hβ hμn

/-- For `0 < α, 0 < β, 0 < μn`, `betaNegBinInfectionProbMV α β μn vn` is strictly decreasing in
the dose variance `vn` on `(μn, ∞)`. -/
theorem betaNegBinInfectionProbMV_strictAntiOn_var {α β μn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) :
    StrictAntiOn (fun vn ↦ betaNegBinInfectionProbMV α β μn vn) (Set.Ioi μn) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  intro v₁ hv₁ v₂ hv₂ hv12
  dsimp only
  rw [betaNegBinInfectionProbMV_eq_integral hα hβ hμn hv₁,
    betaNegBinInfectionProbMV_eq_integral hα hβ hμn hv₂]
  refine integral_lt_of_ae_lt (integrable_negBinDoseMV_beta hα hβ hμn hv₂)
    (integrable_negBinDoseMV_beta hα hβ hμn hv₁) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
  exact negBinDoseInfectionProbMV_strictAntiOn_var hx.1 hμn hv₁ hv₂ hv12

/-- For `μx ∈ (0, 1)`, `vx ∈ (0, v_max(μx))`, and `0 < μn`,
`betaNegBinInfectionProbFullMV μx vx μn vn` is strictly decreasing in `vn` on `(μn, ∞)`. -/
theorem betaNegBinInfectionProbFullMV_strictAntiOn_var {μx vx μn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) (hμn : 0 < μn) :
    StrictAntiOn (fun vn ↦ betaNegBinInfectionProbFullMV μx vx μn vn) (Set.Ioi μn) := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  simpa [betaNegBinInfectionProbFullMV_def] using
    betaNegBinInfectionProbMV_strictAntiOn_var hα hβ hμn

/-! ### Hierarchy of models `A, C₁, C₁', C₂'` -/

/-- Jensen inequality step for `betaModelInfectionProb` over any finite-mean discrete dose
distribution `μN`: `expectedInfectionProb (betaMeasure α β) μN ≤ betaModelInfectionProb α β E[N]`.
-/
theorem expectedInfectionProb_betaMeasure_le_betaModel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (hNint : Integrable (fun n : ℕ ↦ (n : ℝ)) μN) :
    expectedInfectionProb (betaMeasure α β) μN ≤
      betaModelInfectionProb α β (∫ n : ℕ, (n : ℝ) ∂μN) := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  set μn : ℝ := ∫ n : ℕ, (n : ℝ) ∂μN
  have hμn : 0 ≤ μn := integral_nonneg fun n ↦ Nat.cast_nonneg n
  have hpt : ∀ᵐ x ∂betaMeasure α β,
      heterogeneousDoseInfectionProb x μN ≤ homogeneousInfectionProbReal x μn := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
    rw [heterogeneousDoseInfectionProb_eq_one_sub_integral x μN ⟨hx.1.le, hx.2.le⟩,
      homogeneousInfectionProbReal_def]
    refine sub_le_sub_left ?_ 1
    have hpos : 0 < 1 - x := sub_pos.mpr hx.2
    let g : ℝ → ℝ := fun t ↦ (1 - x) ^ t
    have hconv : ConvexOn ℝ (Set.Ici 0) g :=
      (convexOn_rpow_left hpos).subset (Set.subset_univ _) (convex_Ici 0)
    have hcont : Continuous g := by
      have heq : g = fun t : ℝ ↦ Real.exp (Real.log (1 - x) * t) :=
        funext fun t ↦ Real.rpow_def_of_pos hpos t
      rw [heq]
      exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hint_g : Integrable (fun n : ℕ ↦ g (n : ℝ)) μN :=
      integrable_nat_Icc μN fun n ↦ by
        have heq : g (n : ℝ) = (1 - x) ^ n := Real.rpow_natCast (1 - x) n
        rw [heq]
        exact one_sub_pow_mem_Icc ⟨hx.1.le, hx.2.le⟩ n
    simpa [g, Real.rpow_natCast] using hconv.map_integral_le hcont.continuousOn isClosed_Ici
      (ae_of_all μN fun n ↦ Nat.cast_nonneg n) hNint hint_g
  have hint_lhs : Integrable (fun x : ℝ ↦ heterogeneousDoseInfectionProb x μN)
      (betaMeasure α β) := by
    have hcongr : (fun x : ℝ ↦ heterogeneousDoseInfectionProb x μN) =ᵐ[betaMeasure α β]
        fun x : ℝ ↦ 1 - ∫ n : ℕ, (1 - x) ^ n ∂μN := by
      filter_upwards [TauCeti.Probability.ae_mem_Icc_betaMeasure α β] with x hx
      exact heterogeneousDoseInfectionProb_eq_one_sub_integral x μN hx
    have hm : Measurable (fun x : ℝ ↦ 1 - ∫ n : ℕ, (1 - x) ^ n ∂μN) := by
      have hcont : Continuous (Function.uncurry fun (x : ℝ) (n : ℕ) ↦ (1 - x) ^ n) :=
        continuous_prod_of_discrete_right.mpr fun n ↦ (continuous_const.sub continuous_id).pow n
      exact measurable_const.sub hcont.stronglyMeasurable.integral_prod_right.measurable
    refine (integrable_betaMeasure_Icc hα hβ hm fun x hx ↦ ?_).congr hcongr.symm
    rw [← heterogeneousDoseInfectionProb_eq_one_sub_integral x μN hx]
    exact heterogeneousDoseInfectionProb_mem_Icc x μN hx
  calc
    expectedInfectionProb (betaMeasure α β) μN
        = ∫ x, heterogeneousDoseInfectionProb x μN ∂betaMeasure α β :=
          expectedInfectionProb_eq_integral_heterogeneousDose (betaMeasure α β)
            (TauCeti.Probability.ae_mem_Icc_betaMeasure α β) μN
    _ ≤ ∫ x, homogeneousInfectionProbReal x μn ∂betaMeasure α β :=
          integral_mono_ae hint_lhs (integrable_homogeneousReal_beta hα hβ hμn) hpt
    _ = betaModelInfectionProb α β μn := by
          rw [← betweenHostInfectionProbReal_def]
          exact betweenHostInfectionProbReal_betaMeasure hα hβ hμn

/-- Strict inequality `P^{(C₁')}(α, β, μn) < P^{(C₁)}(α, β, μn)` for all `0 < α, 0 < β, 0 < μn`.
-/
theorem betaPoissonInfectionProb_lt_betaModelInfectionProb {α β μn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) :
    betaPoissonInfectionProb α β μn < betaModelInfectionProb α β μn := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [← integral_poissonDoseInfectionProb_betaMeasure hα hβ μn,
    ← betweenHostInfectionProbReal_betaMeasure hα hβ hμn.le, betweenHostInfectionProbReal_def]
  refine integral_lt_of_ae_lt (integrable_poissonDose_beta hα hβ hμn.le)
    (integrable_homogeneousReal_beta hα hβ hμn.le) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
  rw [homogeneousInfectionProbReal_def]
  exact (homogeneous_gt_poisson_gt_negBin_infectionProb hx hμn (lt_add_one μn)).1

/-- Strict inequality `P^{(C₂')}(α, β, μn, vn) < P^{(C₁')}(α, β, μn)` for all
`0 < α, 0 < β, 0 < μn < vn`. -/
theorem betaNegBinInfectionProbMV_lt_betaPoissonInfectionProb {α β μn vn : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hμn : 0 < μn) (hvn : μn < vn) :
    betaNegBinInfectionProbMV α β μn vn < betaPoissonInfectionProb α β μn := by
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  rw [betaNegBinInfectionProbMV_eq_integral hα hβ hμn hvn,
    ← integral_poissonDoseInfectionProb_betaMeasure hα hβ μn]
  refine integral_lt_of_ae_lt (integrable_negBinDoseMV_beta hα hβ hμn hvn)
    (integrable_poissonDose_beta hα hβ hμn.le) ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioo_betaMeasure α β] with x hx
  exact (homogeneous_gt_poisson_gt_negBin_infectionProb hx hμn hvn).2

/-- At unit dose `μn = 1`, Model `C₁` coincides identically with Model `A`:
`P^{(C₁)}(μx, vx, 1) = P^{(A)}(μx, 1) = μx`. -/
theorem betaModelInfectionProbMV_one_right {μx vx : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) :
    betaModelInfectionProbMV μx vx 1 = homogeneousInfectionProbReal μx 1 := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  rw [betaModelInfectionProbMV_def, betaModelInfectionProb_one_right hα hβ,
    betaAlphaOfMoments_div_add hvx.1 hvx.2, homogeneousInfectionProbReal_one_right]

private lemma hasDerivAt_one_sub_rpow {x μn : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ μn) (-μn * (1 - x) ^ (μn - 1)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x :=
    ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  exact (hlin.rpow_const (Or.inl (sub_pos.mpr hx.2).ne')).congr_deriv (by ring)

private lemma beta_moment_survival_integral {μx vx : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx))
    (μn : ℝ) (hμn : 0 ≤ μn) :
    Integrable (fun x : ℝ ↦ (1 - x) ^ μn)
        (betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)) ∧
      ∫ x, (1 - x) ^ μn ∂betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) =
        1 - betaModelInfectionProbMV μx vx μn := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  let _ : IsProbabilityMeasure (betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)) :=
    isProbabilityMeasureBeta hα hβ
  have heq : (fun x : ℝ ↦ (1 - x) ^ μn) = fun x : ℝ ↦ x ^ (0 : ℝ) * (1 - x) ^ μn :=
    funext fun x ↦ by simp
  have hint_g : Integrable (fun x : ℝ ↦ (1 - x) ^ μn)
      (betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)) := by
    rw [heq]
    exact (TauCeti.Probability.integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hα hβ).mpr
      ⟨by linarith, by linarith⟩
  have h := betweenHostInfectionProbReal_betaMeasure hα hβ hμn
  rw [betweenHostInfectionProbReal_def] at h
  have hrew : (fun x ↦ homogeneousInfectionProbReal x μn) = fun x ↦ (1 : ℝ) - (1 - x) ^ μn :=
    funext fun x ↦ homogeneousInfectionProbReal_def x μn
  rw [hrew, integral_sub (integrable_const 1) hint_g, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at h
  refine ⟨hint_g, ?_⟩
  rw [betaModelInfectionProbMV_def]
  linarith

/-- Strict Jensen inequality for `1 < μn`:
`P^{(C₁)}(μx, vx, μn) < P^{(A)}(μx, μn)`. -/
theorem betaModelInfectionProbMV_lt_homogeneous_of_one_lt {μx vx μn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) (hμn : 1 < μn) :
    betaModelInfectionProbMV μx vx μn < homogeneousInfectionProbReal μx μn := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  let μX := betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)
  let _ : IsProbabilityMeasure μX := isProbabilityMeasureBeta hα hβ
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ μn
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn
  have hg_sconv : StrictConvexOn ℝ (Set.Icc 0 1) g := by
    refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) hg_cont ?_
    rw [interior_Icc]
    intro x₁ hx₁ x₂ hx₂ _
    rw [(hasDerivAt_one_sub_rpow hx₁).deriv, (hasDerivAt_one_sub_rpow hx₂).deriv]
    have hrpow : (1 - x₂) ^ (μn - 1) < (1 - x₁) ^ (μn - 1) :=
      Real.rpow_lt_rpow (sub_pos.mpr hx₂.2).le (by linarith) (sub_pos.mpr hμn)
    exact mul_lt_mul_of_neg_left hrpow (neg_neg_of_pos (by linarith))
  have hint_id : Integrable (fun x : ℝ ↦ x) μX := by
    simpa using TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
  obtain ⟨hint_g, hsurv⟩ := beta_moment_survival_integral hμ hvx μn (by linarith)
  have hj := (hg_sconv.ae_eq_const_or_map_average_lt hg_cont isClosed_Icc
    (TauCeti.Probability.ae_mem_Icc_betaMeasure _ _) hint_id hint_g).resolve_left
    fun hconst ↦ not_ae_eq_const_betaMeasure hα hβ hconst
  rw [average_eq_integral, average_eq_integral, TauCeti.Probability.integral_id_betaMeasure hα hβ,
    betaAlphaOfMoments_div_add hvx.1 hvx.2] at hj
  dsimp only [g] at hj
  rw [hsurv, homogeneousInfectionProbReal_def] at *
  linarith

/-- Non-strict Jensen inequality for `1 ≤ μn`:
`P^{(C₁)}(μx, vx, μn) ≤ P^{(A)}(μx, μn)`. -/
theorem betaModelInfectionProbMV_le_homogeneous {μx vx μn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx)) (hμn : 1 ≤ μn) :
    betaModelInfectionProbMV μx vx μn ≤ homogeneousInfectionProbReal μx μn := by
  set α := betaAlphaOfMoments μx vx
  set β := betaBetaOfMoments μx vx
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  let _ : IsProbabilityMeasure (betaMeasure α β) := isProbabilityMeasureBeta hα hβ
  have h := betweenHostInfectionProbReal_le_homogeneous (betaMeasure α β)
    (TauCeti.Probability.ae_mem_Icc_betaMeasure α β) hμn
  rw [betweenHostInfectionProbReal_betaMeasure hα hβ (zero_le_one.trans hμn),
    TauCeti.Probability.integral_id_betaMeasure hα hβ,
    betaAlphaOfMoments_div_add hvx.1 hvx.2] at h
  rw [betaModelInfectionProbMV_def]
  exact h

/-- Small-mean-dose reversal (`0 < μn < 1`): when `0 < μn < 1`, `(1 - x) ^ μn` is strictly concave
on `[0, 1]` so `P^{(A)}(μx, μn) < P^{(C₁)}(μx, vx, μn)`. -/
theorem homogeneous_lt_betaModelInfectionProbMV_of_lt_one {μx vx μn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx))
    (hμn0 : 0 < μn) (hμn1 : μn < 1) :
    homogeneousInfectionProbReal μx μn < betaModelInfectionProbMV μx vx μn := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  let μX := betaMeasure (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)
  let _ : IsProbabilityMeasure μX := isProbabilityMeasureBeta hα hβ
  let g : ℝ → ℝ := fun x ↦ (1 - x) ^ μn
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hμn0.le).continuousOn
  have hg_sconc : StrictConcaveOn ℝ (Set.Icc 0 1) g := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 1) hg_cont ?_
    rw [interior_Icc]
    intro x₁ hx₁ x₂ hx₂ _
    rw [(hasDerivAt_one_sub_rpow hx₁).deriv, (hasDerivAt_one_sub_rpow hx₂).deriv]
    have h1x₂ : 0 < 1 - x₂ := sub_pos.mpr hx₂.2
    have h1x₁ : 1 - x₂ < 1 - x₁ := by linarith
    have hrpow_pos : (1 - x₂) ^ (1 - μn) < (1 - x₁) ^ (1 - μn) :=
      Real.rpow_lt_rpow h1x₂.le h1x₁ (sub_pos.mpr hμn1)
    have hrpow_neg : (1 - x₁) ^ (μn - 1) < (1 - x₂) ^ (μn - 1) := by
      rw [show μn - 1 = -(1 - μn) by ring, Real.rpow_neg h1x₂.le,
        Real.rpow_neg (h1x₂.trans h1x₁).le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos h1x₂ _) hrpow_pos
    exact mul_lt_mul_of_neg_left hrpow_neg (neg_neg_of_pos hμn0)
  have hint_id : Integrable (fun x : ℝ ↦ x) μX := by
    simpa using TauCeti.Probability.integrable_pow_betaMeasure hα hβ 1
  obtain ⟨hint_g, hsurv⟩ := beta_moment_survival_integral hμ hvx μn hμn0.le
  have hj := (hg_sconc.ae_eq_const_or_lt_map_average hg_cont isClosed_Icc
    (TauCeti.Probability.ae_mem_Icc_betaMeasure _ _) hint_id hint_g).resolve_left
    fun hconst ↦ not_ae_eq_const_betaMeasure hα hβ hconst
  rw [average_eq_integral, average_eq_integral, TauCeti.Probability.integral_id_betaMeasure hα hβ,
    betaAlphaOfMoments_div_add hvx.1 hvx.2] at hj
  dsimp only [g] at hj
  rw [hsurv, homogeneousInfectionProbReal_def] at *
  linarith

/-- Concrete witness at `μx = 1 / 2, vx = 1 / 12` (`α = β = 1`), `μn = 1 / 2`: for mean dose
below `1`, Model `C₁` strictly exceeds Model `A` (`1 - 2 ^ (-1 / 2) < 1 / 3`), while
`C₁ > C₁' > C₂'` still holds. -/
theorem inequalities_PA_PC_PCp_small_dose_witness :
    let μx : ℝ := 1 / 2
    let vx : ℝ := 1 / 12
    let μn : ℝ := 1 / 2
    let vn : ℝ := 2
    μx ∈ Set.Ioo (0 : ℝ) 1 ∧ vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx) ∧
    homogeneousInfectionProbReal μx μn = 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) ∧
    betaModelInfectionProbMV μx vx μn = 1 / 3 ∧
    homogeneousInfectionProbReal μx μn < betaModelInfectionProbMV μx vx μn ∧
    betaPoissonInfectionProbMV μx vx μn < betaModelInfectionProbMV μx vx μn ∧
    betaNegBinInfectionProbFullMV μx vx μn vn < betaPoissonInfectionProbMV μx vx μn := by
  intro μx vx μn vn
  have hμ : μx ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx) := by rw [betaMaxVar_def]; norm_num [μx, vx]
  have hαeq : betaAlphaOfMoments μx vx = 1 := by rw [betaAlphaOfMoments_def]; norm_num [μx, vx]
  have hβeq : betaBetaOfMoments μx vx = 1 := by rw [betaBetaOfMoments_def]; norm_num [μx, vx]
  have hPA : homogeneousInfectionProbReal μx μn = 1 - (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [homogeneousInfectionProbReal_def]; norm_num [μx, μn]
  have hPC1 : betaModelInfectionProbMV μx vx μn = 1 / 3 := by
    rw [betaModelInfectionProbMV_def, hαeq, hβeq, betaModelInfectionProb_def]
    have hG32_ne : Real.Gamma (3 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    norm_num [μn]
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    field_simp [hG32_ne]
    ring
  have hlt1 : homogeneousInfectionProbReal μx μn < betaModelInfectionProbMV μx vx μn :=
    homogeneous_lt_betaModelInfectionProbMV_of_lt_one hμ hvx (by norm_num) (by norm_num)
  have hlt2 : betaPoissonInfectionProbMV μx vx μn < betaModelInfectionProbMV μx vx μn := by
    rw [betaPoissonInfectionProbMV_def, betaModelInfectionProbMV_def, hαeq, hβeq]
    exact betaPoissonInfectionProb_lt_betaModelInfectionProb one_pos one_pos (by norm_num)
  have hlt3 : betaNegBinInfectionProbFullMV μx vx μn vn < betaPoissonInfectionProbMV μx vx μn := by
    rw [betaNegBinInfectionProbFullMV_def, betaPoissonInfectionProbMV_def, hαeq, hβeq]
    exact betaNegBinInfectionProbMV_lt_betaPoissonInfectionProb one_pos one_pos
      (by norm_num) (by norm_num)
  exact ⟨hμ, hvx, hPA, hPC1, hlt1, hlt2, hlt3⟩

/-- Unconditional strict hierarchy `P^{(C₁)} > P^{(C₁')} > P^{(C₂')}` for all `0 < μn < vn`. -/
theorem inequalities_PC_PCp_strict {μx vx μn vn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx))
    (hμn : 0 < μn) (hvn : μn < vn) :
    betaModelInfectionProbMV μx vx μn > betaPoissonInfectionProbMV μx vx μn ∧
      betaPoissonInfectionProbMV μx vx μn > betaNegBinInfectionProbFullMV μx vx μn vn := by
  obtain ⟨hα, hβ⟩ := beta_moment_pos_params hμ hvx
  refine ⟨?_, ?_⟩
  · rw [gt_iff_lt, betaPoissonInfectionProbMV_def, betaModelInfectionProbMV_def]
    exact betaPoissonInfectionProb_lt_betaModelInfectionProb hα hβ hμn
  · rw [gt_iff_lt, betaNegBinInfectionProbFullMV_def, betaPoissonInfectionProbMV_def]
    exact betaNegBinInfectionProbMV_lt_betaPoissonInfectionProb hα hβ hμn hvn

/-- Non-strict four-model hierarchy: for `μx ∈ (0, 1)`, `vx ∈ (0, v_max(μx))`, `1 ≤ μn`, and
`μn < vn`,
`P^{(A)}(μx, μn) ≥ P^{(C₁)}(μx, vx, μn) ≥ P^{(C₁')}(μx, vx, μn) ≥ P^{(C₂')}(μx, vx, μn, vn)`. -/
theorem inequalities_PA_PC_PCp {μx vx μn vn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx))
    (hμn : 1 ≤ μn) (hvn : μn < vn) :
    homogeneousInfectionProbReal μx μn ≥ betaModelInfectionProbMV μx vx μn ∧
      betaModelInfectionProbMV μx vx μn ≥ betaPoissonInfectionProbMV μx vx μn ∧
      betaPoissonInfectionProbMV μx vx μn ≥ betaNegBinInfectionProbFullMV μx vx μn vn := by
  have hsub := inequalities_PC_PCp_strict hμ hvx (zero_lt_one.trans_le hμn) hvn
  exact ⟨betaModelInfectionProbMV_le_homogeneous hμ hvx hμn, hsub.1.le, hsub.2.le⟩

/-- Strict four-model hierarchy: for `μx ∈ (0, 1)`, `vx ∈ (0, v_max(μx))`, `1 < μn`, and
`μn < vn`,
`P^{(A)}(μx, μn) > P^{(C₁)}(μx, vx, μn) > P^{(C₁')}(μx, vx, μn) > P^{(C₂')}(μx, vx, μn, vn)`. -/
theorem inequalities_PA_PC_PCp_strict {μx vx μn vn : ℝ}
    (hμ : μx ∈ Set.Ioo (0 : ℝ) 1) (hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx))
    (hμn : 1 < μn) (hvn : μn < vn) :
    homogeneousInfectionProbReal μx μn > betaModelInfectionProbMV μx vx μn ∧
      betaModelInfectionProbMV μx vx μn > betaPoissonInfectionProbMV μx vx μn ∧
      betaPoissonInfectionProbMV μx vx μn > betaNegBinInfectionProbFullMV μx vx μn vn := by
  have hsub := inequalities_PC_PCp_strict hμ hvx (zero_lt_one.trans hμn) hvn
  exact ⟨betaModelInfectionProbMV_lt_homogeneous_of_one_lt hμ hvx hμn, hsub.1, hsub.2⟩

/-- Concrete hierarchy witness: at `vx = 2 / 25` (`0.08`), `μn = 5`, `vn = 20`, every
`μx ∈ [1 / 10, 9 / 10]` lies strictly inside `(μx⁻(vx), μx⁺(vx))` and satisfies the full strict
hierarchy `P^{(A)} > P^{(C₁)} > P^{(C₁')} > P^{(C₂')}`; at the midpoint `μx = 1 / 2`,
`α = β = 17 / 16`, `r = 5 / 3`, `p = 1 / 4`, `P^{(A)}(1 / 2, 5) = 31 / 32`, and
`P^{(C₁)}(1 / 2, 2 / 25, 5) = 5507 / 6560`. -/
theorem fig6_witness :
    let vx : ℝ := 2 / 25
    let μn : ℝ := 5
    let vn : ℝ := 20
    (∀ μx ∈ Set.Icc (1 / 10 : ℝ) (9 / 10),
      μx ∈ Set.Ioo (betaMeanLower vx) (betaMeanUpper vx) ∧
      homogeneousInfectionProbReal μx μn > betaModelInfectionProbMV μx vx μn ∧
      betaModelInfectionProbMV μx vx μn > betaPoissonInfectionProbMV μx vx μn ∧
      betaPoissonInfectionProbMV μx vx μn > betaNegBinInfectionProbFullMV μx vx μn vn) ∧
    (let μx : ℝ := 1 / 2
     betaAlphaOfMoments μx vx = 17 / 16 ∧
     betaBetaOfMoments μx vx = 17 / 16 ∧
     μn ^ 2 / (vn - μn) = 5 / 3 ∧
     μn / vn = 1 / 4 ∧
     homogeneousInfectionProbReal μx μn = 31 / 32 ∧
     betaModelInfectionProbMV μx vx μn = 5507 / 6560 ∧
     (31 / 32 : ℝ) > 5507 / 6560 ∧
     (5507 / 6560 : ℝ) > betaPoissonInfectionProbMV μx vx μn ∧
     betaPoissonInfectionProbMV μx vx μn > betaNegBinInfectionProbFullMV μx vx μn vn) := by
  intro vx μn vn
  have hcurve : ∀ μx ∈ Set.Icc (1 / 10 : ℝ) (9 / 10),
      μx ∈ Set.Ioo (betaMeanLower vx) (betaMeanUpper vx) ∧
      homogeneousInfectionProbReal μx μn > betaModelInfectionProbMV μx vx μn ∧
      betaModelInfectionProbMV μx vx μn > betaPoissonInfectionProbMV μx vx μn ∧
      betaPoissonInfectionProbMV μx vx μn > betaNegBinInfectionProbFullMV μx vx μn vn := by
    intro μx hμcc
    have hvx_lt : vx < betaMaxVar μx := by
      rw [betaMaxVar_def]
      dsimp only [vx]
      nlinarith [hμcc.1, hμcc.2]
    have hmem_pm : μx ∈ Set.Ioo (betaMeanLower vx) (betaMeanUpper vx) :=
      (vx_lt_betaMaxVar_iff_mem_Ioo (by norm_num [vx] : vx ≤ 1 / 4)).mp hvx_lt
    have hμ : μx ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hμcc.1], by linarith [hμcc.2]⟩
    have hvx : vx ∈ Set.Ioo (0 : ℝ) (betaMaxVar μx) := ⟨by norm_num [vx], hvx_lt⟩
    have hineq := inequalities_PA_PC_PCp_strict hμ hvx (μn := μn) (vn := vn)
      (by norm_num [μn]) (by norm_num [μn, vn])
    exact ⟨hmem_pm, hineq.1, hineq.2.1, hineq.2.2⟩
  refine ⟨hcurve, ?_⟩
  intro μx
  have hα : betaAlphaOfMoments μx vx = 17 / 16 := by rw [betaAlphaOfMoments_def]; norm_num [μx, vx]
  have hβ : betaBetaOfMoments μx vx = 17 / 16 := by rw [betaBetaOfMoments_def]; norm_num [μx, vx]
  have hr : μn ^ 2 / (vn - μn) = 5 / 3 := by norm_num [μn, vn]
  have hp : μn / vn = 1 / 4 := by norm_num [μn, vn]
  have hPA : homogeneousInfectionProbReal μx μn = 31 / 32 := by
    rw [homogeneousInfectionProbReal_def]; norm_num [μx, μn]
  have hPC1 : betaModelInfectionProbMV μx vx μn = 5507 / 6560 := by
    rw [betaModelInfectionProbMV_def, hα, hβ, show μn = ((5 : ℕ) : ℝ) by norm_num [μn],
      betaModelInfectionProb_natCast_eq_one_sub_prod (by norm_num) (by norm_num) 5]
    simp [Finset.prod_range_succ]
    norm_num
  have hmid := hcurve μx ⟨by norm_num [μx], by norm_num [μx]⟩
  have h1 := hmid.2.1
  have h2 := hmid.2.2.1
  have h3 := hmid.2.2.2
  rw [hPA, hPC1] at h1
  rw [hPC1] at h2
  exact ⟨hα, hβ, hr, hp, hPA, hPC1, h1, h2, h3⟩

end Papers.arxiv_2404_00822
