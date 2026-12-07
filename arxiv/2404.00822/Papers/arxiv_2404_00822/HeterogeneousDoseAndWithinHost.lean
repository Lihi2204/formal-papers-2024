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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2404_00822.GeneralSingleHit
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Transforms
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.Field

/-!
# Heterogeneous Dose and Within-Host IID Infectivity Models

This module formalizes Section 4.2 (`subsec:ModelAprime`) and Section 4.3 (`subsec:ModelB`) of
Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability: Insights from
single-hit dose-response models* (`arXiv:2404.00822v2`), proved entirely under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2404.00822».heterogeneousDoseInfectionProb`,
  `Papers.«arxiv-2404.00822».heterogeneousDoseInfectionProb_eq_one_sub_integral`: expected
  infection probability `P^{(A')}` under a random discrete dose `μN : Measure ℕ` with homogeneous
  infectivity `x`, and its integral representation `1 - ∫ n, (1 - x) ^ n ∂μN`.
* `Papers.«arxiv-2404.00822».poissonDoseInfectionProb`,
  `Papers.«arxiv-2404.00822».heterogeneousDoseInfectionProb_poissonMeasure`: exponential
  dose-response model `P^{(A'_1)}(x, μn) = 1 - exp (-x * μn)` for Poisson-distributed doses.
* `Papers.«arxiv-2404.00822».negBinDoseInfectionProb`,
  `Papers.«arxiv-2404.00822».negBinDoseInfectionProbMV`,
  `Papers.«arxiv-2404.00822».negBinDoseInfectionProb_eq_shape_mean`,
  `Papers.«arxiv-2404.00822».heterogeneousDoseInfectionProb_negativeBinomialMeasure`,
  `Papers.«arxiv-2404.00822».negativeBinomialMeasure_mean_var_params`: negative-binomial
  dose-response model `P^{(A'_2)}` in both `(r, p)` and mean-variance `(μn, vn)`
  parameterizations, together with the mean and variance bridge for
  `TauCeti.Probability.negativeBinomialMeasure`.
* `Papers.«arxiv-2404.00822».tendsto_negBinDoseInfectionProb_shape_atTop`,
  `Papers.«arxiv-2404.00822».tendsto_negBinDoseInfectionProbMV_at_mean`: convergence of the
  negative-binomial model `A'_2` to the Poisson model `A'_1` as `r → ∞` and as `vn ↘ μn`.
* `Papers.«arxiv-2404.00822».logRatioAuxiliary`,
  `Papers.«arxiv-2404.00822».logRatioAuxiliary_nonpos`,
  `Papers.«arxiv-2404.00822».logRatioAuxiliary_neg`,
  `Papers.«arxiv-2404.00822».hasDerivAt_negBinDoseInfectionProb_shape`,
  `Papers.«arxiv-2404.00822».negBinDoseInfectionProbMV_strictAntiOn_var`,
  `Papers.«arxiv-2404.00822».negBinDoseInfectionProbMV_antiOn_var`: monotonicity of `P^{(A'_2)}`
  with respect to dose variance `vn` at fixed mean dose `μn`.
* `Papers.«arxiv-2404.00822».homogeneous_ge_poisson_ge_negBin_infectionProb`,
  `Papers.«arxiv-2404.00822».homogeneous_gt_poisson_gt_negBin_infectionProb`,
  `Papers.«arxiv-2404.00822».modelAprime_witness`: comparison hierarchy between homogeneous,
  Poisson, and negative-binomial dose models and concrete intended-domain witness.
* `Papers.«arxiv-2404.00822».withinHostIIDInfectionProb`,
  `Papers.«arxiv-2404.00822».withinHostIIDInfectionProb_eq_homogeneous`,
  `Papers.«arxiv-2404.00822».modelB_product_integral_counterexample`: expected infection
  probability `P^{(B)}` for i.i.d. within-host infectivities and counterexample to the
  printed intermediate product-of-integrals formula.

## Source correspondence

* Section 4.2 (`subsec:ModelAprime`, `subsec:A1prime`, `subsec:A2prime`,
  Eqs. `eq:PAprime`, `eq:PAprime1`, `eq:PAprime2_r_p`, `eq:Aprime2_Relation_rp_muv`,
  `eq:PAprime2_mu_r`, Propositions `pro:Aprime2_reduces_to_Aprime1`, `pro:PAprime2_variance`, and
  `pro:Inequalities_PA`, Lemma `le:fyr`, and Figure 2 `fig_P_ModelsA_Ap1_Ap2`) and
  Section 4.3 (`subsec:ModelB`, Eq. `eq:Pinv_B`) of `arXiv:2404.00822v2`.

## Formalization notes

* In `arXiv:2404.00822v2` (Section 4.3, `subsec:ModelB`), the intermediate expression for
  `P^{(B)}(μ_m, n)` is printed as `∏_{i=1}^n ∫_0^1 P^{(A)}(x_i, n) ρ_m(x_i) dx_i` rather than
  `1 - ∏_{i=1}^n ∫_0^1 (1 - x_i) ρ_m(x_i) dx_i`. While the left-hand side `E[1 - ∏_i (1 - X_i)]`
  and right-hand side `1 - (1 - μ_m)^n` agree (`withinHostIIDInfectionProb_eq_homogeneous`), the
  printed middle product of integrals differs in general, as witnessed at `n = 2` under the
  uniform distribution `Beta(1, 1)` on `(0, 1)`, where the middle expression evaluates to `4 / 9`
  while both outer expressions equal `3 / 4`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter

open scoped Topology unitInterval ENNReal NNReal

namespace Papers.arxiv_2404_00822

/-! ### Models of type A': Homogeneous infectivity and heterogeneous dose -/

/-- Expected probability of infection for homogeneous microbial infectivity `x` and random
discrete dose distributed according to `μN : Measure ℕ`. -/
def heterogeneousDoseInfectionProb (x : ℝ) (μN : Measure ℕ) : ℝ :=
  ∑' n : ℕ, (1 - (1 - x) ^ (n + 1)) * (μN {n + 1}).toReal

/-- Unfolding lemma for `heterogeneousDoseInfectionProb`. -/
theorem heterogeneousDoseInfectionProb_def (x : ℝ) (μN : Measure ℕ) :
    heterogeneousDoseInfectionProb x μN =
      ∑' n : ℕ, (1 - (1 - x) ^ (n + 1)) * (μN {n + 1}).toReal := by
  rfl

/-- At zero infectivity `x = 0`, the heterogeneous-dose infection probability vanishes. -/
@[simp]
theorem heterogeneousDoseInfectionProb_zero (μN : Measure ℕ) :
    heterogeneousDoseInfectionProb 0 μN = 0 := by
  simp [heterogeneousDoseInfectionProb]

/-- Integral representation of `heterogeneousDoseInfectionProb`: for any probability measure `μN`
on `ℕ` and `x ∈ [0, 1]`, `heterogeneousDoseInfectionProb x μN = 1 - ∫ n : ℕ, (1 - x) ^ n ∂μN`. -/
theorem heterogeneousDoseInfectionProb_eq_one_sub_integral
    (x : ℝ) (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    heterogeneousDoseInfectionProb x μN = 1 - ∫ n : ℕ, (1 - x) ^ n ∂μN := by
  have hne_top : ∀ n : ℕ, μN {n} ≠ ⊤ := fun n ↦ measure_ne_top μN {n}
  have hsum_measure : Measure.sum (fun n : ℕ ↦ μN {n} • Measure.dirac n) = μN :=
    Measure.sum_smul_dirac μN
  have hint_one : Integrable (fun _ : ℕ ↦ (1 : ℝ)) μN := integrable_const (1 : ℝ)
  rw [← hsum_measure, integrable_sum_dirac_iff hne_top] at hint_one
  have hsum_one : Summable (fun n : ℕ ↦ (μN {n}).toReal) := by
    refine Summable.of_norm ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hint_one
  have htsum_one : ∑' n : ℕ, (μN {n}).toReal = 1 := by
    have hint := integral_sum_dirac (x := (id : ℕ → ℕ)) (c := fun n : ℕ ↦ μN {n})
      (f := fun _ : ℕ ↦ (1 : ℝ)) hne_top
    dsimp only [id_eq] at hint
    rw [hsum_measure, integral_const, probReal_univ, smul_eq_mul, mul_one] at hint
    simpa only [smul_eq_mul, mul_one] using hint.symm
  have hbound : ∀ n : ℕ, ‖(1 - x) ^ n‖ ≤ (1 : ℝ) := by
    intro n
    have h0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h1 : 1 - x ≤ 1 := sub_le_self 1 hx.1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 n)]
    exact pow_le_one₀ h0 h1
  have hint_pow : Integrable (fun n : ℕ ↦ (1 - x) ^ n) μN :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ hbound)
  have hint_pow' := hint_pow
  rw [← hsum_measure, integrable_sum_dirac_iff hne_top] at hint_pow'
  have hsum_pow : Summable (fun n : ℕ ↦ (μN {n}).toReal * (1 - x) ^ n) := by
    refine Summable.of_norm ?_
    simpa [smul_eq_mul] using hint_pow'
  have htsum_pow : ∫ n : ℕ, (1 - x) ^ n ∂μN =
      ∑' n : ℕ, (μN {n}).toReal * (1 - x) ^ n := by
    have hint := integral_sum_dirac (x := (id : ℕ → ℕ)) (c := fun n : ℕ ↦ μN {n})
      (f := fun n : ℕ ↦ (1 - x) ^ n) hne_top
    dsimp only [id_eq] at hint
    rwa [hsum_measure] at hint
  have hsum_diff : Summable (fun n : ℕ ↦ (1 - (1 - x) ^ n) * (μN {n}).toReal) := by
    have h := hsum_one.sub hsum_pow
    refine h.congr fun n ↦ ?_
    ring
  calc
    heterogeneousDoseInfectionProb x μN
        = (1 - (1 - x) ^ 0) * (μN {0}).toReal +
            ∑' n : ℕ, (1 - (1 - x) ^ (n + 1)) * (μN {n + 1}).toReal := by
          simp [heterogeneousDoseInfectionProb_def]
    _ = ∑' n : ℕ, (1 - (1 - x) ^ n) * (μN {n}).toReal :=
          (hsum_diff.tsum_eq_zero_add).symm
    _ = ∑' n : ℕ, ((μN {n}).toReal - (μN {n}).toReal * (1 - x) ^ n) := by
          refine tsum_congr fun n ↦ ?_
          ring
    _ = (∑' n : ℕ, (μN {n}).toReal) - ∑' n : ℕ, (μN {n}).toReal * (1 - x) ^ n :=
          hsum_one.tsum_sub hsum_pow
    _ = 1 - ∫ n : ℕ, (1 - x) ^ n ∂μN := by
          rw [htsum_one, htsum_pow]

/-- When `μN` is a probability measure on `ℕ` and `x ∈ [0, 1]`,
`heterogeneousDoseInfectionProb x μN` lies in `[0, 1]`. -/
theorem heterogeneousDoseInfectionProb_mem_Icc
    (x : ℝ) (μN : Measure ℕ) [IsProbabilityMeasure μN]
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    heterogeneousDoseInfectionProb x μN ∈ Set.Icc (0 : ℝ) 1 := by
  rw [heterogeneousDoseInfectionProb_eq_one_sub_integral x μN hx]
  have h0 : ∀ n : ℕ, (0 : ℝ) ≤ (1 - x) ^ n :=
    fun n ↦ pow_nonneg (sub_nonneg.mpr hx.2) n
  have h1 : ∀ n : ℕ, (1 - x) ^ n ≤ (1 : ℝ) :=
    fun n ↦ pow_le_one₀ (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
  have hint : Integrable (fun n : ℕ ↦ (1 - x) ^ n) μN :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 n)]
        exact h1 n)
  have hint_nonneg : 0 ≤ ∫ n : ℕ, (1 - x) ^ n ∂μN :=
    integral_nonneg h0
  have hint_le_one : ∫ n : ℕ, (1 - x) ^ n ∂μN ≤ 1 := by
    calc
      ∫ n : ℕ, (1 - x) ^ n ∂μN ≤ ∫ _ : ℕ, (1 : ℝ) ∂μN :=
        integral_mono hint (integrable_const (1 : ℝ)) h1
      _ = 1 := by simp
  exact ⟨sub_nonneg.mpr hint_le_one, sub_le_self 1 hint_nonneg⟩

/-! ### Example A'_1: Poisson-distributed dose -/

/-- Exponential dose-response infection probability `1 - exp (-x * μn)` for a Poisson-distributed
dose with mean `μn` and homogeneous infectivity `x`. -/
def poissonDoseInfectionProb (x μn : ℝ) : ℝ :=
  1 - Real.exp (-x * μn)

/-- Unfolding lemma for `poissonDoseInfectionProb`. -/
theorem poissonDoseInfectionProb_def (x μn : ℝ) :
    poissonDoseInfectionProb x μn = 1 - Real.exp (-x * μn) := by
  rfl

/-- At zero infectivity, `poissonDoseInfectionProb` vanishes. -/
@[simp]
theorem poissonDoseInfectionProb_zero_left (μn : ℝ) :
    poissonDoseInfectionProb 0 μn = 0 := by
  simp [poissonDoseInfectionProb]

/-- At zero mean dose, `poissonDoseInfectionProb` vanishes. -/
@[simp]
theorem poissonDoseInfectionProb_zero_right (x : ℝ) :
    poissonDoseInfectionProb x 0 = 0 := by
  simp [poissonDoseInfectionProb]

/-- For a Poisson dose `ProbabilityTheory.poissonMeasure μn` and infectivity `x ∈ [0, 1]`,
`heterogeneousDoseInfectionProb` equals `poissonDoseInfectionProb x μn`. -/
theorem heterogeneousDoseInfectionProb_poissonMeasure
    (x : ℝ) (μn : ℝ≥0) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    heterogeneousDoseInfectionProb x (ProbabilityTheory.poissonMeasure μn) =
      poissonDoseInfectionProb x μn := by
  rw [heterogeneousDoseInfectionProb_eq_one_sub_integral x (ProbabilityTheory.poissonMeasure μn) hx]
  have hpgf : ∫ n : ℕ, (1 - x) ^ n ∂ProbabilityTheory.poissonMeasure μn =
      Real.exp ((μn : ℝ) * ((1 - x) - 1)) := by
    simpa [TauCeti.Probability.pgf_def] using TauCeti.Probability.pgf_poissonMeasure μn (1 - x)
  rw [hpgf, poissonDoseInfectionProb_def]
  ring_nf

/-- When `0 ≤ x` and `0 ≤ μn`, `poissonDoseInfectionProb x μn` is nonnegative. -/
theorem poissonDoseInfectionProb_nonneg {x μn : ℝ} (hx : 0 ≤ x) (hμn : 0 ≤ μn) :
    0 ≤ poissonDoseInfectionProb x μn := by
  by_cases hx1 : x ≤ 1
  · let μ0 : ℝ≥0 := ⟨μn, hμn⟩
    have hμ0 : (μ0 : ℝ) = μn := rfl
    rw [← hμ0, ← heterogeneousDoseInfectionProb_poissonMeasure x μ0 ⟨hx, hx1⟩]
    exact (heterogeneousDoseInfectionProb_mem_Icc x
      (ProbabilityTheory.poissonMeasure μ0) ⟨hx, hx1⟩).1
  · have hlt : -x * μn ≤ 0 := by nlinarith
    have hexp : Real.exp (-x * μn) ≤ 1 := by simpa using Real.exp_le_exp.mpr hlt
    rw [poissonDoseInfectionProb_def]
    linarith

/-- For all `x` and `μn`, `poissonDoseInfectionProb x μn ≤ 1`. -/
theorem poissonDoseInfectionProb_le_one (x μn : ℝ) :
    poissonDoseInfectionProb x μn ≤ 1 := by
  rw [poissonDoseInfectionProb_def, sub_le_self_iff]
  exact (Real.exp_pos _).le

/-- When `0 ≤ x` and `0 ≤ μn`, `poissonDoseInfectionProb x μn` lies in `[0, 1]`. -/
theorem poissonDoseInfectionProb_mem_Icc {x μn : ℝ} (hx : 0 ≤ x) (hμn : 0 ≤ μn) :
    poissonDoseInfectionProb x μn ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨poissonDoseInfectionProb_nonneg hx hμn, poissonDoseInfectionProb_le_one x μn⟩

/-! ### Example A'_2: Negative binomial dose distribution -/

/-- Negative-binomial dose-response infection probability `1 - (p / (p + x * (1 - p))) ^ r`
parameterized by shape `r > 0` and success probability `p ∈ (0, 1]`. -/
def negBinDoseInfectionProb (x r p : ℝ) : ℝ :=
  1 - (p / (p + x * (1 - p))) ^ r

/-- Unfolding lemma for `negBinDoseInfectionProb`. -/
theorem negBinDoseInfectionProb_def (x r p : ℝ) :
    negBinDoseInfectionProb x r p = 1 - (p / (p + x * (1 - p))) ^ r := by
  rfl

/-- At zero infectivity with `p ≠ 0`, `negBinDoseInfectionProb 0 r p` vanishes. -/
@[simp]
theorem negBinDoseInfectionProb_zero_left (r : ℝ) {p : ℝ} (hp : p ≠ 0) :
    negBinDoseInfectionProb 0 r p = 0 := by
  simp [negBinDoseInfectionProb, hp]

/-- When `0 ≤ x`, `0 ≤ r`, `0 < p`, and `p ≤ 1`,
`negBinDoseInfectionProb x r p` lies in `[0, 1]`. -/
theorem negBinDoseInfectionProb_mem_Icc {x r p : ℝ}
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1) :
    negBinDoseInfectionProb x r p ∈ Set.Icc (0 : ℝ) 1 := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hden : 0 < p + x * (1 - p) := by positivity
  have hratio0 : 0 ≤ p / (p + x * (1 - p)) := div_nonneg hp.le hden.le
  have hratio1 : p / (p + x * (1 - p)) ≤ 1 := by
    rw [div_le_one hden]
    linarith [mul_nonneg hx h1p]
  rw [negBinDoseInfectionProb_def]
  exact ⟨sub_nonneg.mpr (Real.rpow_le_one hratio0 hratio1 hr),
    sub_le_self 1 (Real.rpow_nonneg hratio0 r)⟩

/-- Negative-binomial dose-response infection probability parameterized by mean dose `μn` and
dose variance `vn`. -/
def negBinDoseInfectionProbMV (x μn vn : ℝ) : ℝ :=
  negBinDoseInfectionProb x (μn ^ 2 / (vn - μn)) (μn / vn)

/-- Unfolding lemma for `negBinDoseInfectionProbMV`. -/
theorem negBinDoseInfectionProbMV_def (x μn vn : ℝ) :
    negBinDoseInfectionProbMV x μn vn =
      negBinDoseInfectionProb x (μn ^ 2 / (vn - μn)) (μn / vn) := by
  rfl

/-- At zero infectivity with `μn ≠ 0` and `vn ≠ 0`, `negBinDoseInfectionProbMV 0 μn vn` vanishes. -/
@[simp]
theorem negBinDoseInfectionProbMV_zero_left {μn vn : ℝ} (hμn : μn ≠ 0) (hvn : vn ≠ 0) :
    negBinDoseInfectionProbMV 0 μn vn = 0 := by
  simp [negBinDoseInfectionProbMV, negBinDoseInfectionProb, div_ne_zero hμn hvn]

/-- When `0 ≤ x`, `0 < μn`, and `μn < vn`, `negBinDoseInfectionProbMV x μn vn` lies in `[0, 1]`. -/
theorem negBinDoseInfectionProbMV_mem_Icc {x μn vn : ℝ}
    (hx : 0 ≤ x) (hμn : 0 < μn) (hvn : μn < vn) :
    negBinDoseInfectionProbMV x μn vn ∈ Set.Icc (0 : ℝ) 1 := by
  have hvn0 : 0 < vn := lt_trans hμn hvn
  have hr : 0 ≤ μn ^ 2 / (vn - μn) := div_nonneg (sq_nonneg μn) (sub_nonneg.mpr hvn.le)
  have hp : 0 < μn / vn := div_pos hμn hvn0
  have hp1 : μn / vn ≤ 1 := (div_le_one hvn0).mpr hvn.le
  exact negBinDoseInfectionProb_mem_Icc hx hr hp hp1

private theorem negBinDoseInfectionProbMV_eq_shape_mean_aux
    (x : ℝ) {μn vn : ℝ} (hμn : 0 < μn) (hvn : μn < vn) :
    negBinDoseInfectionProbMV x μn vn =
      1 - ((μn ^ 2 / (vn - μn)) / (μn ^ 2 / (vn - μn) + x * μn)) ^
        (μn ^ 2 / (vn - μn)) := by
  rw [negBinDoseInfectionProbMV_def, negBinDoseInfectionProb_def]
  have hvn0 : vn ≠ 0 := (lt_trans hμn hvn).ne'
  have hdiff0 : vn - μn ≠ 0 := (sub_pos.mpr hvn).ne'
  have hbase : (μn / vn) / (μn / vn + x * (1 - μn / vn)) =
      (μn ^ 2 / (vn - μn)) / (μn ^ 2 / (vn - μn) + x * μn) := by
    by_cases hden : μn / vn + x * (1 - μn / vn) = 0
    · have hden2 : μn ^ 2 / (vn - μn) + x * μn = 0 := by
        have hmul : (μn / vn + x * (1 - μn / vn)) * (μn * vn / (vn - μn)) =
            μn ^ 2 / (vn - μn) + x * μn := by
          field_simp [hvn0, hdiff0]
        rw [← hmul, hden, zero_mul]
      rw [hden, hden2, div_zero, div_zero]
    · have hden2 : μn ^ 2 / (vn - μn) + x * μn ≠ 0 := by
        intro h0
        apply hden
        have hmul : (μn ^ 2 / (vn - μn) + x * μn) * ((vn - μn) / (μn * vn)) =
            μn / vn + x * (1 - μn / vn) := by
          field_simp [hμn.ne', hvn0, hdiff0]
        rw [← hmul, h0, zero_mul]
      field_simp [hμn.ne', hvn0, hdiff0, hden, hden2]
  rw [hbase]

/-- Shape-mean expression for `negBinDoseInfectionProbMV`: when `0 < μn`, `μn < vn`, and
`0 ≤ x`, expressing `p` and `r` via `(μn, vn)` gives
`1 - ((μn ^ 2 / (vn - μn)) / (μn ^ 2 / (vn - μn) + x * μn)) ^ (μn ^ 2 / (vn - μn))`. -/
theorem negBinDoseInfectionProb_eq_shape_mean
    (x μn vn : ℝ) (hμn : 0 < μn) (hvn : μn < vn) (hx : 0 ≤ x) :
    negBinDoseInfectionProbMV x μn vn =
      1 - ((μn ^ 2 / (vn - μn)) / (μn ^ 2 / (vn - μn) + x * μn)) ^
        (μn ^ 2 / (vn - μn)) := by
  rw [negBinDoseInfectionProbMV_def, negBinDoseInfectionProb_def]
  have hvn0 : 0 < vn := lt_trans hμn hvn
  have hdiff0 : 0 < vn - μn := sub_pos.mpr hvn
  have hp : 0 < μn / vn := div_pos hμn hvn0
  have h1p : 0 < 1 - μn / vn := by
    rw [sub_pos, div_lt_one hvn0]
    exact hvn
  have hden1 : μn / vn + x * (1 - μn / vn) ≠ 0 := by positivity
  have hden2 : μn ^ 2 / (vn - μn) + x * μn ≠ 0 := by positivity
  have hbase : (μn / vn) / (μn / vn + x * (1 - μn / vn)) =
      (μn ^ 2 / (vn - μn)) / (μn ^ 2 / (vn - μn) + x * μn) := by
    field_simp [hμn.ne', hvn0.ne', hdiff0.ne', hden1, hden2]
  rw [hbase]

/-- For a negative-binomial dose `TauCeti.Probability.negativeBinomialMeasure r p` with `0 < r`,
`0 < p ≤ 1`, and infectivity `x ∈ [0, 1]`, `heterogeneousDoseInfectionProb` equals
`negBinDoseInfectionProb x r p`. -/
theorem heterogeneousDoseInfectionProb_negativeBinomialMeasure
    (x r p : ℝ) (hr : 0 < r) (hp : 0 < p) (hp1 : p ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    heterogeneousDoseInfectionProb x (TauCeti.Probability.negativeBinomialMeasure r p) =
      negBinDoseInfectionProb x r p := by
  let hprob : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure r p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr.le hp hp1
  rw [heterogeneousDoseInfectionProb_eq_one_sub_integral x
    (TauCeti.Probability.negativeBinomialMeasure r p) hx]
  have ht : |(1 - p) * (1 - x)| < 1 := by
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1x0 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have h1x1 : 1 - x ≤ 1 := sub_le_self 1 hx.1
    rw [abs_of_nonneg (mul_nonneg h1p h1x0)]
    calc
      (1 - p) * (1 - x) ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left h1x1 h1p
      _ = 1 - p := mul_one _
      _ < 1 := sub_lt_self 1 hp
  have hpgf : ∫ n : ℕ, (1 - x) ^ n ∂TauCeti.Probability.negativeBinomialMeasure r p =
      Real.rpow (p / (1 - (1 - p) * (1 - x))) r := by
    simpa [TauCeti.Probability.pgf_def] using
      TauCeti.Probability.pgf_negativeBinomialMeasure hr hp hp1 ht
  rw [hpgf, negBinDoseInfectionProb_def]
  have hden : 1 - (1 - p) * (1 - x) = p + x * (1 - p) := by ring
  rw [hden]
  rfl

/-- Parameterization bridge between `(r, p)` and `(μn, vn)` for
`TauCeti.Probability.negativeBinomialMeasure r p`: when `0 < r` and `0 < p < 1`, setting
`μn = r * (1 - p) / p` and `vn = r * (1 - p) / p ^ 2` gives `0 < μn < vn`,
`μn ^ 2 / (vn - μn) = r`, `μn / vn = p`, and matches the mean and variance of
`TauCeti.Probability.negativeBinomialMeasure r p`. -/
theorem negativeBinomialMeasure_mean_var_params
    {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (hp1 : p < 1) :
    let μn : ℝ := r * (1 - p) / p
    let vn : ℝ := r * (1 - p) / p ^ 2
    0 < μn ∧ μn < vn ∧ μn ^ 2 / (vn - μn) = r ∧ μn / vn = p ∧
    ∫ n : ℕ, (n : ℝ) ∂TauCeti.Probability.negativeBinomialMeasure r p = μn ∧
    variance (Nat.cast : ℕ → ℝ) (TauCeti.Probability.negativeBinomialMeasure r p) = vn := by
  intro μn vn
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hμn : 0 < μn := by
    dsimp [μn]
    positivity
  have hvn_sub : vn - μn = r * (1 - p) ^ 2 / p ^ 2 := by
    dsimp [μn, vn]
    field_simp [hp.ne']
  have hvn : μn < vn := by
    rw [← sub_pos, hvn_sub]
    positivity
  have hr_eq : μn ^ 2 / (vn - μn) = r := by
    rw [hvn_sub]
    dsimp [μn]
    field_simp [hp.ne', h1p.ne']
  have hp_eq : μn / vn = p := by
    dsimp [μn, vn]
    field_simp [hr.ne', h1p.ne', hp.ne']
  have hmean : ∫ n : ℕ, (n : ℝ) ∂TauCeti.Probability.negativeBinomialMeasure r p = μn := by
    have h := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure hr.le hp hp1.le
    rwa [integral_map (by fun_prop) (by fun_prop)] at h
  have hvar : variance (Nat.cast : ℕ → ℝ)
      (TauCeti.Probability.negativeBinomialMeasure r p) = vn := by
    have h := TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure hr.le hp hp1.le
    rwa [variance_map (by fun_prop) (by fun_prop), Function.id_comp] at h
  exact ⟨hμn, hvn, hr_eq, hp_eq, hmean, hvar⟩

/-! ### Poisson limit, variance monotonicity, and model hierarchy -/

/-- As the shape parameter `r → ∞` at fixed mean dose `μn`, the negative-binomial infection
probability `1 - (r / (r + x * μn)) ^ r` converges to `poissonDoseInfectionProb x μn`. -/
theorem tendsto_negBinDoseInfectionProb_shape_atTop (x μn : ℝ) :
    Tendsto (fun r : ℝ ↦ 1 - (r / (r + x * μn)) ^ r) atTop
      (𝓝 (poissonDoseInfectionProb x μn)) := by
  rw [poissonDoseInfectionProb_def]
  refine (tendsto_const_nhds (x := (1 : ℝ))).sub ?_
  set a : ℝ := x * μn
  have hexp_lim : Tendsto (fun r : ℝ ↦ Real.exp (r * Real.log (r / (r + a))))
      atTop (𝓝 (Real.exp (-a))) := by
    refine (Real.continuous_exp.tendsto (-a)).comp ?_
    have hlow : ∀ᶠ r : ℝ in atTop, -a ≤ r * Real.log (r / (r + a)) := by
      filter_upwards [eventually_gt_atTop (max 0 (-a))] with r hr
      have hr0 : 0 < r := lt_of_le_of_lt (le_max_left 0 (-a)) hr
      have hra0 : 0 < r + a := by linarith [le_max_right 0 (-a)]
      have hu : 0 < r / (r + a) := div_pos hr0 hra0
      have hlog : 1 - (r / (r + a))⁻¹ ≤ Real.log (r / (r + a)) := by
        have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
        rw [Real.log_inv] at h
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlog hr0.le
      have hid : r * (1 - (r / (r + a))⁻¹) = -a := by
        field_simp [hr0.ne', hra0.ne']
        ring
      linarith
    have hhigh : ∀ᶠ r : ℝ in atTop, r * Real.log (r / (r + a)) ≤ -a * (r / (r + a)) := by
      filter_upwards [eventually_gt_atTop (max 0 (-a))] with r hr
      have hr0 : 0 < r := lt_of_le_of_lt (le_max_left 0 (-a)) hr
      have hra0 : 0 < r + a := by linarith [le_max_right 0 (-a)]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hr0 hra0)
      have hmul := mul_le_mul_of_nonneg_left hlog hr0.le
      have hid : r * (r / (r + a) - 1) = -a * (r / (r + a)) := by
        field_simp [hra0.ne']
        ring
      linarith
    have hratio : Tendsto (fun r : ℝ ↦ -a * (r / (r + a))) atTop (𝓝 (-a)) := by
      have h1 : Tendsto (fun r : ℝ ↦ (1 + a / r)⁻¹) atTop (𝓝 ((1 + (0 : ℝ))⁻¹)) := by
        refine Tendsto.inv₀ ?_ (by norm_num)
        exact tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have h2 : Tendsto (fun r : ℝ ↦ r / (r + a)) atTop (𝓝 1) := by
        have hinv1 : ((1 + (0 : ℝ))⁻¹ : ℝ) = 1 := by norm_num
        rw [hinv1] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (max 0 (-a))] with r hr
        have hr0 : 0 < r := lt_of_le_of_lt (le_max_left 0 (-a)) hr
        have hra0 : 0 < r + a := by linarith [le_max_right 0 (-a)]
        field_simp [hr0.ne', hra0.ne']
      simpa only [mul_one] using h2.const_mul (-a)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hratio hlow hhigh
  have hexp_eq : Real.exp (-a) = Real.exp (-x * μn) := by
    dsimp [a]
    ring_nf
  rw [hexp_eq] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-a))] with r hr
  have hr0 : 0 < r := lt_of_le_of_lt (le_max_left 0 (-a)) hr
  have hra0 : 0 < r + a := by linarith [le_max_right 0 (-a)]
  rw [Real.rpow_def_of_pos (div_pos hr0 hra0) r, mul_comm]

/-- As the dose variance `vn` approaches the mean dose `μn > 0` from above (`vn ↘ μn`),
`negBinDoseInfectionProbMV x μn vn` converges to `poissonDoseInfectionProb x μn`. -/
theorem tendsto_negBinDoseInfectionProbMV_at_mean (x : ℝ) {μn : ℝ} (hμn : 0 < μn) :
    Tendsto (fun vn : ℝ ↦ negBinDoseInfectionProbMV x μn vn) (𝓝[>] μn)
      (𝓝 (poissonDoseInfectionProb x μn)) := by
  have hr_atTop : Tendsto (fun vn : ℝ ↦ μn ^ 2 / (vn - μn)) (𝓝[>] μn) atTop := by
    have hsub : Tendsto (fun vn : ℝ ↦ vn - μn) (𝓝[>] μn) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Tendsto (fun vn : ℝ ↦ vn - μn) (𝓝[>] μn) (𝓝 (μn - μn)) :=
          (continuous_sub_right μn).continuousWithinAt
        rwa [sub_self] at hc
      · filter_upwards [self_mem_nhdsWithin] with vn hvn
        exact sub_pos.mpr hvn
    have hinv : Tendsto (fun vn : ℝ ↦ (vn - μn)⁻¹) (𝓝[>] μn) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub
    have hmul := hinv.const_mul_atTop (sq_pos_of_pos hμn)
    refine hmul.congr fun vn ↦ ?_
    rw [div_eq_mul_inv]
  have hcomp := (tendsto_negBinDoseInfectionProb_shape_atTop x μn).comp hr_atTop
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with vn hvn
  exact (negBinDoseInfectionProbMV_eq_shape_mean_aux x hμn hvn).symm

/-- Auxiliary logarithmic-ratio function `f(y, r) = y + (r + y) * log (r / (r + y))`. -/
def logRatioAuxiliary (y r : ℝ) : ℝ :=
  y + (r + y) * Real.log (r / (r + y))

/-- Unfolding lemma for `logRatioAuxiliary`. -/
theorem logRatioAuxiliary_def (y r : ℝ) :
    logRatioAuxiliary y r = y + (r + y) * Real.log (r / (r + y)) := by
  rfl

/-- `logRatioAuxiliary y r ≤ 0` for all `y ≥ 0` and `r > 0`. -/
theorem logRatioAuxiliary_nonpos {y r : ℝ} (hy : 0 ≤ y) (hr : 0 < r) :
    logRatioAuxiliary y r ≤ 0 := by
  have hry : 0 < r + y := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr hry)
  have hmul := mul_le_mul_of_nonneg_left hlog hry.le
  have hid : (r + y) * (r / (r + y) - 1) = -y := by
    field_simp [hry.ne']
    ring
  rw [logRatioAuxiliary_def]
  linarith

/-- `logRatioAuxiliary y r < 0` for all `y > 0` and `r > 0`. -/
theorem logRatioAuxiliary_neg {y r : ℝ} (hy : 0 < y) (hr : 0 < r) :
    logRatioAuxiliary y r < 0 := by
  have hry : 0 < r + y := by linarith
  have hne : r / (r + y) ≠ 1 := div_ne_one_of_ne (by linarith)
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hr hry) hne
  have hmul := mul_lt_mul_of_pos_left hlog hry
  have hid : (r + y) * (r / (r + y) - 1) = -y := by
    field_simp [hry.ne']
    ring
  rw [logRatioAuxiliary_def]
  linarith

/-- Derivative with respect to the shape parameter `r` of the negative-binomial infection
probability `s ↦ 1 - (s / (s + x * μn)) ^ s` for `r > 0` and `x * μn ≥ 0`. -/
theorem hasDerivAt_negBinDoseInfectionProb_shape (x μn : ℝ) {r : ℝ}
    (hr : 0 < r) (hxm : 0 ≤ x * μn) :
    HasDerivAt (fun s : ℝ ↦ 1 - (s / (s + x * μn)) ^ s)
      (-(r ^ r / (r + x * μn) ^ (r + 1)) * logRatioAuxiliary (x * μn) r) r := by
  set a : ℝ := x * μn
  have hra : 0 < r + a := by linarith
  have hnum : HasDerivAt (fun s : ℝ ↦ s) 1 r := hasDerivAt_id r
  have hden : HasDerivAt (fun s : ℝ ↦ s + a) 1 r := (hasDerivAt_id r).add_const a
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / (s + a))
      ((1 * (r + a) - r * 1) / (r + a) ^ 2) r :=
    hnum.div hden hra.ne'
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (s / (s + a)))
      (((1 * (r + a) - r * 1) / (r + a) ^ 2) / (r / (r + a))) r :=
    hdiv.log (div_pos hr hra).ne'
  have hprod : HasDerivAt (fun s : ℝ ↦ s * Real.log (s / (s + a)))
      (1 * Real.log (r / (r + a)) +
        r * (((1 * (r + a) - r * 1) / (r + a) ^ 2) / (r / (r + a)))) r :=
    hnum.mul hlog
  have hprod_simp :
      1 * Real.log (r / (r + a)) +
        r * (((1 * (r + a) - r * 1) / (r + a) ^ 2) / (r / (r + a))) =
      logRatioAuxiliary a r / (r + a) := by
    rw [logRatioAuxiliary_def]
    field_simp [hr.ne', hra.ne']
    ring
  rw [hprod_simp] at hprod
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (s * Real.log (s / (s + a))))
      (Real.exp (r * Real.log (r / (r + a))) * (logRatioAuxiliary a r / (r + a))) r :=
    hprod.exp
  have hexp_simp :
      Real.exp (r * Real.log (r / (r + a))) * (logRatioAuxiliary a r / (r + a)) =
      (r ^ r / (r + a) ^ (r + 1)) * logRatioAuxiliary a r := by
    rw [mul_comm r (Real.log (r / (r + a))), ← Real.rpow_def_of_pos (div_pos hr hra) r,
      Real.div_rpow hr.le hra.le r, Real.rpow_add hra r 1, Real.rpow_one]
    have hp1 : (r + a) ^ r ≠ 0 := (Real.rpow_pos_of_pos hra r).ne'
    field_simp [hp1, hra.ne']
  rw [hexp_simp] at hexp
  have hev : (fun s : ℝ ↦ (s / (s + a)) ^ s) =ᶠ[𝓝 r]
      (fun s : ℝ ↦ Real.exp (s * Real.log (s / (s + a)))) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    have hs0 : 0 < s := hs
    have hsa0 : 0 < s + a := by linarith
    rw [Real.rpow_def_of_pos (div_pos hs0 hsa0) s, mul_comm]
  have hrpow := hexp.congr_of_eventuallyEq hev
  have hsub := (hasDerivAt_const r (1 : ℝ)).sub hrpow
  convert hsub using 1
  ring

/-- For fixed positive infectivity `x > 0` and positive mean dose `μn > 0`,
`negBinDoseInfectionProbMV x μn vn` is strictly decreasing in the dose variance `vn` on
`(μn, ∞)`. -/
theorem negBinDoseInfectionProbMV_strictAntiOn_var {x μn : ℝ}
    (hx0 : 0 < x) (hμn : 0 < μn) :
    StrictAntiOn (fun vn ↦ negBinDoseInfectionProbMV x μn vn) (Set.Ioi μn) := by
  let φ : ℝ → ℝ := fun s ↦ 1 - (s / (s + x * μn)) ^ s
  have hxm : 0 < x * μn := mul_pos hx0 hμn
  have hφ_mono : StrictMonoOn φ (Set.Ioi (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
    · intro s hs
      exact (hasDerivAt_negBinDoseInfectionProb_shape x μn hs hxm.le).continuousAt
        |>.continuousWithinAt
    · intro s hs
      have hs0 : 0 < s := by simpa [interior_Ioi] using hs
      have hderiv := hasDerivAt_negBinDoseInfectionProb_shape x μn hs0 hxm.le
      rw [hderiv.deriv]
      have hneg := logRatioAuxiliary_neg hxm hs0
      have hpow1 : 0 < s ^ s := Real.rpow_pos_of_pos hs0 s
      have hpow2 : 0 < (s + x * μn) ^ (s + 1) :=
        Real.rpow_pos_of_pos (by linarith) (s + 1)
      have hfrac : 0 < s ^ s / (s + x * μn) ^ (s + 1) := div_pos hpow1 hpow2
      nlinarith
  intro v₁ hv₁ v₂ hv₂ hv12
  have hv₁' : μn < v₁ := hv₁
  have hv₂' : μn < v₂ := hv₂
  have hr₁ : 0 < μn ^ 2 / (v₁ - μn) := div_pos (sq_pos_of_pos hμn) (sub_pos.mpr hv₁')
  have hr₂ : 0 < μn ^ 2 / (v₂ - μn) := div_pos (sq_pos_of_pos hμn) (sub_pos.mpr hv₂')
  have hr_lt : μn ^ 2 / (v₂ - μn) < μn ^ 2 / (v₁ - μn) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hμn) (sub_pos.mpr hv₁') (sub_lt_sub_right hv12 μn)
  dsimp only
  rw [negBinDoseInfectionProb_eq_shape_mean x μn v₁ hμn hv₁' hx0.le,
    negBinDoseInfectionProb_eq_shape_mean x μn v₂ hμn hv₂' hx0.le]
  exact hφ_mono hr₂ hr₁ hr_lt

/-- For fixed nonnegative infectivity `x ≥ 0` and positive mean dose `μn > 0`,
`negBinDoseInfectionProbMV x μn vn` is antitone in the dose variance `vn` on `(μn, ∞)`. -/
theorem negBinDoseInfectionProbMV_antiOn_var {x μn : ℝ}
    (hx0 : 0 ≤ x) (hμn : 0 < μn) :
    AntitoneOn (fun vn ↦ negBinDoseInfectionProbMV x μn vn) (Set.Ioi μn) := by
  rcases hx0.eq_or_lt with rfl | hx_pos
  · intro v₁ hv₁ v₂ hv₂ _
    have hv₁0 : v₁ ≠ 0 := (lt_trans hμn hv₁).ne'
    have hv₂0 : v₂ ≠ 0 := (lt_trans hμn hv₂).ne'
    have hp₁ : μn / v₁ ≠ 0 := div_ne_zero hμn.ne' hv₁0
    have hp₂ : μn / v₂ ≠ 0 := div_ne_zero hμn.ne' hv₂0
    simp [negBinDoseInfectionProbMV, negBinDoseInfectionProb, hp₁, hp₂]
  · exact (negBinDoseInfectionProbMV_strictAntiOn_var hx_pos hμn).antitoneOn

/-- Hierarchy of infection probabilities across homogeneous, Poisson, and negative-binomial
dose models: for `x ∈ [0, 1]`, `0 < μn`, and `μn < vn`,
`1 - (1 - x) ^ μn ≥ poissonDoseInfectionProb x μn ≥ negBinDoseInfectionProbMV x μn vn`. -/
theorem homogeneous_ge_poisson_ge_negBin_infectionProb {x μn vn : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hμn : 0 < μn) (hvn : μn < vn) :
    1 - (1 - x) ^ μn ≥ poissonDoseInfectionProb x μn ∧
      poissonDoseInfectionProb x μn ≥ negBinDoseInfectionProbMV x μn vn := by
  constructor
  · rw [ge_iff_le, poissonDoseInfectionProb_def]
    refine sub_le_sub_left ?_ 1
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [sub_self, Real.zero_rpow hμn.ne']
      exact (Real.exp_pos _).le
    · have h1x : 0 < 1 - x := sub_pos.mpr hx1
      have hlog : Real.log (1 - x) ≤ -x := by
        have h := Real.log_le_sub_one_of_pos h1x
        linarith
      have hmul : Real.log (1 - x) * μn ≤ -x * μn := by
        have h := mul_le_mul_of_nonneg_left hlog hμn.le
        linarith
      rw [Real.rpow_def_of_pos h1x]
      exact Real.exp_le_exp.mpr hmul
  · rw [ge_iff_le]
    refine ge_of_tendsto (tendsto_negBinDoseInfectionProbMV_at_mean x hμn) ?_
    filter_upwards [Ioo_mem_nhdsGT hvn] with v hv
    exact negBinDoseInfectionProbMV_antiOn_var hx.1 hμn hv.1 hvn hv.2.le

/-- Strict hierarchy of infection probabilities across homogeneous, Poisson, and negative-binomial
dose models: for `x ∈ (0, 1)`, `0 < μn`, and `μn < vn`,
`1 - (1 - x) ^ μn > poissonDoseInfectionProb x μn > negBinDoseInfectionProbMV x μn vn`. -/
theorem homogeneous_gt_poisson_gt_negBin_infectionProb {x μn vn : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hμn : 0 < μn) (hvn : μn < vn) :
    1 - (1 - x) ^ μn > poissonDoseInfectionProb x μn ∧
      poissonDoseInfectionProb x μn > negBinDoseInfectionProbMV x μn vn := by
  constructor
  · rw [gt_iff_lt, poissonDoseInfectionProb_def]
    refine sub_lt_sub_left ?_ 1
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hne : 1 - x ≠ 1 := by linarith [hx.1]
    have hlog : Real.log (1 - x) < -x := by
      have h := Real.log_lt_sub_one_of_pos h1x hne
      linarith
    have hmul : Real.log (1 - x) * μn < -x * μn := by
      have h := mul_lt_mul_of_pos_left hlog hμn
      linarith
    rw [Real.rpow_def_of_pos h1x]
    exact Real.exp_lt_exp.mpr hmul
  · rw [gt_iff_lt]
    let v₀ : ℝ := (μn + vn) / 2
    have hv₀_gt : μn < v₀ := by dsimp [v₀]; linarith
    have hv₀_lt : v₀ < vn := by dsimp [v₀]; linarith
    have hle : negBinDoseInfectionProbMV x μn v₀ ≤ poissonDoseInfectionProb x μn := by
      refine ge_of_tendsto (tendsto_negBinDoseInfectionProbMV_at_mean x hμn) ?_
      filter_upwards [Ioo_mem_nhdsGT hv₀_gt] with v hv
      exact negBinDoseInfectionProbMV_antiOn_var hx.1.le hμn hv.1 hv₀_gt hv.2.le
    have hlt : negBinDoseInfectionProbMV x μn vn < negBinDoseInfectionProbMV x μn v₀ :=
      negBinDoseInfectionProbMV_strictAntiOn_var hx.1 hμn hv₀_gt hvn hv₀_lt
    exact lt_of_lt_of_le hlt hle

/-- Concrete intended-domain witness at `x = 1 / 5`, `μn = 5`, `vn = 20`: evaluates all three
dose-response models explicitly and exhibits the strict inequality chain
`1 - (1 - x) ^ μn > poissonDoseInfectionProb x μn > negBinDoseInfectionProbMV x μn vn`. -/
theorem modelAprime_witness :
    let x : ℝ := 1 / 5
    let μn : ℝ := 5
    let vn : ℝ := 20
    1 - (1 - x) ^ μn = 2101 / 3125 ∧
    poissonDoseInfectionProb x μn = 1 - Real.exp (-1) ∧
    negBinDoseInfectionProbMV x μn vn = 1 - (5 / 8 : ℝ) ^ (5 / 3 : ℝ) ∧
    1 - (1 - x) ^ μn > poissonDoseInfectionProb x μn ∧
    poissonDoseInfectionProb x μn > negBinDoseInfectionProbMV x μn vn := by
  intro x μn vn
  have hhom : 1 - (1 - x) ^ μn = 2101 / 3125 := by
    dsimp [x, μn]
    norm_num
  have hpois : poissonDoseInfectionProb x μn = 1 - Real.exp (-1) := by
    dsimp [x, μn, poissonDoseInfectionProb]
    norm_num
  have hnb : negBinDoseInfectionProbMV x μn vn = 1 - (5 / 8 : ℝ) ^ (5 / 3 : ℝ) := by
    dsimp [x, μn, vn, negBinDoseInfectionProbMV, negBinDoseInfectionProb]
    norm_num
  have hineq := homogeneous_gt_poisson_gt_negBin_infectionProb
    (x := x) (μn := μn) (vn := vn) ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
  exact ⟨hhom, hpois, hnb, hineq.1, hineq.2⟩

/-! ### Models of type B: Heterogeneous within-host i.i.d. infectivity -/

/-- Expected infection probability for a dose of `n` microbes whose within-host infectivities
are i.i.d. draws from `ν : Measure ℝ`. -/
def withinHostIIDInfectionProb (ν : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ x : Fin n → ℝ, withinHostInfectionProb x ∂Measure.pi (fun _ ↦ ν)

/-- Unfolding lemma for `withinHostIIDInfectionProb`. -/
theorem withinHostIIDInfectionProb_def (ν : Measure ℝ) (n : ℕ) :
    withinHostIIDInfectionProb ν n =
      ∫ x : Fin n → ℝ, withinHostInfectionProb x ∂Measure.pi (fun _ ↦ ν) := by
  rfl

/-- At zero dose `n = 0`, the i.i.d. within-host infection probability vanishes. -/
@[simp]
theorem withinHostIIDInfectionProb_zero (ν : Measure ℝ) :
    withinHostIIDInfectionProb ν 0 = 0 := by
  simp [withinHostIIDInfectionProb]

/-- Reduction of Model `B` to Model `A` at the mean infectivity: for any probability measure `ν`
supported almost everywhere on `[0, 1]` and any dose `n : ℕ`,
`withinHostIIDInfectionProb ν n = 1 - (1 - ∫ x, x ∂ν) ^ n`. -/
theorem withinHostIIDInfectionProb_eq_homogeneous
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    withinHostIIDInfectionProb ν n = 1 - (1 - ∫ x, x ∂ν) ^ n := by
  rw [withinHostIIDInfectionProb_def]
  simp_rw [withinHostInfectionProb_def]
  have hae_pi : ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ ↦ ν),
      ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).quasiMeasurePreserving.ae hν
  have hmeas_prod : Measurable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (1 - x i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ measurable_const.sub (measurable_pi_apply i)
  have hint_prod : Integrable (fun x : Fin n → ℝ ↦ ∏ i : Fin n, (1 - x i))
      (Measure.pi (fun _ ↦ ν)) := by
    refine Integrable.of_bound hmeas_prod.aestronglyMeasurable 1 ?_
    filter_upwards [hae_pi] with x hx
    have h0 : 0 ≤ ∏ i : Fin n, (1 - x i) :=
      Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (hx i).2
    have h1 : ∏ i : Fin n, (1 - x i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (hx i).2)
        (fun i _ ↦ sub_le_self 1 (hx i).1)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  rw [integral_sub (integrable_const (1 : ℝ)) hint_prod]
  have hone : ∫ _ : Fin n → ℝ, (1 : ℝ) ∂Measure.pi (fun _ ↦ ν) = 1 := by
    simp
  rw [hone]
  have hprod_eq : ∫ x : Fin n → ℝ, ∏ i : Fin n, (1 - x i) ∂Measure.pi (fun _ ↦ ν) =
      ∏ _ : Fin n, ∫ y : ℝ, (1 - y) ∂ν :=
    MeasureTheory.integral_fintype_prod_eq_prod (fun (_ : Fin n) (y : ℝ) ↦ 1 - y)
  have hint_id : Integrable (fun y : ℝ ↦ y) ν := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [hν] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  have hint_one_sub : ∫ y : ℝ, (1 - y) ∂ν = 1 - ∫ y : ℝ, y ∂ν := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint_id]
    simp
  rw [hprod_eq, hint_one_sub]
  simp

/-- Counterexample to the literal printed intermediate product of integrals in Model `B`:
for `n = 2` and the uniform distribution `ν = ProbabilityTheory.betaMeasure 1 1` on `(0, 1)`,
the printed middle expression `∏ _ : Fin 2, ∫ x, (1 - (1 - x) ^ 2) ∂ν` evaluates to `4 / 9`,
whereas `1 - (1 - ∫ x, x ∂ν) ^ 2` and `withinHostIIDInfectionProb ν 2` equal `3 / 4`, and
`4 / 9 ≠ 3 / 4`. -/
theorem modelB_product_integral_counterexample :
    let ν := ProbabilityTheory.betaMeasure 1 1
    IsProbabilityMeasure ν ∧
    (∀ᵐ x ∂ν, x ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∏ _ : Fin 2, ∫ x, (1 - (1 - x) ^ 2) ∂ν) = 4 / 9 ∧
    1 - (1 - ∫ x, x ∂ν) ^ 2 = 3 / 4 ∧
    withinHostIIDInfectionProb ν 2 = 3 / 4 ∧
    (∏ _ : Fin 2, ∫ x, (1 - (1 - x) ^ 2) ∂ν) ≠ 1 - (1 - ∫ x, x ∂ν) ^ 2 := by
  intro ν
  let hprob : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasureBeta one_pos one_pos
  have hae_Ioo : ∀ᵐ x ∂ν, x ∈ Set.Ioo (0 : ℝ) 1 :=
    TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 1
  have hae_Icc : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 :=
    TauCeti.Probability.ae_mem_Icc_betaMeasure 1 1
  have hint1 : ∫ x, x ∂ν = 1 / 2 := by
    rw [TauCeti.Probability.integral_id_betaMeasure one_pos one_pos]
    norm_num
  have hint2 : ∫ x, x ^ 2 ∂ν = 1 / 3 := by
    have hg1 : Real.Gamma 1 = 1 := by simp
    have hg2 : Real.Gamma 2 = 1 := by simp
    have hg3 : Real.Gamma 3 = 2 := by simp [Nat.factorial]
    have hg4 : Real.Gamma 4 = 6 := by simp [Nat.factorial]
    have h12 : (1 : ℝ) + ((2 : ℕ) : ℝ) = 3 := by norm_num
    have h11 : (1 : ℝ) + 1 = 2 := by norm_num
    have h22 : (2 : ℝ) + ((2 : ℕ) : ℝ) = 4 := by norm_num
    calc
      ∫ x, x ^ 2 ∂ν =
          Real.Gamma (1 + ((2 : ℕ) : ℝ)) * Real.Gamma (1 + 1) /
            (Real.Gamma 1 * Real.Gamma (1 + 1 + ((2 : ℕ) : ℝ))) :=
        TauCeti.Probability.integral_pow_betaMeasure one_pos one_pos 2
      _ = 1 / 3 := by
        rw [h12, h11, h22, hg1, hg2, hg3, hg4]
        norm_num
  have hint_poly : ∫ x, (1 - (1 - x) ^ 2) ∂ν = 2 / 3 := by
    have heq : (fun x : ℝ ↦ 1 - (1 - x) ^ 2) = fun x : ℝ ↦ 2 * x - x ^ 2 := by
      funext x
      ring
    rw [heq]
    have hi1 : Integrable (fun x : ℝ ↦ 2 * x) ν :=
      (TauCeti.Probability.integrable_pow_betaMeasure one_pos one_pos 1).congr
        (ae_of_all _ fun x ↦ by simp) |>.const_mul 2
    have hi2 : Integrable (fun x : ℝ ↦ x ^ 2) ν :=
      TauCeti.Probability.integrable_pow_betaMeasure one_pos one_pos 2
    rw [integral_sub hi1 hi2, integral_const_mul, hint1, hint2]
    norm_num
  have hprod : (∏ _ : Fin 2, ∫ x, (1 - (1 - x) ^ 2) ∂ν) = 4 / 9 := by
    rw [hint_poly]
    norm_num
  have hrhs : 1 - (1 - ∫ x, x ∂ν) ^ 2 = 3 / 4 := by
    rw [hint1]
    norm_num
  have hlhs : withinHostIIDInfectionProb ν 2 = 3 / 4 := by
    rw [withinHostIIDInfectionProb_eq_homogeneous ν hae_Icc 2, hrhs]
  have hne : (∏ _ : Fin 2, ∫ x, (1 - (1 - x) ^ 2) ∂ν) ≠ 1 - (1 - ∫ x, x ∂ν) ^ 2 := by
    rw [hprod, hrhs]
    norm_num
  exact ⟨hprob, hae_Ioo, hprod, hrhs, hlhs, hne⟩

end Papers.arxiv_2404_00822
