module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2406_19510.Defs
public import Papers.arxiv_2406_19510.IntervalConvergence
public import Papers.arxiv_2406_19510.MetricSpaces

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Random Graph Laplacians for i.i.d. Uniform Samples on `[-1, 1]`

Formalization of the uniform sampling setup, moment and asymptotic variance estimates, and
Theorem `\label{thm:randomlaponinterval}` from Section 4.5 (`\label{ssec:iidlaponinterval}`,
L670–734) of Akwei et al., *Convergence, optimization and stability of singular eigenmaps*
(`arXiv:2406.19510v2`), isolated in `namespace Papers.arxiv_2406_19510` and proved under standard
Lean axioms. Source discrepancy counterexamples and Corollary `\label{cor:randomlaponinterval}`
(L736–770) are formalized in `Papers/arxiv_2406_19510/IntervalRandomCorollary.lean`.

## Main declarations

- **Uniform sampling setup**: `uniformIccMeasure`, `uniformIccMeasure_def`,
  `isProbabilityMeasure_uniformIccMeasure`, `hasLaw_uniformIccMeasure_of_isUniform`,
  `exists_iid_uniformIccMeasure`.
- **Expectation and asymptotic variance of `intervalApproxRandomLap`**:
  `integral_intervalApproxRandomLap_eq`, `abs_inv_mul_variance_intervalApproxSummand_sub_le`,
  `tendsto_inv_mul_variance_intervalApproxSummand`.
- **Theorem `\label{thm:randomlaponinterval}`**:
  `tendstoInDistribution_intervalApproxRandomLap_fixed_eps`,
  `tendstoInDistribution_intervalApproxRandomLap_sub_averaging`,
  `tendstoInDistribution_intervalApproxRandomLap_sub_secondDeriv`,
  `exists_L1_rate_intervalApproxRandomLap`.

## Source correspondence

- Setup (L672–683): `uniformIccMeasure`, `exists_iid_uniformIccMeasure`.
- Moment & variance computation (L708–722): `integral_intervalApproxRandomLap_eq`,
  `abs_inv_mul_variance_intervalApproxSummand_sub_le`,
  `tendsto_inv_mul_variance_intervalApproxSummand`.
- Theorem `\label{thm:randomlaponinterval}` (L685–734):
  `tendstoInDistribution_intervalApproxRandomLap_fixed_eps`,
  `tendstoInDistribution_intervalApproxRandomLap_sub_averaging`,
  `tendstoInDistribution_intervalApproxRandomLap_sub_secondDeriv`,
  `exists_L1_rate_intervalApproxRandomLap`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Uniform Sampling Measure on `[-1, 1]` and Basic Moment Helpers -/

section UniformSetup

/-- Uniform probability measure `(2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)` on `[-1, 1]`. -/
def uniformIccMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)

lemma uniformIccMeasure_def :
    uniformIccMeasure = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1) := rfl

/-- `uniformIccMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_uniformIccMeasure : IsProbabilityMeasure uniformIccMeasure := by
  refine ⟨?_⟩
  rw [uniformIccMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Icc,
    show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat, smul_eq_mul,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Mathlib's `pdf.IsUniform X (Icc (-1) 1) P volume` implies `HasLaw X uniformIccMeasure P`. -/
lemma hasLaw_uniformIccMeasure_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hu : pdf.IsUniform X (Icc (-1 : ℝ) 1) P volume) :
    HasLaw X uniformIccMeasure P := by
  refine ⟨hu.aemeasurable, ?_⟩
  rw [hu.map_eq, ProbabilityTheory.cond, Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num,
    ENNReal.ofReal_ofNat, uniformIccMeasure_def]

/-- Non-vacuity witness: there exists a probability space carrying a sequence of i.i.d. random
variables with law `uniformIccMeasure`. -/
theorem exists_iid_uniformIccMeasure :
    ∃ (P : Measure (ℕ → ℝ)), IsProbabilityMeasure P ∧
      iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) P ∧
      ∀ j : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω j) uniformIccMeasure P := by
  refine ⟨Measure.infinitePi (fun _ : ℕ ↦ uniformIccMeasure), inferInstance, ?_, fun j ↦ ?_⟩
  · simpa using iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformIccMeasure)
      (X := fun (_ : ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  · exact ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

/-- Integration against `uniformIccMeasure` equals half the Lebesgue integral over `[-1, 1]`. -/
lemma integral_uniformIccMeasure (φ : ℝ → ℝ) :
    ∫ y, φ y ∂uniformIccMeasure = (2 : ℝ)⁻¹ * ∫ y in Icc (-1 : ℝ) 1, φ y ∂volume := by
  rw [uniformIccMeasure_def, integral_smul_measure, smul_eq_mul]
  congr 1; norm_num

/-- A random variable with law `uniformIccMeasure` takes values in `[-1, 1]` almost surely. -/
lemma ae_mem_Icc_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X uniformIccMeasure P) :
    ∀ᵐ ω ∂P, X ω ∈ Icc (-1 : ℝ) 1 := by
  have hmem : ∀ᵐ y ∂uniformIccMeasure, y ∈ Icc (-1 : ℝ) 1 := by
    rw [ae_iff, uniformIccMeasure_def, smul_apply, Measure.restrict_apply' measurableSet_Icc]
    have hempty : {a : ℝ | a ∉ Icc (-1 : ℝ) 1} ∩ Icc (-1 : ℝ) 1 = ∅ := by
      ext a; simp
    rw [hempty, measure_empty, smul_zero]
  exact ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ hmem)

/-- A random variable with law `uniformIccMeasure` avoids the sphere `{y | dist x y = ε}` a.s. -/
lemma ae_dist_ne_of_hasLaw_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X uniformIccMeasure P) (x ε : ℝ) :
    ∀ᵐ ω ∂P, dist x (X ω) ≠ ε := by
  have hset : {y : ℝ | dist x y = ε} ⊆ ({x - ε, x + ε} : Set ℝ) := fun y hy ↦ by
    rw [mem_ofPred_eq, Real.dist_eq] at hy
    simp only [mem_insert_iff, mem_singleton_iff]
    rcases le_or_gt 0 (x - y) with h | h
    · rw [abs_of_nonneg h] at hy; exact Or.inl (by linarith)
    · rw [abs_of_neg h] at hy; exact Or.inr (by linarith)
  have hvol : volume ({x - ε, x + ε} : Set ℝ) = 0 := by
    rw [show ({x - ε, x + ε} : Set ℝ) = {x - ε} ∪ {x + ε} by rfl]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  have hnull : uniformIccMeasure {y : ℝ | dist x y = ε} = 0 := by
    refine measure_mono_null hset ?_
    rw [uniformIccMeasure_def, smul_apply, Measure.restrict_apply' measurableSet_Icc,
      measure_mono_null inter_subset_left hvol, smul_zero]
  have hae : ∀ᵐ y ∂uniformIccMeasure, dist x y ≠ ε := by
    rwa [ae_iff, show {y : ℝ | ¬dist x y ≠ ε} = {y : ℝ | dist x y = ε} by ext y; simp]
  exact ae_of_ae_map hX.aemeasurable (hX.map_eq.symm ▸ hae)

/-- Integrability of `s.indicator g (X ω)` for measurable `s` and continuous `g` on `[-1, 1]`. -/
lemma integrable_comp_uniform_of_continuousOn_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X uniformIccMeasure P) {s : Set ℝ}
    (hs : MeasurableSet s) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
    Integrable (fun ω ↦ s.indicator g (X ω)) P := by
  have hint : Integrable (s.indicator g) uniformIccMeasure := by
    rw [uniformIccMeasure_def]
    exact (hg.integrableOn_Icc.indicator hs).smul_measure (by norm_num)
  exact (integrable_map_measure (hX.map_eq.symm ▸ hint.aestronglyMeasurable)
    hX.aemeasurable).mp (hX.map_eq ▸ hint)

/-- Continuous functions on `[-1, 1]` belong to `L²(uniformIccMeasure)`. -/
lemma memLp_two_of_continuousOn_uniform {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) :
    MemLp g 2 uniformIccMeasure := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hg.abs
  refine MemLp.of_bound ?_ |g y₀| ?_
  · rw [uniformIccMeasure_def]
    exact (hg.aestronglyMeasurable measurableSet_Icc).smul_measure _
  · rw [ae_iff, uniformIccMeasure_def, smul_apply, Measure.restrict_apply' measurableSet_Icc]
    have hempty : {y : ℝ | ¬‖g y‖ ≤ |g y₀|} ∩ Icc (-1) 1 = ∅ := by
      ext y; simp only [mem_inter_iff, mem_ofPred_eq, Real.norm_eq_abs, not_le, mem_empty_iff_false,
        iff_false, not_and]
      intro hlt hy; exact absurd (hy₀ hy) (not_le.mpr hlt)
    rw [hempty, measure_empty, smul_zero]

/-- Expectation of a ball-localized continuous function under `uniformIccMeasure` at an interior
point `x ∈ [-1 + ε, 1 - ε]`. -/
lemma integral_indicator_ball_comp_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X uniformIccMeasure P) {x ε : ℝ} (hε : 0 < ε)
    (hx : x ∈ Icc (-1 + ε) (1 - ε)) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1)) :
    ∫ ω, (Metric.ball x ε).indicator g (X ω) ∂P =
      (2 : ℝ)⁻¹ * ∫ y in (x - ε)..(x + ε), g y := by
  have hsub : Metric.ball x ε ⊆ Icc (-1 : ℝ) 1 := by
    rw [← intervalTruncBall_eq_ball_of_mem_Icc hx]; exact inter_subset_right
  have haesm : AEStronglyMeasurable ((Metric.ball x ε).indicator g) uniformIccMeasure := by
    rw [uniformIccMeasure_def]
    exact ((hg.aestronglyMeasurable measurableSet_Icc).indicator
      Metric.isOpen_ball.measurableSet).smul_measure _
  change ∫ ω, ((Metric.ball x ε).indicator g ∘ X) ω ∂P = _
  rw [hX.integral_comp haesm, integral_uniformIccMeasure,
    setIntegral_indicator Metric.isOpen_ball.measurableSet, inter_eq_right.mpr hsub,
    Real.ball_eq_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]

private lemma integral_sub_const_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    ∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P = (∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 := by
  set μ : ℝ := ∫ ω', Y ω' ∂P
  have h_eq : (fun ω ↦ (Y ω - μ) ^ 2) = fun ω ↦ (Y ω ^ 2 - (2 * μ) * Y ω) + μ ^ 2 :=
    funext fun ω ↦ by ring
  have h1 : Integrable (fun ω ↦ Y ω ^ 2 - (2 * μ) * Y ω) P := hY2.sub (hY.const_mul (2 * μ))
  rw [h_eq, integral_add h1 (integrable_const _),
    integral_sub hY2 (hY.const_mul (2 * μ)), integral_const_mul, integral_const, probReal_univ,
    one_smul]
  ring

/-- `L¹`-to-`L²` Cauchy–Schwarz bound on a probability space: `E[|Y|] ≤ √E[Y²]`. -/
lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    ∫ ω, |Y ω| ∂P ≤ √(∫ ω, Y ω ^ 2 ∂P) := by
  have hsq_eq : (fun ω ↦ |Y ω| ^ 2) = fun ω ↦ Y ω ^ 2 := funext fun ω ↦ sq_abs (Y ω)
  have hnn : 0 ≤ ∫ ω, (|Y ω| - ∫ ω', |Y ω'| ∂P) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_sub_const_sq_eq hY.abs (hsq_eq.symm ▸ hY2), hsq_eq] at hnn
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Exact second moment of a centered sum of `n` i.i.d. `L²` random variables. -/
lemma integral_sq_sum_iid_centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} {n : ℕ}
    (hindep : iIndepFun Y P) (hident : ∀ j, IdentDistrib (Y j) (Y 0) P P)
    (hY2 : MemLp (Y 0) 2 P) :
    ∫ ω, (∑ j : Fin n, (Y j ω - ∫ ω', Y 0 ω' ∂P)) ^ 2 ∂P =
      (n : ℝ) * Var[Y 0; P] := by
  let μ : ℝ := ∫ ω', Y 0 ω' ∂P
  let Z : ℕ → Ω → ℝ := fun j ω ↦ Y j ω - μ
  have hZ_indep : iIndepFun Z P := hindep.comp (fun _ y ↦ y - μ) (fun _ ↦ by fun_prop)
  have hZ_mem : ∀ j, MemLp (Z j) 2 P := fun j ↦
    ((hident j).memLp_iff.mpr hY2).sub (memLp_const μ)
  have hZ_mean : ∀ j, ∫ ω, Z j ω ∂P = 0 := fun j ↦ by
    have hint : Integrable (Y j) P := ((hident j).memLp_iff.mpr hY2).integrable one_le_two
    rw [integral_sub hint (integrable_const μ), (hident j).integral_eq, integral_const,
      probReal_univ, one_smul, sub_self]
  have hZ_sq : ∀ j, ∫ ω, Z j ω ^ 2 ∂P = Var[Y 0; P] := fun j ↦ by
    have hZid : IdentDistrib (Z j) (Z 0) P P :=
      (hident j).comp (u := fun y ↦ y - μ) (by fun_prop)
    have hsq_id := hZid.comp (u := fun y : ℝ ↦ y ^ 2) (by fun_prop)
    change ∫ ω, ((fun y : ℝ ↦ y ^ 2) ∘ Z j) ω ∂P = _
    rw [hsq_id.integral_eq, variance_eq_integral hY2.aemeasurable]; rfl
  have hsq : (fun ω ↦ (∑ j : Fin n, Z j ω) ^ 2) =
      fun ω ↦ ∑ j : Fin n, ∑ k : Fin n, Z j ω * Z k ω := by
    ext ω; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
  have hprod_int : ∀ j k : Fin n, Integrable (fun ω ↦ Z j ω * Z k ω) P := fun j k ↦
    (hZ_mem j).integrable_mul (hZ_mem k)
  change ∫ ω, (∑ j : Fin n, Z j ω) ^ 2 ∂P = _
  rw [hsq, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hprod_int j k]
  calc ∑ j : Fin n, ∫ ω, ∑ k : Fin n, Z j ω * Z k ω ∂P
      = ∑ j : Fin n, ∑ k : Fin n, ∫ ω, Z j ω * Z k ω ∂P :=
        Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun k _ ↦ hprod_int j k
    _ = ∑ j : Fin n, Var[Y 0; P] := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simpa only [sq] using hZ_sq j
        · intro k _ hkj
          have hind : IndepFun (Z j) (Z k) P := hZ_indep.indepFun (Fin.val_ne_of_ne hkj.symm)
          rw [hind.integral_fun_mul_eq_mul_integral (hZ_mem j).aestronglyMeasurable
            (hZ_mem k).aestronglyMeasurable, hZ_mean j, zero_mul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    _ = (n : ℝ) * Var[Y 0; P] := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma integral_eq_sub_of_hasDerivAt_Icc {g g' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc (-1) 1))
    (hg_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc (-1) 1)) :
    ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, g y - g x = ∫ t in x..y, g' t := by
  have hle : ∀ {a b : ℝ}, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → a ≤ b →
      g b - g a = ∫ t in a..b, g' t := fun {a b} ha hb hab ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hg_cont.mono (Icc_subset_Icc ha.1 hb.2))
      (fun t ht ↦ hg_deriv t ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩)
      ((hg'_cont.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)).symm
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact hle hx hy hxy
  · rw [intervalIntegral.integral_symm, ← hle hy hx hyx]; ring

/-- Lipschitz estimate on `[-1, 1]` from a bounded continuous derivative. -/
lemma abs_sub_le_mul_of_hasDerivAt {g g' : ℝ → ℝ} {M : ℝ}
    (hg_cont : ContinuousOn g (Icc (-1) 1))
    (hg_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt g (g' t) t)
    (hg'_cont : ContinuousOn g' (Icc (-1) 1))
    (hM : ∀ t ∈ Icc (-1 : ℝ) 1, |g' t| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |g y - g x| ≤ M * |y - x| := by
  rw [integral_eq_sub_of_hasDerivAt_Icc hg_cont hg_deriv hg'_cont x hx y hy]
  have hint : ∀ a b, a ∈ Icc (-1 : ℝ) 1 → b ∈ Icc (-1 : ℝ) 1 → a ≤ b →
      |∫ t in a..b, g' t| ≤ M * (b - a) := fun a b ha hb hab ↦ by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab
      ((hg'_cont.mono (Icc_subset_Icc ha.1 hb.2)).abs.intervalIntegrable_of_Icc hab)
      intervalIntegrable_const fun t ht ↦ hM t (Icc_subset_Icc ha.1 hb.2 ht)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hint x y hx hy hxy
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
    exact hint y x hy hx hyx

private lemma abs_taylor_rem_le {f'' : ℝ → ℝ} {M₂ : ℝ}
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hM₂ : ∀ t ∈ Icc (-1 : ℝ) 1, |f'' t| ≤ M₂)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |∫ t in x..y, f'' t * (y - t)| ≤ M₂ * (y - x) ^ 2 / 2 := by
  have hf''_int : IntervalIntegrable f'' volume (-1) 1 :=
    hf''_cont.intervalIntegrable_of_Icc (by norm_num)
  have hf''_xy : IntervalIntegrable f'' volume x y := hf''_int.mono_set
    (by rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]; exact uIcc_subset_Icc hx hy)
  rcases le_total x y with hxy | hyx
  · refine (intervalIntegral.abs_integral_le_integral_abs hxy).trans
      ((intervalIntegral.integral_mono_on hxy
        (hf''_xy.mul_continuousOn (by fun_prop)).abs
        ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * (y - t)).intervalIntegrable _ _) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
          exact mul_le_mul_of_nonneg_right
            (hM₂ t (Icc_subset_Icc hx.1 hy.2 ht)) (sub_nonneg.mpr ht.2)).trans_eq (by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) y, sub_self, integral_id]; ring))
  · rw [show (∫ t in x..y, f'' t * (y - t)) = ∫ t in y..x, f'' t * (t - y) by
      rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring]
    refine (intervalIntegral.abs_integral_le_integral_abs hyx).trans
      ((intervalIntegral.integral_mono_on hyx
        (hf''_xy.symm.mul_continuousOn (by fun_prop)).abs
        ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * (t - y)).intervalIntegrable _ _) fun t ht ↦ by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          exact mul_le_mul_of_nonneg_right
            (hM₂ t (Icc_subset_Icc hy.1 hx.2 ht)) (sub_nonneg.mpr ht.1)).trans_eq (by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) y, sub_self, integral_id]; ring))

end UniformSetup

/-! ### 2. Expectation and Asymptotic Variance of `intervalApproxRandomLap` -/

section MomentsAndVariance

/-- **Unbiasedness of `intervalApproxRandomLap` on interior points**: for `n ≥ 1`, `0 < ε`,
`x ∈ [-1 + ε, 1 - ε]`, and `f` continuous on `[-1, 1]`, the expectation of
`intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x` under i.i.d. uniform samples on `[-1, 1]`
equals `intervalAveragingLaplacian ε f x`. -/
theorem integral_intervalApproxRandomLap_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) {x ε : ℝ} (hε : 0 < ε)
    (hx : x ∈ Icc (-1 + ε) (1 - ε)) (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∫ ω, intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω ∂P =
      intervalAveragingLaplacian ε f x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hint_j : ∀ j : Fin n,
      Integrable (fun ω ↦ (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X j ω)) P := fun j ↦
    integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
      Metric.isOpen_ball.measurableSet (hf_cont.sub continuousOn_const)
  have hterm : ∀ j : Fin n,
      ∫ ω, (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X j ω) ∂P =
        (2 : ℝ)⁻¹ * ∫ y in (x - ε)..(x + ε), (f y - f x) := fun j ↦
    integral_indicator_ball_comp_uniform (hX_law j) hε hx (hf_cont.sub continuousOn_const)
  simp_rw [intervalApproxRandomLap_apply]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hint_j j,
    Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, intervalAveragingLaplacian_apply, intervalTruncBall_eq_ball_of_mem_Icc hx,
    Real.ball_eq_Ioo, Measure.real, Real.volume_Ioo, show (x + ε) - (x - ε) = 2 * ε by ring,
    ENNReal.toReal_ofReal (by linarith), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  field_simp [hε.ne', hn_pos.ne']

/-- Interior `O(ε²)` bound for `intervalAveragingLaplacian` from a bound on `|f''|`. -/
lemma abs_intervalAveragingLaplacian_le_interior {f f' f'' : ℝ → ℝ} {M₂ : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hM₂ : ∀ t ∈ Icc (-1 : ℝ) 1, |f'' t| ≤ M₂)
    {x ε : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (-1 + ε) (1 - ε)) :
    |intervalAveragingLaplacian ε f x| ≤ (1 / 6 : ℝ) * M₂ * ε ^ 2 := by
  have hx_cc : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ x hx_cc)
  have hf_int := integral_eq_sub_of_hasDerivAt_Icc hf_cont hf_deriv hf'_cont
  have hf'_int := integral_eq_sub_of_hasDerivAt_Icc hf'_cont hf'_deriv hf''_cont
  have hf''_int : IntervalIntegrable f'' volume (-1) 1 :=
    hf''_cont.intervalIntegrable_of_Icc (by norm_num)
  have hsub : Icc (x - ε) (x + ε) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by linarith [hx.1])
    (by linarith [hx.2])
  have hint_lin : (∫ y in (x - ε)..(x + ε), f' x * (y - x)) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u) x,
      show x - ε - x = -ε by ring, show x + ε - x = ε by ring, integral_id]; ring
  have hrem_eq : ∀ y ∈ uIcc (x - ε) (x + ε),
      f y - f x - f' x * (y - x) = ∫ t in x..y, f'' t * (y - t) := fun y hy ↦ by
    rw [uIcc_of_le (by linarith)] at hy
    linarith [interval_taylor_integral_remainder hf_int hf'_int hf''_int hx_cc (hsub hy)]
  have hsub_int : IntervalIntegrable (fun y ↦ f y - f x - f' x * (y - x)) volume (x - ε) (x + ε) :=
    (((hf_cont.mono hsub).sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).intervalIntegrable_of_Icc
      (by linarith)
  have hf_sub_int : IntervalIntegrable (fun y ↦ f y - f x) volume (x - ε) (x + ε) :=
    ((hf_cont.mono hsub).sub continuousOn_const).intervalIntegrable_of_Icc (by linarith)
  have hint_eq : (∫ y in (x - ε)..(x + ε), (f y - f x)) =
      ∫ y in (x - ε)..(x + ε), (f y - f x - f' x * (y - x)) := by
    rw [intervalIntegral.integral_sub hf_sub_int
        ((by fun_prop : Continuous fun y : ℝ ↦ f' x * (y - x)).intervalIntegrable _ _),
      hint_lin, sub_zero]
  have hint_sq : (∫ y in (x - ε)..(x + ε), (M₂ / 2) * (y - x) ^ 2) = (1 / 3 : ℝ) * M₂ * ε ^ 3 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) x,
      show x - ε - x = -ε by ring, show x + ε - x = ε by ring, integral_pow]; ring
  have hbd : |∫ y in (x - ε)..(x + ε), (f y - f x)| ≤ (1 / 3 : ℝ) * M₂ * ε ^ 3 := by
    rw [hint_eq]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    refine (intervalIntegral.integral_mono_on (by linarith) hsub_int.abs
      ((by fun_prop : Continuous fun y : ℝ ↦ (M₂ / 2) * (y - x) ^ 2).intervalIntegrable _ _)
      fun y hy ↦ ?_).trans_eq hint_sq
    rw [hrem_eq y (by rwa [uIcc_of_le (by linarith)])]
    linarith [abs_taylor_rem_le hf''_cont hM₂ hx_cc (hsub hy)]
  rw [intervalAveragingLaplacian_apply, intervalTruncBall_eq_ball_of_mem_Icc hx,
    Real.ball_eq_Ioo, Measure.real, Real.volume_Ioo, show (x + ε) - (x - ε) = 2 * ε by ring,
    ENNReal.toReal_ofReal (by linarith), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by field_simp [hε.ne']; ring)

private lemma integral_intervalApproxSummand_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hX_law : HasLaw X uniformIccMeasure P) {x ε : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (-1 + ε) (1 - ε)) :
    ∫ ω, ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X ω) ∂P =
      intervalAveragingLaplacian ε f x := by
  rw [integral_const_mul,
    integral_indicator_ball_comp_uniform (g := fun y ↦ f y - f x) hX_law hε hx
      (hf_cont.sub continuousOn_const),
    intervalAveragingLaplacian_apply, intervalTruncBall_eq_ball_of_mem_Icc hx, Real.ball_eq_Ioo,
    Measure.real, Real.volume_Ioo, show (x + ε) - (x - ε) = 2 * ε by ring,
    ENNReal.toReal_ofReal (by linarith), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith)]
  field_simp [hε.ne']

/-- **Quantitative asymptotic variance bound (L709–714)**: for `0 < ε`, `x ∈ [-1 + ε, 1 - ε]`,
and `|f''| ≤ M₂` on `[-1, 1]`, the rescaled summand variance satisfies
`|ε⁻¹ Var[ε⁻¹ 1_{B(x,ε)}(X 0) (f(X 0) - f(x))] - (1 / 3) (f'(x))²|
≤ (1 / 3) |f'(x)| M₂ ε + (1 / 12) M₂² ε² + (1 / 36) M₂² ε³`. -/
theorem abs_inv_mul_variance_intervalApproxSummand_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f f' f'' : ℝ → ℝ} {M₂ : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hM₂ : ∀ t ∈ Icc (-1 : ℝ) 1, |f'' t| ≤ M₂)
    (hX_law : HasLaw X uniformIccMeasure P)
    {x ε : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (-1 + ε) (1 - ε)) :
    |ε⁻¹ * Var[fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X ω); P] -
        (1 / 3 : ℝ) * (f' x) ^ 2| ≤
      (1 / 3 : ℝ) * |f' x| * M₂ * ε + (1 / 12 : ℝ) * M₂ ^ 2 * ε ^ 2 +
        (1 / 36 : ℝ) * M₂ ^ 2 * ε ^ 3 := by
  have hx_cc : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ x hx_cc)
  have hsub : Icc (x - ε) (x + ε) ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
  let Y : Ω → ℝ := fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X ω)
  have hY_int : Integrable Y P :=
    (integrable_comp_uniform_of_continuousOn_indicator hX_law Metric.isOpen_ball.measurableSet
      (hf_cont.sub continuousOn_const)).const_mul ε⁻¹
  have hY2_eq : (fun ω ↦ Y ω ^ 2) =
      fun ω ↦ (ε ^ 2)⁻¹ * (Metric.ball x ε).indicator (fun y ↦ (f y - f x) ^ 2) (X ω) := by
    ext ω; dsimp only [Y]; by_cases h : X ω ∈ Metric.ball x ε <;> simp [h, mul_pow, inv_pow]
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    rw [hY2_eq]
    exact (integrable_comp_uniform_of_continuousOn_indicator hX_law Metric.isOpen_ball.measurableSet
      ((hf_cont.sub continuousOn_const).pow 2)).const_mul _
  have hY_mean : ∫ ω, Y ω ∂P = intervalAveragingLaplacian ε f x :=
    integral_intervalApproxSummand_eq hf_cont hX_law hε hx
  have hY_var : Var[Y; P] = (∫ ω, Y ω ^ 2 ∂P) - (intervalAveragingLaplacian ε f x) ^ 2 := by
    rw [variance_eq_integral hY_int.aemeasurable,
      integral_sub_const_sq_eq hY_int hY2_int, hY_mean]
  have hY2_val : ∫ ω, Y ω ^ 2 ∂P = (2 * ε ^ 2)⁻¹ * ∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2 := by
    rw [hY2_eq, integral_const_mul,
      integral_indicator_ball_comp_uniform (g := fun y ↦ (f y - f x) ^ 2) hX_law hε hx
        ((hf_cont.sub continuousOn_const).pow 2)]
    field_simp [hε.ne']
  have hf_int := integral_eq_sub_of_hasDerivAt_Icc hf_cont hf_deriv hf'_cont
  have hf'_int := integral_eq_sub_of_hasDerivAt_Icc hf'_cont hf'_deriv hf''_cont
  have hf''_int : IntervalIntegrable f'' volume (-1) 1 :=
    hf''_cont.intervalIntegrable_of_Icc (by norm_num)
  have hint_sq : (∫ y in (x - ε)..(x + ε), (f' x) ^ 2 * (y - x) ^ 2) =
      (2 / 3 : ℝ) * (f' x) ^ 2 * ε ^ 3 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) x,
      show x - ε - x = -ε by ring, show x + ε - x = ε by ring, integral_pow]; ring
  have hsq_int : IntervalIntegrable (fun y ↦ (f y - f x) ^ 2) volume (x - ε) (x + ε) :=
    (((hf_cont.mono hsub).sub continuousOn_const).pow 2).intervalIntegrable_of_Icc (by linarith)
  have hdiff_int : |(∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2) -
      (2 / 3 : ℝ) * (f' x) ^ 2 * ε ^ 3| ≤
      ((2 / 3 : ℝ) * |f' x| * M₂ * ε + (1 / 6 : ℝ) * M₂ ^ 2 * ε ^ 2) * ε ^ 3 := by
    rw [← hint_sq, ← intervalIntegral.integral_sub hsq_int
      ((by fun_prop : Continuous fun y : ℝ ↦ (f' x) ^ 2 * (y - x) ^ 2).intervalIntegrable _ _)]
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    have hint_dom : (∫ y in (x - ε)..(x + ε),
        (|f' x| * M₂ * ε + (M₂ ^ 2 / 4) * ε ^ 2) * (y - x) ^ 2) =
        ((2 / 3 : ℝ) * |f' x| * M₂ * ε + (1 / 6 : ℝ) * M₂ ^ 2 * ε ^ 2) * ε ^ 3 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) x,
        show x - ε - x = -ε by ring, show x + ε - x = ε by ring, integral_pow]; ring
    have habs_int : IntervalIntegrable
        (fun y ↦ |(f y - f x) ^ 2 - (f' x) ^ 2 * (y - x) ^ 2|) volume (x - ε) (x + ε) :=
      ((((hf_cont.mono hsub).sub continuousOn_const).pow 2).sub
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))).abs
        |>.intervalIntegrable_of_Icc (by linarith)
    refine (intervalIntegral.integral_mono_on (by linarith) habs_int
      ((by fun_prop : Continuous fun y : ℝ ↦
        (|f' x| * M₂ * ε + (M₂ ^ 2 / 4) * ε ^ 2) * (y - x) ^ 2).intervalIntegrable _ _)
      fun y hy ↦ ?_).trans_eq hint_dom
    set R : ℝ := ∫ t in x..y, f'' t * (y - t)
    have htay : f y - f x = f' x * (y - x) + R :=
      interval_taylor_integral_remainder hf_int hf'_int hf''_int hx_cc (hsub hy)
    have hR : |R| ≤ M₂ * (y - x) ^ 2 / 2 := abs_taylor_rem_le hf''_cont hM₂ hx_cc (hsub hy)
    have hyx : |y - x| ≤ ε := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hR2 : R ^ 2 ≤ (M₂ ^ 2 / 4) * ε ^ 2 * (y - x) ^ 2 := by
      have h1 : R ^ 2 ≤ (M₂ * (y - x) ^ 2 / 2) ^ 2 := by
        rw [← sq_abs R]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
      have h2 : (y - x) ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs (y - x)]; exact pow_le_pow_left₀ (abs_nonneg _) hyx 2
      calc R ^ 2 ≤ (M₂ * (y - x) ^ 2 / 2) ^ 2 := h1
        _ = (M₂ ^ 2 / 4) * (y - x) ^ 2 * (y - x) ^ 2 := by ring
        _ ≤ (M₂ ^ 2 / 4) * ε ^ 2 * (y - x) ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (by positivity)) (sq_nonneg _)
    have hcross : |2 * f' x * (y - x) * R| ≤ |f' x| * M₂ * ε * (y - x) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : 2 * |f' x| * |y - x| * |R| ≤ 2 * |f' x| * |y - x| * (M₂ * (y - x) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      have h2 : 2 * |f' x| * |y - x| * (M₂ * (y - x) ^ 2 / 2) =
          |f' x| * M₂ * |y - x| * (y - x) ^ 2 := by ring
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hyx (by positivity)) (sq_nonneg _))
    rw [htay, show (f' x * (y - x) + R) ^ 2 - (f' x) ^ 2 * (y - x) ^ 2 =
        2 * f' x * (y - x) * R + R ^ 2 by ring]
    calc |2 * f' x * (y - x) * R + R ^ 2|
        ≤ |2 * f' x * (y - x) * R| + |R ^ 2| := abs_add_le _ _
      _ = |2 * f' x * (y - x) * R| + R ^ 2 := by rw [abs_of_nonneg (sq_nonneg R)]
      _ ≤ |f' x| * M₂ * ε * (y - x) ^ 2 + (M₂ ^ 2 / 4) * ε ^ 2 * (y - x) ^ 2 :=
        add_le_add hcross hR2
      _ = (|f' x| * M₂ * ε + (M₂ ^ 2 / 4) * ε ^ 2) * (y - x) ^ 2 := by ring
  have hmean_sq : (intervalAveragingLaplacian ε f x) ^ 2 ≤ (1 / 36 : ℝ) * M₂ ^ 2 * ε ^ 4 := by
    have h1 := abs_intervalAveragingLaplacian_le_interior hf_cont hf_deriv hf'_cont hf'_deriv
      hf''_cont hM₂ hε hx
    have h2 : (intervalAveragingLaplacian ε f x) ^ 2 ≤ ((1 / 6 : ℝ) * M₂ * ε ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith [show ((1 / 6 : ℝ) * M₂ * ε ^ 2) ^ 2 = (1 / 36 : ℝ) * M₂ ^ 2 * ε ^ 4 by ring]
  have hsplit : ε⁻¹ * Var[Y; P] - (1 / 3 : ℝ) * (f' x) ^ 2 =
      (2 * ε ^ 3)⁻¹ * ((∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2) -
        (2 / 3 : ℝ) * (f' x) ^ 2 * ε ^ 3) - ε⁻¹ * (intervalAveragingLaplacian ε f x) ^ 2 := by
    rw [hY_var, hY2_val]; field_simp [hε.ne']; ring
  rw [hsplit]
  calc |(2 * ε ^ 3)⁻¹ * ((∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2) -
          (2 / 3 : ℝ) * (f' x) ^ 2 * ε ^ 3) - ε⁻¹ * (intervalAveragingLaplacian ε f x) ^ 2|
      ≤ |(2 * ε ^ 3)⁻¹ * ((∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2) -
          (2 / 3 : ℝ) * (f' x) ^ 2 * ε ^ 3)| + |ε⁻¹ * (intervalAveragingLaplacian ε f x) ^ 2| :=
        abs_sub _ _
    _ = (2 * ε ^ 3)⁻¹ * |(∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2) -
          (2 / 3 : ℝ) * (f' x) ^ 2 * ε ^ 3| + ε⁻¹ * (intervalAveragingLaplacian ε f x) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * ε ^ 3)⁻¹), abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hε.le),
          abs_of_nonneg (sq_nonneg (intervalAveragingLaplacian ε f x))]
    _ ≤ (2 * ε ^ 3)⁻¹ * (((2 / 3 : ℝ) * |f' x| * M₂ * ε + (1 / 6 : ℝ) * M₂ ^ 2 * ε ^ 2) * ε ^ 3) +
          ε⁻¹ * ((1 / 36 : ℝ) * M₂ ^ 2 * ε ^ 4) :=
        add_le_add (mul_le_mul_of_nonneg_left hdiff_int (by positivity))
          (mul_le_mul_of_nonneg_left hmean_sq (by positivity))
    _ = (1 / 3 : ℝ) * |f' x| * M₂ * ε + (1 / 12 : ℝ) * M₂ ^ 2 * ε ^ 2 +
          (1 / 36 : ℝ) * M₂ ^ 2 * ε ^ 3 := by field_simp [hε.ne']; ring

/-- **Asymptotic variance limit**: for every interior point `x ∈ (-1, 1)` and `C²` function `f` on
`[-1, 1]`, `ε⁻¹ Var[ε⁻¹ 1_{B(x,ε)}(X) (f(X) - f(x))] → (1 / 3) (f'(x))²` as `ε → 0⁺`. -/
theorem tendsto_inv_mul_variance_intervalApproxSummand {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {f f' f'' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hX_law : HasLaw X uniformIccMeasure P) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Tendsto (fun ε : ℝ ↦
        ε⁻¹ * Var[fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X ω); P])
      (𝓝[>] 0) (𝓝 ((1 / 3 : ℝ) * (f' x) ^ 2)) := by
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hf''_cont.abs
  let M₂ : ℝ := |f'' y₀|
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hdom : Tendsto (fun ε : ℝ ↦ (1 / 3 : ℝ) * |f' x| * M₂ * ε +
      (1 / 12 : ℝ) * M₂ ^ 2 * ε ^ 2 + (1 / 36 : ℝ) * M₂ ^ 2 * ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((by fun_prop : Continuous fun ε : ℝ ↦ (1 / 3 : ℝ) * |f' x| * M₂ * ε +
      (1 / 12 : ℝ) * M₂ ^ 2 * ε ^ 2 + (1 / 36 : ℝ) * M₂ ^ 2 * ε ^ 3).continuousAt (x := 0)).tendsto
      |>.mono_left nhdsWithin_le_nhds)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (lt_min (show (0 : ℝ) < x + 1 by linarith [hx.1])
      (show (0 : ℝ) < 1 - x by linarith [hx.2])))] with ε (hε : 0 < ε) hε_lt
  have hx_in : x ∈ Icc (-1 + ε) (1 - ε) :=
    ⟨by linarith [hε_lt.trans_le (min_le_left _ _)],
     by linarith [hε_lt.trans_le (min_le_right _ _)]⟩
  rw [Real.norm_eq_abs]
  exact abs_inv_mul_variance_intervalApproxSummand_sub_le hf_cont hf_deriv hf'_cont hf'_deriv
    hf''_cont (fun t ht ↦ hy₀ ht) hX_law hε hx_in

end MomentsAndVariance

/-! ### 3. Theorem `\label{thm:randomlaponinterval}`: CLTs and Optimal `L¹` Rate -/

section RandomLaplacianIntervalTheorem

private lemma continuousOn_of_holder_Icc {g : ℝ → ℝ} {C α : ℝ} (hC : 0 ≤ C) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |g y - g z| ≤ C * |y - z| ^ α) :
    ContinuousOn g (Icc (-1) 1) := by
  intro x hx; rw [Metric.continuousWithinAt_iff]; intro η hη
  let δ : ℝ := (η / (C + 1)) ^ α⁻¹
  refine ⟨δ, Real.rpow_pos_of_pos (div_pos hη (by linarith)) _, fun y hy hyd ↦ ?_⟩
  rw [Real.dist_eq] at hyd ⊢
  have hδ_pow : δ ^ α = η / (C + 1) := by
    rw [← Real.rpow_mul (div_nonneg hη.le (by linarith)), inv_mul_cancel₀ hα.ne', Real.rpow_one]
  calc |g y - g x| ≤ C * |y - x| ^ α := hhold y hy x hx
    _ ≤ (C + 1) * |y - x| ^ α := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ < (C + 1) * δ ^ α :=
      mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) hyd hα) (by linarith)
    _ = η := by rw [hδ_pow]; field_simp [show C + 1 ≠ 0 by linarith]

private lemma abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_holder_interior
    {f f' f'' : ℝ → ℝ} {C α : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hC : 0 ≤ C) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C * |y - z| ^ α)
    {x ε : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (-1 + ε) (1 - ε)) :
    |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x| ≤ (C / 2) * ε ^ α := by
  have hf''_cont := continuousOn_of_holder_Icc hC hα hhold
  have hx_cc : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : Icc (x - ε) (x + ε) ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
  have hbase := abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_interior
    (integral_eq_sub_of_hasDerivAt_Icc hf_cont hf_deriv hf'_cont)
    (integral_eq_sub_of_hasDerivAt_Icc hf'_cont hf'_deriv hf''_cont)
    (hf''_cont.intervalIntegrable_of_Icc (by norm_num)) hε hx
  have hint_le : ∫ y in (x - ε)..(x + ε), |f'' y - f'' x| ≤ (2 * ε) * (C * ε ^ α) := by
    have hint_f'' : IntervalIntegrable (fun y ↦ |f'' y - f'' x|) volume (x - ε) (x + ε) :=
      ((hf''_cont.mono hsub).sub continuousOn_const).abs.intervalIntegrable_of_Icc (by linarith)
    refine (intervalIntegral.integral_mono_on (by linarith) hint_f''
      (intervalIntegrable_const (c := C * ε ^ α)) fun y hy ↦ ?_).trans_eq ?_
    · have hyx : |y - x| ≤ ε := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact (hhold y (hsub hy) x hx_cc).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hyx hα.le) hC)
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  calc |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x|
      ≤ (4 * ε)⁻¹ * ∫ y in (x - ε)..(x + ε), |f'' y - f'' x| := hbase
    _ ≤ (4 * ε)⁻¹ * ((2 * ε) * (C * ε ^ α)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (C / 2) * ε ^ α := by field_simp [hε.ne']; ring

/-- Uniform upper bound `Var[ε⁻¹ 1_{B(x,ε)}(X)(f(X) - f(x))] ≤ (1 / 3) M₁² ε` from `|f'| ≤ M₁`. -/
lemma variance_intervalApproxSummand_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {f f' : ℝ → ℝ} {M₁ : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hM₁ : ∀ t ∈ Icc (-1 : ℝ) 1, |f' t| ≤ M₁)
    (hX_law : HasLaw X uniformIccMeasure P)
    {x ε : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (-1 + ε) (1 - ε)) :
    Var[fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X ω); P] ≤
      (1 / 3 : ℝ) * M₁ ^ 2 * ε := by
  have hx_cc : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub : Icc (x - ε) (x + ε) ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (by linarith [hx.1]) (by linarith [hx.2])
  let Y : Ω → ℝ := fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X ω)
  have hY_int : Integrable Y P :=
    (integrable_comp_uniform_of_continuousOn_indicator hX_law Metric.isOpen_ball.measurableSet
      (hf_cont.sub continuousOn_const)).const_mul ε⁻¹
  have hY2_eq : (fun ω ↦ Y ω ^ 2) =
      fun ω ↦ (ε ^ 2)⁻¹ * (Metric.ball x ε).indicator (fun y ↦ (f y - f x) ^ 2) (X ω) := by
    ext ω; dsimp only [Y]; by_cases h : X ω ∈ Metric.ball x ε <;> simp [h, mul_pow, inv_pow]
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P := by
    rw [hY2_eq]
    exact (integrable_comp_uniform_of_continuousOn_indicator hX_law Metric.isOpen_ball.measurableSet
      ((hf_cont.sub continuousOn_const).pow 2)).const_mul _
  have hvar_le : Var[Y; P] ≤ ∫ ω, Y ω ^ 2 ∂P := by
    rw [variance_eq_integral hY_int.aemeasurable, integral_sub_const_sq_eq hY_int hY2_int]
    linarith [sq_nonneg (∫ ω, Y ω ∂P)]
  have hY2_val : ∫ ω, Y ω ^ 2 ∂P = (2 * ε ^ 2)⁻¹ * ∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2 := by
    rw [hY2_eq, integral_const_mul,
      integral_indicator_ball_comp_uniform (g := fun y ↦ (f y - f x) ^ 2) hX_law hε hx
        ((hf_cont.sub continuousOn_const).pow 2)]
    field_simp [hε.ne']
  have hint_bd : ∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2 ≤ (2 / 3 : ℝ) * M₁ ^ 2 * ε ^ 3 := by
    have hsq_int : IntervalIntegrable (fun y ↦ (f y - f x) ^ 2) volume (x - ε) (x + ε) :=
      (((hf_cont.mono hsub).sub continuousOn_const).pow 2).intervalIntegrable_of_Icc (by linarith)
    refine (intervalIntegral.integral_mono_on (by linarith) hsq_int
      ((by fun_prop : Continuous fun y : ℝ ↦ M₁ ^ 2 * (y - x) ^ 2).intervalIntegrable _ _)
      fun y hy ↦ ?_).trans_eq ?_
    · have hlip := abs_sub_le_mul_of_hasDerivAt hf_cont hf_deriv hf'_cont hM₁ hx_cc (hsub hy)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hlip 2
      simpa only [sq_abs, mul_pow] using hsq
    · rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) x,
        show x - ε - x = -ε by ring, show x + ε - x = ε by ring, integral_pow]; ring
  calc Var[Y; P] ≤ ∫ ω, Y ω ^ 2 ∂P := hvar_le
    _ = (2 * ε ^ 2)⁻¹ * ∫ y in (x - ε)..(x + ε), (f y - f x) ^ 2 := hY2_val
    _ ≤ (2 * ε ^ 2)⁻¹ * ((2 / 3 : ℝ) * M₁ ^ 2 * ε ^ 3) :=
        mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ = (1 / 3 : ℝ) * M₁ ^ 2 * ε := by field_simp [hε.ne']

/-- Exact mean-square error of `ε⁻² intervalApproxRandomLap` around `ε⁻² intervalAveragingLaplacian`
at an interior point `x ∈ [-1 + ε, 1 - ε]`. -/
lemma integral_sq_inv_sq_mul_intervalApproxRandomLap_sub_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n) {x ε : ℝ} (hε : 0 < ε)
    (hx : x ∈ Icc (-1 + ε) (1 - ε)) (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∫ ω, ((ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
        (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x) ^ 2 ∂P =
      ((n : ℝ) * ε ^ 4)⁻¹ *
        Var[fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X 0 ω); P] := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun y ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun z ↦ f z - f x) y
  let Y : ℕ → Ω → ℝ := fun j ω ↦ g (X j ω)
  have hg_mem : MemLp g 2 uniformIccMeasure := by
    have h1 : MemLp (fun y ↦ f y - f x) 2 uniformIccMeasure :=
      memLp_two_of_continuousOn_uniform (hf_cont.sub continuousOn_const)
    exact (MemLp.indicator (Metric.isOpen_ball (x := x) (ε := ε)).measurableSet.nullMeasurableSet
      h1).const_mul ε⁻¹
  have hY0_mem : MemLp (Y 0) 2 P := (hX_law 0).memLp_comp hg_mem
  have hY_indep : iIndepFun Y P :=
    hindep.comp₀ (fun _ ↦ g) (fun j ↦ (hX_law j).aemeasurable)
      (fun j ↦ (hX_law j).map_eq ▸ hg_mem.aemeasurable)
  have hX_id : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(hX_law j).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law j).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hY_id : ∀ j, IdentDistrib (Y j) (Y 0) P P := fun j ↦
    (hX_id j).comp_of_aemeasurable (u := g) ((hX_law j).map_eq ▸ hg_mem.aemeasurable)
  have hY0_mean : ∫ ω, Y 0 ω ∂P = intervalAveragingLaplacian ε f x :=
    integral_intervalApproxSummand_eq hf_cont (hX_law 0) hε hx
  have hrew : (fun ω ↦ ((ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
      (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x) ^ 2) =
      fun ω ↦ ((n : ℝ) * ε ^ 2)⁻¹ ^ 2 * (∑ j : Fin n, (Y j ω - ∫ ω', Y 0 ω' ∂P)) ^ 2 := by
    ext ω
    rw [intervalApproxRandomLap_apply, hY0_mean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_pow]
    congr 1
    have hsum : ∑ j : Fin n, Y j ω =
        ε⁻¹ * ∑ j : Fin n, (Metric.ball x ε).indicator (fun z ↦ f z - f x) (X j ω) := by
      simp only [Y, g, Finset.mul_sum]
    rw [hsum]; field_simp [hε.ne', hn_pos.ne']
  rw [hrew, integral_const_mul, integral_sq_sum_iid_centered hY_indep hY_id hY0_mem]
  have hmul : ((n : ℝ) * ε ^ 2)⁻¹ ^ 2 * (n : ℝ) = ((n : ℝ) * ε ^ 4)⁻¹ := by
    field_simp [hε.ne', hn_pos.ne']
  rw [← mul_assoc, hmul]

/-- **Theorem `\label{thm:randomlaponinterval}` (Part 1, fixed `ε > 0`, `n → ∞`)**: for fixed
`0 < ε` and interior `x ∈ [-1 + ε, 1 - ε]`,
`√(n ε³) (ε⁻² L_{ε,n}(ω) f(x) - ε⁻² L_ε f(x)) → σ(ε) Z` in distribution as `n → ∞`, where
`Z ~ N(0, 1)` and `σ(ε)² = ε⁻¹ Var[ε⁻¹ 1_{B(x,ε)}(X 0) (f(X 0) - f(x))] = (1/3)(f'(x))²(1+O(ε))`.
-/
theorem tendstoInDistribution_intervalApproxRandomLap_fixed_eps {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {f : ℝ → ℝ}
    {x ε : ℝ} (hε : 0 < ε) (hx : x ∈ Icc (-1 + ε) (1 - ε))
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε ^ 3) *
        ((ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
          (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x))
      atTop
      (fun ω' ↦
        √(ε⁻¹ * Var[fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X 0 ω); P]) *
          Z ω')
      (fun _ ↦ P) P' := by
  let K : ℝ → ℝ → ℝ := fun a y ↦ ε⁻¹ * (Metric.ball a ε).indicator (fun _ ↦ (1 : ℝ)) y
  have hK_meas : Measurable (K x) :=
    measurable_const.mul (measurable_const.indicator Metric.isOpen_ball.measurableSet)
  have hK_bdd : ∃ M : ℝ, ∀ y : ℝ, |K x y| ≤ M := ⟨ε⁻¹, fun y ↦ by
    dsimp only [K]; by_cases hy : y ∈ Metric.ball x ε
    · simp [hy, abs_of_pos (inv_pos.mpr hε)]
    · simp [hy, inv_nonneg.mpr hε.le]⟩
  have hf_mem : MemLp f 2 uniformIccMeasure := memLp_two_of_continuousOn_uniform hf_cont
  have hmc := (tendstoInDistribution_kernelAverage_sub_expectation (K := K) hK_meas hK_bdd hf_mem
    hindep hX_law hZ).continuous_comp (g := fun t : ℝ ↦ (√ε)⁻¹ * t) (by fun_prop)
  have hK_eq : ∀ y : ℝ, K x y * (f y - f x) =
      ε⁻¹ * (Metric.ball x ε).indicator (fun z ↦ f z - f x) y := fun y ↦ by
    dsimp only [K]; by_cases hy : y ∈ Metric.ball x ε <;> simp [hy]
  have hmean : ∫ ω', K x (X 0 ω') * (f (X 0 ω') - f x) ∂P = intervalAveragingLaplacian ε f x := by
    simp_rw [hK_eq]
    exact integral_intervalApproxSummand_eq hf_cont (hX_law 0) hε hx
  have hlim_eq : ((fun t : ℝ ↦ (√ε)⁻¹ * t) ∘ fun ω' ↦
      √Var[fun ω ↦ K x (X 0 ω) * (f (X 0 ω) - f x); P] * Z ω') =
      fun ω' ↦ √(ε⁻¹ *
        Var[fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X 0 ω); P]) * Z ω' := by
    ext ω'; simp only [Function.comp_apply, hK_eq, ← mul_assoc]
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr hε.le)]
  have hseq_eq : (fun (n : ℕ) ↦ (fun t : ℝ ↦ (√ε)⁻¹ * t) ∘ fun ω ↦
      √(n : ℝ) * (kernelAverageLaplacian K X n f x ω -
        ∫ ω', K x (X 0 ω') * (f (X 0 ω') - f x) ∂P)) =
      fun (n : ℕ) ω ↦ √((n : ℝ) * ε ^ 3) *
        ((ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
          (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x) := by
    ext n ω
    simp only [Function.comp_apply, hmean, kernelAverageLaplacian_apply,
      intervalApproxRandomLap_apply]
    have hsum : ∑ j ∈ Finset.range n, K x (X j ω) * (f (X j ω) - f x) =
        ε⁻¹ * ∑ j : Fin n, (Metric.ball x ε).indicator (fun z ↦ f z - f x) (X j ω) := by
      simp_rw [hK_eq, ← Finset.mul_sum, Finset.sum_range]
    rw [hsum]
    have hrt : √((n : ℝ) * ε ^ 3) = √(n : ℝ) * (ε * √ε) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), show ε ^ 3 = ε ^ 2 * ε by ring,
        Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
    rw [hrt]
    have hsqrt_ne : √ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hsq_rt : √ε ^ 2 = ε := Real.sq_sqrt hε.le
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hε.ne', hsqrt_ne, hn_ne]
      rw [hsq_rt]
  rwa [hseq_eq, hlim_eq] at hmc

/-- **Theorem `\label{thm:randomlaponinterval}` (Part 2a, `ε(n) → 0⁺`, `n ε(n)³ → ∞`, centered at
`L_{ε(n)}`)**: for every interior `x ∈ (-1, 1)` and `C²` function `f` on `[-1, 1]`,
`√(n ε(n)³) (ε(n)⁻² L_{ε(n),n}(ω) f(x) - ε(n)⁻² L_{ε(n)} f(x)) → (1 / √3) |f'(x)| Z` in
distribution, uniformly covering both `f'(x) ≠ 0` and `f'(x) = 0`. -/
theorem tendstoInDistribution_intervalApproxRandomLap_sub_averaging {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {f f' f'' : ℝ → ℝ} {ε : ℕ → ℝ} {x : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hf''_cont : ContinuousOn f'' (Icc (-1) 1))
    (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 3) atTop atTop)
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))
      atTop
      (fun ω' ↦ (1 / √3) * |f' x| * Z ω')
      (fun _ ↦ P) P' := by
  obtain ⟨y₁, _, hy₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hf'_cont.abs
  let M₁ : ℝ := |f' y₁|
  have hM₁ : ∀ t ∈ Icc (-1 : ℝ) 1, |f' t| ≤ M₁ := fun t ht ↦ hy₁ ht
  have hM₁_nn : 0 ≤ M₁ := abs_nonneg _
  let g : ℕ → ℝ → ℝ := fun n y ↦ (Metric.ball x (ε n)).indicator (fun z ↦ f z - f x) y
  let μs : ℕ → ℝ := fun n ↦ ∫ ω, g n (X 0 ω) ∂P
  let W : ℕ → ℕ → Ω → ℝ := fun n j ω ↦ (√((n : ℝ) * ε n ^ 3))⁻¹ * (g n (X j ω) - μs n)
  have hg_int : ∀ n j, Integrable (fun ω ↦ g n (X j ω)) P := fun n j ↦
    integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
      Metric.isOpen_ball.measurableSet (hf_cont.sub continuousOn_const)
  have hg_aem : ∀ n, AEMeasurable (g n) uniformIccMeasure := fun n ↦ by
    rw [uniformIccMeasure_def]
    exact (((hf_cont.sub continuousOn_const).aestronglyMeasurable measurableSet_Icc).indicator
      Metric.isOpen_ball.measurableSet).smul_measure _ |>.aemeasurable
  have hX_id : ∀ j, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨(hX_law j).aemeasurable, (hX_law 0).aemeasurable,
      (hX_law j).map_eq.trans (hX_law 0).map_eq.symm⟩
  have hg_id : ∀ n j, IdentDistrib (fun ω ↦ g n (X j ω)) (fun ω ↦ g n (X 0 ω)) P P := fun n j ↦
    (hX_id j).comp_of_aemeasurable (u := g n) ((hX_law j).map_eq ▸ hg_aem n)
  have hW_meas : ∀ n, ∀ j < n, AEStronglyMeasurable (W n j) P := fun n j _ ↦
    ((hg_int n j).aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul _
  obtain ⟨y₀, _, hy₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num))
    (hf_cont.sub continuousOn_const).abs
  let M₀ : ℝ := |f y₀ - f x|
  have hW_int4 : ∀ n, ∀ j < n, Integrable (fun ω ↦ |W n j ω| ^ (2 + (2 : ℝ))) P := fun n j _ ↦ by
    have h4 : (fun ω ↦ |W n j ω| ^ (2 + (2 : ℝ))) = fun ω ↦ W n j ω ^ 4 := funext fun ω ↦ by
      rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    rw [h4]
    refine Integrable.of_bound ((hW_meas n j ‹_›).pow 4)
      (((√((n : ℝ) * ε n ^ 3))⁻¹ * (M₀ + |μs n|)) ^ 4) ?_
    filter_upwards [ae_mem_Icc_of_hasLaw_uniform (hX_law j)] with ω hω
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ W n j ω ^ 4),
      show W n j ω ^ 4 = |W n j ω| ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
    dsimp only [W]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ le_rfl))
      (inv_nonneg.mpr (Real.sqrt_nonneg _))
    dsimp only [g]
    by_cases hb : X j ω ∈ Metric.ball x (ε n)
    · rw [Set.indicator_of_mem hb]; exact hy₀ hω
    · rw [Set.indicator_of_notMem hb, abs_zero]; exact abs_nonneg _
  have hev_in : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ x ∈ Icc (-1 + ε n) (1 - ε n) := by
    have hε_lt : ∀ᶠ n : ℕ in atTop, ε n < min (x + 1) (1 - x) :=
      hε_zero.eventually (Iio_mem_nhds (lt_min (by linarith [hx.1]) (by linarith [hx.2])))
    filter_upwards [eventually_ge_atTop 1, hε_lt] with n hn hlt
    exact ⟨hn, ⟨by linarith [hlt.trans_le (min_le_left _ _)],
      by linarith [hlt.trans_le (min_le_right _ _)]⟩⟩
  have hW_lyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ ω, |W n j ω| ^ (2 + (2 : ℝ)) ∂P) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦
        8 * M₁ ^ 4 * (((n : ℝ) * ε n ^ 3)⁻¹ * (ε n ^ 2 + ε n ^ 5))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) * ε n ^ 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hnε3
      have h2 : Tendsto (fun n : ℕ ↦ ε n ^ 2 + ε n ^ 5) atTop (𝓝 0) := by
        simpa using (hε_zero.pow 2).add (hε_zero.pow 5)
      simpa using (h1.mul h2).const_mul (8 * M₁ ^ 4)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      ?_ hdom
    filter_upwards [hev_in] with n ⟨hn, hx_in⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hεn : 0 < ε n := hε_pos n
    have hsub : Icc (x - ε n) (x + ε n) ⊆ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (by linarith [hx_in.1]) (by linarith [hx_in.2])
    have hx_cc : x ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hg4_bd : ∫ ω, |g n (X 0 ω)| ^ 4 ∂P ≤ M₁ ^ 4 * ε n ^ 5 := by
      have hrew : (fun ω ↦ |g n (X 0 ω)| ^ 4) =
          fun ω ↦ (Metric.ball x (ε n)).indicator (fun y ↦ |f y - f x| ^ 4) (X 0 ω) := by
        ext ω; dsimp only [g]; by_cases h : X 0 ω ∈ Metric.ball x (ε n) <;> simp [h]
      rw [hrew, integral_indicator_ball_comp_uniform (g := fun y ↦ |f y - f x| ^ 4) (hX_law 0)
        hεn hx_in (((hf_cont.sub continuousOn_const).abs).pow 4)]
      have hint_bd : ∫ y in (x - ε n)..(x + ε n), |f y - f x| ^ 4 ≤
          (2 * ε n) * (M₁ * ε n) ^ 4 := by
        have hi : IntervalIntegrable (fun y ↦ |f y - f x| ^ 4) volume (x - ε n) (x + ε n) :=
          (((hf_cont.mono hsub).sub continuousOn_const).abs.pow 4).intervalIntegrable_of_Icc
            (by linarith)
        refine (intervalIntegral.integral_mono_on (by linarith) hi
          (intervalIntegrable_const (c := (M₁ * ε n) ^ 4))
          fun y hy ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
        have hlip := abs_sub_le_mul_of_hasDerivAt hf_cont hf_deriv hf'_cont hM₁ hx_cc (hsub hy)
        have hyx : |y - x| ≤ ε n := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact pow_le_pow_left₀ (abs_nonneg _)
          (hlip.trans (mul_le_mul_of_nonneg_left hyx hM₁_nn)) 4
      calc (2 : ℝ)⁻¹ * ∫ y in (x - ε n)..(x + ε n), |f y - f x| ^ 4
          ≤ (2 : ℝ)⁻¹ * ((2 * ε n) * (M₁ * ε n) ^ 4) :=
            mul_le_mul_of_nonneg_left hint_bd (by norm_num)
        _ = M₁ ^ 4 * ε n ^ 5 := by ring
    have hμ_bd : |μs n| ≤ M₁ * ε n ^ 2 := by
      have h1 : |μs n| ≤ ∫ ω, |g n (X 0 ω)| ∂P := abs_integral_le_integral_abs
      have hrew : (fun ω ↦ |g n (X 0 ω)|) =
          fun ω ↦ (Metric.ball x (ε n)).indicator (fun y ↦ |f y - f x|) (X 0 ω) := by
        ext ω; dsimp only [g]; by_cases h : X 0 ω ∈ Metric.ball x (ε n) <;> simp [h]
      rw [hrew, integral_indicator_ball_comp_uniform (g := fun y ↦ |f y - f x|) (hX_law 0)
        hεn hx_in (hf_cont.sub continuousOn_const).abs] at h1
      have hint_bd : ∫ y in (x - ε n)..(x + ε n), |f y - f x| ≤ (2 * ε n) * (M₁ * ε n) := by
        have hi : IntervalIntegrable (fun y ↦ |f y - f x|) volume (x - ε n) (x + ε n) :=
          ((hf_cont.mono hsub).sub continuousOn_const).abs.intervalIntegrable_of_Icc (by linarith)
        refine (intervalIntegral.integral_mono_on (by linarith) hi
          (intervalIntegrable_const (c := M₁ * ε n))
          fun y hy ↦ ?_).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
        have hlip := abs_sub_le_mul_of_hasDerivAt hf_cont hf_deriv hf'_cont hM₁ hx_cc (hsub hy)
        have hyx : |y - x| ≤ ε n := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact hlip.trans (mul_le_mul_of_nonneg_left hyx hM₁_nn)
      calc |μs n| ≤ (2 : ℝ)⁻¹ * ∫ y in (x - ε n)..(x + ε n), |f y - f x| := h1
        _ ≤ (2 : ℝ)⁻¹ * ((2 * ε n) * (M₁ * ε n)) := mul_le_mul_of_nonneg_left hint_bd (by norm_num)
        _ = M₁ * ε n ^ 2 := by ring
    have hμ4_bd : |μs n| ^ 4 ≤ M₁ ^ 4 * ε n ^ 8 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hμ_bd 4
      linarith [show (M₁ * ε n ^ 2) ^ 4 = M₁ ^ 4 * ε n ^ 8 by ring]
    have h4_le : ∀ a b : ℝ, |a - b| ^ 4 ≤ 8 * (|a| ^ 4 + |b| ^ 4) := fun a b ↦ by
      have h4 : ∀ t : ℝ, |t| ^ 4 = t ^ 4 := fun t ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
      rw [h4, h4, h4]; nlinarith [sq_nonneg ((a + b) ^ 2), sq_nonneg (a ^ 2 - b ^ 2)]
    have hterm_eq : ∀ j ∈ Finset.range n,
        ∫ ω, |W n j ω| ^ (2 + (2 : ℝ)) ∂P =
          (((n : ℝ) * ε n ^ 3) ^ 2)⁻¹ * ∫ ω, |g n (X 0 ω) - μs n| ^ 4 ∂P := fun j _ ↦ by
      have h_id := (hg_id n j).comp (u := fun y : ℝ ↦ |y - μs n| ^ 4) (by fun_prop)
      have hrew : (fun ω ↦ |W n j ω| ^ (2 + (2 : ℝ))) =
          fun ω ↦ (((n : ℝ) * ε n ^ 3) ^ 2)⁻¹ * ((fun y : ℝ ↦ |y - μs n| ^ 4) ∘
            (fun ω' ↦ g n (X j ω'))) ω := by
        ext ω; dsimp only [W, Function.comp_apply]
        rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, abs_mul, mul_pow,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
      rw [hrew, integral_const_mul, h_id.integral_eq]; rfl
    have hg_sub4_le : ∫ ω, |g n (X 0 ω) - μs n| ^ 4 ∂P ≤
        8 * (M₁ ^ 4 * ε n ^ 5 + M₁ ^ 4 * ε n ^ 8) := by
      have hi1 : Integrable (fun ω ↦ |g n (X 0 ω) - μs n| ^ 4) P := by
        have h1 := hW_int4 n 0 hn
        have hs_pos : 0 < ((√((n : ℝ) * ε n ^ 3))⁻¹) ^ 4 := by positivity
        have hrew : (fun ω ↦ |g n (X 0 ω) - μs n| ^ 4) =
            fun ω ↦ (((√((n : ℝ) * ε n ^ 3))⁻¹) ^ 4)⁻¹ * |W n 0 ω| ^ (2 + (2 : ℝ)) := by
          ext ω; dsimp only [W]
          rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, abs_mul, mul_pow,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            inv_mul_cancel_left₀ hs_pos.ne']
        rw [hrew]; exact h1.const_mul _
      have hi2 : Integrable (fun ω ↦ |g n (X 0 ω)| ^ 4) P := by
        have hrew : (fun ω ↦ |g n (X 0 ω)| ^ 4) =
            fun ω ↦ (Metric.ball x (ε n)).indicator (fun y ↦ |f y - f x| ^ 4) (X 0 ω) := by
          ext ω; dsimp only [g]; by_cases h : X 0 ω ∈ Metric.ball x (ε n) <;> simp [h]
        rw [hrew]
        exact integrable_comp_uniform_of_continuousOn_indicator (hX_law 0)
          Metric.isOpen_ball.measurableSet ((hf_cont.sub continuousOn_const).abs.pow 4)
      calc ∫ ω, |g n (X 0 ω) - μs n| ^ 4 ∂P
          ≤ ∫ ω, 8 * (|g n (X 0 ω)| ^ 4 + |μs n| ^ 4) ∂P :=
            integral_mono hi1 ((hi2.add (integrable_const _)).const_mul 8)
              fun ω ↦ h4_le (g n (X 0 ω)) (μs n)
        _ = 8 * ((∫ ω, |g n (X 0 ω)| ^ 4 ∂P) + |μs n| ^ 4) := by
            rw [integral_const_mul, integral_add hi2 (integrable_const _), integral_const,
              probReal_univ, one_smul]
        _ ≤ 8 * (M₁ ^ 4 * ε n ^ 5 + M₁ ^ 4 * ε n ^ 8) := by linarith
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (n : ℝ) * ((((n : ℝ) * ε n ^ 3) ^ 2)⁻¹ * ∫ ω, |g n (X 0 ω) - μs n| ^ 4 ∂P)
        ≤ (n : ℝ) * ((((n : ℝ) * ε n ^ 3) ^ 2)⁻¹ *
            (8 * (M₁ ^ 4 * ε n ^ 5 + M₁ ^ 4 * ε n ^ 8))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_sub4_le (by positivity))
            hn_pos.le
      _ = 8 * M₁ ^ 4 * (((n : ℝ) * ε n ^ 3)⁻¹ * (ε n ^ 2 + ε n ^ 5)) := by
          field_simp [hn_pos.ne', hεn.ne']
  have hW_indep : ∀ n, iIndepFun ((Finset.range n).restrict (W n)) P := fun n ↦ by
    let φ : ℝ → ℝ := fun y ↦ (√((n : ℝ) * ε n ^ 3))⁻¹ * (g n y - μs n)
    have hφ_aem : AEMeasurable φ uniformIccMeasure :=
      ((hg_aem n).sub aemeasurable_const).const_mul _
    have hcomp : iIndepFun (W n) P :=
      hindep.comp₀ (fun _ ↦ φ) (fun j ↦ (hX_law j).aemeasurable)
        (fun j ↦ (hX_law j).map_eq ▸ hφ_aem)
    change iIndepFun (fun i : Finset.range n ↦ W n i.1) P
    exact hcomp.precomp Subtype.val_injective
  have hW_mean : ∀ n, ∀ j < n, ∫ ω, W n j ω ∂P = 0 := fun n j _ ↦ by
    dsimp only [W]
    rw [integral_const_mul, integral_sub (hg_int n j) (integrable_const _),
      (hg_id n j).integral_eq, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
  let v : ℝ≥0 := ⟨(1 / 3 : ℝ) * (f' x) ^ 2, by positivity⟩
  have hW_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, W n j ω ^ 2 ∂P)
      atTop (𝓝 (v : ℝ)) := by
    have hlim : Tendsto (fun n ↦
        (ε n)⁻¹ * Var[fun ω ↦ (ε n)⁻¹ * g n (X 0 ω); P]) atTop (𝓝 (v : ℝ)) :=
      (tendsto_inv_mul_variance_intervalApproxSummand hf_cont hf_deriv hf'_cont hf'_deriv
        hf''_cont (hX_law 0) hx).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hε_zero (Eventually.of_forall hε_pos))
    refine hlim.congr' ?_
    filter_upwards [hev_in] with n ⟨hn, _⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hεn : 0 < ε n := hε_pos n
    have hterm : ∀ j ∈ Finset.range n, ∫ ω, W n j ω ^ 2 ∂P =
        ((n : ℝ) * ε n ^ 3)⁻¹ * Var[fun ω ↦ g n (X 0 ω); P] := fun j _ ↦ by
      have h_id := (hg_id n j).comp (u := fun y : ℝ ↦ (y - μs n) ^ 2) (by fun_prop)
      have hrew : (fun ω ↦ W n j ω ^ 2) =
          fun ω ↦ ((n : ℝ) * ε n ^ 3)⁻¹ *
            ((fun y : ℝ ↦ (y - μs n) ^ 2) ∘ fun ω' ↦ g n (X j ω')) ω := by
        ext ω; dsimp only [W, Function.comp_apply]
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      rw [hrew, integral_const_mul, h_id.integral_eq,
        variance_eq_integral (hg_int n 0).aemeasurable]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      variance_const_mul]
    field_simp [hn_pos.ne', hεn.ne']
  have hZ_scaled : HasLaw (fun ω' ↦ (1 / √3) * |f' x| * Z ω') (gaussianReal 0 v) P' := by
    have h := gaussianReal_const_mul hZ ((1 / √3) * |f' x|)
    rw [mul_zero, mul_one] at h
    have hv_eq : NNReal.mk (((1 / √3) * |f' x|) ^ 2) (sq_nonneg _) = v := by
      apply Subtype.ext
      change ((1 / √3) * |f' x|) ^ 2 = (1 / 3 : ℝ) * (f' x) ^ 2
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num), sq_abs]
    exact hv_eq ▸ h
  have hclt := tendstoInDistribution_sum_of_lyapunov (δ := 2) (by norm_num) hW_meas hW_int4
    hW_lyap hW_indep hW_mean hW_var hZ_scaled
  have htarget_aem : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x)) P := fun n ↦ by
    have hsum_aem : AEMeasurable (fun ω ↦ ∑ j : Fin n, g n (X j ω)) P :=
      Finset.aemeasurable_fun_sum _ fun j _ ↦ (hg_int n j).aemeasurable
    exact (((hsum_aem.const_mul _).const_mul _).sub aemeasurable_const).const_mul _
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hclt htarget_aem fun η hη ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_in] with n ⟨hn, hx_in⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hεn : 0 < ε n := hε_pos n
  have hμ_eq : μs n = ε n * intervalAveragingLaplacian (ε n) f x := by
    dsimp only [μs, g]
    rw [integral_indicator_ball_comp_uniform (g := fun z ↦ f z - f x) (hX_law 0) hεn hx_in
      (hf_cont.sub continuousOn_const), intervalAveragingLaplacian_apply,
      intervalTruncBall_eq_ball_of_mem_Icc hx_in, Real.ball_eq_Ioo, Measure.real, Real.volume_Ioo,
      show (x + ε n) - (x - ε n) = 2 * ε n by ring, ENNReal.toReal_ofReal (by linarith),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
    field_simp [hεn.ne']
  have heq : ∀ ω : Ω,
      √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x) =
      ∑ j ∈ Finset.range n, W n j ω := fun ω ↦ by
    rw [intervalApproxRandomLap_apply]
    simp only [W, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_range, hμ_eq]
    have hrt_pos : 0 < √((n : ℝ) * ε n ^ 3) := Real.sqrt_pos.mpr (by positivity)
    have hsq : √((n : ℝ) * ε n ^ 3) ^ 2 = (n : ℝ) * ε n ^ 3 := Real.sq_sqrt (by positivity)
    field_simp [hn_pos.ne', hεn.ne', hrt_pos.ne']
    simp only [g]; rw [hsq]
  have hempty : {ω : Ω | η ≤ dist (√((n : ℝ) * ε n ^ 3) *
      ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
        (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))
      (∑ j ∈ Finset.range n, W n j ω)} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    rw [heq ω, dist_self]; exact hη
  rw [hempty, measureReal_empty]

/-- **Theorem `\label{thm:randomlaponinterval}` (Part 2b, centered at `(1 / 6) f''(x)` under
undersmoothing)**: if `f''` is `α`-Hölder on `[-1, 1]` (`α > 0`), `x ∈ (-1, 1)`, `ε(n) → 0⁺`,
`n ε(n)³ → ∞`, and `n ε(n)^(3 + 2α) → 0`, then
`√(n ε(n)³) (ε(n)⁻² L_{ε(n),n}(ω) f(x) - (1 / 6) f''(x)) → (1 / √3) |f'(x)| Z` in distribution. -/
theorem tendstoInDistribution_intervalApproxRandomLap_sub_secondDeriv {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    {f f' f'' : ℝ → ℝ} {C α : ℝ} {ε : ℕ → ℝ} {x : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hC : 0 ≤ C) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C * |y - z| ^ α)
    (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hε_pos : ∀ n, 0 < ε n) (hε_zero : Tendsto ε atTop (𝓝 0))
    (hnε3 : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ 3) atTop atTop)
    (hunder : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε n ^ (3 + 2 * α)) atTop (𝓝 0))
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (1 / 6 : ℝ) * f'' x))
      atTop
      (fun ω' ↦ (1 / √3) * |f' x| * Z ω')
      (fun _ ↦ P) P' := by
  have hf''_cont := continuousOn_of_holder_Icc hC hα hhold
  have hbase := tendstoInDistribution_intervalApproxRandomLap_sub_averaging hf_cont hf_deriv
    hf'_cont hf'_deriv hf''_cont hx hε_pos hε_zero hnε3 hindep hX_law hZ
  have htarget_aem : ∀ n : ℕ, AEMeasurable
      (fun ω ↦ √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (1 / 6 : ℝ) * f'' x)) P := fun n ↦ by
    have hsum_aem : AEMeasurable (fun ω ↦ ∑ j : Fin n,
        (Metric.ball x (ε n)).indicator (fun z ↦ f z - f x) (X j ω)) P :=
      Finset.aemeasurable_fun_sum _ fun j _ ↦
        (integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
          Metric.isOpen_ball.measurableSet (hf_cont.sub continuousOn_const)).aemeasurable
    exact (((hsum_aem.const_mul _).const_mul _).sub aemeasurable_const).const_mul _
  have hbias_zero : Tendsto (fun n : ℕ ↦ √((n : ℝ) * ε n ^ 3) *
      |(ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x - (1 / 6 : ℝ) * f'' x|)
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (C / 2) * √((n : ℝ) * ε n ^ (3 + 2 * α))) atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0 |>.comp hunder).const_mul (C / 2)
    refine squeeze_zero'
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) ?_ hdom
    have hε_lt : ∀ᶠ n : ℕ in atTop, ε n < min (x + 1) (1 - x) :=
      hε_zero.eventually (Iio_mem_nhds (lt_min (by linarith [hx.1]) (by linarith [hx.2])))
    filter_upwards [hε_lt] with n hlt
    have hx_in : x ∈ Icc (-1 + ε n) (1 - ε n) :=
      ⟨by linarith [hlt.trans_le (min_le_left _ _)],
       by linarith [hlt.trans_le (min_le_right _ _)]⟩
    have hbd := abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_holder_interior hf_cont hf_deriv
      hf'_cont hf'_deriv hC hα hhold (hε_pos n) hx_in
    have hpow : √((n : ℝ) * ε n ^ 3) * ε n ^ α = √((n : ℝ) * ε n ^ (3 + 2 * α)) := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg (hε_pos n).le α),
        ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hε_pos n).le 3)), mul_assoc,
        show (ε n ^ α) ^ 2 = ε n ^ (2 * α) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (hε_pos n).le]; congr 1; ring,
        ← Real.rpow_natCast (ε n) 3, ← Real.rpow_add (hε_pos n)]; norm_num
    calc √((n : ℝ) * ε n ^ 3) *
          |(ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x - (1 / 6 : ℝ) * f'' x|
        ≤ √((n : ℝ) * ε n ^ 3) * ((C / 2) * ε n ^ α) :=
          mul_le_mul_of_nonneg_left hbd (Real.sqrt_nonneg _)
      _ = (C / 2) * (√((n : ℝ) * ε n ^ 3) * ε n ^ α) := by ring
      _ = (C / 2) * √((n : ℝ) * ε n ^ (3 + 2 * α)) := by rw [hpow]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hbase htarget_aem fun η hη ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hbias_zero.eventually (Iio_mem_nhds hη)] with n hlt
  have hempty : {ω : Ω | η ≤ dist
      (√((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (1 / 6 : ℝ) * f'' x))
      (√((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x))} = ∅ := by
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    rw [Real.dist_eq, show √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (1 / 6 : ℝ) * f'' x) -
        √((n : ℝ) * ε n ^ 3) *
        ((ε n ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) (ε n) f x ω -
          (ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x) =
        √((n : ℝ) * ε n ^ 3) *
          ((ε n ^ 2)⁻¹ * intervalAveragingLaplacian (ε n) f x - (1 / 6 : ℝ) * f'' x) by ring,
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hlt
  rw [hempty, measureReal_empty]

/-- Scaling identities for the optimal bandwidth `ε = n ^ (-(1 / (3 + 2 * α)))`. -/
lemma rpow_optimal_eps_identities {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    let ε : ℝ := (n : ℝ) ^ (-(1 / (3 + 2 * α)))
    0 < ε ∧ ε ^ α = (n : ℝ) ^ (-(α / (3 + 2 * α))) ∧
      (√((n : ℝ) * ε ^ 3))⁻¹ = (n : ℝ) ^ (-(α / (3 + 2 * α))) := by
  intro ε
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : (0 : ℝ) < 3 + 2 * α := by linarith
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hn_pos _
  refine ⟨hε_pos, ?_, ?_⟩
  · dsimp only [ε]; rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
  · dsimp only [ε]
    have hexp_ne : (1 : ℝ) + -(1 / (3 + 2 * α)) * (3 : ℕ) ≠ 0 := by
      push_cast
      rw [show (1 : ℝ) + -(1 / (3 + 2 * α)) * 3 = (2 * α) / (3 + 2 * α) by
        field_simp [hden.ne']; ring]
      positivity
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) 3, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_one_add' hn_pos.le hexp_ne,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, ← Real.rpow_neg hn_pos.le]
    congr 1; push_cast; field_simp [hden.ne']; ring

/-- **Theorem `\label{thm:randomlaponinterval}` (Part 3, optimal `L¹` rate, L700–705)**: for every
interior `x ∈ (-1, 1)` and `α`-Hölder `f''` (`α > 0`), taking `ε(n) = n^(-1/(3 + 2α))` yields a
constant `C > 0` such that for all `n ≥ 1`,
`E[|ε(n)⁻² L_{ε(n),n}(ω) f(x) - (1 / 6) f''(x)|] ≤ C n^(-α / (3 + 2α))`. -/
theorem exists_L1_rate_intervalApproxRandomLap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {f f' f'' : ℝ → ℝ} {C_h α : ℝ} {x : ℝ}
    (hf_cont : ContinuousOn f (Icc (-1) 1))
    (hf_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Icc (-1) 1))
    (hf'_deriv : ∀ t ∈ Ioo (-1) 1, HasDerivAt f' (f'' t) t)
    (hC_h : 0 ≤ C_h) (hα : 0 < α)
    (hhold : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, |f'' y - f'' z| ≤ C_h * |y - z| ^ α)
    (hx : x ∈ Ioo (-1 : ℝ) 1)
    (hindep : iIndepFun X P) (hX_law : ∀ j : ℕ, HasLaw (X j) uniformIccMeasure P) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      let ε : ℝ := (n : ℝ) ^ (-(1 / (3 + 2 * α)))
      ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
          (1 / 6 : ℝ) * f'' x| ∂P ≤ C * (n : ℝ) ^ (-(α / (3 + 2 * α))) := by
  obtain ⟨y₁, _, hy₁⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hf'_cont.abs
  let M₁ : ℝ := |f' y₁|
  have hM₁ : ∀ t ∈ Icc (-1 : ℝ) 1, |f' t| ≤ M₁ := fun t ht ↦ hy₁ ht
  have hM₁_nn : 0 ≤ M₁ := abs_nonneg _
  have hε_lim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / (3 + 2 * α)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / (3 + 2 * α))).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hε_lim.eventually
    (Iio_mem_nhds (lt_min (show (0 : ℝ) < x + 1 by linarith [hx.1])
      (show (0 : ℝ) < 1 - x by linarith [hx.2]))))
  let C_asym : ℝ := M₁ / √3 + C_h / 2 + 1
  let a : ℕ → ℝ := fun k ↦
    let εk : ℝ := (k : ℝ) ^ (-(1 / (3 + 2 * α)))
    (∫ ω, |(εk ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin k ↦ X j) εk f x ω -
      (1 / 6 : ℝ) * f'' x| ∂P) / (k : ℝ) ^ (-(α / (3 + 2 * α)))
  let C : ℝ := max C_asym (∑ k ∈ Finset.Ico 1 N₀, a k)
  refine ⟨C, lt_of_lt_of_le (by positivity : (0 : ℝ) < C_asym) (le_max_left _ _), fun n hn ↦ ?_⟩
  intro ε
  obtain ⟨hε_pos, hε_pow, hε_rt⟩ := rpow_optimal_eps_identities hα hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < (n : ℝ) ^ (-(α / (3 + 2 * α))) := Real.rpow_pos_of_pos hn_pos _
  by_cases hn_ge : N₀ ≤ n
  · have hlt := hN₀ n hn_ge
    have hx_in : x ∈ Icc (-1 + ε) (1 - ε) :=
      ⟨by linarith [hlt.trans_le (min_le_left _ _)],
       by linarith [hlt.trans_le (min_le_right _ _)]⟩
    have hL_int : Integrable (fun ω ↦
        (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
          (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x) P := by
      have h1 : Integrable (fun ω ↦ ∑ j : Fin n,
          (Metric.ball x ε).indicator (fun z ↦ f z - f x) (X j ω)) P :=
        integrable_finsetSum _ fun j _ ↦
          integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
            Metric.isOpen_ball.measurableSet (hf_cont.sub continuousOn_const)
      exact ((h1.const_mul _).const_mul _).sub (integrable_const _)
    have hL_sq_int : Integrable (fun ω ↦
        ((ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
          (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x) ^ 2) P := by
      have h1 : MemLp (fun ω ↦
          (ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
            (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x) 2 P := by
        have hsum : MemLp (fun ω ↦ ∑ j : Fin n,
            (Metric.ball x ε).indicator (fun z ↦ f z - f x) (X j ω)) 2 P :=
          memLp_finsetSum _ fun j _ ↦ (hX_law j).memLp_comp
            (MemLp.indicator (Metric.isOpen_ball (x := x) (ε := ε)).measurableSet.nullMeasurableSet
              (memLp_two_of_continuousOn_uniform (hf_cont.sub continuousOn_const)))
        exact ((hsum.const_mul _).const_mul _).sub (memLp_const _)
      exact h1.integrable_sq
    have hvar_bd : ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
        (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x| ∂P ≤
        (M₁ / √3) * (√((n : ℝ) * ε ^ 3))⁻¹ := by
      refine (integral_abs_le_sqrt_integral_sq hL_int hL_sq_int).trans ?_
      rw [integral_sq_inv_sq_mul_intervalApproxRandomLap_sub_eq hn hε_pos hx_in hf_cont
        hindep hX_law]
      have hv := variance_intervalApproxSummand_le hf_cont hf_deriv hf'_cont hM₁ (hX_law 0)
        hε_pos hx_in
      calc √(((n : ℝ) * ε ^ 4)⁻¹ *
            Var[fun ω ↦ ε⁻¹ * (Metric.ball x ε).indicator (fun y ↦ f y - f x) (X 0 ω); P])
          ≤ √(((n : ℝ) * ε ^ 4)⁻¹ * ((1 / 3 : ℝ) * M₁ ^ 2 * ε)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (by positivity))
        _ = √((M₁ ^ 2 / 3) * ((n : ℝ) * ε ^ 3)⁻¹) := by
            congr 1; field_simp [hn_pos.ne', hε_pos.ne']
        _ = (M₁ / √3) * (√((n : ℝ) * ε ^ 3))⁻¹ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg M₁),
              Real.sqrt_sq hM₁_nn, Real.sqrt_inv]
    have hbias_bd := abs_inv_sq_mul_intervalAveragingLaplacian_sub_le_holder_interior hf_cont
      hf_deriv hf'_cont hf'_deriv hC_h hα hhold hε_pos hx_in
    have htri : ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
        (1 / 6 : ℝ) * f'' x| ∂P ≤
        (∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
          (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x| ∂P) +
        |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x| := by
      have htot_int : Integrable (fun ω ↦
          |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
            (1 / 6 : ℝ) * f'' x|) P := by
        have hsum : Integrable (fun ω ↦ ∑ j : Fin n,
            (Metric.ball x ε).indicator (fun z ↦ f z - f x) (X j ω)) P :=
          integrable_finsetSum _ fun j _ ↦
            integrable_comp_uniform_of_continuousOn_indicator (hX_law j)
              Metric.isOpen_ball.measurableSet (hf_cont.sub continuousOn_const)
        exact (((hsum.const_mul _).const_mul _).sub (integrable_const _)).abs
      calc ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
              (1 / 6 : ℝ) * f'' x| ∂P
          ≤ ∫ ω, (|(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
              (ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x| +
              |(ε ^ 2)⁻¹ * intervalAveragingLaplacian ε f x - (1 / 6 : ℝ) * f'' x|) ∂P :=
            integral_mono htot_int (hL_int.abs.add (integrable_const _))
              fun ω ↦ abs_sub_le _ _ _
        _ = _ := by
            rw [integral_add hL_int.abs (integrable_const _), integral_const, probReal_univ,
              one_smul]
    calc ∫ ω, |(ε ^ 2)⁻¹ * intervalApproxRandomLap (fun j : Fin n ↦ X j) ε f x ω -
            (1 / 6 : ℝ) * f'' x| ∂P
        ≤ (M₁ / √3) * (√((n : ℝ) * ε ^ 3))⁻¹ + (C_h / 2) * ε ^ α :=
          htri.trans (add_le_add hvar_bd hbias_bd)
      _ = (M₁ / √3 + C_h / 2) * (n : ℝ) ^ (-(α / (3 + 2 * α))) := by
          rw [hε_rt, hε_pow]; ring
      _ ≤ C * (n : ℝ) ^ (-(α / (3 + 2 * α))) :=
          mul_le_mul_of_nonneg_right
            ((show M₁ / √3 + C_h / 2 ≤ C_asym by dsimp only [C_asym]; linarith).trans
              (le_max_left _ _)) hr_pos.le
  · have hn_mem : n ∈ Finset.Ico 1 N₀ := Finset.mem_Ico.mpr ⟨hn, not_le.mp hn_ge⟩
    have ha_nn : ∀ k ∈ Finset.Ico 1 N₀, 0 ≤ a k := fun k hk ↦
      div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    have ha_le : a n ≤ C :=
      (Finset.single_le_sum ha_nn hn_mem).trans (le_max_right _ _)
    exact (div_le_iff₀ hr_pos).mp ha_le

end RandomLaplacianIntervalTheorem

end Papers.arxiv_2406_19510

end

