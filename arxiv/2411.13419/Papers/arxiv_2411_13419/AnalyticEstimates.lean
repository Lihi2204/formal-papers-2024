module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Forest fire model on $\\mathbb{Z}_+$ with delays", arXiv:2411.13419v2,
   https://arxiv.org/abs/2411.13419v2, DOI: https://doi.org/10.1017/jpr.2025.10040. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BorelCantelli.Conditional
public import Papers.arxiv_2411_13419.ProbabilisticLemmas

import Mathlib.Analysis.PSeries
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Analytic, Harmonic, and Conditional Borel–Cantelli Estimates for Forest Fire Models

Reusable analytic, measure-theoretic, and adapted conditional Borel–Cantelli infrastructure for
one-dimensional forest fire processes on $\mathbb{Z}_+$ with burning durations and spreading
delays:

1. **Constant-delay first-fire infinite-spread integral and large-delay asymptotics**: two-sided
   explicit bounds on $\int_0^\infty \prod_{k=1}^\infty (1 - e^{-u - a k}) \, e^{-u} \, \mathrm{d}u$
   (`constDelayFirstInfProb`) for $a > 0$, a sharp $1 / (6 (e^a - 1)^2)$
   remainder estimate, and large-$a$ asymptotics.
2. **Harmonic window sums, Cesàro-logarithmic sums, and the inhomogeneous counterexample law**:
   logarithmic sandwich bounds for $\sum_{x \le i < n} 1/i$, infinite-product vanishing for
   subcritical logarithmic delay profiles ($c \le 1$), asymptotic logarithmic bounds for
   $m_x = (c + o(1))/x$ and $C_x = o(1/\sqrt{x})$, and the probability measures
   `inhomogCounterLaw` refuting the unamended almost-sure condition
   $\mathbb{P}(\lim_{x \to \infty} |\Delta_x|\sqrt{x} = 0) = 1$.
3. **Localized conditional Borel–Cantelli, linear conditional drift, and Section 4 tail series**:
   pathwise localized upper conditional Borel–Cantelli and Dubins–Freedman linear lower-drift
   estimates without probability-space enlargement, concave power-step increments, geometric
   logarithmic tail bounds, and stretched exponential-polynomial summability.

## Main declarations

* `constDelayFirstInfProb`, `constDelayFirstInfProb_def`,
  `constDelayFirstInfProb_zero`,
  `constDelayFirstInfProb_mem_Icc`,
  `constDelayFirstInfProb_mem_Ioo`,
  `integral_seqProdProb_max_zero_eq_constDelayFirstInfProb`,
  `integral_seqProdProb_eq_constDelayFirstInfProb`,
  `one_sub_one_div_two_mul_exp_sub_one_le_constDelayFirstInfProb`,
  `constDelayFirstInfProb_le_exp_sub_one_mul_one_sub_exp`,
  `abs_constDelayFirstInfProb_sub_le`,
  `tendsto_exp_sub_one_mul_constDelayFirstInfProb_sub`,
  `tendsto_constDelayFirstInfProb_sub`.
* `log_div_le_sum_Ico_one_div`,
  `sum_Ico_one_div_le_log_div_add_one`,
  `seqProdProb_one_sub_exp_neg_eq_zero_of_le_add_mul_log`,
  `eventually_sum_range_le_mul_log_of_tendsto`,
  `eventually_mul_log_le_sum_range_of_tendsto`,
  `eventually_sum_range_sq_le_mul_log_of_tendsto_mul_sqrt`.
* `inhomogCounterLaw`, `inhomogCounterLaw_def`,
  `inhomogCounterLaw_zero`, `inhomogCounterLaw_one`,
  `inhomogCounterLaw_of_le_one`,
  `inhomogCounterLaw_of_two_le`,
  `instIsProbabilityMeasureInhomogCounterLaw`,
  `ae_nonneg_inhomogCounterLaw`,
  `integrable_id_inhomogCounterLaw`,
  `integral_id_inhomogCounterLaw_of_two_le`,
  `integral_id_inhomogCounterLaw_pos`,
  `tendsto_mul_integral_id_inhomogCounterLaw`,
  `inhomogCounterLaw_ne_zero_of_two_le`,
  `tsum_inhomogCounterLaw_ne_zero_ne_top`,
  `ae_eventually_eq_zero_of_hasLaw_inhomogCounterLaw`,
  `ae_tendsto_abs_mul_sqrt_zero_of_hasLaw_inhomogCounterLaw`.
* `ae_eventually_notMem_of_condExp_indicator_le`,
  `ae_eventually_notMem_of_condEventProb_le`,
  `ae_eventually_mul_le_sum_indicator_of_le_condExp_indicator`,
  `ae_eventually_mul_le_of_le_condExp_indicator`,
  `ae_eventually_mul_le_sum_indicator_of_le_condEventProb`,
  `ae_eventually_mul_le_of_le_condEventProb`,
  `tendsto_rpow_add_rpow_sub_rpow_atTop`,
  `exists_le_rpow_add_rpow_sub_rpow`,
  `exists_pow_one_sub_exp_neg_floor_mul_log_le`,
  `summable_mul_exp_neg_rpow`,
  `summable_exp_neg_rpow`,
  `summable_mul_exp_neg_rpow_div_rpow`,
  `summable_log_mul_exp_neg_rpow_div_rpow`.

## Source correspondence

`revision1__1_.tex`:
* `\label{eq:bound}` (Proposition 3.3): `constDelayFirstInfProb`,
  `integral_seqProdProb_max_zero_eq_constDelayFirstInfProb`,
  `integral_seqProdProb_eq_constDelayFirstInfProb`,
  `one_sub_one_div_two_mul_exp_sub_one_le_constDelayFirstInfProb`,
  `constDelayFirstInfProb_le_exp_sub_one_mul_one_sub_exp`,
  `abs_constDelayFirstInfProb_sub_le`,
  `tendsto_exp_sub_one_mul_constDelayFirstInfProb_sub`,
  `tendsto_constDelayFirstInfProb_sub`.
* `\label{eqAn}`, `\label{eqFin}` (Section 3.2):
  `log_div_le_sum_Ico_one_div`,
  `sum_Ico_one_div_le_log_div_add_one`,
  `seqProdProb_one_sub_exp_neg_eq_zero_of_le_add_mul_log`,
  `eventually_sum_range_le_mul_log_of_tendsto`,
  `eventually_mul_log_le_sum_range_of_tendsto`,
  `eventually_sum_range_sq_le_mul_log_of_tendsto_mul_sqrt`,
  `inhomogCounterLaw`,
  `tendsto_mul_integral_id_inhomogCounterLaw`,
  `ae_eventually_eq_zero_of_hasLaw_inhomogCounterLaw`,
  `ae_tendsto_abs_mul_sqrt_zero_of_hasLaw_inhomogCounterLaw`.
* `\label{Lemma 3}`, `\label{lem_mlam}`, `\label{eqmi}`, `\label{eq:Ci}`, `\label{eq:B}`,
  `\label{eqcomplim}` (Section 4):
  `ae_eventually_notMem_of_condExp_indicator_le`,
  `ae_eventually_notMem_of_condEventProb_le`,
  `ae_eventually_mul_le_sum_indicator_of_le_condExp_indicator`,
  `ae_eventually_mul_le_of_le_condExp_indicator`,
  `ae_eventually_mul_le_sum_indicator_of_le_condEventProb`,
  `ae_eventually_mul_le_of_le_condEventProb`,
  `tendsto_rpow_add_rpow_sub_rpow_atTop`,
  `exists_le_rpow_add_rpow_sub_rpow`,
  `exists_pow_one_sub_exp_neg_floor_mul_log_le`,
  `summable_mul_exp_neg_rpow`,
  `summable_exp_neg_rpow`,
  `summable_mul_exp_neg_rpow_div_rpow`,
  `summable_log_mul_exp_neg_rpow_div_rpow`.

## Formalization note

In Section 3.2(d) of `revision1__1_.tex` (lines 380–385 and 418),
the proof invokes deterministic essential bounds $0 \le \Delta_x \le C_x$ a.s. with
$C_x \sqrt{x} \to 0$ inside Hoeffding's inequality, whereas the printed hypothesis only assumes
almost-sure decay $\mathbb{P}(\lim_{x \to \infty} |\Delta_x|\sqrt{x} = 0) = 1$. The probability
measures `inhomogCounterLaw` satisfy $\Delta_x \ge 0$ a.s.,
$\mathbb{E}\Delta_x = 2 / x$ for $x \ge 2$ ($c = 2 > 1$), and $\sum_x \mathbb{P}(\Delta_x \ne 0) <
\infty$, so $\Delta_x = 0$ eventually a.s. (hence $|\Delta_x|\sqrt{x} \to 0$ a.s.) even though
every fire eventually experiences zero delays and no infinite fire can occur; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_13419

open Filter Finset MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Constant-Delay First-Fire Infinite-Spread Integral & Large-`a` Asymptotic -/

section ConstDelayFirstInfProb

/-- Expected infinite-spread probability
`∫ u, seqProdProb (fun k ↦ 1 - exp (-u - a * (k + 1))) ∂(expMeasure 1)` of the first origin fire
in the instant-burning constant-delay model with spreading delay `a`. -/
noncomputable def constDelayFirstInfProb (a : ℝ) : ℝ :=
  ∫ u, seqProdProb (fun k ↦ 1 - Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) ∂(expMeasure 1)

/-- Definitional expansion of `constDelayFirstInfProb`. -/
theorem constDelayFirstInfProb_def (a : ℝ) :
    constDelayFirstInfProb a =
      ∫ u, seqProdProb (fun k ↦ 1 - Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) ∂(expMeasure 1) := by
  rfl

private noncomputable def clampedConstDelayProd (a u : ℝ) : ℝ :=
  seqProdProb (fun k ↦ 1 - Real.exp (-max 0 u - a * ((k + 1 : ℕ) : ℝ)))

private lemma clampedConstDelayFactor_mem_Icc {a : ℝ} (ha : 0 ≤ a) (k : ℕ) (u : ℝ) :
    1 - Real.exp (-max 0 u - a * ((k + 1 : ℕ) : ℝ)) ∈ Set.Icc 0 1 := by
  have h_nonpos : -max 0 u - a * ((k + 1 : ℕ) : ℝ) ≤ 0 := by
    linarith [le_max_left 0 u, mul_nonneg ha (Nat.cast_nonneg (k + 1))]
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr h_nonpos), sub_le_self 1 (Real.exp_nonneg _)⟩

private lemma measurable_clampedConstDelayProd {a : ℝ} (ha : 0 ≤ a) :
    Measurable (clampedConstDelayProd a) :=
  measurable_seqProdProb
    (fun _ ↦ measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_const.max measurable_id).neg.sub measurable_const)))
    (clampedConstDelayFactor_mem_Icc ha)

private lemma clampedConstDelayProd_mem_Icc {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    clampedConstDelayProd a u ∈ Set.Icc 0 1 :=
  ⟨seqProdProb_nonneg fun k ↦ (clampedConstDelayFactor_mem_Icc ha k u).1,
    seqProdProb_le_one fun k ↦ (clampedConstDelayFactor_mem_Icc ha k u).1⟩

private lemma integrable_clampedConstDelayProd {a : ℝ} (ha : 0 ≤ a) :
    Integrable (clampedConstDelayProd a) (expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact Integrable.of_bound (measurable_clampedConstDelayProd ha).aestronglyMeasurable 1
    (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (clampedConstDelayProd_mem_Icc ha u).1]
      exact (clampedConstDelayProd_mem_Icc ha u).2)

private lemma clampedConstDelayProd_ae_eq (a : ℝ) :
    clampedConstDelayProd a =ᵐ[expMeasure 1]
      fun u ↦ seqProdProb (fun k ↦ 1 - Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) := by
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
  dsimp only [clampedConstDelayProd]
  simp_rw [max_eq_right hu.le]

private lemma integrable_constDelayProd {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun u ↦ seqProdProb (fun k ↦ 1 - Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))))
      (expMeasure 1) :=
  (integrable_clampedConstDelayProd ha).congr (clampedConstDelayProd_ae_eq a)

/-- At zero spreading delay `a = 0`, the expected infinite-spread probability vanishes. -/
@[simp, grind =]
theorem constDelayFirstInfProb_zero : constDelayFirstInfProb 0 = 0 := by
  rw [constDelayFirstInfProb_def]
  have hae : (fun u ↦ seqProdProb
      (fun k ↦ 1 - Real.exp (-u - 0 * ((k + 1 : ℕ) : ℝ)))) =ᵐ[expMeasure 1]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
    simp only [zero_mul, sub_zero]
    refine seqProdProb_eq_zero_of_not_summable
      (fun _ ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩) fun hsum ↦ ?_
    have h0 := hsum.tendsto_atTop_zero
    rw [tendsto_const_nhds_iff] at h0
    exact (Real.exp_pos (-u)).ne' h0
  exact (integral_congr_ae hae).trans (by simp)

/-- For every nonnegative delay `0 ≤ a`, `constDelayFirstInfProb a` lies in `[0, 1]`. -/
theorem constDelayFirstInfProb_mem_Icc {a : ℝ} (ha : 0 ≤ a) :
    constDelayFirstInfProb a ∈ Set.Icc 0 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [constDelayFirstInfProb_def, ← integral_congr_ae (clampedConstDelayProd_ae_eq a)]
  refine ⟨integral_nonneg fun u ↦ (clampedConstDelayProd_mem_Icc ha u).1, ?_⟩
  exact (integral_mono (integrable_clampedConstDelayProd ha) (integrable_const 1)
    fun u ↦ (clampedConstDelayProd_mem_Icc ha u).2).trans_eq (by simp)

/-- Law-invariance bridge (clamped form): for any unit-rate exponential random variable
`HasLaw X (expMeasure 1) P` and `0 ≤ a`, the expectation of
`seqProdProb (fun k ↦ 1 - exp (-max 0 (X ω) - a * (k + 1)))` equals `constDelayFirstInfProb a`. -/
theorem integral_seqProdProb_max_zero_eq_constDelayFirstInfProb {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ ω, seqProdProb (fun k ↦ 1 - Real.exp (-max 0 (X ω) - a * ((k + 1 : ℕ) : ℝ))) ∂P =
      constDelayFirstInfProb a := by
  change ∫ ω, clampedConstDelayProd a (X ω) ∂P = constDelayFirstInfProb a
  rw [← integral_map hX.aemeasurable (measurable_clampedConstDelayProd ha).aestronglyMeasurable,
    hX.map_eq, constDelayFirstInfProb_def]
  exact integral_congr_ae (clampedConstDelayProd_ae_eq a)

/-- Law-invariance bridge (unclamped form): for any unit-rate exponential random variable
`HasLaw X (expMeasure 1) P` and `0 ≤ a`, the expectation of
`seqProdProb (fun k ↦ 1 - exp (-X ω - a * (k + 1)))` equals `constDelayFirstInfProb a`. -/
theorem integral_seqProdProb_eq_constDelayFirstInfProb {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (expMeasure 1) P)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ ω, seqProdProb (fun k ↦ 1 - Real.exp (-X ω - a * ((k + 1 : ℕ) : ℝ))) ∂P =
      constDelayFirstInfProb a := by
  rw [← integral_seqProdProb_max_zero_eq_constDelayFirstInfProb hX ha]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX] with ω hω
  simp_rw [max_eq_right hω.le]

private lemma summable_exp_neg_add_mul {a : ℝ} (ha : 0 < a) (u : ℝ) :
    Summable (fun k : ℕ ↦ Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) := by
  have hfun : (fun k : ℕ ↦ Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) =
      fun k : ℕ ↦ Real.exp (-u - a) * (Real.exp (-a)) ^ k := by
    ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hfun]
  exact (summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _

private lemma tsum_exp_neg_add_mul {a : ℝ} (ha : 0 < a) (u : ℝ) :
    (∑' k : ℕ, Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) = Real.exp (-u) / (Real.exp a - 1) := by
  have hfun : (fun k : ℕ ↦ Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) =
      fun k : ℕ ↦ Real.exp (-u - a) * (Real.exp (-a)) ^ k := by
    ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hr_lt : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r_ne : 1 - Real.exp (-a) ≠ 0 := (sub_pos.mpr hr_lt).ne'
  rw [hfun, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt]
  have hnum : Real.exp (-u - a) * Real.exp a = Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden : (1 - Real.exp (-a)) * Real.exp a = Real.exp a - 1 := by
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc Real.exp (-u - a) * (1 - Real.exp (-a))⁻¹
      = (Real.exp (-u - a) * Real.exp a) / ((1 - Real.exp (-a)) * Real.exp a) := by
          have hexp_ne : Real.exp a ≠ 0 := (Real.exp_pos a).ne'
          field_simp [h1r_ne, hexp_ne]
    _ = Real.exp (-u) / (Real.exp a - 1) := by rw [hnum, hden]

private lemma integral_exp_neg_expMeasure_one :
    ∫ u, Real.exp (-u) ∂(expMeasure 1) = 1 / 2 := by
  have h := TauCeti.Probability.mgf_id_expMeasure (r := 1) (t := -1) one_pos (by norm_num)
  rw [mgf] at h; norm_num at h; exact h

/-- **Weierstrass lower bound for the first-fire infinite-spread probability**: for all `a > 0`,
`1 - 1 / (2 * (exp a - 1)) ≤ constDelayFirstInfProb a`. -/
theorem one_sub_one_div_two_mul_exp_sub_one_le_constDelayFirstInfProb {a : ℝ} (ha : 0 < a) :
    1 - 1 / (2 * (Real.exp a - 1)) ≤ constDelayFirstInfProb a := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hμ_pos : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hint_exp : Integrable (fun u ↦ Real.exp (-u)) (expMeasure 1) := by
    simpa using (TauCeti.Probability.integrable_exp_mul_expMeasure_iff (r := 1) (t := -1)
      one_pos).mpr (by norm_num)
  have hint_lhs : Integrable (fun u ↦ 1 - Real.exp (-u) / (Real.exp a - 1)) (expMeasure 1) :=
    (integrable_const 1).sub (hint_exp.div_const _)
  have hae_le : (fun u ↦ 1 - Real.exp (-u) / (Real.exp a - 1)) ≤ᵐ[expMeasure 1]
      fun u ↦ seqProdProb (fun k ↦ 1 - Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
    have hy_Icc : ∀ k : ℕ, Real.exp (-u - a * ((k + 1 : ℕ) : ℝ)) ∈ Set.Icc 0 1 := fun k ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (by linarith [mul_nonneg ha.le (Nat.cast_nonneg (k + 1))])⟩
    have hlow := one_sub_tsum_le_seqProdProb hy_Icc (summable_exp_neg_add_mul ha u)
    rwa [tsum_exp_neg_add_mul ha u] at hlow
  rw [constDelayFirstInfProb_def]
  calc 1 - 1 / (2 * (Real.exp a - 1))
      = (∫ _u, (1 : ℝ) ∂(expMeasure 1)) -
          (∫ u, Real.exp (-u) ∂(expMeasure 1)) / (Real.exp a - 1) := by
        rw [integral_const, probReal_univ, one_smul, integral_exp_neg_expMeasure_one]
        field_simp [hμ_pos.ne']
    _ = ∫ u, (1 - Real.exp (-u) / (Real.exp a - 1)) ∂(expMeasure 1) := by
        rw [← integral_div, ← integral_sub (integrable_const 1) (hint_exp.div_const _)]
    _ ≤ ∫ u, seqProdProb (fun k ↦ 1 - Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))) ∂(expMeasure 1) :=
        integral_mono_ae hint_lhs (integrable_constDelayProd ha.le) hae_le

/-- **Exponential upper bound for the first-fire infinite-spread probability**: for all `a > 0`,
`constDelayFirstInfProb a ≤ (exp a - 1) * (1 - exp (-1 / (exp a - 1)))`. -/
theorem constDelayFirstInfProb_le_exp_sub_one_mul_one_sub_exp {a : ℝ} (ha : 0 < a) :
    constDelayFirstInfProb a ≤ (Real.exp a - 1) * (1 - Real.exp (-1 / (Real.exp a - 1))) := by
  set μ : ℝ := Real.exp a - 1
  have hμ_pos : 0 < μ := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  let rhsFn : ℝ → ℝ := fun u ↦ Real.exp (-(Real.exp (-u) / μ))
  have hrhs_int : Integrable rhsFn (expMeasure 1) := by
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun u ↦ ?_)
    · exact (Real.continuous_exp.comp
        ((Real.continuous_exp.comp continuous_neg).div_const μ).neg).measurable.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Real.exp_nonneg _) hμ_pos.le))
  have hae_le : (fun u ↦ seqProdProb (fun k ↦ 1 - Real.exp (-u - a * ((k + 1 : ℕ) : ℝ))))
      ≤ᵐ[expMeasure 1] rhsFn := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with u hu
    have hy_Icc : ∀ k : ℕ, Real.exp (-u - a * ((k + 1 : ℕ) : ℝ)) ∈ Set.Icc 0 1 := fun k ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (by linarith [mul_nonneg ha.le (Nat.cast_nonneg (k + 1))])⟩
    have hup := seqProdProb_le_exp_neg_tsum hy_Icc (summable_exp_neg_add_mul ha u)
    rwa [tsum_exp_neg_add_mul ha u] at hup
  let G : ℝ → ℝ := fun u ↦ μ * Real.exp (-(Real.exp (-u) / μ))
  let G' : ℝ → ℝ := fun u ↦ Real.exp (-u) * Real.exp (-(Real.exp (-u) / μ))
  have hG_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt G (G' u) u := fun u _ ↦ by
    have hd := ((((hasDerivAt_id u).neg.exp).div_const μ).neg.exp).const_mul μ
    refine hd.congr_deriv ?_
    dsimp only [G', Pi.neg_apply, id_eq]; field_simp [hμ_ne]
  have hG'_nonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ G' u := fun u _ ↦
    mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  have hG_tendsto : Tendsto G atTop (𝓝 μ) := by
    have h1 : Tendsto (fun u : ℝ ↦ -(Real.exp (-u) / μ)) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).div_const μ).neg
    simpa using (Real.continuous_exp.tendsto 0).comp h1 |>.const_mul μ
  have h_ftc := integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv hG'_nonneg hG_tendsto
  have h_eval : ∫ u, rhsFn u ∂(expMeasure 1) = μ * (1 - Real.exp (-1 / μ)) := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos]
    have hcongr : ∫ x in Set.Ioi (0 : ℝ), (1 * Real.exp (-(1 * x))) • rhsFn x =
        ∫ x in Set.Ioi (0 : ℝ), G' x :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [rhsFn, G']
    rw [hcongr, h_ftc]; dsimp only [G]; rw [neg_zero, Real.exp_zero, neg_div]; ring
  rw [constDelayFirstInfProb_def]
  exact (integral_mono_ae (integrable_constDelayProd ha.le) hrhs_int hae_le).trans_eq h_eval

/-- For every strictly positive delay `0 < a`, `constDelayFirstInfProb a` lies strictly inside
`(0, 1)`. -/
theorem constDelayFirstInfProb_mem_Ioo {a : ℝ} (ha : 0 < a) :
    constDelayFirstInfProb a ∈ Set.Ioo 0 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ⟨?_, ?_⟩
  · rw [constDelayFirstInfProb_def, ← integral_congr_ae (clampedConstDelayProd_ae_eq a)]
    have hlow : ∀ u : ℝ, seqProdProb (fun k ↦ 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * a)) ≤
        clampedConstDelayProd a u := fun u ↦
      seqProdProb_mono
        (fun k ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) ha.le])))
        (fun k ↦ by
          have hexp := Real.exp_le_exp.mpr
            (by linarith [le_max_left 0 u] : -max 0 u - a * ((k + 1 : ℕ) : ℝ) ≤
              -((k + 1 : ℕ) : ℝ) * a)
          linarith)
    calc 0 < seqProdProb (fun k ↦ 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * a)) :=
          seqProdProb_one_sub_exp_neg_mul_pos ha
      _ = ∫ _u, seqProdProb (fun k ↦ 1 - Real.exp (-((k + 1 : ℕ) : ℝ) * a)) ∂(expMeasure 1) := by
          simp
      _ ≤ ∫ u, clampedConstDelayProd a u ∂(expMeasure 1) :=
          integral_mono (integrable_const _) (integrable_clampedConstDelayProd ha.le) hlow
  · set μ : ℝ := Real.exp a - 1
    have hμ_pos : 0 < μ := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
    have hlt : 1 - 1 / μ < Real.exp (-1 / μ) := by
      have h := Real.add_one_lt_exp (div_ne_zero (by norm_num : (-1 : ℝ) ≠ 0) hμ_pos.ne')
      have halg : -1 / μ + 1 = 1 - 1 / μ := by ring
      linarith
    have hmul : μ * (1 - Real.exp (-1 / μ)) < μ * (1 / μ) :=
      mul_lt_mul_of_pos_left (by linarith) hμ_pos
    rw [mul_one_div_cancel hμ_pos.ne'] at hmul
    exact (constDelayFirstInfProb_le_exp_sub_one_mul_one_sub_exp ha).trans_lt hmul

private lemma cubic_le_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  let p₂ : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2
  have hp₂ : ∀ x : ℝ, HasDerivAt p₂ (-1 + x) x := fun x ↦
    (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring)
  have hexp : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x := fun x ↦
    ((hasDerivAt_id x).neg.exp).congr_deriv (by simp)
  let f₂ : ℝ → ℝ := fun x ↦ p₂ x - Real.exp (-x)
  have hf₂_deriv : ∀ x : ℝ, HasDerivAt f₂ (Real.exp (-x) - (1 - x)) x := fun x ↦
    ((hp₂ x).sub (hexp x)).congr_deriv (by ring)
  have hf₂_mono : Monotone f₂ := monotone_of_hasDerivAt_nonneg hf₂_deriv fun x ↦ by
    change 0 ≤ Real.exp (-x) - (1 - x)
    linarith [Real.add_one_le_exp (-x)]
  let p₃ : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - x ^ 3 / 6
  have hp₃ : ∀ x : ℝ, HasDerivAt p₃ (-p₂ x) x := fun x ↦
    ((hp₂ x).sub ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by dsimp only [p₂]; ring)
  let f₃ : ℝ → ℝ := fun x ↦ Real.exp (-x) - p₃ x
  have hf₃_deriv : ∀ x : ℝ, HasDerivAt f₃ (f₂ x) x := fun x ↦
    ((hexp x).sub (hp₃ x)).congr_deriv (by dsimp only [f₂, p₂]; ring)
  have hf₃_mono : MonotoneOn f₃ (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf₃_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf₃_deriv x).hasDerivWithinAt) fun x hx ↦ by
        have h0 : f₂ 0 = 0 := by simp [f₂, p₂]
        exact h0 ▸ hf₂_mono (interior_subset hx)
  have h0 : f₃ 0 ≤ f₃ t := hf₃_mono self_mem_Ici ht ht
  have hf₃0 : f₃ 0 = 0 := by simp [f₃, p₃]
  rw [hf₃0] at h0
  dsimp only [f₃, p₃] at h0
  linarith

/-- **Quantitative large-`a` remainder bound**: for every `a > 0`,
`|constDelayFirstInfProb a - (1 - 1 / (2 * (exp a - 1)))| ≤ 1 / (6 * (exp a - 1) ^ 2)`. -/
theorem abs_constDelayFirstInfProb_sub_le {a : ℝ} (ha : 0 < a) :
    |constDelayFirstInfProb a - (1 - 1 / (2 * (Real.exp a - 1)))| ≤
      1 / (6 * (Real.exp a - 1) ^ 2) := by
  set μ : ℝ := Real.exp a - 1
  have hμ_pos : 0 < μ := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hμ_ne : μ ≠ 0 := hμ_pos.ne'
  have hlow := one_sub_one_div_two_mul_exp_sub_one_le_constDelayFirstInfProb ha
  have hup := constDelayFirstInfProb_le_exp_sub_one_mul_one_sub_exp ha
  set t : ℝ := 1 / μ
  have ht_pos : 0 < t := by positivity
  have hcub := cubic_le_exp_neg ht_pos.le
  rw [abs_of_nonneg (by linarith)]
  have ht_eq : -1 / μ = -t := by simp [t, neg_div]
  rw [ht_eq] at hup
  have h1 : 1 - Real.exp (-t) ≤ t - t ^ 2 / 2 + t ^ 3 / 6 := by linarith
  have h2 : μ * (1 - Real.exp (-t)) ≤ μ * (t - t ^ 2 / 2 + t ^ 3 / 6) :=
    mul_le_mul_of_nonneg_left h1 hμ_pos.le
  have h3 : μ * (t - t ^ 2 / 2 + t ^ 3 / 6) = 1 - 1 / (2 * μ) + 1 / (6 * μ ^ 2) := by
    dsimp only [t]; field_simp [hμ_ne]
  linarith

/-- **Refined large-`a` asymptotic**: as `a → ∞`,
`(exp a - 1) * (constDelayFirstInfProb a - (1 - 1 / (2 * (exp a - 1)))) → 0`. -/
theorem tendsto_exp_sub_one_mul_constDelayFirstInfProb_sub :
    Tendsto (fun a ↦ (Real.exp a - 1) *
      (constDelayFirstInfProb a - (1 - 1 / (2 * (Real.exp a - 1))))) atTop (𝓝 0) := by
  have h_inv : Tendsto (fun a : ℝ ↦ 1 / (6 * (Real.exp a - 1))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun a : ℝ ↦ 6 * (Real.exp a - 1)) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6)
        (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
    exact (tendsto_inv_atTop_zero.comp h2).congr fun a ↦ (one_div _).symm
  refine squeeze_zero_norm' ?_ h_inv
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hμ_pos : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hμ_pos]
  calc (Real.exp a - 1) * |constDelayFirstInfProb a - (1 - 1 / (2 * (Real.exp a - 1)))|
      ≤ (Real.exp a - 1) * (1 / (6 * (Real.exp a - 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_constDelayFirstInfProb_sub_le ha) hμ_pos.le
    _ = 1 / (6 * (Real.exp a - 1)) := by
        have hne : Real.exp a - 1 ≠ 0 := hμ_pos.ne'
        field_simp [hne]

/-- **Large-`a` asymptotic**: as `a → ∞`,
`constDelayFirstInfProb a - (1 - 1 / (2 * (exp a - 1))) → 0`. -/
theorem tendsto_constDelayFirstInfProb_sub :
    Tendsto (fun a ↦ constDelayFirstInfProb a - (1 - 1 / (2 * (Real.exp a - 1))))
      atTop (𝓝 0) := by
  have h_inv : Tendsto (fun a : ℝ ↦ (Real.exp a - 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.atTop_add tendsto_const_nhds)
  have h_prod := h_inv.mul tendsto_exp_sub_one_mul_constDelayFirstInfProb_sub
  rw [zero_mul] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hne : Real.exp a - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)).ne'
  field_simp [hne]

end ConstDelayFirstInfProb

/-! ### 2. Harmonic Window Bounds, Logarithmic Sums & Inhomogeneous Counterexample Law -/

section HarmonicAndLogSums

/-- **Harmonic window lower bound**: for integers `1 ≤ x ≤ n`,
`log (n / x) ≤ ∑ i ∈ Finset.Ico x n, (1 / i)`. -/
theorem log_div_le_sum_Ico_one_div {x n : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    Real.log ((n : ℝ) / (x : ℝ)) ≤ ∑ i ∈ Finset.Ico x n, (1 / (i : ℝ)) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  induction n, hxn using Nat.le_induction with
  | base =>
    rw [div_self hx_pos.ne', Real.log_one, Finset.Ico_self, Finset.sum_empty]
  | succ k hxk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < ((k + 1 : ℕ) : ℝ) / (k : ℝ))
      have halg : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        push_cast; field_simp [hk_pos.ne']; ring
      linarith
    have hsplit : Real.log (((k + 1 : ℕ) : ℝ) / (x : ℝ)) =
        Real.log ((k : ℝ) / (x : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp [hx_pos.ne', hk_pos.ne']
    rw [Finset.sum_Ico_succ_top hxk, hsplit]; linarith

/-- **Harmonic window upper bound**: for integers `1 ≤ x ≤ n`,
`∑ i ∈ Finset.Ico x n, (1 / i) ≤ log (n / x) + 1`. -/
theorem sum_Ico_one_div_le_log_div_add_one {x n : ℕ} (hx : 1 ≤ x) (hxn : x ≤ n) :
    ∑ i ∈ Finset.Ico x n, (1 / (i : ℝ)) ≤ Real.log ((n : ℝ) / (x : ℝ)) + 1 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases eq_or_lt_of_le hxn with rfl | hlt
  · rw [div_self hx_pos.ne', Real.log_one, Finset.Ico_self, Finset.sum_empty]; norm_num
  · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hx_le_one : 1 / (x : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hx) hx_pos.le
    have htail : ∑ i ∈ Finset.Ico (x + 1) n, (1 / (i : ℝ)) ≤
        Real.log ((n : ℝ) / (x : ℝ)) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt2
      · rw [Finset.Ico_self, Finset.sum_empty]
        exact Real.log_nonneg ((one_le_div hx_pos).mpr (by exact_mod_cast Nat.le_succ x))
      · have hshift : ∑ i ∈ Finset.Ico (x + 1) n, (1 / (i : ℝ)) =
            ∑ k ∈ Finset.Ico x (n - 1), (1 / ((k + 1 : ℕ) : ℝ)) := by
          have h1 := Finset.sum_Ico_add' (fun i : ℕ ↦ 1 / (i : ℝ)) x (n - 1) 1
          have hn_eq : n - 1 + 1 = n := by omega
          rw [hn_eq] at h1
          exact h1.symm
        rw [hshift]
        have hterm : ∀ k ∈ Finset.Ico x (n - 1),
            1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
          intro k hk
          have hk1 : 1 ≤ k := le_trans hx (Finset.mem_Ico.mp hk).1
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
          rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
          have halg : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hk1_pos.ne']; ring
          linarith
        have htel := Finset.sum_Ico_sub (fun k : ℕ ↦ Real.log (k : ℝ)) (by omega : x ≤ n - 1)
        have hlog_mono : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le n 1)
        have hsum_le := (Finset.sum_le_sum hterm).trans_eq htel
        rw [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' hx_pos.ne']
        linarith
    linarith

/-- **Subcritical logarithmic divergence criterion**: if `c ≤ 1`, `1 ≤ x`, and `S : ℕ → ℝ` is
nonnegative with `S m ≤ M + c * log ((x + 1 + m) / x)` for all `m`, then
`seqProdProb (fun m ↦ 1 - exp (-S m)) = 0`. -/
theorem seqProdProb_one_sub_exp_neg_eq_zero_of_le_add_mul_log {c : ℝ} {x : ℕ} {S : ℕ → ℝ}
    (hc : c ≤ 1) (hx : 1 ≤ x) (hS0 : ∀ m : ℕ, 0 ≤ S m)
    (hSM : ∃ M : ℝ, ∀ m : ℕ, S m ≤ M + c * Real.log (((x + 1 + m : ℕ) : ℝ) / (x : ℝ))) :
    seqProdProb (fun m ↦ 1 - Real.exp (-S m)) = 0 := by
  obtain ⟨M, hM⟩ := hSM
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  refine seqProdProb_eq_zero_of_not_summable
    (fun m ↦ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hS0 m))⟩) fun hsum ↦ ?_
  have hlow : ∀ m : ℕ,
      (Real.exp (-M) * (x : ℝ)) * (((m + (x + 1) : ℕ) : ℝ))⁻¹ ≤ Real.exp (-S m) := fun m ↦ by
    have hnum_pos : (0 : ℝ) < ((x + 1 + m : ℕ) : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (((x + 1 + m : ℕ) : ℝ) / (x : ℝ)) :=
      Real.log_nonneg ((one_le_div hx_pos).mpr (by exact_mod_cast (by omega : x ≤ x + 1 + m)))
    have hSm_le : S m ≤ M + Real.log (((x + 1 + m : ℕ) : ℝ) / (x : ℝ)) :=
      (hM m).trans (by nlinarith)
    have hexp_le : Real.exp (-M - Real.log (((x + 1 + m : ℕ) : ℝ) / (x : ℝ))) ≤
        Real.exp (-S m) := Real.exp_le_exp.mpr (by linarith)
    have hexp_eq : Real.exp (-M - Real.log (((x + 1 + m : ℕ) : ℝ) / (x : ℝ))) =
        (Real.exp (-M) * (x : ℝ)) * (((m + (x + 1) : ℕ) : ℝ))⁻¹ := by
      rw [sub_eq_add_neg, Real.exp_add,
        Real.exp_neg (Real.log (((x + 1 + m : ℕ) : ℝ) / (x : ℝ))),
        Real.exp_log (div_pos hnum_pos hx_pos), inv_div, Nat.add_comm (x + 1) m]
      ring
    rwa [← hexp_eq]
  have hconst_pos : 0 < Real.exp (-M) * (x : ℝ) := mul_pos (Real.exp_pos _) hx_pos
  have h_harm_sum : Summable (fun m : ℕ ↦
      (Real.exp (-M) * (x : ℝ)) * (((m + (x + 1) : ℕ) : ℝ))⁻¹) :=
    Summable.of_nonneg_of_le (fun m ↦ by positivity) hlow hsum
  have h_inv_shift : Summable (fun m : ℕ ↦ (((m + (x + 1) : ℕ) : ℝ))⁻¹) :=
    (h_harm_sum.mul_left (Real.exp (-M) * (x : ℝ))⁻¹).congr fun m ↦ by
      field_simp [hconst_pos.ne']
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff (x + 1)).mp h_inv_shift)

/-- **Asymptotic logarithmic sum upper bound**: if `x * m x → c` as `x → ∞` and `ε > 0`, then
eventually `∑ x ∈ Finset.range n, m x ≤ (c + ε) * log n`. -/
theorem eventually_sum_range_le_mul_log_of_tendsto {m : ℕ → ℝ} {c : ℝ}
    (hm : Tendsto (fun x : ℕ ↦ (x : ℝ) * m x) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∑ x ∈ Finset.range n, m x ≤ (c + ε) * Real.log (n : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hm.eventually (Iio_mem_nhds (by linarith : c < c + ε / 2)))
  set x₀ : ℕ := max N₀ 1
  have hx₀_ge : 1 ≤ x₀ := le_max_right N₀ 1
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le : ∀ x : ℕ, x₀ ≤ x → m x ≤ (c + ε / 2) * (1 / (x : ℝ)) := fun x hx ↦ by
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (x : ℝ) * m x < c + ε / 2 := hN₀ x (le_trans (le_max_left N₀ 1) hx)
    have h2 : m x < (c + ε / 2) / (x : ℝ) := (lt_div_iff₀ hx_pos).mpr (by linarith)
    linarith [show (c + ε / 2) / (x : ℝ) = (c + ε / 2) * (1 / (x : ℝ)) by ring]
  set K₀ : ℝ := (∑ x ∈ Finset.range x₀, m x) + |c + ε / 2| * (|Real.log (x₀ : ℝ)| + 1)
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (max x₀ 2),
    hlog_top.eventually_ge_atTop (2 * K₀ / ε)] with n hn hlog_ge
  have hnx₀ : x₀ ≤ n := le_trans (le_max_left x₀ 2) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Finset.sum_range_add_sum_Ico _ hnx₀]
  have hIco : ∑ x ∈ Finset.Ico x₀ n, m x ≤
      (c + ε / 2) * ∑ x ∈ Finset.Ico x₀ n, (1 / (x : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦ hm_le x (Finset.mem_Ico.mp hx).1
  have htail_bound : (c + ε / 2) * ∑ x ∈ Finset.Ico x₀ n, (1 / (x : ℝ)) ≤
      |c + ε / 2| * (|Real.log (x₀ : ℝ)| + 1) + (c + ε / 2) * Real.log (n : ℝ) := by
    rcases le_or_gt 0 (c + ε / 2) with hnn | hneg
    · have hup := sum_Ico_one_div_le_log_div_add_one hx₀_ge hnx₀
      rw [Real.log_div hn_pos.ne' hx₀_pos.ne'] at hup
      have hm1 := mul_le_mul_of_nonneg_left hup hnn
      rw [abs_of_nonneg hnn]; nlinarith [neg_le_abs (Real.log (x₀ : ℝ))]
    · have hlow := log_div_le_sum_Ico_one_div hx₀_ge hnx₀
      rw [Real.log_div hn_pos.ne' hx₀_pos.ne'] at hlow
      have hm1 := mul_le_mul_of_nonpos_left hlow hneg.le
      rw [abs_of_neg hneg]; nlinarith [le_abs_self (Real.log (x₀ : ℝ))]
  have hK₀_le : K₀ ≤ (ε / 2) * Real.log (n : ℝ) := by
    have hdiv := (div_le_iff₀ hε).mp hlog_ge
    linarith
  dsimp only [K₀] at hK₀_le
  linarith

/-- **Asymptotic logarithmic sum lower bound**: if `x * m x → c` as `x → ∞` and `ε > 0`, then
eventually `(c - ε) * log n ≤ ∑ x ∈ Finset.range n, m x`. -/
theorem eventually_mul_log_le_sum_range_of_tendsto {m : ℕ → ℝ} {c : ℝ}
    (hm : Tendsto (fun x : ℕ ↦ (x : ℝ) * m x) atTop (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (c - ε) * Real.log (n : ℝ) ≤ ∑ x ∈ Finset.range n, m x := by
  have hm_neg : Tendsto (fun x : ℕ ↦ (x : ℝ) * (-m x)) atTop (𝓝 (-c)) := by
    simpa only [mul_neg] using hm.neg
  filter_upwards [eventually_sum_range_le_mul_log_of_tendsto hm_neg hε] with n hn
  rw [Finset.sum_neg_distrib] at hn; linarith

/-- **Squared `o(1 / √x)` variance-proxy bound**: if `C x * √x → 0` as `x → ∞`, then for every
`η > 0`, eventually `∑ x ∈ Finset.range n, (C x) ^ 2 ≤ η * log n`. -/
theorem eventually_sum_range_sq_le_mul_log_of_tendsto_mul_sqrt {C : ℕ → ℝ}
    (hC : Tendsto (fun x : ℕ ↦ C x * Real.sqrt (x : ℝ)) atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∑ x ∈ Finset.range n, (C x) ^ 2 ≤ η * Real.log (n : ℝ) := by
  have hsq : Tendsto (fun x : ℕ ↦ (x : ℝ) * (C x) ^ 2) atTop (𝓝 0) := by
    have hp : Tendsto (fun x : ℕ ↦ (C x * Real.sqrt (x : ℝ)) ^ 2) atTop (𝓝 (0 ^ 2)) := hC.pow 2
    norm_num at hp
    exact hp.congr fun x ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg x), mul_comm]
  filter_upwards [eventually_sum_range_le_mul_log_of_tendsto hsq hη] with n hn
  simpa using hn

end HarmonicAndLogSums

section InhomogCounterLaw

/-- Two-point probability measure family on `ℝ` refuting the unamended almost-sure condition
`ℙ(lim_{x → ∞} |Δ_x| √x = 0) = 1` in the supercritical inhomogeneous spreading-delay regime:
for `x ≤ 1` it is `δ_1`, and for `x ≥ 2` it places mass `1 - 2 / x^2` at `0` and mass `2 / x^2`
at `x`. -/
noncomputable def inhomogCounterLaw (x : ℕ) : Measure ℝ :=
  if x ≤ 1 then Measure.dirac 1
  else
    ENNReal.ofReal (1 - 2 / (x : ℝ) ^ 2) • Measure.dirac 0 +
      ENNReal.ofReal (2 / (x : ℝ) ^ 2) • Measure.dirac (x : ℝ)

/-- Definitional expansion of `inhomogCounterLaw`. -/
theorem inhomogCounterLaw_def (x : ℕ) :
    inhomogCounterLaw x =
      if x ≤ 1 then Measure.dirac 1
      else
        ENNReal.ofReal (1 - 2 / (x : ℝ) ^ 2) • Measure.dirac 0 +
          ENNReal.ofReal (2 / (x : ℝ) ^ 2) • Measure.dirac (x : ℝ) := by
  rfl

/-- Evaluation of `inhomogCounterLaw` at `x = 0`. -/
@[simp, grind =]
theorem inhomogCounterLaw_zero : inhomogCounterLaw 0 = Measure.dirac 1 := by
  simp [inhomogCounterLaw]

/-- Evaluation of `inhomogCounterLaw` at `x = 1`. -/
@[simp, grind =]
theorem inhomogCounterLaw_one : inhomogCounterLaw 1 = Measure.dirac 1 := by
  simp [inhomogCounterLaw]

/-- For `x ≤ 1`, `inhomogCounterLaw x = Measure.dirac 1`. -/
theorem inhomogCounterLaw_of_le_one {x : ℕ} (hx : x ≤ 1) :
    inhomogCounterLaw x = Measure.dirac 1 := by
  rw [inhomogCounterLaw_def, ite_eq_left hx]

/-- For `x ≥ 2`, `inhomogCounterLaw x` is the convex combination of `δ_0` and `δ_x` with weights
`1 - 2 / x^2` and `2 / x^2`. -/
theorem inhomogCounterLaw_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    inhomogCounterLaw x =
      ENNReal.ofReal (1 - 2 / (x : ℝ) ^ 2) • Measure.dirac 0 +
        ENNReal.ofReal (2 / (x : ℝ) ^ 2) • Measure.dirac (x : ℝ) := by
  rw [inhomogCounterLaw_def, ite_eq_right (by omega)]

private lemma two_div_sq_mem_Icc_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    2 / (x : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩

/-- Every `inhomogCounterLaw x` (`x : ℕ`) is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureInhomogCounterLaw (x : ℕ) :
    IsProbabilityMeasure (inhomogCounterLaw x) := by
  constructor
  by_cases hx : x ≤ 1
  · rw [inhomogCounterLaw_of_le_one hx, Measure.dirac_apply' 1 MeasurableSet.univ]
    simp
  · have hx2 : 2 ≤ x := by omega
    have hw := two_div_sq_mem_Icc_of_two_le hx2
    rw [inhomogCounterLaw_of_two_le hx2, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' 0 MeasurableSet.univ, Measure.dirac_apply' (x : ℝ) MeasurableSet.univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hw.2) hw.1, sub_add_cancel, ENNReal.ofReal_one]

/-- Every `inhomogCounterLaw x` is supported on `[0, ∞)`. -/
theorem ae_nonneg_inhomogCounterLaw (x : ℕ) :
    ∀ᵐ u ∂(inhomogCounterLaw x), 0 ≤ u := by
  rw [ae_iff]
  have hm : MeasurableSet {u : ℝ | ¬ 0 ≤ u} := (measurableSet_Ici (a := (0 : ℝ))).compl
  by_cases hx : x ≤ 1
  · rw [inhomogCounterLaw_of_le_one hx, Measure.dirac_apply' 1 hm]; simp
  · rw [inhomogCounterLaw_of_two_le (by omega), add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' 0 hm, Measure.dirac_apply' (x : ℝ) hm]; simp

/-- The identity function on `ℝ` is integrable under `inhomogCounterLaw x` for every `x : ℕ`. -/
theorem integrable_id_inhomogCounterLaw (x : ℕ) :
    Integrable id (inhomogCounterLaw x) := by
  by_cases hx : x ≤ 1
  · rw [inhomogCounterLaw_of_le_one hx]; exact integrable_dirac (by simp)
  · rw [inhomogCounterLaw_of_two_le (by omega)]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- For every `x ≥ 2`, the mean `∫ u, u ∂(inhomogCounterLaw x)` equals `2 / x`. -/
theorem integral_id_inhomogCounterLaw_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    ∫ u, u ∂(inhomogCounterLaw x) = 2 / (x : ℝ) := by
  have hw := two_div_sq_mem_Icc_of_two_le hx
  have hx_ne : (x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hint0 : Integrable id (ENNReal.ofReal (1 - 2 / (x : ℝ) ^ 2) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hintx : Integrable id (ENNReal.ofReal (2 / (x : ℝ) ^ 2) • Measure.dirac (x : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change ∫ u, id u ∂(inhomogCounterLaw x) = 2 / (x : ℝ)
  rw [inhomogCounterLaw_of_two_le hx, integral_add_measure hint0 hintx,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [id_eq, smul_eq_mul, ENNReal.toReal_ofReal hw.1]
  field_simp [hx_ne]; ring

/-- For every `x : ℕ`, the expectation `∫ u, u ∂(inhomogCounterLaw x)` is strictly positive. -/
theorem integral_id_inhomogCounterLaw_pos (x : ℕ) :
    0 < ∫ u, u ∂(inhomogCounterLaw x) := by
  by_cases hx : x ≤ 1
  · rw [inhomogCounterLaw_of_le_one hx, integral_dirac]; exact zero_lt_one
  · rw [integral_id_inhomogCounterLaw_of_two_le (by omega)]
    have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity

/-- Supercritical mean asymptotics `x * ∫ u, u ∂(inhomogCounterLaw x) → 2` (`c = 2 > 1`). -/
theorem tendsto_mul_integral_id_inhomogCounterLaw :
    Tendsto (fun x : ℕ ↦ (x : ℝ) * ∫ u, u ∂(inhomogCounterLaw x)) atTop (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx_ne : (x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [integral_id_inhomogCounterLaw_of_two_le hx, mul_div_cancel₀ 2 hx_ne]

/-- For `x ≥ 2`, `(inhomogCounterLaw x) {u | u ≠ 0} = ENNReal.ofReal (2 / x^2)`. -/
theorem inhomogCounterLaw_ne_zero_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    (inhomogCounterLaw x) {u | u ≠ 0} = ENNReal.ofReal (2 / (x : ℝ) ^ 2) := by
  have hm : MeasurableSet {u : ℝ | u ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  have hx_ne : (x : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [inhomogCounterLaw_of_two_le hx, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' 0 hm, Measure.dirac_apply' (x : ℝ) hm]
  simp [hx_ne]

/-- Summability of non-zero support probabilities:
`∑' x : ℕ, (inhomogCounterLaw x) {u | u ≠ 0} ≠ ⊤`. -/
theorem tsum_inhomogCounterLaw_ne_zero_ne_top :
    (∑' x : ℕ, (inhomogCounterLaw x) {u | u ≠ 0}) ≠ ⊤ := by
  let g : ℕ → ℝ := fun x ↦ if x ≤ 1 then 1 else 2 / (x : ℝ) ^ 2
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by dsimp only [g]; split_ifs <;> positivity
  have hg_sum : Summable g := by
    rw [← summable_nat_add_iff 2]
    have hs : Summable (fun k : ℕ ↦ 2 * (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left 2
    refine hs.congr fun k ↦ ?_
    dsimp only [g]
    rw [ite_eq_right (by omega), div_eq_mul_inv]
  have heq : ∀ x : ℕ, (inhomogCounterLaw x) {u | u ≠ 0} = ENNReal.ofReal (g x) := fun x ↦ by
    dsimp only [g]
    by_cases hx : x ≤ 1
    · have hm : MeasurableSet {u : ℝ | u ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
      rw [ite_eq_left hx, ENNReal.ofReal_one, inhomogCounterLaw_of_le_one hx,
        Measure.dirac_apply' 1 hm]
      simp
    · rw [ite_eq_right hx, inhomogCounterLaw_ne_zero_of_two_le (by omega)]
  simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
  exact ENNReal.ofReal_ne_top

/-- **First Borel–Cantelli vanishing for `inhomogCounterLaw` sequences**: for any sequence
`W : ℕ → Ω → ℝ` with marginals `HasLaw (W x) (inhomogCounterLaw x) P` (even without assuming
independence across `x`), almost surely `W x ω = 0` for all sufficiently large `x`. -/
theorem ae_eventually_eq_zero_of_hasLaw_inhomogCounterLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℕ → Ω → ℝ} (hlaw : ∀ x, HasLaw (W x) (inhomogCounterLaw x) P) :
    ∀ᵐ ω ∂P, ∀ᶠ x in atTop, W x ω = 0 := by
  have hm : MeasurableSet {u : ℝ | u ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
  have hmeas_eq : ∀ x : ℕ, P {ω | W x ω ≠ 0} = (inhomogCounterLaw x) {u | u ≠ 0} := fun x ↦ by
    change P (W x ⁻¹' {u | u ≠ 0}) = (inhomogCounterLaw x) {u | u ≠ 0}
    rw [← Measure.map_apply_of_aemeasurable (hlaw x).aemeasurable hm, (hlaw x).map_eq]
  have htsum : (∑' x : ℕ, P {ω | W x ω ≠ 0}) ≠ ⊤ := by
    simp_rw [hmeas_eq]; exact tsum_inhomogCounterLaw_ne_zero_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  exact hω.mono fun x hx ↦ Classical.not_not.mp hx

/-- Consequently, for any sequence `W : ℕ → Ω → ℝ` with marginals
`HasLaw (W x) (inhomogCounterLaw x) P`, almost surely `|W x ω| * √x → 0` as `x → ∞`. -/
theorem ae_tendsto_abs_mul_sqrt_zero_of_hasLaw_inhomogCounterLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℕ → Ω → ℝ} (hlaw : ∀ x, HasLaw (W x) (inhomogCounterLaw x) P) :
    ∀ᵐ ω ∂P, Tendsto (fun x ↦ |W x ω| * Real.sqrt (x : ℝ)) atTop (𝓝 0) := by
  filter_upwards [ae_eventually_eq_zero_of_hasLaw_inhomogCounterLaw hlaw] with ω hω
  exact tendsto_const_nhds.congr' (hω.mono fun x hx ↦ by simp [hx])

end InhomogCounterLaw

/-! ### 3. Adapted Conditional Borel–Cantelli, Monotone Drift & Section 4 Tail Series -/

section ConditionalBorelCantelliAndDrift

private def shiftedEvents {Ω : Type*} (A : ℕ → Set Ω) : ℕ → Set Ω
  | 0 => ∅
  | i + 1 => A i

private lemma measurableSet_shiftedEvents {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[ℱ (i + 1)] (A i)) :
    ∀ n, MeasurableSet[ℱ n] (shiftedEvents A n)
  | 0 => @MeasurableSet.empty Ω (ℱ 0)
  | i + 1 => hA i

private abbrev paritySubFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    (r : ℕ) : Filtration ℕ mΩ where
  seq k := ℱ (2 * k + r)
  mono' _ _ hij := ℱ.mono (by omega)
  le' k := ℱ.le (2 * k + r)

/-- **Localized conditional upper Borel–Cantelli** (one-step conditional expectation form): if each
`A i` is `ℱ (i + 1)`-measurable, almost surely `ω ∈ G i` eventually, `b : ℕ → ℝ` is summable, and
on `G i` the conditional probability `P[(A i).indicator 1 | ℱ i]` is bounded above by `b i`, then
almost surely `ω ∉ A i` for all sufficiently large `i`. -/
theorem ae_eventually_notMem_of_condExp_indicator_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A G : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet[ℱ (i + 1)] (A i))
    (hG_ev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ G i) {b : ℕ → ℝ} (hb : Summable b)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ω ∈ G i → P[(A i).indicator (1 : Ω → ℝ) | ℱ i] ω ≤ b i) :
    ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∉ A i := by
  let s : ℕ → Set Ω := shiftedEvents A
  have hs : ∀ n, MeasurableSet[ℱ n] (s n) := measurableSet_shiftedEvents hA
  filter_upwards [ae_finite_mem_iff_summable_condEventProb (μ := P) hs,
    ae_all_iff.mpr (condEventProb_nonneg_ae ℱ P s), hG_ev, ae_all_iff.mpr hbound]
    with ω hfin_iff hnn hGω hbω
  obtain ⟨N, hN⟩ := eventually_atTop.mp hGω
  have hsum_s : Summable (fun k ↦ condEventProb ℱ P s k ω) := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun k ↦ hnn (k + N)) (fun k ↦ ?_)
      ((summable_nat_add_iff N).mpr hb)
    rw [condEventProb_apply]; exact hbω (k + N) (hN (k + N) (Nat.le_add_left N k))
  obtain ⟨M, hM⟩ := Set.finite_iff_bddAbove.mp (hfin_iff.mpr hsum_s)
  refine eventually_atTop.mpr ⟨M, fun i hi hmem ↦ ?_⟩
  have hle : i + 1 ≤ M := hM (show ω ∈ s (i + 1) from hmem)
  omega

/-- **Localized conditional upper Borel–Cantelli** (`condEventProb` form): if each `A i` is
`ℱ (i + 1)`-measurable, almost surely `ω ∈ G i` eventually, `b : ℕ → ℝ` is summable, and on `G i`
`condEventProb ℱ P A i ω ≤ b i` almost surely, then almost surely `ω ∉ A i` for all sufficiently
large `i`. -/
theorem ae_eventually_notMem_of_condEventProb_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A G : ℕ → Set Ω}
    (hA : ∀ i, MeasurableSet[ℱ (i + 1)] (A i))
    (hG_ev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ G i) {b : ℕ → ℝ} (hb : Summable b)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ω ∈ G i → condEventProb ℱ P A i ω ≤ b i) :
    ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∉ A i := by
  have hparity : ∀ r : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ A (2 * k + r + 1) := fun r ↦ by
    let ℱr : Filtration ℕ mΩ := paritySubFiltration ℱ r
    have hAr : ∀ k, MeasurableSet[ℱr (k + 1)] (A (2 * k + r + 1)) := fun k ↦
      ℱ.mono (by omega) _ (hA (2 * k + r + 1))
    have hGr_ev : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ G (2 * k + r) :=
      hG_ev.mono fun ω hω ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp hω
        exact eventually_atTop.mpr ⟨N, fun k hk ↦ hN (2 * k + r) (by omega)⟩
    have hbr_sum : Summable (fun k : ℕ ↦ |b (2 * k + r)|) :=
      hb.abs.comp_injective fun i j hij ↦ by omega
    have hbr_bound : ∀ k, ∀ᵐ ω ∂P, ω ∈ G (2 * k + r) →
        P[(A (2 * k + r + 1)).indicator (1 : Ω → ℝ) | ℱr k] ω ≤ |b (2 * k + r)| := fun k ↦ by
      filter_upwards [hbound (2 * k + r)] with ω hω hG
      have h := (hω hG).trans (le_abs_self _)
      rwa [condEventProb_apply] at h
    exact ae_eventually_notMem_of_condExp_indicator_le hAr hGr_ev hbr_sum hbr_bound
  filter_upwards [hparity 0, hparity 1] with ω h0 h1
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp h0
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp h1
  refine eventually_atTop.mpr ⟨2 * max K₀ K₁ + 2, fun i hi ↦ ?_⟩
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have heq : 2 * (m - 1) + 1 + 1 = 2 * m := by omega
    rw [← heq]; exact hK₁ (m - 1) (by omega)
  · simpa [Nat.add_zero] using hK₀ m (by omega)

private lemma ae_eventually_mul_le_sum_indicator_of_le_condExp_indicator_lt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {A G : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[ℱ (i + 1)] (A i))
    (hG_ev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ G i) {p q : ℝ} (hq0 : 0 < q) (hqp : q < p)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ω ∈ G i → p ≤ P[(A i).indicator (1 : Ω → ℝ) | ℱ i] ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      q * (n : ℝ) ≤ ∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
  have hp_pos : 0 < p := lt_trans hq0 hqp
  let s : ℕ → Set Ω := shiftedEvents A
  have hs : ∀ n, MeasurableSet[ℱ n] (s n) := measurableSet_shiftedEvents hA
  filter_upwards [ae_tendsto_process_div_cumCondEventProb_of_tendsto_atTop (ℱ := ℱ) (μ := P) hs,
    ae_all_iff.mpr (condEventProb_nonneg_ae ℱ P s), hG_ev, ae_all_iff.mpr hbound]
    with ω hrat hnn hGω hbω
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.mp hGω
  have hcum_ge : ∀ n : ℕ, i₀ ≤ n → ((n : ℝ) - (i₀ : ℝ)) * p ≤ cumCondEventProb ℱ P s n ω := by
    intro n hni₀
    rw [cumCondEventProb_apply, ← Finset.sum_range_add_sum_Ico _ hni₀]
    have hpre : 0 ≤ ∑ k ∈ Finset.range i₀, condEventProb ℱ P s k ω :=
      Finset.sum_nonneg fun k _ ↦ hnn k
    have hsuf : ((n : ℝ) - (i₀ : ℝ)) * p ≤ ∑ k ∈ Finset.Ico i₀ n, condEventProb ℱ P s k ω := by
      calc ((n : ℝ) - (i₀ : ℝ)) * p
          = ((n - i₀ : ℕ) : ℝ) * p := by rw [Nat.cast_sub hni₀]
        _ = ∑ _k ∈ Finset.Ico i₀ n, p := by simp
        _ ≤ ∑ k ∈ Finset.Ico i₀ n, condEventProb ℱ P s k ω :=
            Finset.sum_le_sum fun k hk ↦ by
              rw [condEventProb_apply]; exact hbω k (hi₀ k (Finset.mem_Ico.mp hk).1)
    linarith
  have hA_top : Tendsto (fun n ↦ cumCondEventProb ℱ P s n ω) atTop atTop :=
    tendsto_atTop_mono' atTop (eventually_ge_atTop i₀ |>.mono fun n hn ↦ hcum_ge n hn)
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hp_pos)
  set r : ℝ := (q + p) / (2 * p)
  have hr_lt_one : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  filter_upwards [eventually_ge_atTop (i₀ + 1), (hrat hA_top).eventually (Ici_mem_nhds hr_lt_one),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((q + p) * (i₀ : ℝ) / (p - q))]
    with n hn1 hratio hn_large
  have hni₀ : i₀ ≤ n := by omega
  have hcum_pos : 0 < cumCondEventProb ℱ P s n ω := by
    have h1 : (i₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    nlinarith [hcum_ge n hni₀]
  have hproc_ge : r * cumCondEventProb ℱ P s n ω ≤ BorelCantelli.process s n ω :=
    (le_div_iff₀ hcum_pos).mp hratio
  have hproc_eq : BorelCantelli.process s n ω =
      ∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
    simp only [BorelCantelli.process, s, shiftedEvents, Finset.sum_apply, Pi.one_def]
  rw [← hproc_eq]
  have hstep1 : r * (((n : ℝ) - (i₀ : ℝ)) * p) ≤ r * cumCondEventProb ℱ P s n ω :=
    mul_le_mul_of_nonneg_left (hcum_ge n hni₀) hr_pos.le
  have hstep2 : r * (((n : ℝ) - (i₀ : ℝ)) * p) = ((q + p) / 2) * ((n : ℝ) - (i₀ : ℝ)) := by
    dsimp only [r]; field_simp [hp_pos.ne']
  have hstep3 : (q + p) * (i₀ : ℝ) ≤ (p - q) * (n : ℝ) := by
    have hm := (div_le_iff₀ (sub_pos.mpr hqp)).mp hn_large
    linarith
  linarith

/-- **Localized conditional positive-drift lower bound** (one-step conditional expectation form):
if each `A i` is `ℱ (i + 1)`-measurable, almost surely `ω ∈ G i` eventually, `0 < p`, and on `G i`
`p ≤ P[(A i).indicator 1 | ℱ i] ω`, then almost surely
`(p / 2) * n ≤ ∑ i ∈ Finset.range n, (A i).indicator 1 ω` for all sufficiently large `n`. -/
theorem ae_eventually_mul_le_sum_indicator_of_le_condExp_indicator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {A G : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[ℱ (i + 1)] (A i))
    (hG_ev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ G i) {p : ℝ} (hp : 0 < p)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ω ∈ G i → p ≤ P[(A i).indicator (1 : Ω → ℝ) | ℱ i] ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (p / 2) * (n : ℝ) ≤ ∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω :=
  ae_eventually_mul_le_sum_indicator_of_le_condExp_indicator_lt hA hG_ev
    (half_pos hp) (half_lt_self hp) hbound

private lemma sum_indicator_mul_le_of_monotone_step {Ω : Type*} {A : ℕ → Set Ω}
    {U : ℕ → Ω → ℝ} (hU0 : ∀ ω, 0 ≤ U 0 ω) (hU_mono : ∀ i ω, U i ω ≤ U (i + 1) ω)
    {step : ℝ} (hstep_A : ∀ i ω, ω ∈ A i → step ≤ U (i + 1) ω - U i ω) (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) * step ≤ U n ω := by
  rw [Finset.sum_mul]
  have htel : ∑ i ∈ Finset.range n, (U (i + 1) ω - U i ω) = U n ω - U 0 ω :=
    Finset.sum_range_sub (fun i ↦ U i ω) n
  have hle : ∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω * step ≤
      ∑ i ∈ Finset.range n, (U (i + 1) ω - U i ω) := Finset.sum_le_sum fun i _ ↦ by
    by_cases hmem : ω ∈ A i
    · simp only [Set.indicator_of_mem hmem, one_mul]; exact hstep_A i ω hmem
    · simp only [Set.indicator_of_notMem hmem, zero_mul]; exact sub_nonneg.mpr (hU_mono i ω)
  linarith [hU0 ω]

/-- **Localized conditional monotone-process linear lower bound** (one-step conditional expectation
form): if `U` is nonnegative at `0`, pathwise monotone in `i`, and increases by at least `step ≥ 0`
whenever `A i` occurs, where `P[(A i).indicator 1 | ℱ i] ≥ p > 0` on `G i`, then almost surely
`(p * step / 2) * n ≤ U n ω` for all sufficiently large `n`. -/
theorem ae_eventually_mul_le_of_le_condExp_indicator
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {A G : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[ℱ (i + 1)] (A i))
    (hG_ev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ G i) {p : ℝ} (hp : 0 < p)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ω ∈ G i → p ≤ P[(A i).indicator (1 : Ω → ℝ) | ℱ i] ω)
    {U : ℕ → Ω → ℝ} (hU0 : ∀ ω, 0 ≤ U 0 ω) (hU_mono : ∀ i ω, U i ω ≤ U (i + 1) ω)
    {step : ℝ} (hstep : 0 ≤ step) (hstep_A : ∀ i ω, ω ∈ A i → step ≤ U (i + 1) ω - U i ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (p * step / 2) * (n : ℝ) ≤ U n ω := by
  filter_upwards [ae_eventually_mul_le_sum_indicator_of_le_condExp_indicator hA hG_ev hp hbound]
    with ω hω
  refine hω.mono fun n hn ↦ ?_
  calc (p * step / 2) * (n : ℝ) = ((p / 2) * (n : ℝ)) * step := by ring
    _ ≤ (∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) * step :=
        mul_le_mul_of_nonneg_right hn hstep
    _ ≤ U n ω := sum_indicator_mul_le_of_monotone_step hU0 hU_mono hstep_A n ω

/-- **Localized conditional positive-drift lower bound** (`condEventProb` form): if each `A i` is
`ℱ (i + 1)`-measurable, almost surely `ω ∈ G i` eventually, `0 < p`, and on `G i`
`p ≤ condEventProb ℱ P A i ω` almost surely, then almost surely
`(p / 2) * n ≤ ∑ i ∈ Finset.range n, (A i).indicator 1 ω` for all sufficiently large `n`. -/
theorem ae_eventually_mul_le_sum_indicator_of_le_condEventProb
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {A G : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[ℱ (i + 1)] (A i))
    (hG_ev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ G i) {p : ℝ} (hp : 0 < p)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ω ∈ G i → p ≤ condEventProb ℱ P A i ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (p / 2) * (n : ℝ) ≤ ∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
  have hparity : ∀ r : ℕ, ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in atTop,
      ((3 / 4) * p) * (m : ℝ) ≤
        ∑ k ∈ Finset.range m, (A (2 * k + r + 1)).indicator (fun _ ↦ (1 : ℝ)) ω := fun r ↦ by
    let ℱr : Filtration ℕ mΩ := paritySubFiltration ℱ r
    have hAr : ∀ k, MeasurableSet[ℱr (k + 1)] (A (2 * k + r + 1)) := fun k ↦
      ℱ.mono (by omega) _ (hA (2 * k + r + 1))
    have hGr_ev : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∈ G (2 * k + r) :=
      hG_ev.mono fun ω hω ↦ by
        obtain ⟨N, hN⟩ := eventually_atTop.mp hω
        exact eventually_atTop.mpr ⟨N, fun k hk ↦ hN (2 * k + r) (by omega)⟩
    have hbr_bound : ∀ k, ∀ᵐ ω ∂P, ω ∈ G (2 * k + r) →
        p ≤ P[(A (2 * k + r + 1)).indicator (1 : Ω → ℝ) | ℱr k] ω := fun k ↦ by
      filter_upwards [hbound (2 * k + r)] with ω hω hG
      have h := hω hG
      rwa [condEventProb_apply] at h
    exact ae_eventually_mul_le_sum_indicator_of_le_condExp_indicator_lt (q := (3 / 4) * p)
      hAr hGr_ev (by positivity) (by linarith) hbr_bound
  let e₀ : ℕ ↪ ℕ := ⟨fun k ↦ 2 * k + 1, fun i j hij ↦ by dsimp at hij; omega⟩
  let e₁ : ℕ ↪ ℕ := ⟨fun k ↦ 2 * k + 2, fun i j hij ↦ by dsimp at hij; omega⟩
  filter_upwards [hparity 0, hparity 1] with ω h0 h1
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp h0
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp h1
  refine eventually_atTop.mpr ⟨max 6 (2 * max M₀ M₁ + 2), fun n hn ↦ ?_⟩
  set m : ℕ := (n - 1) / 2
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hm_ge : max M₀ M₁ ≤ m := by
    have h1 : 2 * max M₀ M₁ + 2 ≤ n := le_trans (le_max_right _ _) hn
    omega
  have hs0 := hM₀ m (le_trans (le_max_left M₀ M₁) hm_ge)
  have hs1 := hM₁ m (le_trans (le_max_right M₀ M₁) hm_ge)
  have hdisj : Disjoint ((Finset.range m).map e₀) ((Finset.range m).map e₁) := by
    refine Finset.disjoint_left.mpr fun x hx0 hx1 ↦ ?_
    obtain ⟨k0, _, rfl⟩ := Finset.mem_map.mp hx0
    obtain ⟨k1, _, heq⟩ := Finset.mem_map.mp hx1
    change 2 * k1 + 2 = 2 * k0 + 1 at heq; omega
  have hsub : (Finset.range m).map e₀ ∪ (Finset.range m).map e₁ ⊆ Finset.range n := fun x hx ↦ by
    rw [Finset.mem_range]
    rcases Finset.mem_union.mp hx with hx0 | hx1
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx0
      have hkm : k < m := Finset.mem_range.mp hk
      change 2 * k + 1 < n; omega
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx1
      have hkm : k < m := Finset.mem_range.mp hk
      change 2 * k + 2 < n; omega
  let f : ℕ → ℝ := fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω
  have hsum_ge : (∑ k ∈ Finset.range m, f (2 * k + 1)) +
      (∑ k ∈ Finset.range m, f (2 * k + 2)) ≤ ∑ i ∈ Finset.range n, f i := by
    have hm0 : ∑ i ∈ (Finset.range m).map e₀, f i = ∑ k ∈ Finset.range m, f (2 * k + 1) :=
      Finset.sum_map _ e₀ f
    have hm1 : ∑ i ∈ (Finset.range m).map e₁, f i = ∑ k ∈ Finset.range m, f (2 * k + 2) :=
      Finset.sum_map _ e₁ f
    rw [← hm0, ← hm1, ← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦
      Set.indicator_apply_nonneg fun _ ↦ zero_le_one
  have hm_real : ((n : ℝ) - 2) / 2 ≤ (m : ℝ) := by
    have hnat : n - 2 ≤ 2 * m := by omega
    have hcast : ((n - 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 2 ≤ n)] at hcast
    push_cast at hcast; linarith
  have hn6_real : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn6
  have hlin : (p / 2) * (n : ℝ) ≤ ((3 / 4) * p) * (m : ℝ) + ((3 / 4) * p) * (m : ℝ) := by
    nlinarith
  exact hlin.trans ((add_le_add hs0 hs1).trans hsum_ge)

/-- **Localized conditional monotone-process linear lower bound** (`condEventProb` form): if `U` is
nonnegative at `0`, pathwise monotone in `i`, and increases by at least `step ≥ 0` whenever `A i`
occurs, where `condEventProb ℱ P A i ω ≥ p > 0` on `G i`, then almost surely
`(p * step / 2) * n ≤ U n ω` for all sufficiently large `n`. -/
theorem ae_eventually_mul_le_of_le_condEventProb
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {A G : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[ℱ (i + 1)] (A i))
    (hG_ev : ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∈ G i) {p : ℝ} (hp : 0 < p)
    (hbound : ∀ i, ∀ᵐ ω ∂P, ω ∈ G i → p ≤ condEventProb ℱ P A i ω)
    {U : ℕ → Ω → ℝ} (hU0 : ∀ ω, 0 ≤ U 0 ω) (hU_mono : ∀ i ω, U i ω ≤ U (i + 1) ω)
    {step : ℝ} (hstep : 0 ≤ step) (hstep_A : ∀ i ω, ω ∈ A i → step ≤ U (i + 1) ω - U i ω) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (p * step / 2) * (n : ℝ) ≤ U n ω := by
  filter_upwards [ae_eventually_mul_le_sum_indicator_of_le_condEventProb hA hG_ev hp hbound]
    with ω hω
  refine hω.mono fun n hn ↦ ?_
  calc (p * step / 2) * (n : ℝ) = ((p / 2) * (n : ℝ)) * step := by ring
    _ ≤ (∑ i ∈ Finset.range n, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) * step :=
        mul_le_mul_of_nonneg_right hn hstep
    _ ≤ U n ω := sum_indicator_mul_le_of_monotone_step hU0 hU_mono hstep_A n ω

end ConditionalBorelCantelliAndDrift

section TailAndConcaveEstimates

/-- **Power-step asymptotic limit**: for every `ε > 0`,
`(m + m ^ (1 - ε)) ^ ε - m ^ ε → ε` as `m → +∞`. -/
theorem tendsto_rpow_add_rpow_sub_rpow_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℝ ↦ (m + m ^ (1 - ε)) ^ ε - m ^ ε) atTop (𝓝 ε) := by
  have hd : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ ε) ε 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
    exact (h1.rpow_const (Or.inl (by norm_num : (1 : ℝ) + 0 ≠ 0))).congr_deriv (by simp)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hd
  have hrpow_nhds : Tendsto (fun m : ℝ ↦ m ^ (-ε)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_rpow_neg_atTop hε,
        eventually_gt_atTop (0 : ℝ) |>.mono fun m hm ↦ (Real.rpow_pos_of_pos hm (-ε)).ne'⟩
  refine (hslope.comp hrpow_nhds).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  dsimp only [Function.comp_apply]
  have hm_neg_eq : (m ^ (-ε))⁻¹ = m ^ ε := by rw [Real.rpow_neg hm.le, inv_inv]
  have hm_factor : m + m ^ (1 - ε) = m * (1 + m ^ (-ε)) := by
    have hadd : m ^ (1 : ℝ) * m ^ (-ε) = m ^ (1 - ε) := by
      rw [← Real.rpow_add hm, sub_eq_add_neg]
    rw [Real.rpow_one] at hadd
    linarith
  rw [zero_add, add_zero, Real.one_rpow, smul_eq_mul, hm_neg_eq, hm_factor,
    Real.mul_rpow hm.le (by positivity)]
  ring

/-- **Concave power-step lower bound**: for every `ε > 0`, there exists `M₀ ≥ 1` such that
`ε / 2 ≤ (m + m ^ (1 - ε)) ^ ε - m ^ ε` for all `m ≥ M₀`. -/
theorem exists_le_rpow_add_rpow_sub_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ ≥ (1 : ℝ), ∀ m : ℝ, M₀ ≤ m → ε / 2 ≤ (m + m ^ (1 - ε)) ^ ε - m ^ ε := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((tendsto_rpow_add_rpow_sub_rpow_atTop hε).eventually (Ici_mem_nhds (half_lt_self hε)))
  exact ⟨max 1 M, le_max_left 1 M, fun m hm ↦ hM m (le_trans (le_max_right 1 M) hm)⟩

/-- **Geometric logarithmic tail bound**: for every `θ > 0`, there exists `c₁ > 0` such that
`(1 - exp (-θ)) ^ ⌊c₁ * log i⌋₊ ≤ 1 / i ^ 2` for all `i ≥ 2`. -/
theorem exists_pow_one_sub_exp_neg_floor_mul_log_le {θ : ℝ} (hθ : 0 < θ) :
    ∃ c₁ > 0, ∀ i : ℕ, 2 ≤ i →
      (1 - Real.exp (-θ)) ^ ⌊c₁ * Real.log (i : ℝ)⌋₊ ≤ 1 / (i : ℝ) ^ 2 := by
  set q : ℝ := 1 - Real.exp (-θ)
  have hq_pos : 0 < q := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hq_lt_one : q < 1 := sub_lt_self 1 (Real.exp_pos (-θ))
  have hneg_log_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq_pos hq_lt_one)
  have hlog_ne : Real.log q ≠ 0 := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set c₁ : ℝ := 2 / (-Real.log q) + 1 / Real.log 2
  refine ⟨c₁, by positivity, fun i hi ↦ ?_⟩
  have hi2 : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi_pos : (0 : ℝ) < (i : ℝ) := by linarith
  have hlogi_div : 1 ≤ Real.log (i : ℝ) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log zero_lt_two hi2)
  have hfloor_ge : 2 / (-Real.log q) * Real.log (i : ℝ) ≤ (⌊c₁ * Real.log (i : ℝ)⌋₊ : ℝ) := by
    have hsub := (Nat.sub_one_lt_floor (c₁ * Real.log (i : ℝ))).le
    have hexp : c₁ * Real.log (i : ℝ) - 1 =
        2 / (-Real.log q) * Real.log (i : ℝ) + (Real.log (i : ℝ) / Real.log 2 - 1) := by
      dsimp only [c₁]; ring
    linarith
  have hmul : 2 * Real.log (i : ℝ) ≤ (⌊c₁ * Real.log (i : ℝ)⌋₊ : ℝ) * (-Real.log q) := by
    have hm := mul_le_mul_of_nonneg_right hfloor_ge hneg_log_pos.le
    have hlhs : 2 / (-Real.log q) * Real.log (i : ℝ) * (-Real.log q) = 2 * Real.log (i : ℝ) := by
      field_simp [hlog_ne]
    linarith
  have hpow_eq : q ^ ⌊c₁ * Real.log (i : ℝ)⌋₊ =
      Real.exp ((⌊c₁ * Real.log (i : ℝ)⌋₊ : ℝ) * Real.log q) := by
    rw [← Real.exp_log hq_pos, ← Real.exp_nat_mul, Real.log_exp]
  have hrhs_eq : 1 / (i : ℝ) ^ 2 = Real.exp (-(2 * Real.log (i : ℝ))) := by
    rw [Real.exp_neg, (by ring : 2 * Real.log (i : ℝ) = Real.log (i : ℝ) * 2),
      Real.exp_mul, Real.exp_log hi_pos, Real.rpow_two, one_div]
  rw [hpow_eq, hrhs_eq]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Stretched-exponential polynomial summability**: for every `γ > 0`,
`fun i : ℕ ↦ (i : ℝ) * exp (-(i ^ γ))` is summable. -/
theorem summable_mul_exp_neg_rpow {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun i : ℕ ↦ (i : ℝ) * Real.exp (-((i : ℝ) ^ γ))) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 / γ)
  have hkγ : 3 ≤ γ * (k : ℝ) := by linarith [(div_lt_iff₀ hγ).mp hk]
  have hdom : Summable (fun i : ℕ ↦ (Nat.factorial k : ℝ) * (((i : ℝ) ^ 2)⁻¹)) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left _
  rw [← summable_nat_add_iff 1] at hdom ⊢
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hdom
  set n : ℕ := m + 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have htaylor := Real.pow_div_factorial_le_exp ((n : ℝ) ^ γ) (by positivity) k
  have hpow_ge : (n : ℝ) ^ 3 ≤ (((n : ℝ) ^ γ) ^ k) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ γ) k, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (n : ℝ) 3]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by exact_mod_cast hkγ)
  have hexp_ge : (n : ℝ) ^ 3 / (Nat.factorial k : ℝ) ≤ Real.exp ((n : ℝ) ^ γ) :=
    (div_le_div_of_nonneg_right hpow_ge (Nat.cast_nonneg _)).trans htaylor
  have hpos_lhs : 0 < (n : ℝ) ^ 3 / (Nat.factorial k : ℝ) :=
    div_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos k))
  have hexp_neg_le : Real.exp (-((n : ℝ) ^ γ)) ≤ (Nat.factorial k : ℝ) / (n : ℝ) ^ 3 := by
    rw [Real.exp_neg]; simpa only [inv_div] using inv_anti₀ hpos_lhs hexp_ge
  calc (n : ℝ) * Real.exp (-((n : ℝ) ^ γ))
      ≤ (n : ℝ) * ((Nat.factorial k : ℝ) / (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left hexp_neg_le hn_pos.le
    _ = (Nat.factorial k : ℝ) * (((n : ℝ) ^ 2)⁻¹) := by field_simp [hn_pos.ne']

/-- Unweighted stretched-exponential summability: for every `γ > 0`,
`fun i : ℕ ↦ exp (-(i ^ γ))` is summable. -/
theorem summable_exp_neg_rpow {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun i : ℕ ↦ Real.exp (-((i : ℝ) ^ γ))) := by
  have hdom := summable_mul_exp_neg_rpow hγ
  rw [← summable_nat_add_iff 1] at hdom ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_) hdom
  exact le_mul_of_one_le_left (Real.exp_nonneg _)
    (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))

/-- **Exponential-polynomial ratio decay summability**: for any `α > 0` and `r > (β + 2) / α`,
`fun i : ℕ ↦ (i : ℝ) * exp (-(i ^ (r * α)) / (i ^ β))` is summable. -/
theorem summable_mul_exp_neg_rpow_div_rpow {α β r : ℝ} (hα : 0 < α) (hr : (β + 2) / α < r) :
    Summable (fun i : ℕ ↦ (i : ℝ) * Real.exp (-((i : ℝ) ^ (r * α)) / ((i : ℝ) ^ β))) := by
  have hγ : 0 < r * α - β := by linarith [(div_lt_iff₀ hα).mp hr]
  have hdom := summable_mul_exp_neg_rpow hγ
  rw [← summable_nat_add_iff 1] at hdom ⊢
  refine hdom.congr fun m ↦ ?_
  have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  rw [Real.rpow_sub hn_pos, neg_div]

/-- Logarithmic-factor variant of `summable_mul_exp_neg_rpow_div_rpow`: for `α > 0` and
`r > (β + 2) / α`, `fun i : ℕ ↦ log i * exp (-(i ^ (r * α)) / (i ^ β))` is summable. -/
theorem summable_log_mul_exp_neg_rpow_div_rpow {α β r : ℝ} (hα : 0 < α)
    (hr : (β + 2) / α < r) :
    Summable (fun i : ℕ ↦ Real.log (i : ℝ) * Real.exp (-((i : ℝ) ^ (r * α)) / ((i : ℝ) ^ β))) := by
  have hdom := summable_mul_exp_neg_rpow_div_rpow hα hr
  rw [← summable_nat_add_iff 1] at hdom ⊢
  refine Summable.of_nonneg_of_le
    (fun m ↦ mul_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)))
      (Real.exp_nonneg _))
    (fun _ ↦ mul_le_mul_of_nonneg_right (Real.log_le_self (Nat.cast_nonneg _))
      (Real.exp_nonneg _))
    hdom

end TailAndConcaveEstimates

end Papers.arxiv_2411_13419
