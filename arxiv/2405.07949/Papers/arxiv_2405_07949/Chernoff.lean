module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sungjin Im, Ravi Kumar, Shi Li, Aditya
   Petety, Manish Purohit, "Online Load and Graph Balancing for Random Order Inputs",
   arXiv:2405.07949, https://arxiv.org/abs/2405.07949, DOI:
   https://doi.org/10.1145/3626183.3659983. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Lower-Tail Chernoff Bound (Appendix A)

This module formalizes Theorem `thm:chernoff` (`main.tex:723-730`) from Appendix A of
`arXiv:2405.07949`, proving both the strict multiplicative lower-tail Chernoff inequality
for independent Bernoulli random variables on a general probability space and the simplified
Gaussian-style upper bound `exp (-μ δ² / 2)`, together with the `PMF.pi` corollary reusing
`Cslib.Probability.PMF.pi_sum_le_one_sub_mul`.

## Main results

* `Papers.arxiv_2405_07949.chernoff_base_le_exp_sq_div_two`: algebraic bound
  `(exp (-δ) / (1 - δ)^(1 - δ))^μ ≤ exp (-μ δ² / 2)` for `μ ≥ 0` and `δ ∈ [0, 1)`.
* `Papers.arxiv_2405_07949.chernoff_lower_tail_strict`: strict lower-tail Chernoff bound
  `P(∑ X_i < (1 - δ) μ) < (exp (-δ) / (1 - δ)^(1 - δ))^μ` for independent Bernoulli variables
  and `0 < δ < 1` (`main.tex:723-728`).
* `Papers.arxiv_2405_07949.chernoff_lower_tail_le_exp`: combined lower-tail bound
  `P(∑ X_i < (1 - δ) μ) < exp (-μ δ² / 2)` (`main.tex:729`).
* `Papers.arxiv_2405_07949.chernoff_lower_tail_pmf`: finite-product `PMF.pi` corollary via
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`.
-/

open MeasureTheory ProbabilityTheory

public section

namespace Papers.arxiv_2405_07949

/-- Key scalar inequality `(1 - δ) log (1 - δ) + δ - δ² / 2 ≥ 0` for `δ ∈ [0, 1)`. -/
private theorem one_sub_mul_log_add_sub_sq_nonneg {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    0 ≤ (1 - δ) * Real.log (1 - δ) + δ - δ ^ 2 / 2 := by
  let f : ℝ → ℝ := fun x => (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  have hcont : ContinuousOn f (Set.Icc 0 δ) := by
    refine ContinuousOn.sub (ContinuousOn.add ?_ continuousOn_id)
      ((continuousOn_id.pow 2).div_const 2)
    refine ContinuousOn.mul (continuousOn_const.sub continuousOn_id) ?_
    refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun x hx => ?_
    linarith [hx.2]
  have hderiv : ∀ x ∈ Set.Ioo 0 δ, HasDerivAt f (-Real.log (1 - x) - x) x := by
    intro x hx
    have hpos : 1 - x ≠ 0 := by linarith [hx.2]
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - x)) x :=
      h1.log hpos
    have hmul : HasDerivAt (fun t => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) x :=
      h1.mul hlog
    have hsq : HasDerivAt (fun t => t ^ 2 / 2) x x := by
      have h2 := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert h2 using 1
      ring
    have hall : HasDerivAt f
        (-1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + 1 - x) x :=
      (hmul.add (hasDerivAt_id x)).sub hsq
    have hval : -1 * Real.log (1 - x) + (1 - x) * (-1 / (1 - x)) + 1 - x =
        -Real.log (1 - x) - x := by
      field_simp [hpos]
      ring
    exact hval ▸ hall
  have hmono : MonotoneOn f (Set.Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) hcont
      (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).differentiableAt
        |>.differentiableWithinAt)
      (fun x hx => ?_)
    have hx' : x ∈ Set.Ioo 0 δ := by simpa [interior_Icc] using hx
    rw [(hderiv x hx').deriv]
    have hpos : 0 < 1 - x := by linarith [hx'.2]
    have hle := Real.log_le_sub_one_of_pos hpos
    linarith
  have h0 : f 0 = 0 := by simp [f]
  have := hmono (Set.left_mem_Icc.mpr hδ0) (Set.right_mem_Icc.mpr hδ0) hδ0
  simpa [f, h0] using this

/-- Algebraic simplification of the multiplicative Chernoff lower-tail base (`main.tex:729`):
for `μ ≥ 0` and `δ ∈ [0, 1)`, `(exp (-δ) / (1 - δ)^(1 - δ))^μ ≤ exp (-μ δ² / 2)`. -/
theorem chernoff_base_le_exp_sq_div_two {μ δ : ℝ} (hμ : 0 ≤ μ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ μ ≤ Real.exp (-(μ * δ ^ 2 / 2)) := by
  have hpos : 0 < 1 - δ := by linarith
  have hpow : (1 - δ) ^ (1 - δ) = Real.exp ((1 - δ) * Real.log (1 - δ)) := by
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  rw [hpow, ← Real.exp_sub, ← Real.exp_mul]
  refine Real.exp_le_exp.mpr ?_
  have hscalar := one_sub_mul_log_add_sub_sq_nonneg hδ0 hδ1
  have hle : -δ - (1 - δ) * Real.log (1 - δ) ≤ -(δ ^ 2 / 2) := by linarith
  calc (-δ - (1 - δ) * Real.log (1 - δ)) * μ
      ≤ (-(δ ^ 2 / 2)) * μ := mul_le_mul_of_nonneg_right hle hμ
    _ = -(μ * δ ^ 2 / 2) := by ring

/-- Moment generating function of a single Bernoulli random variable `X ∈ {0, 1}` with
`p = P(X = 1)` is bounded by `exp (p * (exp t - 1))`. -/
private theorem mgf_bernoulli_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hmeas : Measurable X)
    (hbern : ∀ ω, X ω = 0 ∨ X ω = 1) (t : ℝ) :
    mgf X P t ≤ Real.exp (P.real {ω | X ω = 1} * (Real.exp t - 1)) := by
  have hset : MeasurableSet {ω | X ω = 1} := hmeas (measurableSet_singleton 1)
  have hbound : ∀ ω, Real.exp (t * X ω) =
      1 + (Real.exp t - 1) * Set.indicator {ω | X ω = 1} (fun _ => (1 : ℝ)) ω := by
    intro ω
    rcases hbern ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hint_ind : Integrable (Set.indicator {ω | X ω = 1} (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hset
  calc mgf X P t
      = ∫ ω, (1 + (Real.exp t - 1) * Set.indicator {ω | X ω = 1} (fun _ => (1 : ℝ)) ω) ∂P := by
        unfold mgf
        exact integral_congr_ae (Filter.Eventually.of_forall hbound)
    _ = (∫ _ω, (1 : ℝ) ∂P) + (Real.exp t - 1) *
          ∫ ω, Set.indicator {ω | X ω = 1} (fun _ => (1 : ℝ)) ω ∂P := by
        rw [integral_add (integrable_const 1) (hint_ind.const_mul _), integral_const_mul]
    _ = 1 + P.real {ω | X ω = 1} * (Real.exp t - 1) := by
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one,
          integral_indicator_const _ hset, smul_eq_mul, mul_one, mul_comm]
    _ ≤ Real.exp (P.real {ω | X ω = 1} * (Real.exp t - 1)) := by
        linarith [Real.add_one_le_exp (P.real {ω | X ω = 1} * (Real.exp t - 1))]

/-- **Multiplicative Chernoff Lower-Tail Bound** (`thm:chernoff`, `main.tex:723-728`):
for independent Bernoulli random variables `X_1, ..., X_n` with `p_i = P(X_i = 1)`,
`X = ∑ X_i`, `μ = ∑ p_i`, and `0 < δ < 1`,
`P(X < (1 - δ) μ) < (exp (-δ) / (1 - δ)^(1 - δ))^μ`. -/
theorem chernoff_lower_tail_strict {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hbern : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let mean : ℝ := ∑ i, P.real {ω | X i ω = 1}
    P.real {ω | ∑ i, X i ω < (1 - δ) * mean} <
      (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ mean := by
  intro mean
  have hpos1 : 0 < 1 - δ := by linarith
  have hmean_nonneg : 0 ≤ mean := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hrhs_pos : 0 < (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ mean :=
    Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hpos1 _)) _
  let E : Set Ω := {ω | ∑ i, X i ω < (1 - δ) * mean}
  have hS_meas : Measurable (fun ω => ∑ i, X i ω) :=
    Finset.measurable_sum Finset.univ fun i _ => hmeas i
  have hE_meas : MeasurableSet E := measurableSet_lt hS_meas measurable_const
  by_cases hE0 : P.real E = 0
  · simpa [E, hE0] using hrhs_pos
  have hE_pos : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hE0)
  have hPE_ne_zero : P E ≠ 0 := by
    intro h0
    apply hE0
    simp [measureReal_def, h0]
  -- Choose `t = log (1 - δ) < 0`.
  let t : ℝ := Real.log (1 - δ)
  have ht_neg : t < 0 := Real.log_neg hpos1 (by linarith)
  -- Integrability of `exp (t * ∑ X_i)`.
  have hXi_bound : ∀ i ω, |Real.exp (t * X i ω)| ≤ 1 := by
    intro i ω
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_one_iff.mpr ?_
    rcases hbern i ω with h0 | h1
    · simp [h0]
    · simp [h1, ht_neg.le]
  have hint_i : ∀ i, Integrable (fun ω => Real.exp (t * X i ω)) P := fun i =>
    Integrable.of_bound
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        (hmeas i)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (hXi_bound i))
  have hint_sum : Integrable (fun ω => Real.exp (t * ∑ i, X i ω)) P := by
    have h := hindep.integrable_exp_mul_sum hmeas (s := Finset.univ) (t := t)
      (fun i _ => hint_i i)
    simpa [Finset.sum_apply] using h
  -- Strict Markov inequality on `E`: on `E`, `exp (t * ∑ X_i) > exp (t * (1 - δ) * mean)`.
  have hstrict_int :
      Real.exp (t * ((1 - δ) * mean)) * P.real E < ∫ ω in E, Real.exp (t * ∑ i, X i ω) ∂P := by
    have hlt_pt : ∀ ω ∈ E, Real.exp (t * ((1 - δ) * mean)) < Real.exp (t * ∑ i, X i ω) := by
      intro ω hω
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left hω ht_neg)
    have hconst_int : IntegrableOn (fun _ => Real.exp (t * ((1 - δ) * mean))) E P :=
      integrableOn_const
    have hsub : 0 < ∫ ω in E, (Real.exp (t * ∑ i, X i ω) - Real.exp (t * ((1 - δ) * mean))) ∂P := by
      have hpos_ae : ∀ᵐ ω ∂(P.restrict E),
          0 < Real.exp (t * ∑ i, X i ω) - Real.exp (t * ((1 - δ) * mean)) := by
        filter_upwards [ae_restrict_mem hE_meas] with ω hω
        linarith [hlt_pt ω hω]
      have hne_zero : P.restrict E ≠ 0 := by
        intro h0
        have := congrArg (fun m => m Set.univ) h0
        simp [hPE_ne_zero] at this
      have : NeZero (P.restrict E) := ⟨hne_zero⟩
      exact integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h => h.le)
        (hint_sum.integrableOn.sub hconst_int) |>.mpr (by
          have hsupp : Function.support
              (fun ω => Real.exp (t * ∑ i, X i ω) - Real.exp (t * ((1 - δ) * mean))) ∩ E = E := by
            ext ω
            simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
            intro hω
            linarith [hlt_pt ω hω]
          rw [Measure.restrict_apply' hE_meas, hsupp]
          exact pos_iff_ne_zero.mpr hPE_ne_zero)
    rw [integral_sub hint_sum.integrableOn hconst_int, setIntegral_const, smul_eq_mul, mul_comm]
      at hsub
    linarith
  have hint_le_mgf : ∫ ω in E, Real.exp (t * ∑ i, X i ω) ∂P ≤ mgf (fun ω => ∑ i, X i ω) P t :=
    setIntegral_le_integral hint_sum (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  -- Product MGF bound using independence.
  have hmgf_le : mgf (fun ω => ∑ i, X i ω) P t ≤ Real.exp (-δ * mean) := by
    have hsum_fn : (fun ω => ∑ i, X i ω) = ∑ i : ι, X i := by
      funext ω; simp [Finset.sum_apply]
    rw [hsum_fn, hindep.mgf_sum hmeas]
    calc ∏ i : ι, mgf (X i) P t
        ≤ ∏ i : ι, Real.exp (P.real {ω | X i ω = 1} * (Real.exp t - 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => mgf_nonneg)
            (fun i _ => mgf_bernoulli_le (hmeas i) (hbern i) t)
      _ = Real.exp (∑ i : ι, P.real {ω | X i ω = 1} * (Real.exp t - 1)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-δ * mean) := by
          rw [← Finset.sum_mul, Real.exp_log hpos1]
          congr 1
          ring
  -- Divide by `exp (t * (1 - δ) * mean) > 0`.
  have hcomb : Real.exp (t * ((1 - δ) * mean)) * P.real E < Real.exp (-δ * mean) :=
    lt_of_lt_of_le (lt_of_lt_of_le hstrict_int hint_le_mgf) hmgf_le
  have hdiv : P.real E < Real.exp (-δ * mean) / Real.exp (t * ((1 - δ) * mean)) :=
    (lt_div_iff₀' (Real.exp_pos _)).mpr hcomb
  refine lt_of_lt_of_eq hdiv ?_
  have hpow : (1 - δ) ^ (1 - δ) = Real.exp ((1 - δ) * t) := by
    rw [Real.rpow_def_of_pos hpos1, mul_comm]
  rw [hpow, ← Real.exp_sub, ← Real.exp_sub, ← Real.exp_mul]
  congr 1
  ring

/-- Combined multiplicative Chernoff lower-tail bound (`thm:chernoff`, `main.tex:723-730`):
`P(∑ X_i < (1 - δ) μ) < exp (-μ δ² / 2)` for independent Bernoulli random variables and
`0 < δ < 1`. -/
theorem chernoff_lower_tail_le_exp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hbern : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let mean : ℝ := ∑ i, P.real {ω | X i ω = 1}
    P.real {ω | ∑ i, X i ω < (1 - δ) * mean} < Real.exp (-(mean * δ ^ 2 / 2)) := by
  intro mean
  have hmean_nonneg : 0 ≤ mean := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  exact lt_of_lt_of_le (chernoff_lower_tail_strict hindep hmeas hbern hδ0 hδ1)
    (chernoff_base_le_exp_sq_div_two hmean_nonneg hδ0.le hδ1)

/-- Finite product `PMF.pi` lower-tail Chernoff bound directly reusing
`Cslib.Probability.PMF.pi_sum_le_one_sub_mul`. -/
theorem chernoff_lower_tail_pmf {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ δ : ℝ} (hμ : μ ≤ ∑ i, ∑ a, (p i a).toReal * score i a) (hδ : 0 ≤ δ) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | ∑ i, score i (outcome i) < (1 - δ) * μ}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 2)) := by
  have hsub : {outcome : ∀ i, α i | ∑ i, score i (outcome i) < (1 - δ) * μ} ⊆
      {outcome : ∀ i, α i | ∑ i, score i (outcome i) ≤ (1 - δ) * μ} := by
    intro outcome h
    exact le_of_lt (Set.mem_ofPred.mp h)
  have hmono := (Cslib.Probability.PMF.pi p).toOuterMeasure.mono hsub
  have hne_top : (Cslib.Probability.PMF.pi p).toOuterMeasure
      {outcome | ∑ i, score i (outcome i) ≤ (1 - δ) * μ} ≠ ⊤ := by
    have hle1 : (Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | ∑ i, score i (outcome i) ≤ (1 - δ) * μ} ≤ 1 := by
      calc _ ≤ (Cslib.Probability.PMF.pi p).toOuterMeasure Set.univ :=
            (Cslib.Probability.PMF.pi p).toOuterMeasure.mono (Set.subset_univ _)
        _ = 1 := by
            rw [PMF.toOuterMeasure_apply]
            simpa only [Set.mem_univ, Set.indicator_univ] using
              (Cslib.Probability.PMF.pi p).tsum_coe
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
  exact (ENNReal.toReal_mono hne_top hmono).trans
    (Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore hμ hδ)

end Papers.arxiv_2405_07949
