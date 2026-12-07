module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Duchi, Saminul Haque, "An
   information-theoretic lower bound in time-uniform estimation", arXiv:2402.08794 (v2),
   https://arxiv.org/abs/2402.08794. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.Statistics.Semiparametric.TangentSpace.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2402_08794.Defs

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2402_08794.Attainability

/-!
# Counterexamples for GLM, Semiparametric, and Boundary Errata in `arXiv:2402.08794v2`

This module constructs self-contained, genuine-carrier Lean 4 counterexamples demonstrating the
remaining three mathematical discrepancies between literal statements in `arXiv:2402.08794v2`
and their sharp repaired counterparts:

1. **Conditional variance typo in `sections/glm-example.tex:43-58`**: `A''(θ | x)` equals
   `Var_θ(T(Y, X) | X = x)` rather than `Var_θ(Y | X = x)` (`glm_conditional_variance_typo`).
2. **QMD without quadratic KL expansion in `sections/semiparametric-example.tex:19`**: a curve
   differentiable in quadratic mean at `P` can fail `P ≪ P_h` and satisfy `klDiv P P_h = ∞` for
   all nonzero `h` near `0` (`qmd_without_kl_quadratic_expansion`).
3. **Domain boundary at `n = 1` in Proposition 5 (`sections/attainability.tex:44-77`)**:
   `log_2(1) = 0` places `log(log_2 1)` outside `(0, ∞)` (`attainability_n_one_boundary`).

## Main declarations

- `Papers.arxiv_2402_08794.glm_conditional_variance_typo`
- `Papers.arxiv_2402_08794.uniformUnitInterval`
- `Papers.arxiv_2402_08794.truncatedUniformPath`
- `Papers.arxiv_2402_08794.qmd_without_kl_quadratic_expansion`
- `Papers.arxiv_2402_08794.attainability_n_one_boundary`

## Source correspondence

- `arXiv:2402.08794v2`:
  - `sections/glm-example.tex:43-58`: `glm_conditional_variance_typo`.
  - `sections/semiparametric-example.tex:19`: `qmd_without_kl_quadratic_expansion`.
  - `sections/attainability.tex:44-77`:
    `attainability_n_one_boundary`.

## Formalization Notes

All three theorems in this module formalize concrete counterexamples to the literal source
statements above.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_08794

section Erratum4GLMConditionalVariance

/-- **Erratum 4 (`sections/glm-example.tex:43-58`)**:
In the one-parameter conditional exponential family $p_\theta(y \mid x) = \exp(\theta T(y, x) -
A(\theta \mid x))$, the second derivative $A''(\theta \mid x)$ equals
$\mathrm{Var}_\theta(T(Y, X) \mid X = x)$ rather than $\mathrm{Var}_\theta(Y \mid X = x)$.
With $T(y, x) = 20 y$ for $y \in \{0, 1\}$, $A''(0 \mid x) = 100 \ne 1/4 =
\mathrm{Var}_0(Y \mid X = x)$, and the doubling inverse-logit estimator achieves an error rate
strictly smaller than the literal Corollary bound
$\frac{1}{4}\sqrt{\frac{(1-\alpha)\log\log n}{M n}}$ for all sufficiently large $n$. -/
theorem glm_conditional_variance_typo :
    let Y_val : Bool → ℝ := fun y ↦ if y then 1 else 0
    let T : Bool → ℝ → ℝ := fun y _ ↦ 20 * Y_val y
    let μ : Measure Bool := Measure.count
    let P_cond : ℝ → Measure Bool := fun θ ↦ μ.tilted (fun y ↦ θ * T y 0)
    let P_glm : ℝ → Measure (ℝ × Bool) := fun θ ↦ (Measure.dirac (0 : ℝ)).prod (P_cond θ)
    let θParam : Measure (ℝ × Bool) → ℝ := fun ν ↦
      (1 / 20 : ℝ) * Real.log (ν.real {p : ℝ × Bool | p.2 = true} /
        (1 - ν.real {p : ℝ × Bool | p.2 = true}))
    let M_lit : ℝ := ∫ x : ℝ, ProbabilityTheory.variance Y_val (μ.tilted (fun y ↦ 0 * T y x))
      ∂(Measure.dirac (0 : ℝ))
    iteratedDeriv 2 (ProbabilityTheory.cgf (fun y ↦ T y 0) μ) 0 ≠
        ProbabilityTheory.variance Y_val (P_cond 0) ∧
      ∃ (α : ℝ) (t : ℕ → ℝ) (θHat : (n : ℕ) → (Fin n → ℝ × Bool) → ℝ),
        α ∈ Set.Ioo (0 : ℝ) 1 ∧
        IsTimeUniformEstimator (P_glm '' Set.Icc (-1 / 80 : ℝ) (1 / 80)) θParam α t θHat ∧
        ¬ (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
          (1 / 4 : ℝ) * Real.sqrt ((1 - α) * Real.log (Real.log (n : ℝ)) / (M_lit * (n : ℝ))) ≤
            t n) := by
  dsimp only
  let Y_val : Bool → ℝ := fun y ↦ if y then 1 else 0
  let T₀ : Bool → ℝ := fun y ↦ 20 * Y_val y
  let μ : Measure Bool := Measure.count
  let P_cond : ℝ → Measure Bool := fun θ ↦ μ.tilted (fun y ↦ θ * T₀ y)
  let P_glm : ℝ → Measure (ℝ × Bool) := fun θ ↦ (Measure.dirac (0 : ℝ)).prod (P_cond θ)
  let θParam : Measure (ℝ × Bool) → ℝ := fun ν ↦
    (1 / 20 : ℝ) * Real.log (ν.real {p : ℝ × Bool | p.2 = true} /
      (1 - ν.real {p : ℝ × Bool | p.2 = true}))
  have huniv : ProbabilityTheory.integrableExpSet T₀ μ = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Integrable.of_finite
  have hθ_int : ∀ θ : ℝ, θ ∈ interior (ProbabilityTheory.integrableExpSet T₀ μ) := fun θ ↦ by
    rw [huniv, interior_univ]; trivial
  have hP0_prob : IsProbabilityMeasure (P_cond 0) := isProbabilityMeasure_tilted_mul (hθ_int 0)
  have hY_memLp : MemLp Y_val 2 (P_cond 0) :=
    MemLp.of_bound (Measurable.aestronglyMeasurable Measurable.of_discrete) 1
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [Y_val])
  have hY_mean : ∫ b, Y_val b ∂(P_cond 0) = 1 / 2 := by
    rw [ProbabilityTheory.integral_tilted_mul_eq_mgf, ProbabilityTheory.mgf_zero',
      Measure.count_real_univ, Nat.card_eq_fintype_card, Fintype.card_bool, integral_count,
      Fintype.sum_bool]
    norm_num [Y_val]
  have hY_var : ProbabilityTheory.variance Y_val (P_cond 0) = 1 / 4 := by
    rw [ProbabilityTheory.variance_eq_integral hY_memLp.aemeasurable, hY_mean,
      ProbabilityTheory.integral_tilted_mul_eq_mgf, ProbabilityTheory.mgf_zero',
      Measure.count_real_univ, Nat.card_eq_fintype_card, Fintype.card_bool, integral_count,
      Fintype.sum_bool]
    norm_num [Y_val]
  have hT_memLp : MemLp T₀ 2 (P_cond 0) :=
    MemLp.of_bound (Measurable.aestronglyMeasurable Measurable.of_discrete) 20
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [T₀, Y_val])
  have hT_mean : ∫ b, T₀ b ∂(P_cond 0) = 10 := by
    rw [ProbabilityTheory.integral_tilted_mul_eq_mgf, ProbabilityTheory.mgf_zero',
      Measure.count_real_univ, Nat.card_eq_fintype_card, Fintype.card_bool, integral_count,
      Fintype.sum_bool]
    norm_num [T₀, Y_val]
  have hT_var : ProbabilityTheory.variance T₀ (P_cond 0) = 100 := by
    rw [ProbabilityTheory.variance_eq_integral hT_memLp.aemeasurable, hT_mean,
      ProbabilityTheory.integral_tilted_mul_eq_mgf, ProbabilityTheory.mgf_zero',
      Measure.count_real_univ, Nat.card_eq_fintype_card, Fintype.card_bool, integral_count,
      Fintype.sum_bool]
    norm_num [T₀, Y_val]
  have hderiv2 : iteratedDeriv 2 (ProbabilityTheory.cgf T₀ μ) 0 = 100 := by
    rw [← ProbabilityTheory.variance_tilted_mul (hθ_int 0), hT_var]
  refine ⟨by rw [hderiv2, hY_var]; norm_num, 1 / 64, ?_⟩
  let t_p : ℕ → ℝ := fun n ↦ Real.sqrt (4 * ((1 / 2 : ℝ≥0) : ℝ) ^ 2 *
    (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (2 / (1 / 64 : ℝ)) + 1 / 2) / (n : ℝ))
  let t : ℕ → ℝ := fun n ↦ (1 / 3 : ℝ) * t_p n
  let clip : ℝ → ℝ := fun u ↦ min (max u (1 / 4)) (3 / 4)
  let logit : ℝ → ℝ := fun u ↦ (1 / 20 : ℝ) * Real.log (u / (1 - u))
  let θHat : (n : ℕ) → (Fin n → ℝ × Bool) → ℝ := fun n z ↦
    logit (clip (doublingEstimator sampleMean n (fun i : Fin n ↦ Y_val (z i).2)))
  refine ⟨t, θHat, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [isTimeUniformEstimator_iff]
    refine ⟨fun n ↦ ?_, ?_⟩
    · have hcont : Continuous (fun u : ℝ ↦ logit (clip u)) := by
        have hclip_cont : Continuous clip :=
          (continuous_id.max continuous_const).min continuous_const
        have hratio_cont : Continuous (fun u : ℝ ↦ clip u / (1 - clip u)) := by
          refine hclip_cont.div (continuous_const.sub hclip_cont) fun u ↦ ?_
          have hle : clip u ≤ 3 / 4 := min_le_right _ _
          linarith
        refine continuous_const.mul (hratio_cont.log fun u ↦ ?_)
        have hge : 1 / 4 ≤ clip u := le_min (le_max_right _ _) (by norm_num)
        have hle : clip u ≤ 3 / 4 := min_le_right _ _
        exact div_ne_zero (by linarith) (by linarith)
      exact hcont.measurable.comp ((measurable_doublingEstimator measurable_sampleMean n).comp
        (Measurable.of_eval fun i ↦ by fun_prop))
    · rintro _ ⟨θ, hθ, rfl⟩
      have hPθ_prob : IsProbabilityMeasure (P_cond θ) := isProbabilityMeasure_tilted_mul (hθ_int θ)
      let p : ℝ := Real.exp (20 * θ) / (Real.exp (20 * θ) + 1)
      have hmgf_θ : ProbabilityTheory.mgf T₀ μ θ = Real.exp (20 * θ) + 1 := by
        change ∫ b, Real.exp (θ * T₀ b) ∂(Measure.count : Measure Bool) = _
        rw [integral_count, Fintype.sum_bool]
        simp [T₀, Y_val, mul_comm]
      have htrue_prob : (P_cond θ).real {true} = p := by
        rw [measureReal_def,
          ProbabilityTheory.tilted_mul_apply_eq_ofReal_integral_mgf' (MeasurableSet.singleton true),
          integral_singleton, count_real_singleton, hmgf_θ,
          ENNReal.toReal_ofReal (by positivity)]
        simp [p, T₀, Y_val, mul_comm]
      have hp_bounds : p ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
        have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        have hlt2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          by_contra hgt; push Not at hgt
          have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) hgt.le 4
          rw [h4] at hpow; norm_num at hpow; linarith [Real.exp_one_lt_d9]
        have hexp_hi : Real.exp (20 * θ) ≤ 2 :=
          (Real.exp_le_exp.mpr (by linarith [hθ.2])).trans hlt2
        have hexp_lo : 1 / 2 ≤ Real.exp (20 * θ) := by
          have hinv : 1 / 2 ≤ Real.exp (-(1 / 4 : ℝ)) := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hlt2
          exact hinv.trans (Real.exp_le_exp.mpr (by linarith [hθ.1]))
        have hden : 0 < Real.exp (20 * θ) + 1 := by positivity
        dsimp [p]
        exact ⟨(le_div_iff₀ hden).mpr (by linarith), (div_le_iff₀ hden).mpr (by linarith)⟩
      have hθ_logit : logit p = θ := by
        dsimp [logit]
        have hden : Real.exp (20 * θ) + 1 ≠ 0 := by positivity
        have hratio : p / (1 - p) = Real.exp (20 * θ) := by dsimp [p]; field_simp [hden]; ring
        rw [hratio, Real.log_exp]; ring
      have hθParam_eq : θParam (P_glm θ) = θ := by
        have hset : {q : ℝ × Bool | q.2 = true} = Set.univ ×ˢ ({true} : Set Bool) := by
          ext ⟨x, b⟩; simp
        have hprob_true : (P_glm θ).real {q : ℝ × Bool | q.2 = true} = p := by
          dsimp [P_glm]; rw [hset, measureReal_def, Measure.prod_prod]
          simpa [Measure.real] using htrue_prob
        dsimp [θParam]; rw [hprob_true]; exact hθ_logit
      have hgoal_eq : (1 / 20 : ℝ) * Real.log
          (((fun θ ↦ (Measure.dirac (0 : ℝ)).prod
              (Measure.count.tilted fun y ↦ θ * (20 * if y = true then 1 else 0))) θ).real
            {p : ℝ × Bool | p.2 = true} /
          (1 - ((fun θ ↦ (Measure.dirac (0 : ℝ)).prod
              (Measure.count.tilted fun y ↦ θ * (20 * if y = true then 1 else 0))) θ).real
            {p : ℝ × Bool | p.2 = true})) = θ := hθParam_eq
      rw [hgoal_eq]
      let ν : Measure ℝ := (P_cond θ).map Y_val
      have hν_prob : IsProbabilityMeasure ν :=
        ⟨by dsimp [ν]; rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hν_mean : ∫ u, u ∂ν = p := by
        dsimp [ν]
        rw [integral_map (f := fun u : ℝ ↦ u) Measurable.of_discrete.aemeasurable
            continuous_id.aestronglyMeasurable,
          integral_fintype Integrable.of_finite, Fintype.sum_bool]
        simp [Y_val, htrue_prob]
      have hsubg_ν : HasSubgaussianMGF (fun u : ℝ ↦ u - ∫ x, x ∂ν) ((1 / 2 : ℝ≥0) ^ 2) ν := by
        have hbd : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := by
          dsimp [ν]
          rw [ae_map_iff (p := fun u : ℝ ↦ u ∈ Set.Icc (0 : ℝ) 1)
            Measurable.of_discrete.aemeasurable measurableSet_Icc]
          exact ae_of_all _ fun b ↦ by cases b <;> norm_num [Y_val]
        convert hasSubgaussianMGF_of_mem_Icc (X := id) (a := (0 : ℝ)) (b := 1)
          aemeasurable_id hbd using 3
        · rfl
        · rfl
        · apply NNReal.eq; simp
      have htu := subgaussian_doubling_time_uniform (model := {ν}) (θ := fun μ ↦ ∫ x, x ∂μ)
        (α := 1 / 64) (σ := 1 / 2) (fun _ h ↦ h ▸ hν_prob) (fun _ h ↦ h ▸ hsubg_ν)
        ⟨by norm_num, by norm_num⟩
      have hcov := (isTimeUniformEstimator_iff.mp htu).2 ν rfl
      rw [hν_mean] at hcov
      let φ : (ℕ → ℝ × Bool) → (ℕ → ℝ) := fun ω k ↦ Y_val (ω k).2
      have hφ_meas : Measurable φ := Measurable.of_eval fun k ↦ by fun_prop
      have hmap_iid : (iidLaw (P_glm θ)).map φ = iidLaw ν := by
        rw [iidLaw_def, iidLaw_def]
        have hν_eq : ν = (P_glm θ).map (fun q : ℝ × Bool ↦ Y_val q.2) := by
          change (P_cond θ).map Y_val = _
          rw [← Measure.snd_prod (μ := Measure.dirac (0 : ℝ)) (ν := P_cond θ),
            Measure.snd, Measure.map_map Measurable.of_discrete measurable_snd]; rfl
        simp_rw [hν_eq]
        exact Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ P_glm θ)
          (f := fun (_ : ℕ) (q : ℝ × Bool) ↦ Y_val q.2)
          (fun _ ↦ (Measurable.of_discrete : Measurable Y_val).comp measurable_snd)
      let E_real : Set (ℕ → ℝ) := {u : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n →
        |doublingEstimator sampleMean n (fun i : Fin n ↦ u i) - p| ≤ t_p n}
      have hE_sub : φ ⁻¹' E_real ⊆
          {ω : ℕ → ℝ × Bool | ∀ n : ℕ, 1 ≤ n → |θHat n (fun i : Fin n ↦ ω i) - θ| ≤ t n} := by
        intro ω hω n hn1
        have hpu := hω n hn1
        let u := doublingEstimator sampleMean n (fun i : Fin n ↦ Y_val (ω i).2)
        have hclip_lip : |clip u - p| ≤ |u - p| := by
          dsimp [clip]
          have hp_lo : 1 / 4 ≤ p := by linarith [hp_bounds.1]
          have hp_hi : p ≤ 3 / 4 := by linarith [hp_bounds.2]
          have h1 : -(u - p) ≤ |u - p| := neg_le_abs (u - p)
          have h2 : u - p ≤ |u - p| := le_abs_self (u - p)
          have h3 : 0 ≤ |u - p| := abs_nonneg (u - p)
          rw [abs_le]
          rcases le_total u (1 / 4) with hu1 | hu1
          · rw [max_eq_right hu1, min_eq_left (by norm_num)]; constructor <;> linarith
          · rw [max_eq_left hu1]
            rcases le_total u (3 / 4) with hu2 | hu2
            · rw [min_eq_left hu2]; exact ⟨by linarith, h2⟩
            · rw [min_eq_right hu2]; constructor <;> linarith
        have hclip_mem : clip u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
          dsimp [clip]; exact ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩
        have hlogit_lip : |logit (clip u) - logit p| ≤ (1 / 3 : ℝ) * |clip u - p| := by
          have hderiv_bound : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
              HasDerivAt logit ((1 / 20 : ℝ) / (x * (1 - x))) x ∧
                ‖(1 / 20 : ℝ) / (x * (1 - x))‖ ≤ 1 / 3 := by
            intro x hx
            have hx_pos : 0 < x := by linarith [hx.1]
            have hx1_pos : 0 < 1 - x := by linarith [hx.2]
            have hdiv : HasDerivAt (fun y : ℝ ↦ y / (1 - y)) (1 / (1 - x) ^ 2) x := by
              convert (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) hx1_pos.ne' using 1
              · ext y; simp [div_eq_mul_inv]
              · simp only [id_eq]; ring
            have hlog := (Real.hasDerivAt_log (div_ne_zero hx_pos.ne' hx1_pos.ne')).comp x hdiv
            have hcomp : HasDerivAt logit ((1 / 20 : ℝ) / (x * (1 - x))) x := by
              convert hlog.const_mul (1 / 20 : ℝ) using 1
              · ext y; simp [logit]
              · field_simp [hx_pos.ne', hx1_pos.ne']
            refine ⟨hcomp, ?_⟩
            rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [hx.1, hx.2]
          have hp_mem : p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
            ⟨by linarith [hp_bounds.1], by linarith [hp_bounds.2]⟩
          have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun x hx ↦ (hderiv_bound x hx).1.hasDerivWithinAt)
            (fun x hx ↦ (hderiv_bound x hx).2)
            (convex_Icc (1 / 4 : ℝ) (3 / 4)) hp_mem hclip_mem
          simpa only [Real.norm_eq_abs] using hmv
        dsimp [θHat, t]; rw [← hθ_logit]
        exact hlogit_lip.trans (mul_le_mul_of_nonneg_left (hclip_lip.trans hpu) (by norm_num))
      have hE_meas : MeasurableSet E_real := by
        change MeasurableSet {u : ℕ → ℝ | ∀ n : ℕ, 1 ≤ n →
          |doublingEstimator sampleMean n (fun i : Fin n ↦ u i) - p| ≤ t_p n}
        simp only [Set.ofPred_forall]
        refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun (_ : 1 ≤ n) ↦ ?_
        have hm : Measurable (fun u : ℕ → ℝ ↦
            |doublingEstimator sampleMean n (fun i : Fin n ↦ u i) - p|) :=
          continuous_abs.measurable.comp
            (((measurable_doublingEstimator measurable_sampleMean n).comp
              (Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ))).sub measurable_const)
        exact measurableSet_le hm measurable_const
      have hpre_prob : (iidLaw (P_glm θ)).real (φ ⁻¹' E_real) = (iidLaw ν).real E_real := by
        rw [← hmap_iid, measureReal_def, measureReal_def, Measure.map_apply hφ_meas hE_meas]
      exact hcov.trans (hpre_prob ▸ measureReal_mono hE_sub (measure_ne_top _ _))
  · intro hcontra
    let N₀ : ℕ := Nat.ceil (Real.exp (Real.exp 200)) + 4
    obtain ⟨n, hn, hle⟩ := hcontra N₀
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have hM_eq : (∫ x : ℝ, ProbabilityTheory.variance Y_val (μ.tilted (fun y ↦ 0 * T₀ y))
        ∂(Measure.dirac (0 : ℝ))) = 1 / 4 := by
      change (∫ x : ℝ, ProbabilityTheory.variance Y_val (P_cond 0) ∂(Measure.dirac (0 : ℝ))) = 1 / 4
      rw [integral_dirac, hY_var]
    rw [hM_eq] at hle
    have hlogb_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
        have hlt : Real.exp (1 / 2 : ℝ) < 2 := by
          have hexp1_lt : Real.exp 1 < 4 :=
            lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)
          have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
            rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hlt
      have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
        have hexp1 : Real.exp 1 < (n : ℝ) :=
          lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 4)) hn_ge4
        exact (Real.lt_log_iff_exp_lt hn_pos).mpr hexp1
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      have hmul_ge : (2 * Real.log (n : ℝ)) * (1 / 2 : ℝ) ≤
          (2 * Real.log (n : ℝ)) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (by linarith)
      linarith
    have hexp_le_n : Real.exp (Real.exp 200) ≤ (n : ℝ) := by
      have hceil : Real.exp (Real.exp 200) ≤ (Nat.ceil (Real.exp (Real.exp 200)) : ℝ) :=
        Nat.le_ceil _
      have hcast : (Nat.ceil (Real.exp (Real.exp 200)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp (Real.exp 200)) ≤ n)
      exact hceil.trans hcast
    have hloglog : (200 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
      have hlog1 : Real.exp 200 ≤ Real.log (n : ℝ) :=
        (Real.le_log_iff_exp_le hn_pos).mpr hexp_le_n
      exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 200) hlog1)).mpr hlog1
    have hlog_shift : Real.log (Real.logb 2 (n : ℝ) + 1) ≤ Real.log (Real.log (n : ℝ)) + 1 := by
      have hlogn_ge200 : (200 : ℝ) ≤ Real.log (n : ℝ) :=
        le_trans (by linarith [Real.add_one_le_exp (200 : ℝ)])
          ((Real.le_log_iff_exp_le hn_pos).mpr hexp_le_n)
      have hpos1 : 0 < Real.logb 2 (n : ℝ) + 1 := by
        have : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
        linarith
      have h2_le_e : 2 * Real.log (n : ℝ) + 1 ≤ Real.log (n : ℝ) * Real.exp 1 := by
        have h1 := Real.exp_one_gt_d9
        nlinarith
      calc Real.log (Real.logb 2 (n : ℝ) + 1)
          ≤ Real.log (Real.log (n : ℝ) * Real.exp 1) :=
            Real.log_le_log hpos1 (by linarith)
        _ = Real.log (Real.log (n : ℝ)) + 1 := by
            rw [Real.log_mul (by linarith : Real.log (n : ℝ) ≠ 0) (Real.exp_pos 1).ne',
              Real.log_exp]
    have hlog128_lt : Real.log (2 / (1 / 64 : ℝ)) < 6 := by
      have h128 : (128 : ℝ) < Real.exp 6 := by
        have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        have h2_gt : (7 : ℝ) < Real.exp 2 := by nlinarith
        have h6 : Real.exp 6 = Real.exp 2 * Real.exp 2 * Real.exp 2 := by
          rw [show (6 : ℝ) = 2 + 2 + 2 by norm_num, Real.exp_add, Real.exp_add]
        nlinarith
      rw [show (2 / (1 / 64 : ℝ)) = 128 by norm_num]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h128
    have hsq_lt : (t n) ^ 2 <
        ((1 / 4 : ℝ) * Real.sqrt ((1 - (1 / 64 : ℝ)) * Real.log (Real.log (n : ℝ)) /
          ((1 / 4 : ℝ) * (n : ℝ)))) ^ 2 := by
      dsimp [t, t_p]
      have harg_t : 0 ≤ 4 * (1 / 2 : ℝ) ^ 2 *
          (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (2 / (1 / 64 : ℝ)) + 1 / 2) /
          (n : ℝ) := by
        have : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by linarith)
        have : 0 ≤ Real.log (Real.logb 2 (n : ℝ) + 1) := Real.log_nonneg (by linarith)
        have : 0 ≤ Real.log (2 / (1 / 64 : ℝ)) := Real.log_nonneg (by norm_num)
        positivity
      have harg_lb : 0 ≤ (1 - (1 / 64 : ℝ)) * Real.log (Real.log (n : ℝ)) /
          ((1 / 4 : ℝ) * (n : ℝ)) := by positivity
      rw [mul_pow, Real.sq_sqrt harg_t, mul_pow, Real.sq_sqrt harg_lb]
      have hsimp_lhs : ((1 / 3 : ℝ) ^ 2 * (4 * (1 / 2 : ℝ) ^ 2 *
          (2 * Real.log (Real.logb 2 (n : ℝ) + 1) + Real.log (2 / (1 / 64 : ℝ)) + 1 / 2) /
          (n : ℝ))) =
          ((1 / 9 : ℝ) * (2 * Real.log (Real.logb 2 (n : ℝ) + 1) +
            Real.log (2 / (1 / 64 : ℝ)) + 1 / 2)) * (n : ℝ)⁻¹ := by
        norm_num [div_eq_mul_inv]; ring
      have hsimp_rhs : ((1 / 4 : ℝ) ^ 2 * ((1 - (1 / 64 : ℝ)) * Real.log (Real.log (n : ℝ)) /
          ((1 / 4 : ℝ) * (n : ℝ)))) =
          ((63 / 256 : ℝ) * Real.log (Real.log (n : ℝ))) * (n : ℝ)⁻¹ := by
        norm_num [div_eq_mul_inv, mul_inv]; ring
      rw [hsimp_lhs, hsimp_rhs]
      refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hn_pos)
      nlinarith
    have hsq_le : ((1 / 4 : ℝ) * Real.sqrt ((1 - (1 / 64 : ℝ)) * Real.log (Real.log (n : ℝ)) /
        ((1 / 4 : ℝ) * (n : ℝ)))) ^ 2 ≤ (t n) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hle 2
    linarith

end Erratum4GLMConditionalVariance

section Erratum5QMDWithoutKL

/-- The uniform Borel probability measure `Uniform(0, 1]` on `ℝ`. -/
noncomputable def uniformUnitInterval : Measure ℝ :=
  Measure.restrict volume (Set.Ioc (0 : ℝ) 1)

lemma uniformUnitInterval_def :
    uniformUnitInterval = Measure.restrict volume (Set.Ioc (0 : ℝ) 1) := by rfl

instance instIsProbabilityMeasure_uniformUnitInterval :
    IsProbabilityMeasure uniformUnitInterval where
  measure_univ := by simp [uniformUnitInterval, Real.volume_Ioc]

/-- Local path `P_h = Uniform(h⁴, 1]` for `0 < |h| < 1` (and `Uniform(0, 1]` otherwise). -/
noncomputable def truncatedUniformPath (h : ℝ) : Measure ℝ :=
  if h = 0 ∨ 1 ≤ |h| then uniformUnitInterval
  else ENNReal.ofReal ((1 - h ^ 4)⁻¹) • Measure.restrict volume (Set.Ioc (h ^ 4) 1)

lemma truncatedUniformPath_def (h : ℝ) :
    truncatedUniformPath h =
      if h = 0 ∨ 1 ≤ |h| then uniformUnitInterval
      else ENNReal.ofReal ((1 - h ^ 4)⁻¹) • Measure.restrict volume (Set.Ioc (h ^ 4) 1) := by rfl

/-- **Erratum 5 (`sections/semiparametric-example.tex:19`)**:
Differentiability in quadratic mean (`HasDQMScoreAt P_path P g`) does NOT imply the Kullback–Leibler
quadratic expansion `klDiv P P_h = (h² / 2) ∫ g² dP + o(h²)`: on `ℝ` with `P = Uniform(0, 1]` and
`P_h = Uniform(h⁴, 1]` for `0 < |h| < 1`, `P_path` is QMD at `P` with score `g = 0`, yet
`¬ (P ≪ P_h)` and `klDiv P P_h = ∞` for every `0 < |h| < 1`. -/
theorem qmd_without_kl_quadratic_expansion :
    HasDQMScoreAt truncatedUniformPath uniformUnitInterval (0 : Lp ℝ 2 uniformUnitInterval) ∧
      ∀ h : ℝ, 0 < |h| → |h| < 1 → klDiv uniformUnitInterval (truncatedUniformPath h) = ⊤ := by
  have hprob_near : ∀ᶠ h : ℝ in 𝓝 0, IsProbabilityMeasure (truncatedUniformPath h) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    dsimp [truncatedUniformPath]
    split_ifs with hcond
    · infer_instance
    · refine ⟨?_⟩
      have hh4_lt : h ^ 4 < 1 := by
        have hsq : h ^ 2 < 1 := by nlinarith [abs_nonneg h, sq_abs h]
        nlinarith [sq_nonneg h]
      have h1h4_pos : 0 < 1 - h ^ 4 := by linarith
      simp [Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1h4_pos.le),
        inv_mul_cancel₀ h1h4_pos.ne']
  refine ⟨⟨by simp [truncatedUniformPath], hprob_near, ?_⟩, ?_⟩
  · have hrem_le : ∀ᶠ h : ℝ in 𝓝[≠] (0 : ℝ),
        0 ≤ h⁻¹ ^ 2 * dqmRemainderSq uniformUnitInterval (truncatedUniformPath h) h 0 ∧
          h⁻¹ ^ 2 * dqmRemainderSq uniformUnitInterval (truncatedUniformPath h) h 0 ≤
            2 * h ^ 2 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one),
        self_mem_nhdsWithin] with h hh hne
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have hcond : ¬ (h = 0 ∨ 1 ≤ |h|) := by push Not; exact ⟨hne, hh⟩
      have hP_eq : truncatedUniformPath h =
          ENNReal.ofReal ((1 - h ^ 4)⁻¹) • Measure.restrict volume (Set.Ioc (h ^ 4) 1) := by
        simp [truncatedUniformPath, hcond]
      have hh4_pos : 0 < h ^ 4 := by
        rw [show h ^ 4 = (h ^ 2) ^ 2 by ring]
        exact pow_pos (sq_pos_of_ne_zero hne) 2
      have hh4_lt : h ^ 4 < 1 := by
        have hsq : h ^ 2 < 1 := by nlinarith [abs_nonneg h, sq_abs h]
        nlinarith [sq_nonneg h]
      have h1h4_pos : 0 < 1 - h ^ 4 := by linarith
      have hprob_h : IsProbabilityMeasure (truncatedUniformPath h) := by
        rw [hP_eq]
        refine ⟨?_⟩
        simp [Real.volume_Ioc, ← ENNReal.ofReal_mul (inv_nonneg.mpr h1h4_pos.le),
          inv_mul_cancel₀ h1h4_pos.ne']
      have hac1 : uniformUnitInterval ≪ volume := Measure.restrict_le_self.absolutelyContinuous
      have hac2 : truncatedUniformPath h ≪ volume := by
        rw [hP_eq]
        exact Measure.AbsolutelyContinuous.smul_left Measure.restrict_le_self.absolutelyContinuous _
      rw [dqmRemainderSq_eq_integral_of_ac hac1 hac2]
      have hrn1 : uniformUnitInterval.rnDeriv volume =ᵐ[volume]
          (Set.Ioc (0 : ℝ) 1).indicator 1 := by
        filter_upwards [Measure.rnDeriv_restrict volume volume (s := Set.Ioc (0 : ℝ) 1)
            measurableSet_Ioc, Measure.rnDeriv_self (volume : Measure ℝ)] with x hx1 hx2
        rw [uniformUnitInterval, hx1]
        by_cases hx_mem : x ∈ Set.Ioc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hx_mem, hx2, Pi.one_apply]
        · rw [Set.indicator_of_notMem hx_mem, Set.indicator_of_notMem hx_mem]
      have hrn2 : (truncatedUniformPath h).rnDeriv volume =ᵐ[volume]
          (Set.Ioc (h ^ 4) 1).indicator (fun _ ↦ ENNReal.ofReal ((1 - h ^ 4)⁻¹)) := by
        rw [hP_eq]
        refine (Measure.rnDeriv_smul_left _ _ _).trans ?_
        filter_upwards [Measure.rnDeriv_restrict volume volume (s := Set.Ioc (h ^ 4) 1)
            measurableSet_Ioc, Measure.rnDeriv_self (volume : Measure ℝ)] with x hx1 hx2
        rw [Pi.smul_apply, hx1, ENNReal.smul_def, smul_eq_mul]
        by_cases hx_mem : x ∈ Set.Ioc (h ^ 4) 1
        · rw [Set.indicator_of_mem hx_mem, Set.indicator_of_mem hx_mem, hx2, mul_one]
          rfl
        · rw [Set.indicator_of_notMem hx_mem, Set.indicator_of_notMem hx_mem, mul_zero]
      have hint_eq :
          ∫ x, (√(((truncatedUniformPath h).rnDeriv volume x).toReal) -
            √((uniformUnitInterval.rnDeriv volume x).toReal) -
            (h / 2) * (0 : Lp ℝ 2 uniformUnitInterval) x *
              √((uniformUnitInterval.rnDeriv volume x).toReal)) ^ 2 ∂volume =
          ∫ x, ((Set.Ioc (0 : ℝ) (h ^ 4)).indicator (fun _ ↦ (1 : ℝ)) x +
            (Set.Ioc (h ^ 4) 1).indicator
              (fun _ ↦ (√((1 - h ^ 4)⁻¹) - 1) ^ 2) x) ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards [hrn1, hrn2] with x hx1 hx2
        rw [hx1, hx2]
        by_cases hx0 : x ≤ 0
        · simp [show x ∉ Set.Ioc (0 : ℝ) 1 by simp [hx0],
            show x ∉ Set.Ioc (h ^ 4) 1 by simp [show x ≤ h ^ 4 by linarith],
            show x ∉ Set.Ioc (0 : ℝ) (h ^ 4) by simp [hx0]]
        · push Not at hx0
          by_cases hxh : x ≤ h ^ 4
          · simp [show x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hx0, hxh.trans hh4_lt.le⟩,
              show x ∉ Set.Ioc (h ^ 4) 1 by simp [hxh],
              show x ∈ Set.Ioc (0 : ℝ) (h ^ 4) from ⟨hx0, hxh⟩]
          · push Not at hxh
            by_cases hx1_le : x ≤ 1
            · simp [show x ∈ Set.Ioc (0 : ℝ) 1 from ⟨hx0, hx1_le⟩,
                show x ∈ Set.Ioc (h ^ 4) 1 from ⟨hxh, hx1_le⟩,
                show x ∉ Set.Ioc (0 : ℝ) (h ^ 4) by simp [not_le.mpr hxh],
                ENNReal.toReal_ofReal (inv_nonneg.mpr h1h4_pos.le)]
            · push Not at hx1_le
              simp [show x ∉ Set.Ioc (0 : ℝ) 1 by simp [not_le.mpr hx1_le],
                show x ∉ Set.Ioc (h ^ 4) 1 by simp [not_le.mpr hx1_le],
                show x ∉ Set.Ioc (0 : ℝ) (h ^ 4) by simp [not_le.mpr (hh4_lt.trans hx1_le)]]
      rw [hint_eq, integral_add (integrable_indicator_iff measurableSet_Ioc |>.mpr
            (integrableOn_const (by simp [Real.volume_Ioc])))
          (integrable_indicator_iff measurableSet_Ioc |>.mpr
            (integrableOn_const (by simp [Real.volume_Ioc]))),
        integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
        setIntegral_const, setIntegral_const, Measure.real, Measure.real,
        Real.volume_Ioc, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hh4_pos.le,
        ENNReal.toReal_ofReal h1h4_pos.le, smul_eq_mul, smul_eq_mul, mul_one]
      have hsqrt_pos : 0 < √(1 - h ^ 4) := Real.sqrt_pos.mpr h1h4_pos
      have hsq_sqrt : (√(1 - h ^ 4)) ^ 2 = 1 - h ^ 4 := Real.sq_sqrt h1h4_pos.le
      have halg : h ^ 4 + (1 - h ^ 4) * (√((1 - h ^ 4)⁻¹) - 1) ^ 2 = 2 - 2 * √(1 - h ^ 4) := by
        rw [Real.sqrt_inv]
        have hne_s : √(1 - h ^ 4) ≠ 0 := hsqrt_pos.ne'
        calc h ^ 4 + (1 - h ^ 4) * ((√(1 - h ^ 4))⁻¹ - 1) ^ 2
            = h ^ 4 + (√(1 - h ^ 4)) ^ 2 * ((√(1 - h ^ 4))⁻¹ - 1) ^ 2 := by rw [hsq_sqrt]
          _ = h ^ 4 + (1 - √(1 - h ^ 4)) ^ 2 := by
              have : √(1 - h ^ 4) * ((√(1 - h ^ 4))⁻¹ - 1) = 1 - √(1 - h ^ 4) := by
                field_simp [hne_s]
              nlinarith
          _ = 2 - 2 * √(1 - h ^ 4) := by linarith [hsq_sqrt]
      rw [halg]
      have hsqrt_lb : 1 - h ^ 4 ≤ √(1 - h ^ 4) := by
        calc 1 - h ^ 4 = √((1 - h ^ 4) ^ 2) := (Real.sqrt_sq h1h4_pos.le).symm
          _ ≤ √(1 - h ^ 4) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (h ^ 4)])
      have hsqrt_ub : √(1 - h ^ 4) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_⟩
      calc h⁻¹ ^ 2 * (2 - 2 * √(1 - h ^ 4))
          ≤ h⁻¹ ^ 2 * (2 * h ^ 4) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = 2 * h ^ 2 := by field_simp [hne]
    have hlim_rhs : Tendsto (fun h : ℝ ↦ 2 * h ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun h : ℝ ↦ 2 * h ^ 2) := by fun_prop
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (hrem_le.mono fun _ h ↦ h.1) (hrem_le.mono fun _ h ↦ h.2)
  · intro h habs0 habs1
    have hne : h ≠ 0 := abs_pos.mp habs0
    have hcond : ¬ (h = 0 ∨ 1 ≤ |h|) := by push Not; exact ⟨hne, habs1⟩
    have hh4_pos : 0 < h ^ 4 := by
      rw [show h ^ 4 = (h ^ 2) ^ 2 by ring]
      exact pow_pos (sq_pos_of_ne_zero hne) 2
    have hh4_lt : h ^ 4 < 1 := by
      have hsq : h ^ 2 < 1 := by nlinarith [sq_abs h]
      nlinarith [sq_nonneg h]
    refine klDiv_of_not_ac fun hac ↦ ?_
    have hnull : (truncatedUniformPath h) (Set.Ioc (0 : ℝ) (h ^ 4)) = 0 := by
      simp only [truncatedUniformPath, hcond, ↓reduceIte, smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Ioc]
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (h ^ 4)) (Set.Ioc (h ^ 4) 1) := by
        rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
      rw [hdisj.inter_eq, measure_empty, mul_zero]
    have hpos_m : uniformUnitInterval (Set.Ioc (0 : ℝ) (h ^ 4)) = ENNReal.ofReal (h ^ 4) := by
      simp only [uniformUnitInterval, Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hh4_lt.le), Real.volume_Ioc, sub_zero]
    have h0 := hac hnull
    rw [hpos_m, ENNReal.ofReal_eq_zero] at h0
    linarith

end Erratum5QMDWithoutKL

section Erratum6AttainabilityBoundary

/-- **Erratum 6 (`sections/attainability.tex:44-77`)**:
At $n = 1$, $\log_2(1) = 0$ lies outside $(0, \infty)$, so $\log \log_2 n$ is undefined at $n = 1$
(and the Basel series $\frac{6}{\pi^2} \sum_{k=1}^\infty \frac{\alpha}{k^2} = \alpha$ allocates
budget exclusively to powers $2^k$ with $k \ge 1$, i.e., $n \ge 2$). For every $n \ge 2$,
$\log_2 n \ge 1 > 0$. -/
theorem attainability_n_one_boundary :
    Real.logb 2 ((1 : ℕ) : ℝ) = 0 ∧
      Real.logb 2 ((1 : ℕ) : ℝ) ∉ Set.Ioi (0 : ℝ) ∧
      ∀ n : ℕ, 2 ≤ n → (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  refine ⟨by simp, by simp, fun n hn ↦ ?_⟩
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [← Real.logb_self_eq_one h2_gt]
  exact (Real.logb_le_logb h2_gt (by norm_num) hn_pos).mpr hn_ge2

end Erratum6AttainabilityBoundary

end Papers.arxiv_2402_08794
