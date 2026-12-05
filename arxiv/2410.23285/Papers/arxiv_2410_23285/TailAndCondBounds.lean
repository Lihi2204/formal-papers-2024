module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Posterior Moment Bounds, Typical-Set Tails, and Terminal KL Bound

Formalizes the general polynomial posterior moment bound (`moment_sub_smul_pow_posterior_le`),
the repaired conditional moment and score bounds of `lem:bound_cond`
(`eq:bound_cond`, `eq:bound_cond_score_fn`), assumptions `Assu:distribution` and `Assu:score-error`,
the typical set `typicalSet` (`eq:def-E-t`) with a complete proof of the tail bound
`prob_not_mem_typicalSet_le` (`[li2024d, A.18b]`), and the repaired terminal KL bound
(`eq:KL-step-T`) in `arXiv:2410.23285v3`.

## Main declarations

* `exists_closedBall_measure_ge_half`, `moment_sub_smul_pow_posterior_le`,
  `moment_sub_smul_pow_posterior_schedule_le`
* `posterior_sub_smul_pow_le_of_neg_log_density`, `norm_tildeScore_le_of_neg_log_density`,
  `tau_rpow_lb`, `schedule_tau_rpow_lb`
* `MomentAssumption`, `ScoreAssumption`, `typicalSet`, `measurableSet_typicalSet`,
  `stdGaussian_norm_gt_le_exp`, `stdGaussian_norm_gt_le`, `prob_not_mem_typicalSet_le`
* `neg_log_one_sub_sub_le_sq`, `klDiv_forwardLaw_top_le`, `klDiv_forwardLaw_top_le_rpow`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### General polynomial posterior moment bound -/

section PosteriorMoments

/-- Every Borel probability measure on a pseudometric space gives mass at least `1 / 2` to some
integer-radius closed ball centered at `0`. -/
theorem exists_closedBall_measure_ge_half {E : Type*} [PseudoMetricSpace E] [Zero E]
    [MeasurableSpace E] (P₀ : Measure E) [IsProbabilityMeasure P₀] :
    ∃ R₀ : ℕ, (1 / 2 : ℝ≥0∞) ≤ P₀ (Metric.closedBall 0 R₀) := by
  have hunion : (⋃ R : ℕ, Metric.closedBall (0 : E) (R : ℝ)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦
      let ⟨R, hR⟩ := exists_nat_ge (dist x 0); Set.mem_iUnion.mpr ⟨R, hR⟩
  have htend := tendsto_measure_iUnion_atTop (μ := P₀) (fun _ _ h ↦
    Metric.closedBall_subset_closedBall (Nat.cast_le.mpr h) :
      Monotone fun R : ℕ ↦ Metric.closedBall (0 : E) (R : ℝ))
  rw [hunion, measure_univ] at htend
  obtain ⟨R₀, hR₀⟩ := ((tendsto_order.1 htend).1 (1 / 2) (by norm_num)).exists
  exact ⟨R₀, hR₀.le⟩

private lemma pow_mul_exp_neg_div_four_le {τ u : ℝ} (hτ : 0 < τ) (hu : 0 ≤ u) (k : ℕ) :
    u ^ k * Real.exp (-u ^ 2 / (4 * τ)) ≤
      2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2) := by
  set v : ℝ := u / (2 * √τ)
  have hsq : u ^ 2 / (4 * τ) = v ^ 2 := by simp only [v, div_pow, mul_pow, Real.sq_sqrt hτ.le]; ring
  have hv_bd : v ^ k * Real.exp (-v ^ 2) ≤ 1 + (Nat.factorial k : ℝ) := by
    rcases le_total v 1 with hv1 | hv1
    · have h1 : v ^ k * Real.exp (-v ^ 2) ≤ 1 * 1 := mul_le_mul
        (pow_le_one₀ (div_nonneg hu (by positivity)) hv1)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg v))) (Real.exp_pos _).le zero_le_one
      linarith [Nat.cast_nonneg (α := ℝ) k.factorial]
    · have h1 : v ^ k ≤ (v ^ 2) ^ k := by rw [← pow_mul]; exact pow_le_pow_right₀ hv1 (by omega)
      have h2 := Real.pow_div_factorial_le_exp (v ^ 2) (sq_nonneg v) k
      rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at h2
      have h3 : (v ^ 2) ^ k * Real.exp (-v ^ 2) ≤ (Nat.factorial k : ℝ) := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
      exact ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3).trans
        (le_add_of_nonneg_left zero_le_one)
  have hpow : (2 * √τ) ^ k = 2 ^ k * τ ^ ((k : ℝ) / 2) := by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (τ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hτ.le]
    congr 2; ring
  have hu_eq : u = 2 * √τ * v := by simp only [v]; field_simp [(Real.sqrt_pos.mpr hτ).ne']
  calc u ^ k * Real.exp (-u ^ 2 / (4 * τ))
      = (2 * √τ * v) ^ k * Real.exp (-v ^ 2) := by rw [neg_div, hsq]; nth_rw 1 [hu_eq]
    _ = (2 * √τ) ^ k * (v ^ k * Real.exp (-v ^ 2)) := by rw [mul_pow]; ring
    _ ≤ (2 * √τ) ^ k * (1 + (Nat.factorial k : ℝ)) :=
        mul_le_mul_of_nonneg_left hv_bd (by positivity)
    _ = 2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2) := by rw [hpow]; ring

private lemma integral_sub_smul_pow_posterior_split {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {R B_out : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B_out)
    (hOut : ∀ x₀, R < ‖x - √(1 - τ) • x₀‖ →
      postWeight τ x x₀ / (∫ u, postWeight τ x u ∂P₀) * ‖x - √(1 - τ) • x₀‖ ^ k ≤ B_out) :
    ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) ≤ R ^ k + B_out := by
  have hτ0 : 0 < τ := hτ.1
  have : IsProbabilityMeasure (posterior P₀ τ x) := isProbabilityMeasure_posterior P₀ hτ x
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x₀ ↦ ‖x - √(1 - τ) • x₀‖ ^ k
  set S : Set (EuclideanSpace ℝ (Fin d)) := {x₀ | ‖x - √(1 - τ) • x₀‖ ≤ R}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hin_le : ∫ x₀ in S, f x₀ ∂(posterior P₀ τ x) ≤ R ^ k := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) k)
      (integrable_const (R ^ k))
      (ae_restrict_of_forall_mem hS fun x₀ hx₀ ↦ pow_le_pow_left₀ (norm_nonneg _) hx₀ k)).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (pow_nonneg hR k)
      ((measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ)
  set Z : ℝ := ∫ u, postWeight τ x u ∂P₀
  have hpost_prod : Integrable (fun x₀ ↦ postWeight τ x x₀ * Sᶜ.indicator f x₀) P₀ := by
    refine Integrable.of_bound ((continuous_postWeight_snd τ x).measurable.mul
        ((by fun_prop : Continuous f).measurable.indicator hS.compl)).aestronglyMeasurable
      (1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k) (ae_of_all _ fun x₀ ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (postWeight_pos τ x x₀).le
      (Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (norm_nonneg _) k) x₀))]
    by_cases hx₀ : x₀ ∈ Sᶜ
    · simp only [Set.indicator_of_mem hx₀, postWeight_def]
      rw [mul_comm]; exact norm_pow_mul_exp_neg_sq_le hτ0 k (x - √(1 - τ) • x₀)
    · simp only [Set.indicator_of_notMem hx₀, mul_zero]; positivity
  have hout_le : ∫ x₀ in Sᶜ, f x₀ ∂(posterior P₀ τ x) ≤ B_out := by
    rw [← integral_indicator hS.compl, integral_posterior_eq P₀ hτ0 x (Sᶜ.indicator f),
      smul_eq_mul, ← integral_const_mul]
    refine (integral_mono (hpost_prod.const_mul Z⁻¹) (integrable_const B_out) fun x₀ ↦ ?_).trans
      (by simp [integral_const, probReal_univ])
    by_cases hx₀ : x₀ ∈ Sᶜ
    · rw [Set.indicator_of_mem hx₀]
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hOut x₀ (not_le.mp hx₀)
    · simp only [Set.indicator_of_notMem hx₀, mul_zero]; exact hB
  rw [← integral_add_compl hS (integrable_sub_smul_pow_posterior P₀ hτ0 x k)]
  exact add_le_add hin_le hout_le

/-- General polynomial moment bound for the Bayes posterior residual `‖x - √(1 - τ) x₀‖^k`
under an arbitrary Borel probability measure `P₀` with a median-radius ball `closedBall 0 R₀`. -/
theorem moment_sub_smul_pow_posterior_le {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {R₀ : ℕ} (hR₀ : (1 / 2 : ℝ≥0∞) ≤ P₀ (Metric.closedBall 0 R₀))
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) ≤
      2 ^ (2 * k) * (‖x‖ ^ k + (R₀ : ℝ) ^ k) +
        2 ^ (k + 1) * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2) := by
  have hτ0 : 0 < τ := hτ.1
  have hs1τ : √(1 - τ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  set r : ℝ := ‖x‖ + (R₀ : ℝ); have hr_nn : 0 ≤ r := by positivity
  set Z : ℝ := ∫ u, postWeight τ x u ∂P₀; have hZ : 0 < Z := integral_postWeight_pos P₀ hτ0 x
  have hZ_lb : (1 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * τ)) ≤ Z := by
    have hball_lb : ∀ u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
        Real.exp (-r ^ 2 / (2 * τ)) ≤ postWeight τ x u := fun u hu ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hu
      have hu_bd : ‖√(1 - τ) • u‖ ≤ R₀ := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact (mul_le_of_le_one_left (norm_nonneg u) hs1τ).trans hu
      have hnorm : ‖x - √(1 - τ) • u‖ ≤ r := (norm_sub_le _ _).trans (add_le_add le_rfl hu_bd)
      rw [postWeight_def, Real.exp_le_exp, div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [norm_nonneg (x - √(1 - τ) • u)]
    have hset : ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀,
        Real.exp (-r ^ 2 / (2 * τ)) ∂P₀ ≤ Z :=
      (setIntegral_mono_on (integrable_const _) (integrable_postWeight P₀ hτ0 x).integrableOn
        measurableSet_closedBall hball_lb).trans (setIntegral_le_integral
          (integrable_postWeight P₀ hτ0 x) (ae_of_all _ fun _ ↦ (postWeight_pos τ x _).le))
    have hP_half : (1 / 2 : ℝ) ≤ P₀.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀) := by
      rw [← ofReal_measureReal (measure_ne_top P₀ _)] at hR₀
      exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp (by simpa using hR₀)
    rw [setIntegral_const, smul_eq_mul] at hset
    exact (mul_le_mul_of_nonneg_right hP_half (Real.exp_pos _).le).trans hset
  have hsplit := integral_sub_smul_pow_posterior_split P₀ hτ x k (R := 2 * r)
    (B_out := 2 ^ (k + 1) * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2))
    (by positivity) (by positivity) fun x₀ hx₀ ↦ by
      set u : ℝ := ‖x - √(1 - τ) • x₀‖; have hu_nn : 0 ≤ u := norm_nonneg _
      have hexp_u : postWeight τ x x₀ ≤
          Real.exp (-r ^ 2 / (2 * τ)) * Real.exp (-u ^ 2 / (4 * τ)) := by
        rw [postWeight_def, ← Real.exp_add, Real.exp_le_exp]
        have hu2 : 4 * r ^ 2 ≤ u ^ 2 := by nlinarith
        rw [show -r ^ 2 / (2 * τ) + -u ^ 2 / (4 * τ) = -(2 * r ^ 2 + u ^ 2) / (4 * τ) by ring,
          show -u ^ 2 / (2 * τ) = -(2 * u ^ 2) / (4 * τ) by ring]
        exact div_le_div_of_nonneg_right (by linarith [sq_nonneg r]) (by positivity)
      have hnum_le : postWeight τ x x₀ * u ^ k ≤ Real.exp (-r ^ 2 / (2 * τ)) *
          (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)) :=
        (mul_le_mul_of_nonneg_right hexp_u (pow_nonneg hu_nn k)).trans_eq (by ring) |>.trans
          (mul_le_mul_of_nonneg_left (pow_mul_exp_neg_div_four_le hτ0 hu_nn k) (Real.exp_pos _).le)
      calc postWeight τ x x₀ / Z * u ^ k = (postWeight τ x x₀ * u ^ k) / Z := by ring
        _ ≤ (Real.exp (-r ^ 2 / (2 * τ)) * (2 ^ k * (1 + (Nat.factorial k : ℝ)) *
              τ ^ ((k : ℝ) / 2))) / ((1 / 2 : ℝ) * Real.exp (-r ^ 2 / (2 * τ))) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hZ_lb
        _ = 2 ^ (k + 1) * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2) := by
            field_simp [(Real.exp_pos _).ne']; ring
  have hsum_pow : (2 * r) ^ k ≤ 2 ^ (2 * k) * (‖x‖ ^ k + (R₀ : ℝ) ^ k) := by
    have hmax : r ≤ 2 * max ‖x‖ (R₀ : ℝ) := by
      simp only [r]; linarith [le_max_left ‖x‖ (R₀ : ℝ), le_max_right ‖x‖ (R₀ : ℝ)]
    have hmax_pow : (max ‖x‖ (R₀ : ℝ)) ^ k ≤ ‖x‖ ^ k + (R₀ : ℝ) ^ k := by
      rcases le_total ‖x‖ (R₀ : ℝ) with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    calc (2 * r) ^ k ≤ (2 * (2 * max ‖x‖ (R₀ : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmax zero_le_two) k
      _ = 2 ^ (2 * k) * (max ‖x‖ (R₀ : ℝ)) ^ k := by
          rw [← mul_assoc, mul_pow, show (2 * 2 : ℝ) ^ k = (2 ^ 2) ^ k by norm_num, ← pow_mul]
      _ ≤ 2 ^ (2 * k) * (‖x‖ ^ k + (R₀ : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hmax_pow (by positivity)
  linarith

/-- Uniform specialization of `moment_sub_smul_pow_posterior_le` across `[τ_{t-1}, τ_t]`. -/
theorem moment_sub_smul_pow_posterior_schedule_le {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {R₀ : ℕ} (hR₀ : (1 / 2 : ℝ≥0∞) ≤ P₀ (Metric.closedBall 0 R₀))
    {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht : 2 ≤ t)
    {r : ℝ} (hr : r ∈ Set.Icc (tauPrev T C₀ C₁ t) (tau T C₀ C₁ t))
    (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ∫ x₀, ‖x - √(1 - r) • x₀‖ ^ k ∂(posterior P₀ r x) ≤
      2 ^ (2 * k) * (‖x‖ ^ k + (R₀ : ℝ) ^ k) + 2 ^ (k + 1) * (1 + (Nat.factorial k : ℝ)) := by
  have hr_pos : 0 < r := (tauPrev_pos hT hC₀ hC₁ hStep ht).trans_le hr.1
  have hr_lt : r < 1 := hr.2.trans_lt (tau_lt_one hT hC₀ hC₁ hStep t)
  have hr_pow : r ^ ((k : ℝ) / 2) ≤ 1 := Real.rpow_le_one hr_pos.le hr_lt.le (by positivity)
  exact (moment_sub_smul_pow_posterior_le P₀ hR₀ ⟨hr_pos, hr_lt⟩ x k).trans
    (by simpa only [mul_one] using (by gcongr : _ + _ * r ^ ((k : ℝ) / 2) ≤ _ + _ * 1))

end PosteriorMoments

/-! ### Repaired `lem:bound_cond` (`eq:bound_cond` and `eq:bound_cond_score_fn`) -/

section BoundCond

/-- Repaired conditional moment bound (`eq:bound_cond`): under `(T : ℝ)^(-c) ≤ τ` and
`-log p̃_τ(x) ≤ θ d log T`, all `k`-th moments of `‖x - √(1 - τ) X₀‖` under `posterior P₀ τ x`
grow at most as `(θ d τ log T)^{k/2}`. -/
theorem posterior_sub_smul_pow_le_of_neg_log_density {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {T : ℕ} {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T) (k : ℕ) :
    ∫ x₀, ‖x - √(1 - τ) • x₀‖ ^ k ∂(posterior P₀ τ x) ≤
      ((2 * c + 6) ^ ((k : ℝ) / 2) + (1 + (Nat.factorial k : ℝ)) * 8 ^ ((k : ℝ) / 2)) *
        (θ * d * τ * Real.log T) ^ ((k : ℝ) / 2) := by
  have hτ0 : 0 < τ := hτ.1
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogT : 1 / 2 ≤ Real.log T := by
    have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
  have hden_lb : (T : ℝ) ^ (-(θ * d)) ≤ tildeDensity P₀ τ x := by
    rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_log (tildeDensity_pos P₀ hτ x), Real.exp_le_exp]
    nlinarith
  set Z : ℝ := ∫ u, postWeight τ x u ∂P₀; have hZ : 0 < Z := integral_postWeight_pos P₀ hτ0 x
  have hZ_eq : tildeDensity P₀ τ x = (2 * π * τ) ^ (-(d : ℝ) / 2) * Z := by
    rw [tildeDensity_eq_integral_gaussian P₀ hτ x]; simp_rw [← postWeight_def]; rfl
  have h2piτ : (T : ℝ) ^ (-c) ≤ 2 * π * τ :=
    hτ_lb.trans (le_mul_of_one_le_left hτ0.le (by linarith [Real.pi_gt_three]))
  have hpre_lb : (T : ℝ) ^ (-(c / 2 * θ * d)) ≤ (2 * π * τ) ^ ((d : ℝ) / 2) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hT_ge1
      (by nlinarith [mul_nonneg hc (Nat.cast_nonneg d)] : -(c / 2 * θ * d) ≤ -(c / 2 * d))
    have h2 : (T : ℝ) ^ (-(c / 2 * d)) = ((T : ℝ) ^ (-c)) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_mul hT_pos.le]; congr 1; ring
    exact h1.trans (h2 ▸ Real.rpow_le_rpow (by positivity) h2piτ (by positivity))
  have hZ_lb : (T : ℝ) ^ (-((c / 2 + 1) * θ * d)) ≤ Z := by
    have hZ_mul : Z = (2 * π * τ) ^ ((d : ℝ) / 2) * tildeDensity P₀ τ x := by
      rw [hZ_eq, ← mul_assoc, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        ← Real.rpow_add (by positivity : 0 < 2 * π * τ), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hZ_mul, show -((c / 2 + 1) * θ * d) = -(c / 2 * θ * d) + -(θ * d) by ring,
      Real.rpow_add hT_pos]
    exact mul_le_mul hpre_lb hden_lb (by positivity) (by positivity)
  set A : ℝ := θ * d * τ * Real.log T; have hA_nn : 0 ≤ A := by positivity
  set R_cond : ℝ := √((2 * c + 6) * A)
  have hR_sq : R_cond ^ 2 = (2 * c + 6) * A := Real.sq_sqrt (by positivity)
  have hR_pow : R_cond ^ k = (2 * c + 6) ^ ((k : ℝ) / 2) * A ^ ((k : ℝ) / 2) := by
    dsimp only [R_cond]
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hA_nn, ← Real.rpow_natCast,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul hA_nn]; congr 2 <;> ring
  have h4τ_le : 4 * τ ≤ 8 * A := by
    have h1 : 1 ≤ θ * d * (2 * Real.log T) := by
      nlinarith [mul_le_mul hθ hd_ge1 zero_le_one (by linarith)]
    calc 4 * τ = 4 * τ * 1 := by ring
      _ ≤ 4 * τ * (θ * d * (2 * Real.log T)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * A := by simp only [A]; ring
  have hsplit := integral_sub_smul_pow_posterior_split P₀ hτ x k (R := R_cond)
    (B_out := (1 + (Nat.factorial k : ℝ)) * 8 ^ ((k : ℝ) / 2) * A ^ ((k : ℝ) / 2))
    (Real.sqrt_nonneg _) (by positivity) fun x₀ hx₀ ↦ by
      set u : ℝ := ‖x - √(1 - τ) • x₀‖
      have hu2 : R_cond ^ 2 < u ^ 2 :=
        pow_lt_pow_left₀ hx₀ (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
      have h_exp_arg : -u ^ 2 / (4 * τ) ≤ -((c / 2 + 3 / 2) * θ * d * Real.log T) := by
        have hR_div : R_cond ^ 2 / (4 * τ) = (c / 2 + 3 / 2) * θ * d * Real.log T := by
          rw [hR_sq]; simp only [A]; field_simp [hτ0.ne']; ring
        rw [neg_div, neg_le_neg_iff, ← hR_div]
        exact div_le_div_of_nonneg_right hu2.le (by positivity)
      have hexp_div_le : Real.exp (-u ^ 2 / (4 * τ)) ≤ Z := by
        refine (Real.exp_le_exp.mpr h_exp_arg).trans ?_
        rw [show -((c / 2 + 3 / 2) * θ * d * Real.log T) =
          Real.log T * -((c / 2 + 3 / 2) * θ * d) by ring, ← Real.rpow_def_of_pos hT_pos]
        exact (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by nlinarith)).trans hZ_lb
      have hpost_split : postWeight τ x x₀ =
          Real.exp (-u ^ 2 / (4 * τ)) * Real.exp (-u ^ 2 / (4 * τ)) := by
        rw [postWeight_def, ← Real.exp_add]; congr 1; ring
      have hτ_le : 2 ^ k * τ ^ ((k : ℝ) / 2) ≤ 8 ^ ((k : ℝ) / 2) * A ^ ((k : ℝ) / 2) := by
        have h4pow := Real.rpow_le_rpow (by positivity) h4τ_le (show 0 ≤ (k : ℝ) / 2 by positivity)
        rw [Real.mul_rpow (by norm_num) hτ0.le, Real.mul_rpow (by norm_num) hA_nn,
          show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul zero_le_two, show (↑(2 : ℕ) : ℝ) * ((k : ℝ) / 2) = (k : ℝ) by
            push_cast; ring, Real.rpow_natCast] at h4pow
        exact h4pow
      calc postWeight τ x x₀ / Z * u ^ k
          = (Real.exp (-u ^ 2 / (4 * τ)) / Z) * (u ^ k * Real.exp (-u ^ 2 / (4 * τ))) := by
            rw [hpost_split]; ring
        _ ≤ 1 * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)) :=
            mul_le_mul ((div_le_one hZ).mpr hexp_div_le)
              (pow_mul_exp_neg_div_four_le hτ0 (norm_nonneg _) k) (by positivity) zero_le_one
        _ ≤ (1 + (Nat.factorial k : ℝ)) * (8 ^ ((k : ℝ) / 2) * A ^ ((k : ℝ) / 2)) := by
            rw [one_mul, mul_comm (2 ^ k), mul_assoc]
            exact mul_le_mul_of_nonneg_left hτ_le (by positivity)
        _ = (1 + (Nat.factorial k : ℝ)) * 8 ^ ((k : ℝ) / 2) * A ^ ((k : ℝ) / 2) := by ring
  rw [hR_pow] at hsplit; linarith

/-- Pointwise score norm bound (`eq:bound_cond_score_fn`) under `-log p̃_τ(x) ≤ θ d log T` and
`(T : ℝ)^(-c) ≤ τ`. -/
theorem norm_tildeScore_le_of_neg_log_density {d : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {T : ℕ} {c θ τ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hc : 0 ≤ c) (hθ : 1 ≤ θ)
    (hτ : τ ∈ Set.Ioo 0 1) (hτ_lb : (T : ℝ) ^ (-c) ≤ τ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ τ x) ≤ θ * d * Real.log T) :
    ‖tildeScore P₀ τ x‖ ≤ (√(2 * c + 6) + 2 * √8) * √(θ * d * Real.log T / τ) := by
  have hτ0 : 0 < τ := hτ.1
  have h1 : ‖tildeScore P₀ τ x‖ ≤ τ⁻¹ * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ∂(posterior P₀ τ x) := by
    rw [tildeScore_eq_tweedie P₀ hτ x, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hτ0)]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hτ0.le)
  have hm := posterior_sub_smul_pow_le_of_neg_log_density P₀ hd hT hc hθ hτ hτ_lb hx 1
  simp only [pow_one, Nat.cast_one, Nat.factorial_one, ← Real.sqrt_eq_rpow] at hm
  have hτ_inv : τ⁻¹ * √τ = (√τ)⁻¹ := by
    field_simp [(Real.sqrt_pos.mpr hτ0).ne']; rw [Real.sq_sqrt hτ0.le]
  have h_arg : τ⁻¹ * √(θ * d * τ * Real.log T) = √(θ * d * Real.log T / τ) := by
    rw [show θ * d * τ * Real.log T = (θ * d * Real.log T) * τ by ring,
      Real.sqrt_mul (by positivity), ← mul_assoc, mul_comm τ⁻¹, mul_assoc, hτ_inv,
      ← div_eq_mul_inv, ← Real.sqrt_div (by positivity)]
  calc ‖tildeScore P₀ τ x‖ ≤ τ⁻¹ * ∫ x₀, ‖x - √(1 - τ) • x₀‖ ∂(posterior P₀ τ x) := h1
    _ ≤ τ⁻¹ * ((√(2 * c + 6) + 2 * √8) * √(θ * d * τ * Real.log T)) := by
        refine mul_le_mul_of_nonneg_left (hm.trans_eq ?_) (inv_nonneg.mpr hτ0.le); ring_nf
    _ = (√(2 * c + 6) + 2 * √8) * √(θ * d * Real.log T / τ) := by rw [mul_left_comm, h_arg]

/-- Polynomial noise-level lower bound `T^{-(2 C₁ + 1)} ≤ τ_t` for the accelerated schedule. -/
theorem tau_rpow_lb {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) (t : ℕ) :
    (T : ℝ) ^ (-(2 * C₁ + 1)) ≤ tau T C₀ C₁ t := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hhalf : (T : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div, inv_le_inv₀ hT_pos zero_lt_two]; exact_mod_cast hT
  calc (T : ℝ) ^ (-(2 * C₁ + 1)) = (T : ℝ) ^ (-1 : ℝ) * (T : ℝ) ^ (-2 * C₁) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
    _ ≤ (1 / 2) * (T : ℝ) ^ (-2 * C₁) := mul_le_mul_of_nonneg_right hhalf (by positivity)
    _ ≤ 1 - alphaBar T C₀ C₁ t := one_sub_alphaBar_ge_half_rpow hT hC₀ hC₁ hStep t
    _ = tau T C₀ C₁ t := (tau_def T C₀ C₁ t).symm

/-- Polynomial noise-level lower bound `T^{-(2 C₁ + 2)} ≤ r` across `[τ_{t-1}, τ_t]`. -/
theorem schedule_tau_rpow_lb {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep4 : C₁ * Real.log T / T ≤ 1 / 4)
    {t : ℕ} (ht : 2 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (tauPrev T C₀ C₁ t) (tau T C₀ C₁ t)) :
    (T : ℝ) ^ (-(2 * C₁ + 2)) ≤ r := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hhalf : (T : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div, inv_le_inv₀ hT_pos zero_lt_two]; exact_mod_cast hT
  calc (T : ℝ) ^ (-(2 * C₁ + 2)) = (T : ℝ) ^ (-1 : ℝ) * (T : ℝ) ^ (-(2 * C₁ + 1)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
    _ ≤ (1 / 2) * tau T C₀ C₁ t :=
        mul_le_mul hhalf (tau_rpow_lb hT hC₀ hC₁ (by linarith) t) (by positivity) (by norm_num)
    _ ≤ tauPrev T C₀ C₁ t := half_tau_le_tauPrev hT (by linarith) hC₁ hStep4 ht
    _ ≤ r := hr.1

end BoundCond

/-! ### Assumptions, typical set, and high-probability tail bounds -/

section TypicalSetAndTails

/-- Target data second-moment assumption (`Assu:distribution`): `E[‖X₀‖²] < T^{C_R}`. -/
def MomentAssumption {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C_R : ℝ) : Prop :=
  Integrable (fun x₀ ↦ ‖x₀‖ ^ 2) P₀ ∧ ∫ x₀, ‖x₀‖ ^ 2 ∂P₀ < (T : ℝ) ^ C_R

/-- Unfolding formula for `MomentAssumption`. -/
theorem momentAssumption_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C_R : ℝ) : MomentAssumption P₀ T C_R ↔
      Integrable (fun x₀ ↦ ‖x₀‖ ^ 2) P₀ ∧ ∫ x₀, ‖x₀‖ ^ 2 ∂P₀ < (T : ℝ) ^ C_R := by
  rw [MomentAssumption]

/-- Characterization of `MomentAssumption`. -/
@[simp] theorem momentAssumption_iff {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C_R : ℝ) : MomentAssumption P₀ T C_R ↔
      Integrable (fun x₀ ↦ ‖x₀‖ ^ 2) P₀ ∧ ∫ x₀, ‖x₀‖ ^ 2 ∂P₀ < (T : ℝ) ^ C_R := by
  rw [MomentAssumption]

/-- `L^2` score-estimation assumption (`Assu:score-error`, `eq:score-error`):
`ε_t² = E_{X_t ~ p_{X_t}}[‖s_t(X_t) - s⋆_t(X_t)‖²]` and `ε_score² = (1/T) ∑_{t=1}^T ε_t²`. -/
def ScoreAssumption {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → ℝ) (ε_score : ℝ) : Prop :=
  (∀ t, 1 ≤ t → t ≤ T → Measurable (s t) ∧
    Integrable (fun x ↦ ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2)
      (forwardLaw P₀ (alpha T C₀ C₁) t) ∧
    ∫ x, ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2 ∂(forwardLaw P₀ (alpha T C₀ C₁) t) =
      (ε t) ^ 2) ∧
  (0 ≤ ε_score ∧ (∀ t, 0 ≤ ε t) ∧
    ε_score ^ 2 = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2)

/-- Unfolding formula for `ScoreAssumption`. -/
theorem scoreAssumption_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → ℝ) (ε_score : ℝ) :
    ScoreAssumption P₀ T C₀ C₁ s ε ε_score ↔
      (∀ t, 1 ≤ t → t ≤ T → Measurable (s t) ∧
        Integrable (fun x ↦ ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2)
          (forwardLaw P₀ (alpha T C₀ C₁) t) ∧
        ∫ x, ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2 ∂(forwardLaw P₀ (alpha T C₀ C₁) t) =
          (ε t) ^ 2) ∧
      (0 ≤ ε_score ∧ (∀ t, 0 ≤ ε t) ∧
        ε_score ^ 2 = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2) := by
  rw [ScoreAssumption]

/-- Characterization of `ScoreAssumption`. -/
@[simp] theorem scoreAssumption_iff {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ε : ℕ → ℝ) (ε_score : ℝ) :
    ScoreAssumption P₀ T C₀ C₁ s ε ε_score ↔
      (∀ t, 1 ≤ t → t ≤ T → Measurable (s t) ∧
        Integrable (fun x ↦ ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2)
          (forwardLaw P₀ (alpha T C₀ C₁) t) ∧
        ∫ x, ‖s t x - tildeScore P₀ (tau T C₀ C₁ t) x‖ ^ 2 ∂(forwardLaw P₀ (alpha T C₀ C₁) t) =
          (ε t) ^ 2) ∧
      (0 ≤ ε_score ∧ (∀ t, 0 ≤ ε t) ∧
        ε_score ^ 2 = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (ε t) ^ 2) := by
  rw [ScoreAssumption]

/-- High-probability typical set `E_t` (`eq:def-E-t`). -/
def typicalSet {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ C₂ C₃ c_R : ℝ) (t : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T ∧
    ‖x‖ ≤ C₃ * (√(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) +
      √((1 - alphaBar T C₀ C₁ t) * d * Real.log T))}

/-- Unfolding formula for `typicalSet`. -/
theorem typicalSet_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ C₂ C₃ c_R : ℝ) (t : ℕ) :
    typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t =
      {x | -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T ∧
        ‖x‖ ≤ C₃ * (√(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) +
          √((1 - alphaBar T C₀ C₁ t) * d * Real.log T))} := by
  rw [typicalSet]

/-- Membership characterization for `typicalSet`. -/
@[simp] theorem mem_typicalSet_iff {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ)
    (C₀ C₁ C₂ C₃ c_R : ℝ) (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t ↔
      -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T ∧
      ‖x‖ ≤ C₃ * (√(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) +
        √((1 - alphaBar T C₀ C₁ t) * d * Real.log T)) := by
  rw [typicalSet_def, Set.mem_ofPred_eq]

/-- Measurability of `typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t`. -/
theorem measurableSet_typicalSet {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite P₀]
    (T : ℕ) (C₀ C₁ C₂ C₃ c_R : ℝ) (t : ℕ) :
    MeasurableSet (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t) := by
  have hker : Continuous (Function.uncurry fun x₀ y : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.heatKernel (heatTime (tau T C₀ C₁ t)) (y - x₀)) := by
    simp only [Function.uncurry_def, TauCeti.heatKernel_apply]; fun_prop
  have hconv : Measurable (heatConv P₀ (heatTime (tau T C₀ C₁ t))) := by
    rw [show heatConv P₀ (heatTime (tau T C₀ C₁ t)) =
      fun y ↦ ∫ x₀, TauCeti.heatKernel (heatTime (tau T C₀ C₁ t)) (y - x₀) ∂P₀ from
      funext (heatConv_def P₀ _)]
    exact (hker.stronglyMeasurable.integral_prod_left).measurable
  have hdens : Measurable (tildeDensity P₀ (tau T C₀ C₁ t)) := by
    rw [show tildeDensity P₀ (tau T C₀ C₁ t) = fun x ↦
        (1 - tau T C₀ C₁ t) ^ (-(d : ℝ) / 2) *
          heatConv P₀ (heatTime (tau T C₀ C₁ t)) ((√(1 - tau T C₀ C₁ t))⁻¹ • x) from
      funext (tildeDensity_def P₀ _)]
    exact measurable_const.mul (hconv.comp (continuous_const_smul _).measurable)
  rw [typicalSet_def]
  exact (measurableSet_le (Real.measurable_log.comp hdens).neg measurable_const).inter
    (measurableSet_le measurable_norm measurable_const)

/-- Exponential Chernoff tail bound for the norm of a standard Gaussian vector `Z ~ N(0, I_d)`. -/
theorem stdGaussian_norm_gt_le_exp (d : ℕ) {T : ℕ} (hT : 1 ≤ T) {K : ℝ} (hK : 0 ≤ K) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))) {z | K * √(d * Real.log T) < ‖z‖} ≤
      ENNReal.ofReal (Real.exp (-(K ^ 2 / 4) * d * Real.log T + d)) := by
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast hT)
  set ε : ℝ := (K * √(d * Real.log T)) ^ 2
  have hε_eq : ε = K ^ 2 * d * Real.log T := by
    simp only [ε, mul_pow, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg d) hlogT)]; ring
  have hsub : {z : EuclideanSpace ℝ (Fin d) | K * √(d * Real.log T) < ‖z‖} ⊆
      {z | ε ≤ ‖z‖ ^ 2} := fun z hz ↦ by
    change K * √(d * Real.log T) < ‖z‖ at hz; change ε ≤ ‖z‖ ^ 2
    exact pow_le_pow_left₀ (mul_nonneg hK (Real.sqrt_nonneg _)) hz.le 2
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ ‖z‖ ^ 2) =
      TauCeti.Probability.chiSquaredMeasure d := by
    simp [TauCeti.Probability.stdGaussian_map_norm_sq]
  have hint_exp : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Real.exp ((1 / 4 : ℝ) * ‖z‖ ^ 2)) (stdGaussian _) := by
    have hmem : (1 / 4 : ℝ) ∈ integrableExpSet id (TauCeti.Probability.chiSquaredMeasure d) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure (Nat.cast_pos.mpr hd)]
        norm_num
    change Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x))
      (TauCeti.Probability.chiSquaredMeasure d) at hmem
    rw [← hmap] at hmem
    have hint_comp : Integrable ((fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * x)) ∘
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2)) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      (integrable_map_measure (by fun_prop) (by fun_prop)).mp hmem
    exact hint_comp
  have hmgf : mgf (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (stdGaussian _) (1 / 4) =
      (2 : ℝ) ^ ((d : ℝ) / 2) := by
    have hmgf_map : mgf (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2) (stdGaussian _) (1 / 4) =
        mgf id (TauCeti.Probability.chiSquaredMeasure d) (1 / 4) := by
      rw [← hmap, mgf, mgf, integral_map (by fun_prop) (by fun_prop)]; rfl
    rw [hmgf_map, TauCeti.Probability.mgf_id_chiSquaredMeasure (Nat.cast_nonneg d) (by norm_num),
      show (1 - 2 * (1 / 4 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, neg_neg]
  have hchernoff := measure_ge_le_exp_mul_mgf (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (X := fun z ↦ ‖z‖ ^ 2) ε (t := 1 / 4) (by norm_num) hint_exp
  rw [hmgf] at hchernoff
  have h2_le_exp : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ Real.exp d :=
    calc (2 : ℝ) ^ ((d : ℝ) / 2) ≤ (Real.exp 1) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow zero_le_two (by linarith [Real.exp_one_gt_d9]) (by positivity)
      _ = Real.exp ((d : ℝ) / 2) := by rw [Real.exp_one_rpow]
      _ ≤ Real.exp d := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have h_real : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {z | K * √(d * Real.log T) < ‖z‖} ≤ Real.exp (-(K ^ 2 / 4) * d * Real.log T + d) := by
    refine (measureReal_mono hsub).trans (hchernoff.trans ?_); rw [Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) h2_le_exp (by positivity) (by positivity)
    rw [hε_eq]; ring_nf; rfl
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal h_real

/-- Polynomial tail bound `P(‖Z‖ > 10 √(d log T)) ≤ T^{-20}` for `Z ~ N(0, I_d)`,
`d ≥ 1`, `T ≥ 2`. -/
theorem stdGaussian_norm_gt_le {d T : ℕ} (hd : 1 ≤ d) (hT : 2 ≤ T) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))) {z | 10 * √(d * Real.log T) < ‖z‖} ≤
      ENNReal.ofReal ((T : ℝ) ^ (-(20 : ℝ))) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogT : 1 / 2 ≤ Real.log T := by
    have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
  have harg : -((10 : ℝ) ^ 2 / 4) * d * Real.log T + d ≤ -(20 : ℝ) * Real.log T := by nlinarith
  refine (stdGaussian_norm_gt_le_exp d (by omega) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (Real.exp_le_exp.mpr harg).trans_eq (by rw [Real.rpow_def_of_pos hT_pos, mul_comm])

private lemma gamma_half_add_ge_half_factorial (m : ℕ) :
    (1 / 2 : ℝ) * (Nat.factorial m : ℝ) ≤ Real.Gamma ((m : ℝ) + 3 / 2) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add]
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    linarith [Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three] : 1 ≤ π)]
  | succ m ih =>
    rw [Nat.cast_succ, show (m : ℝ) + 1 + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    nlinarith [Real.Gamma_pos_of_pos (show (0 : ℝ) < (m : ℝ) + 3 / 2 by positivity)]

private lemma volume_closedBall_typical_le {d T : ℕ} {C₃ c_R : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T)
    (hcR : 0 ≤ c_R) (hC₃ : 10 ≤ C₃) (R_norm : ℝ)
    (hR : R_norm ≤ C₃ * ((T : ℝ) ^ (2 * c_R) + √(d * Real.log T))) :
    volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_norm) ≤
      ENNReal.ofReal ((T : ℝ) ^ ((2 * c_R + 2 * C₃ + 8) * d)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have h2_le_T : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogT : 1 / 2 ≤ Real.log T := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2_le_T]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx_rpow : ∀ x : ℝ, 0 ≤ x → x ≤ (T : ℝ) ^ (2 * x) := fun x hx ↦
    calc x ≤ Real.exp x := (Real.add_one_le_exp x).trans' (by linarith)
      _ ≤ Real.exp (2 * x * Real.log T) := Real.exp_le_exp.mpr (by nlinarith)
      _ = (T : ℝ) ^ (2 * x) := by rw [Real.rpow_def_of_pos hT_pos, mul_comm (Real.log T)]
  have hlog_le_T : √(Real.log T) ≤ T := by
    have h1 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith)
    exact (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.mpr ⟨hT_pos.le, by nlinarith⟩)
  have hM_le : C₃ * ((T : ℝ) ^ (2 * c_R) + √(Real.log T)) ≤ (T : ℝ) ^ (2 * c_R + 2 * C₃ + 2) := by
    have hsum : (T : ℝ) ^ (2 * c_R) + √(Real.log T) ≤ 2 * (T : ℝ) ^ (2 * c_R + 1) := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith : 2 * c_R ≤ 2 * c_R + 1)
      have h2 := (Real.rpow_one (T : ℝ)).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith : 1 ≤ 2 * c_R + 1))
      linarith
    calc C₃ * ((T : ℝ) ^ (2 * c_R) + √(Real.log T))
        ≤ (T : ℝ) ^ (2 * C₃) * (2 * (T : ℝ) ^ (2 * c_R + 1)) :=
          mul_le_mul (hx_rpow C₃ (by linarith)) hsum (by positivity) (by positivity)
      _ ≤ (T : ℝ) ^ (2 * C₃) * ((T : ℝ) ^ (1 : ℝ) * (T : ℝ) ^ (2 * c_R + 1)) := by
          rw [Real.rpow_one]; gcongr
      _ = (T : ℝ) ^ (2 * c_R + 2 * C₃ + 2) := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
  set M : ℝ := (T : ℝ) ^ (2 * c_R + 2 * C₃ + 2)
  have hR_le : max R_norm 0 ≤ M * √d := by
    rw [max_le_iff]; refine ⟨hR.trans ?_, by positivity⟩
    have h1 : (T : ℝ) ^ (2 * c_R) ≤ √d * (T : ℝ) ^ (2 * c_R) :=
      le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hd1)
    calc C₃ * ((T : ℝ) ^ (2 * c_R) + √(d * Real.log T))
        ≤ C₃ * (√d * (T : ℝ) ^ (2 * c_R) + √d * √(Real.log T)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d)]; gcongr
      _ = √d * (C₃ * ((T : ℝ) ^ (2 * c_R) + √(Real.log T))) := by ring
      _ ≤ M * √d := (mul_le_mul_of_nonneg_left hM_le (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
  have hgam_d : (√d) ^ d / Real.Gamma ((d : ℝ) / 2 + 1) ≤ (T : ℝ) ^ (4 * d) := by
    have hexp_d : Real.exp d ≤ (T : ℝ) ^ (2 * d) := by
      have h4T : (4 : ℝ) ^ d ≤ (T : ℝ) ^ (2 * d) :=
        (pow_le_pow_left₀ (by norm_num) (by nlinarith : (4 : ℝ) ≤ (T : ℝ) ^ 2) d).trans_eq
          (by rw [← pow_mul])
      calc Real.exp d = (Real.exp 1) ^ d := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (4 : ℝ) ^ d := pow_le_pow_left₀ (Real.exp_pos 1).le
            (by linarith [Real.exp_one_lt_d9]) d
        _ ≤ (T : ℝ) ^ (2 * d) := h4T
    rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, rfl⟩
    · rw [← two_mul] at hm; subst hm
      rw [show ((2 * m : ℕ) : ℝ) / 2 + 1 = ((m : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact (Real.pow_div_factorial_le_exp ((2 * m : ℕ) : ℝ) (Nat.cast_nonneg _) m).trans
        (hexp_d.trans (pow_le_pow_right₀ hT_ge1 (by omega)))
    · have hm_eq : ((2 * m + 1 : ℕ) : ℝ) / 2 + 1 = (m : ℝ) + 3 / 2 := by push_cast; ring
      have hgam_lb := gamma_half_add_ge_half_factorial m
      have hpow_split : (√((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 1) =
          √((2 * m + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) ^ m) := by
        rw [pow_succ', pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
      have hfac := Real.pow_div_factorial_le_exp ((2 * m + 1 : ℕ) : ℝ) (Nat.cast_nonneg _) m
      have h2sqrt : 2 * √((2 * m + 1 : ℕ) : ℝ) ≤ (T : ℝ) ^ (2 * (2 * m + 1)) := by
        have hs : √((2 * m + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
        have hpow2 : 2 * (2 * m + 1) ≤ 2 ^ (2 * (2 * m + 1)) :=
          (Nat.lt_two_pow_self (n := 2 * (2 * m + 1))).le
        calc 2 * √((2 * m + 1 : ℕ) : ℝ) ≤ 2 * ((2 * m + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hs zero_le_two
          _ = ((2 * (2 * m + 1) : ℕ) : ℝ) := by exact_mod_cast rfl
          _ ≤ ((2 ^ (2 * (2 * m + 1)) : ℕ) : ℝ) := by exact_mod_cast hpow2
          _ ≤ (T : ℝ) ^ (2 * (2 * m + 1)) := by exact_mod_cast Nat.pow_le_pow_left hT _
      rw [hm_eq, hpow_split, mul_div_assoc]
      calc √((2 * m + 1 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) ^ m / Real.Gamma ((m : ℝ) + 3 / 2))
          ≤ √((2 * m + 1 : ℕ) : ℝ) *
              (((2 * m + 1 : ℕ) : ℝ) ^ m / ((1 / 2 : ℝ) * (Nat.factorial m : ℝ))) := by gcongr
        _ = (2 * √((2 * m + 1 : ℕ) : ℝ)) * (((2 * m + 1 : ℕ) : ℝ) ^ m / (Nat.factorial m : ℝ)) :=
            by ring
        _ ≤ (T : ℝ) ^ (2 * (2 * m + 1)) * (T : ℝ) ^ (2 * (2 * m + 1)) :=
            mul_le_mul h2sqrt (hfac.trans hexp_d) (by positivity) (by positivity)
        _ = (T : ℝ) ^ (4 * (2 * m + 1)) := by rw [← pow_add]; congr 1; omega
  have hpi_le : √π ^ d ≤ (T : ℝ) ^ (2 * d) := by
    have h1 : √π ≤ (2 : ℝ) ^ 2 := by
      have : √π ≤ 2 := ((Real.sqrt_lt' zero_lt_two).mpr (by linarith [Real.pi_lt_four])).le
      linarith
    simpa [← pow_mul] using pow_le_pow_left₀ (Real.sqrt_nonneg π)
      (h1.trans (pow_le_pow_left₀ zero_le_two h2_le_T 2)) d
  rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hvol_real : (max R_norm 0) ^ d * (√π ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) ≤
      (T : ℝ) ^ ((2 * c_R + 2 * C₃ + 8) * d) := by
    have hMpow : (max R_norm 0) ^ d ≤ M ^ d * (√d) ^ d := by
      simpa [mul_pow] using pow_le_pow_left₀ (le_max_right _ _) hR_le d
    calc (max R_norm 0) ^ d * (√π ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
        ≤ (M ^ d * (√d) ^ d) * (√π ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) :=
          mul_le_mul_of_nonneg_right hMpow
            (div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le)
      _ = M ^ d * √π ^ d * ((√d) ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) := by ring
      _ ≤ M ^ d * (T : ℝ) ^ (2 * d) * (T : ℝ) ^ (4 * d) := by gcongr
      _ = (T : ℝ) ^ ((2 * c_R + 2 * C₃ + 8) * d) := by
          simp only [M, ← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le, ← Real.rpow_add hT_pos]
          congr 1; push_cast; ring
  rcases le_total R_norm 0 with hRn | hRn
  · rw [ENNReal.ofReal_of_nonpos hRn, zero_pow (by omega), zero_mul]; positivity
  · rw [← ENNReal.ofReal_pow hRn, ← ENNReal.ofReal_mul (pow_nonneg hRn d)]
    exact ENNReal.ofReal_le_ofReal (by simpa [max_eq_left hRn] using hvol_real)

/-- Extended-nonnegative tail bound for the typical set `typicalSet` under `tildeLaw`. -/
theorem tildeLaw_not_mem_typicalSet_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ C_R c_R : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2)
    (hMom : MomentAssumption P₀ T C_R) (hcR_nn : 0 ≤ c_R) (hcR : C_R + 20 ≤ 4 * c_R)
    (hC₃ : 10 ≤ C₃) (hC₂ : 2 * c_R + 2 * C₃ + 30 ≤ C₂) (t : ℕ) :
    tildeLaw P₀ (tau T C₀ C₁ t) (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ ≤
      3 * ENNReal.ofReal ((T : ℝ) ^ (-(20 : ℝ))) := by
  set τ : ℝ := tau T C₀ C₁ t; have hC₀_pos : 0 < C₀ := by linarith
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have h1τ_eq : 1 - τ = alphaBar T C₀ C₁ t := by dsimp only [τ]; rw [tau_def, sub_sub_cancel]
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set R_norm : ℝ := C₃ * (√(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) +
    √((1 - alphaBar T C₀ C₁ t) * d * Real.log T))
  set B : Set (EuclideanSpace ℝ (Fin d)) := {x | ‖x‖ ≤ R_norm}
  set E_dens : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | -Real.log (tildeDensity P₀ τ x) ≤ C₂ * d * Real.log T}
  have hB_meas : MeasurableSet B := measurableSet_le measurable_norm measurable_const
  have hE_sub : (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ ⊆ Bᶜ ∪ (E_densᶜ ∩ B) := fun x hx ↦ by
    rw [Set.mem_compl_iff, mem_typicalSet_iff] at hx
    by_cases hBx : x ∈ B <;> [exact Or.inr ⟨fun h ↦ hx ⟨h, hBx⟩, hBx⟩; exact Or.inl hBx]
  have h_norm_tail : tildeLaw P₀ τ Bᶜ ≤ 2 * ENNReal.ofReal ((T : ℝ) ^ (-(20 : ℝ))) := by
    have hgau_eq : multivariateGaussian 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z ↦ √τ • z) := by
      have h := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one 0 (√τ)
      simpa only [smul_zero, zero_add, Real.sq_sqrt hτ.1.le,
        multivariateGaussian_zero_one] using h.symm
    have h_conv_B : tildeLaw P₀ τ Bᶜ = ∫⁻ x₀, ∫⁻ z, Bᶜ.indicator 1 (√(1 - τ) • x₀ + √τ • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂P₀ := by
      have hind : Measurable (Bᶜ.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) :=
        measurable_one.indicator hB_meas.compl
      have hm_out : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
          ∫⁻ y, Bᶜ.indicator 1 (x + y) ∂multivariateGaussian 0 (τ • 1) :=
        (hind.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
      rw [tildeLaw_def, ← lintegral_indicator_one hB_meas.compl, Measure.lintegral_conv hind,
        lintegral_map hm_out (continuous_const_smul _).measurable]
      refine lintegral_congr fun x₀ ↦ ?_
      rw [hgau_eq, lintegral_map (f := fun y ↦ Bᶜ.indicator 1 (√(1 - τ) • x₀ + y))
        (hind.comp (measurable_const.add measurable_id)) (continuous_const_smul _).measurable]
    rw [h_conv_B]
    set S₀ : Set (EuclideanSpace ℝ (Fin d)) := {x₀ | (T : ℝ) ^ (2 * c_R) < ‖x₀‖}
    set Sz : Set (EuclideanSpace ℝ (Fin d)) := {z | 10 * √(d * Real.log T) < ‖z‖}
    have hS₀ : MeasurableSet S₀ := measurableSet_lt measurable_const measurable_norm
    have hSz : MeasurableSet Sz := measurableSet_lt measurable_const measurable_norm
    have hpt (x₀ z : EuclideanSpace ℝ (Fin d)) :
        Bᶜ.indicator 1 (√(1 - τ) • x₀ + √τ • z) ≤
          S₀.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x₀ + Sz.indicator 1 z := by
      by_cases hmem : √(1 - τ) • x₀ + √τ • z ∈ Bᶜ
      · rw [Set.indicator_of_mem hmem]
        have hlt : R_norm < ‖√(1 - τ) • x₀ + √τ • z‖ := not_le.mp hmem
        have htri : ‖√(1 - τ) • x₀ + √τ • z‖ ≤ √(1 - τ) * ‖x₀‖ + √τ * ‖z‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)])
        by_cases hx₀ : x₀ ∈ S₀
        · rw [Set.indicator_of_mem hx₀]; exact le_self_add
        · have hx₀_le : ‖x₀‖ ≤ (T : ℝ) ^ (2 * c_R) := not_lt.mp hx₀
          have hz_mem : z ∈ Sz := by
            by_contra hz
            have hz_le : ‖z‖ ≤ 10 * √(d * Real.log T) := not_lt.mp hz
            have hle1 : √(1 - τ) * ‖x₀‖ ≤ √(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) := by
              rw [h1τ_eq]; exact mul_le_mul_of_nonneg_left hx₀_le (Real.sqrt_nonneg _)
            have hle2 : √τ * ‖z‖ ≤ 10 * √((1 - alphaBar T C₀ C₁ t) * d * Real.log T) := by
              rw [show 1 - alphaBar T C₀ C₁ t = τ from (tau_def T C₀ C₁ t).symm, mul_assoc τ,
                Real.sqrt_mul hτ.1.le]
              linarith [mul_le_mul_of_nonneg_left hz_le (Real.sqrt_nonneg τ)]
            have h10 : 10 * √((1 - alphaBar T C₀ C₁ t) * d * Real.log T) ≤
                C₃ * √((1 - alphaBar T C₀ C₁ t) * d * Real.log T) :=
              mul_le_mul_of_nonneg_right hC₃ (Real.sqrt_nonneg _)
            have h1_le : √(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R) ≤
                C₃ * (√(alphaBar T C₀ C₁ t) * (T : ℝ) ^ (2 * c_R)) :=
              le_mul_of_one_le_left (by positivity) (by linarith)
            simp only [R_norm, mul_add] at hlt; linarith
          rw [Set.indicator_of_mem hz_mem]; exact le_add_self
      · rw [Set.indicator_of_notMem hmem]; exact bot_le
    have hsplit : (∫⁻ x₀, ∫⁻ z, Bᶜ.indicator 1 (√(1 - τ) • x₀ + √τ • z)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ∂P₀) ≤ P₀ S₀ + (stdGaussian _) Sz := by
      refine (lintegral_mono fun x₀ ↦ lintegral_mono fun z ↦ hpt x₀ z).trans ?_
      have h_in (x₀ : EuclideanSpace ℝ (Fin d)) :
          ∫⁻ z, S₀.indicator 1 x₀ + Sz.indicator 1 z ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
            S₀.indicator 1 x₀ + (stdGaussian _) Sz := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_indicator_one hSz]
      simp_rw [h_in]
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hS₀,
        lintegral_const, measure_univ, mul_one]
    have hP₀_bd : P₀ S₀ ≤ ENNReal.ofReal ((T : ℝ) ^ (-(20 : ℝ))) := by
      have hS₀_sub : S₀ ⊆ {x₀ | (T : ℝ) ^ (4 * c_R) ≤ ‖x₀‖ ^ 2} := fun x₀ hx₀ ↦ by
        change (T : ℝ) ^ (2 * c_R) < ‖x₀‖ at hx₀; change (T : ℝ) ^ (4 * c_R) ≤ ‖x₀‖ ^ 2
        rw [← show ((T : ℝ) ^ (2 * c_R)) ^ 2 = (T : ℝ) ^ (4 * c_R) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; ring]
        exact pow_le_pow_left₀ (by positivity) hx₀.le 2
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
        hMom.1 ((T : ℝ) ^ (4 * c_R))
      have hP₀_real : P₀.real S₀ ≤ (T : ℝ) ^ (-(20 : ℝ)) := by
        have h2 : P₀.real {x₀ | (T : ℝ) ^ (4 * c_R) ≤ ‖x₀‖ ^ 2} ≤
            (T : ℝ) ^ (-(4 * c_R)) * ∫ x₀, ‖x₀‖ ^ 2 ∂P₀ := by
          rw [Real.rpow_neg hT_pos.le, inv_mul_eq_div, le_div_iff₀' (by positivity)]; exact hmarkov
        have h3 : (T : ℝ) ^ (-(4 * c_R)) * ∫ x₀, ‖x₀‖ ^ 2 ∂P₀ ≤ (T : ℝ) ^ (C_R - 4 * c_R) := by
          rw [show C_R - 4 * c_R = -(4 * c_R) + C_R by ring, Real.rpow_add hT_pos]
          exact mul_le_mul_of_nonneg_left hMom.2.le (by positivity)
        exact (measureReal_mono hS₀_sub).trans
          (h2.trans (h3.trans (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith))))
      rw [← ofReal_measureReal (measure_ne_top P₀ S₀)]; exact ENNReal.ofReal_le_ofReal hP₀_real
    exact hsplit.trans ((add_le_add hP₀_bd (stdGaussian_norm_gt_le hd hT)).trans_eq
      (by rw [two_mul]))
  have h_dens_tail : tildeLaw P₀ τ (E_densᶜ ∩ B) ≤ ENNReal.ofReal ((T : ℝ) ^ (-(20 : ℝ))) := by
    have hpt_dens : ∀ x ∈ E_densᶜ ∩ B,
        ENNReal.ofReal (tildeDensity P₀ τ x) ≤ ENNReal.ofReal ((T : ℝ) ^ (-C₂ * d)) := fun x hx ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hgt : C₂ * d * Real.log T < -Real.log (tildeDensity P₀ τ x) := not_le.mp hx.1
      calc tildeDensity P₀ τ x = Real.exp (Real.log (tildeDensity P₀ τ x)) :=
            (Real.exp_log (tildeDensity_pos P₀ hτ x)).symm
        _ ≤ Real.exp (-(C₂ * d * Real.log T)) := Real.exp_le_exp.mpr (by linarith)
        _ = (T : ℝ) ^ (-C₂ * d) := by rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
    have hE_meas : MeasurableSet E_dens := measurableSet_le
      (Real.measurable_log.comp (contDiff_tildeDensity P₀ hτ).continuous.measurable).neg
      measurable_const
    rw [tildeLaw_eq_withDensity P₀ hτ, withDensity_apply _ (hE_meas.compl.inter hB_meas)]
    have h_int_mono : (∫⁻ x in E_densᶜ ∩ B, ENNReal.ofReal (tildeDensity P₀ τ x) ∂volume) ≤
        ENNReal.ofReal ((T : ℝ) ^ (-C₂ * d)) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_norm) :=
      calc (∫⁻ x in E_densᶜ ∩ B, ENNReal.ofReal (tildeDensity P₀ τ x) ∂volume)
          ≤ ∫⁻ _ in E_densᶜ ∩ B, ENNReal.ofReal ((T : ℝ) ^ (-C₂ * d)) ∂volume :=
            lintegral_mono_ae (ae_restrict_of_forall_mem (hE_meas.compl.inter hB_meas) hpt_dens)
        _ = ENNReal.ofReal ((T : ℝ) ^ (-C₂ * d)) * volume (E_densᶜ ∩ B) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((T : ℝ) ^ (-C₂ * d)) *
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R_norm) :=
            mul_le_mul_of_nonneg_left (measure_mono fun x hx ↦ by
              have hx2 : ‖x‖ ≤ R_norm := hx.2
              simpa [Metric.mem_closedBall, dist_zero_right] using hx2) bot_le
    have hR_norm_le : R_norm ≤ C₃ * ((T : ℝ) ^ (2 * c_R) + √(d * Real.log T)) := by
      have ha_lt := alphaBar_lt_one hT hC₀_pos hC₁ hStep t
      have ha_nn := (alphaBar_pos hT hC₀_pos hC₁ hStep t).le
      have hs2 : √((1 - alphaBar T C₀ C₁ t) * d * Real.log T) ≤ √(d * Real.log T) := by
        refine Real.sqrt_le_sqrt ?_; rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity)
          (by linarith)
      simp only [R_norm]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_of_le_one_left (by positivity) (Real.sqrt_le_one.mpr ha_lt.le)) hs2) (by linarith)
    have hvol := volume_closedBall_typical_le hd hT hcR_nn hC₃ R_norm hR_norm_le
    refine h_int_mono.trans ((mul_le_mul_of_nonneg_left hvol bot_le).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hT_pos]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hT_ge1 (by nlinarith))
  exact (measure_mono hE_sub).trans ((measure_union_le _ _).trans
    ((add_le_add h_norm_tail h_dens_tail).trans_eq (by ring)))

/-- Real-valued typical-set tail bound (`[li2024d, A.18b]`):
`P(X̃_τ ∉ E_t) ≤ 3 T^{-20}` for `1 ≤ d`, `2 ≤ T`. -/
theorem prob_not_mem_typicalSet_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ C_R c_R : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2)
    (hMom : MomentAssumption P₀ T C_R) (hcR_nn : 0 ≤ c_R) (hcR : C_R + 20 ≤ 4 * c_R)
    (hC₃ : 10 ≤ C₃) (hC₂ : 2 * c_R + 2 * C₃ + 30 ≤ C₂) (t : ℕ) :
    (tildeLaw P₀ (tau T C₀ C₁ t)).real (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ ≤
      3 * (T : ℝ) ^ (-(20 : ℝ)) := by
  have h := tildeLaw_not_mem_typicalSet_le P₀ hd hT hC₀ hC₁ hStep hMom hcR_nn hcR hC₃ hC₂ t
  have h3 : (3 : ℝ≥0∞) * ENNReal.ofReal ((T : ℝ) ^ (-(20 : ℝ))) =
      ENNReal.ofReal (3 * (T : ℝ) ^ (-(20 : ℝ))) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (h.trans_eq h3)

/-- Typical-set tail bound under the forward Markov chain marginal `forwardLaw` (`1 ≤ t ≤ T`). -/
theorem forwardLaw_not_mem_typicalSet_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ C₃ C_R c_R : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2)
    (hMom : MomentAssumption P₀ T C_R) (hcR_nn : 0 ≤ c_R) (hcR : C_R + 20 ≤ 4 * c_R)
    (hC₃ : 10 ≤ C₃) (hC₂ : 2 * c_R + 2 * C₃ + 30 ≤ C₂) {t : ℕ} (ht₁ : 1 ≤ t) (ht₂ : t ≤ T) :
    (forwardLaw P₀ (alpha T C₀ C₁) t).real (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R t)ᶜ ≤
      3 * (T : ℝ) ^ (-(20 : ℝ)) := by
  rw [forwardLaw_eq_tildeLaw P₀ hT (by linarith) hC₁ hStep ht₁ ht₂]
  exact prob_not_mem_typicalSet_le P₀ hd hT hC₀ hC₁ hStep hMom hcR_nn hcR hC₃ hC₂ t

end TypicalSetAndTails

/-! ### Repaired terminal KL bound (`eq:KL-step-T`) -/

section TerminalKL

/-- Elementary logarithmic remainder inequality: `-log(1 - x) - x ≤ x²` for `x ∈ [0, 1/2]`. -/
theorem neg_log_one_sub_sub_le_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    -Real.log (1 - x) - x ≤ x ^ 2 := by
  have hx0 : 0 ≤ x := hx.1; have hx12 : x ≤ 1 / 2 := hx.2; have h1x : 0 < 1 - x := by linarith
  have hexp := Real.sum_le_exp_of_nonneg (show 0 ≤ x + x ^ 2 by positivity) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at hexp
  have hpoly : 1 ≤ (1 - x) * (1 + (x + x ^ 2) + (x + x ^ 2) ^ 2 / 2) := by
    have hrem : 0 ≤ x ^ 2 / 2 * (1 - x - x ^ 2 - x ^ 3) := by
      have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
      have hx3 : x ^ 3 ≤ 1 / 8 := by nlinarith
      nlinarith [sq_nonneg x]
    linarith
  have hexp_neg : Real.exp (-(x + x ^ 2)) ≤ 1 - x := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact hpoly.trans (mul_le_mul_of_nonneg_left hexp h1x.le)
  linarith [(Real.le_log_iff_exp_le h1x).mpr hexp_neg]

/-- Repaired terminal KL divergence bound (`eq:KL-step-T`):
`KL(p_{X_T} ‖ N(0, I_d)) ≤ (1 / 2) ᾱ_T E[‖X₀‖²] + (d / 2) ᾱ_T²`. -/
theorem klDiv_forwardLaw_top_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2)
    (hint : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦ ‖x₀‖ ^ 2) P₀) :
    InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal ((1 / 2) * alphaBar T C₀ C₁ T * (∫ x₀, ‖x₀‖ ^ 2 ∂P₀) +
        (d : ℝ) / 2 * alphaBar T C₀ C₁ T ^ 2) := by
  have hC₀_pos : 0 < C₀ := by linarith
  rw [forwardLaw_eq_tildeLaw P₀ hT hC₀_pos hC₁ hStep (by omega : 1 ≤ T) le_rfl]
  set a : ℝ := alphaBar T C₀ C₁ T; set τ : ℝ := tau T C₀ C₁ T
  have ha_pos : 0 < a := alphaBar_pos hT hC₀_pos hC₁ hStep T
  have ha_le_half : a ≤ 1 / 2 := by
    have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    calc a = (T : ℝ) ^ (-C₀) := alphaBar_top T C₀ C₁
      _ ≤ (T : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
      _ ≤ 1 / 2 := by
          rw [Real.rpow_neg_one, one_div, inv_le_inv₀ (by positivity) zero_lt_two]
          exact_mod_cast hT
  have hτ_eq : τ = 1 - a := tau_def T C₀ C₁ T; have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep T
  have hlog_rem : -Real.log (1 - a) - a ≤ a ^ 2 :=
    neg_log_one_sub_sub_le_sq ⟨ha_pos.le, ha_le_half⟩
  let κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun x₀ ↦ multivariateGaussian (√a • x₀) (τ • (1 : Matrix (Fin d) (Fin d) ℝ))
      measurable' := by fun_prop }
  let η : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    Kernel.const (EuclideanSpace ℝ (Fin d)) (stdGaussian (EuclideanSpace ℝ (Fin d)))
  have : IsMarkovKernel κ := ⟨fun x ↦ by
    change IsProbabilityMeasure (multivariateGaussian (√a • x) (τ • 1)); infer_instance⟩
  have hκ_comp : κ ∘ₘ P₀ = tildeLaw P₀ τ := by
    apply Measure.ext_of_lintegral; intro f hf
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ y, f (x + y) ∂multivariateGaussian 0 (τ • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
      (hf.comp (measurable_fst.add measurable_snd)).lintegral_prod_right'
    rw [Measure.lintegral_bind κ.aemeasurable hf.aemeasurable, tildeLaw_def,
      Measure.lintegral_conv hf,
      MeasureTheory.lintegral_map hm (continuous_const_smul _).measurable]
    refine lintegral_congr fun x₀ ↦ ?_
    have hmap : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (τ • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ √a • x₀ + z) = κ x₀ := by
      change (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        (τ • (1 : Matrix (Fin d) (Fin d) ℝ))).map (fun z ↦ √a • x₀ + z) =
        multivariateGaussian (√a • x₀) (τ • (1 : Matrix (Fin d) (Fin d) ℝ))
      have h := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one.smul hτ_pos.le) (√a • x₀) 1
      simpa only [one_smul, smul_zero, add_zero, one_pow] using h
    rw [show √(1 - τ) = √a by rw [hτ_eq, sub_sub_cancel], ← hmap,
      MeasureTheory.lintegral_map hf (by fun_prop)]
  have hkl_comp := InformationTheory.klDiv_comp_same_le_lintegral (μ := P₀) (κ := κ) (η := η)
  rw [hκ_comp, show η ∘ₘ P₀ = stdGaussian (EuclideanSpace ℝ (Fin d)) by simp [η]] at hkl_comp
  have hkl_pt (x₀ : EuclideanSpace ℝ (Fin d)) : InformationTheory.klDiv (κ x₀) (η x₀) ≤
      ENNReal.ofReal ((1 / 2) * a * ‖x₀‖ ^ 2 + (d : ℝ) / 2 * a ^ 2) := by
    change InformationTheory.klDiv
        (multivariateGaussian (√a • x₀) (τ • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ _
    rw [← multivariateGaussian_zero_one, InformationTheory.klDiv_multivariateGaussian (√a • x₀) 0
      (Matrix.PosDef.one.smul hτ_pos) Matrix.PosDef.one]
    have hdet : Real.log ((1 : Matrix (Fin d) (Fin d) ℝ).det /
        (τ • (1 : Matrix (Fin d) (Fin d) ℝ)).det) = -(d : ℝ) * Real.log (1 - a) := by
      rw [Matrix.det_one, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one,
        one_div, Real.log_inv, Real.log_pow, hτ_eq]; ring
    have htr : ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
        (τ • (1 : Matrix (Fin d) (Fin d) ℝ))).trace = (1 - a) * d := by
      rw [inv_one, one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, hτ_eq]
    have hquad : ⟪0 - √a • x₀, (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (0 - √a • x₀)⟫ =
        a * ‖x₀‖ ^ 2 := by
      simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg a), mul_pow, Real.sq_sqrt ha_pos.le]
    rw [Fintype.card_fin, hdet, htr, hquad]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 2⁻¹ * (-(d : ℝ) * Real.log (1 - a) - d + (1 - a) * d + a * ‖x₀‖ ^ 2) =
      (1 / 2) * a * ‖x₀‖ ^ 2 + (d : ℝ) / 2 * (-Real.log (1 - a) - a) by ring]; gcongr
  refine hkl_comp.trans ((lintegral_mono hkl_pt).trans ?_)
  have hint_rhs : Integrable (fun x₀ : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2) * a * ‖x₀‖ ^ 2 + (d : ℝ) / 2 * a ^ 2) P₀ :=
    (hint.const_mul _).add (integrable_const _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (ae_of_all _ fun _ ↦ by positivity),
    integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Polynomial terminal KL bound `KL(p_{X_T} ‖ N(0, I_d)) ≤ T^{-20}` under
`MomentAssumption P₀ T C_R`, `0 ≤ C_R`, `(d : ℝ) ≤ T`, and `C_R + 20 ≤ C₀`. -/
theorem klDiv_forwardLaw_top_le_rpow {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C_R : ℝ} (hT : 2 ≤ T) (hCR_nn : 0 ≤ C_R) (hCR : C_R + 20 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2)
    (hdT : (d : ℝ) ≤ T) (hMom : MomentAssumption P₀ T C_R) :
    InformationTheory.klDiv (forwardLaw P₀ (alpha T C₀ C₁) T)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
      ENNReal.ofReal ((T : ℝ) ^ (-(20 : ℝ))) := by
  have hC₀ : 1 ≤ C₀ := by linarith
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hkl := klDiv_forwardLaw_top_le P₀ hT hC₀ hC₁ hStep hMom.1
  have h1 : (1 / 2) * alphaBar T C₀ C₁ T * (∫ x₀, ‖x₀‖ ^ 2 ∂P₀) ≤
      (1 / 2) * (T : ℝ) ^ (-(20 : ℝ)) := by
    rw [alphaBar_top]
    have hmul : (T : ℝ) ^ (-C₀) * (∫ x₀, ‖x₀‖ ^ 2 ∂P₀) ≤ (T : ℝ) ^ (C_R - C₀) := by
      rw [show C_R - C₀ = -C₀ + C_R by ring, Real.rpow_add hT_pos]
      exact mul_le_mul_of_nonneg_left hMom.2.le (by positivity)
    have hexp : (T : ℝ) ^ (C_R - C₀) ≤ (T : ℝ) ^ (-(20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
    nlinarith [hmul.trans hexp]
  have h2 : (d : ℝ) / 2 * alphaBar T C₀ C₁ T ^ 2 ≤ (1 / 2) * (T : ℝ) ^ (-(20 : ℝ)) := by
    rw [alphaBar_top, show ((T : ℝ) ^ (-C₀)) ^ 2 = (T : ℝ) ^ (-2 * C₀) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; congr 1; ring]
    have hT_mul : (d : ℝ) * (T : ℝ) ^ (-2 * C₀) ≤ (T : ℝ) ^ (1 - 2 * C₀) := by
      rw [show 1 - 2 * C₀ = 1 + (-2 * C₀) by ring, Real.rpow_add hT_pos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hdT (by positivity)
    have hexp : (T : ℝ) ^ (1 - 2 * C₀) ≤ (T : ℝ) ^ (-(20 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
    nlinarith [hT_mul.trans hexp]
  exact hkl.trans (ENNReal.ofReal_le_ofReal (by linarith))

end TerminalKL

end

end Papers.arxiv_2410_23285
