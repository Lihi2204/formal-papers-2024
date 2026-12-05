module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Ronald Meester, "On the
   relation between likelihood ratios and p-values for testing success probabilities of
   Bernoulli trials", arXiv:2408.12905, https://arxiv.org/abs/2408.12905. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12905.GenericBounds
public import Papers.arxiv_2408_12905.PointHypotheses
public import Papers.arxiv_2408_12905.UniformVsFair

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Composite-Hypothesis Bayes Factors, Uniform `7.5` Bound, and Five-Sigma Witness

This module connects the exact binomial composite-hypothesis likelihood ratios
(`measureLikelihoodRatio` and `densityLikelihoodRatio`) to `bernoulliLikelihood`, `uniformFairLR`,
`pointLikelihoodRatio`, and `gaussianApproxLR`, proves the paper's headline uniform `7.5` bound
across all probability distributions at $\theta_0 = 1/2$, $|u| \le 1.960$, $n \ge 23$, establishes
the non-asymptotic Theorem 2 sandwich between `densityLikelihoodRatio` and `gaussianApproxLR`, and
verifies Researcher B's five-sigma example from Table 4.

## Main declarations

- `Papers.arxiv_2408_12905.measureLikelihoodRatio`,
  `Papers.arxiv_2408_12905.measureLikelihoodRatio_def`: exact Bayes factor for an arbitrary
  probability measure $\mu$ on $[0, 1]$ against $\theta = \theta_0$.
- `Papers.arxiv_2408_12905.densityLikelihoodRatio_eq_div_bernoulliLikelihood`,
  `Papers.arxiv_2408_12905.densityLikelihoodRatio_half_const_one`,
  `Papers.arxiv_2408_12905.densityLikelihoodRatio_eq_integral_pointLikelihoodRatio`: exact
  marginal-likelihood, uniform-prior, and standardized-$x$ representations of
  `densityLikelihoodRatio`.
- `Papers.arxiv_2408_12905.measureLikelihoodRatio_le_pointLikelihoodRatio_zero`,
  `Papers.arxiv_2408_12905.densityLikelihoodRatio_le_pointLikelihoodRatio_zero`,
  `Papers.arxiv_2408_12905.pointStdDevScore_half_eq_fairStdDevScore`,
  `Papers.arxiv_2408_12905.pointLikelihoodRatio_half_le_seven_point_five`,
  `Papers.arxiv_2408_12905.measureLikelihoodRatio_half_le_seven_point_five`,
  `Papers.arxiv_2408_12905.densityLikelihoodRatio_half_le_seven_point_five`: maximum-likelihood
  domination across arbitrary composite priors and the uniform $7.5$ bound for $n \ge 23$ and
  $|u| \le 1.960$.
- `Papers.arxiv_2408_12905.densityLikelihoodRatio_bounds_gaussianApproxLR`: non-asymptotic
  two-sided error bounds relating `densityLikelihoodRatio` to `gaussianApproxLR` via Theorem 2.
- `Papers.arxiv_2408_12905.researcherB_five_sigma_witness`: verified Table 4 five-sigma witness
  ($n = 10^{11}$, $k = 49{,}999{,}214{,}176$).

## Source correspondence

`LRvsPvalR2.tex` (`arXiv:2408.12905v2`): Abstract (lines 43–46),
Section 1 (lines 142–145), Section 2.2 (lines 460–473, Table 2), Section 2.3 (lines 517–539,
Table 4 lines 613–649), and Section 4 (lines 1282–1285).
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set Real
open scoped Topology NNReal

namespace Papers.arxiv_2408_12905

/-- Exact likelihood ratio (Bayes factor) for an arbitrary probability distribution `μ` on
`[0, 1]` against the point null hypothesis `θ = θ₀`, given `k` successes in `n` Bernoulli
trials. -/
def measureLikelihoodRatio (θ₀ : ℝ) (n k : ℕ) (μ : Measure ℝ) : ℝ :=
  ∫ θ in Set.Icc (0 : ℝ) 1, (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k) ∂μ

/-- Defining integral formula for `Papers.arxiv_2408_12905.measureLikelihoodRatio`. -/
theorem measureLikelihoodRatio_def (θ₀ : ℝ) (n k : ℕ) (μ : Measure ℝ) :
    measureLikelihoodRatio θ₀ n k μ =
      ∫ θ in Set.Icc (0 : ℝ) 1, (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k) ∂μ := by
  rfl

private lemma setIntegral_Ioo_eq_intervalIntegral_of_le' {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x in Set.Ioo a b, f x = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private lemma c₀_pos_of_mem_Ioo' {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sqrt (θ₀ * (1 - θ₀)) :=
  Real.sqrt_pos.mpr (mul_pos hθ₀.1 (sub_pos.mpr hθ₀.2))

private lemma sqrt_natCast_pos' {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < Real.sqrt n :=
  Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega)))

private lemma empiricalMean_eq' {θ₀ : ℝ} {n k : ℕ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := (θ₀ * n - k) / (c₀ * Real.sqrt n)
    (k : ℝ) / n = θ₀ - u * (c₀ / Real.sqrt n) := by
  intro c₀ u
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo' hθ₀
  have hsn : 0 < Real.sqrt n := sqrt_natCast_pos' hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  dsimp only [u]; field_simp [hc₀.ne', hsn.ne', hn_pos.ne']; rw [hsn_sq]; ring

/-- Ratio-of-marginal-likelihoods representation of `densityLikelihoodRatio` in terms of
`bernoulliLikelihood` for `θ₀ ∈ (0, 1)` and `k ≤ n`. -/
theorem densityLikelihoodRatio_eq_div_bernoulliLikelihood {θ₀ : ℝ} {n k : ℕ} (f : ℝ → ℝ)
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hk : k ≤ n) :
    densityLikelihoodRatio θ₀ n k f =
      ((n.choose k : ℝ) * ∫ θ in Set.Ioo (0 : ℝ) 1, f θ * θ ^ k * (1 - θ) ^ (n - k)) /
        bernoulliLikelihood n k θ₀ := by
  have hc : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have h0 : θ₀ ^ k ≠ 0 := pow_ne_zero k hθ₀.1.ne'
  have h1 : (1 - θ₀) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) (sub_pos.mpr hθ₀.2).ne'
  rw [densityLikelihoodRatio_def, bernoulliLikelihood_def]
  have hcongr : (∫ θ in Set.Ioo (0 : ℝ) 1,
        f θ * (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k)) =
      (∫ θ in Set.Ioo (0 : ℝ) 1, f θ * θ ^ k * (1 - θ) ^ (n - k)) *
        (θ₀ ^ k * (1 - θ₀) ^ (n - k))⁻¹ := by
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [div_pow, div_pow]; field_simp [h0, h1]
  rw [hcongr]; field_simp [hc, h0, h1]

/-- For `θ₀ = 1 / 2` and constant density `1` on `(0, 1)`, `densityLikelihoodRatio` coincides
with `uniformFairLR`. -/
theorem densityLikelihoodRatio_half_const_one {n k : ℕ} (hk : k ≤ n) :
    densityLikelihoodRatio (1 / 2) n k (fun _ ↦ 1) = uniformFairLR n k := by
  rw [densityLikelihoodRatio_eq_div_bernoulliLikelihood _ ⟨by norm_num, by norm_num⟩ hk,
    uniformFairLR_def, bernoulliLikelihood_def,
    setIntegral_Ioo_eq_intervalIntegral_of_le' zero_le_one]
  simp only [one_mul, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  rw [mul_assoc (n.choose k : ℝ), ← pow_add, Nat.add_sub_of_le hk]

/-- Exact standardized-$x$ integral representation of `densityLikelihoodRatio` in terms of
`pointHypothesisParam` and `pointLikelihoodRatio`. -/
theorem densityLikelihoodRatio_eq_integral_pointLikelihoodRatio {θ₀ : ℝ} {n k : ℕ} (f : ℝ → ℝ)
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let c₀ := Real.sqrt (θ₀ * (1 - θ₀))
    let u := pointStdDevScore θ₀ n k
    densityLikelihoodRatio θ₀ n k f = (c₀ / Real.sqrt n) *
      ∫ x in Set.Ioo (-u - (1 - θ₀) * Real.sqrt n / c₀) (-u + θ₀ * Real.sqrt n / c₀),
        f (pointHypothesisParam θ₀ n k x) * pointLikelihoodRatio θ₀ n k x := by
  intro c₀ u
  have hc₀ : 0 < c₀ := c₀_pos_of_mem_Ioo' hθ₀
  have hsn : 0 < Real.sqrt n := sqrt_natCast_pos' hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha : 0 < c₀ / Real.sqrt n := div_pos hc₀ hsn
  have hsn_sq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hu_eq : u = (θ₀ * n - k) / (c₀ * Real.sqrt n) := by
    dsimp only [u]; rw [pointStdDevScore_def, bernoulliStdDev_def]
  have hkn : (k : ℝ) / n = θ₀ - u * (c₀ / Real.sqrt n) := by
    rw [hu_eq]; exact empiricalMean_eq' hθ₀ hn
  have hparam_eq : ∀ x : ℝ, (k : ℝ) / n - x * (c₀ / Real.sqrt n) =
      pointHypothesisParam θ₀ n k x := fun x ↦ by
    rw [pointHypothesisParam_def, bernoulliStdDev_def]
    change (k : ℝ) / n - x * (c₀ / Real.sqrt n) = (k - x * (c₀ * Real.sqrt n)) / n
    field_simp [hn_pos.ne', hsn.ne']
    linear_combination x * c₀ * hsn_sq
  let G : ℝ → ℝ := Set.indicator (Set.Ioo (0 : ℝ) 1)
    (fun θ ↦ f θ * (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k))
  have hG_int : ∫ θ : ℝ, G θ = densityLikelihoodRatio θ₀ n k f := by
    dsimp only [G]; rw [integral_indicator measurableSet_Ioo, densityLikelihoodRatio_def]
  have hchg : ∫ x : ℝ, G ((k : ℝ) / n - x * (c₀ / Real.sqrt n)) =
      (c₀ / Real.sqrt n)⁻¹ * ∫ θ : ℝ, G θ := by
    have h1 : (fun x : ℝ ↦ G ((k : ℝ) / n - x * (c₀ / Real.sqrt n))) =
        fun x : ℝ ↦ (fun y : ℝ ↦ G ((k : ℝ) / n - y)) (x * (c₀ / Real.sqrt n)) := rfl
    rw [h1, Measure.integral_comp_mul_right (fun y : ℝ ↦ G ((k : ℝ) / n - y)) (c₀ / Real.sqrt n),
      smul_eq_mul, abs_of_pos (inv_pos.mpr ha), integral_sub_left_eq_self G volume ((k : ℝ) / n)]
  have hset : ∀ x : ℝ, ((k : ℝ) / n - x * (c₀ / Real.sqrt n) ∈ Set.Ioo (0 : ℝ) 1) ↔
      x ∈ Set.Ioo (-u - (1 - θ₀) * Real.sqrt n / c₀) (-u + θ₀ * Real.sqrt n / c₀) := fun x ↦ by
    simp only [Set.mem_Ioo, hkn]
    have hl : 0 < θ₀ - u * (c₀ / Real.sqrt n) - x * (c₀ / Real.sqrt n) ↔
        x < -u + θ₀ * Real.sqrt n / c₀ := by
      have hrew : θ₀ - u * (c₀ / Real.sqrt n) - x * (c₀ / Real.sqrt n) =
          (c₀ / Real.sqrt n) * ((-u + θ₀ * Real.sqrt n / c₀) - x) := by
        field_simp [hc₀.ne', hsn.ne']; ring
      rw [hrew, mul_pos_iff_of_pos_left ha, sub_pos]
    have hr : θ₀ - u * (c₀ / Real.sqrt n) - x * (c₀ / Real.sqrt n) < 1 ↔
        -u - (1 - θ₀) * Real.sqrt n / c₀ < x := by
      have hrew : 1 - (θ₀ - u * (c₀ / Real.sqrt n) - x * (c₀ / Real.sqrt n)) =
          (c₀ / Real.sqrt n) * (x - (-u - (1 - θ₀) * Real.sqrt n / c₀)) := by
        field_simp [hc₀.ne', hsn.ne']; ring
      rw [← sub_pos, hrew, mul_pos_iff_of_pos_left ha, sub_pos]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hr.mp h2, hl.mp h1⟩, fun ⟨h1, h2⟩ ↦ ⟨hl.mpr h2, hr.mpr h1⟩⟩
  have hind : (fun x : ℝ ↦ G ((k : ℝ) / n - x * (c₀ / Real.sqrt n))) =
      Set.indicator (Set.Ioo (-u - (1 - θ₀) * Real.sqrt n / c₀) (-u + θ₀ * Real.sqrt n / c₀))
        (fun x : ℝ ↦ f (pointHypothesisParam θ₀ n k x) * pointLikelihoodRatio θ₀ n k x) := by
    ext x
    by_cases hx : x ∈ Set.Ioo (-u - (1 - θ₀) * Real.sqrt n / c₀) (-u + θ₀ * Real.sqrt n / c₀)
    · dsimp only [G]
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem ((hset x).mpr hx), hparam_eq x,
        pointLikelihoodRatio_def, mul_assoc]
    · dsimp only [G]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt (hset x).mp hx)]
  rw [← hG_int, show ∫ θ : ℝ, G θ = (c₀ / Real.sqrt n) * ((c₀ / Real.sqrt n)⁻¹ * ∫ θ : ℝ, G θ) by
    rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul], ← hchg, hind,
    integral_indicator measurableSet_Ioo]

private lemma kernel_eq_pointLikelihoodRatio {θ₀ : ℝ} {n : ℕ} (k : ℕ) (θ : ℝ)
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let x := ((k : ℝ) - n * θ) / bernoulliStdDev θ₀ n
    pointHypothesisParam θ₀ n k x = θ ∧
      (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k) = pointLikelihoodRatio θ₀ n k x := by
  intro x
  have hσ : bernoulliStdDev θ₀ n ≠ 0 := (bernoulliStdDev_pos hθ₀.1 hθ₀.2 hn).ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : pointHypothesisParam θ₀ n k x = θ := by
    dsimp only [x]; rw [pointHypothesisParam_def, div_mul_cancel₀ _ hσ]; field_simp [hn_ne]; ring
  exact ⟨hp, by rw [pointLikelihoodRatio_def, hp]⟩

private lemma kernel_nonneg_and_le_zero {θ₀ θ : ℝ} {n k : ℕ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hk : k ≤ n) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k) ∧
      (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k) ≤ pointLikelihoodRatio θ₀ n k 0 := by
  obtain ⟨hp, heq⟩ := kernel_eq_pointLikelihoodRatio k θ hθ₀ hn
  rw [heq]
  exact ⟨pointLikelihoodRatio_nonneg hθ₀.1 hθ₀.2 (hp.symm ▸ hθ),
    pointLikelihoodRatio_le_zero hθ₀.1 hθ₀.2 hn hk (hp.symm ▸ hθ)⟩

/-- For **every** probability measure `μ` on `ℝ`, the Bayes factor `measureLikelihoodRatio` is
bounded above by the maximum-likelihood point ratio `pointLikelihoodRatio θ₀ n k 0`. -/
theorem measureLikelihoodRatio_le_pointLikelihoodRatio_zero {θ₀ : ℝ} {n k : ℕ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hk : k ≤ n) :
    measureLikelihoodRatio θ₀ n k μ ≤ pointLikelihoodRatio θ₀ n k 0 := by
  let K : ℝ → ℝ := fun θ ↦ (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k)
  have hK_cont : Continuous K := by dsimp only [K]; fun_prop
  have hLR0_nn : 0 ≤ pointLikelihoodRatio θ₀ n k 0 :=
    (kernel_nonneg_and_le_zero hθ₀ hn hk ⟨zero_le_one, le_rfl⟩).1.trans
      (kernel_nonneg_and_le_zero hθ₀ hn hk ⟨zero_le_one, le_rfl⟩).2
  have hK_int : IntegrableOn K (Set.Icc (0 : ℝ) 1) μ := by
    refine (integrable_const (pointLikelihoodRatio θ₀ n k 0)).mono'
      hK_cont.measurable.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun θ hθ ↦ by
      obtain ⟨hnn, hle⟩ := kernel_nonneg_and_le_zero hθ₀ hn hk hθ
      rwa [Real.norm_of_nonneg hnn]
  rw [measureLikelihoodRatio_def]
  calc
    ∫ θ in Set.Icc (0 : ℝ) 1, K θ ∂μ
      ≤ ∫ _ in Set.Icc (0 : ℝ) 1, pointLikelihoodRatio θ₀ n k 0 ∂μ :=
        setIntegral_mono_on hK_int (integrable_const _) measurableSet_Icc
          fun θ hθ ↦ (kernel_nonneg_and_le_zero hθ₀ hn hk hθ).2
    _ = μ.real (Set.Icc (0 : ℝ) 1) * pointLikelihoodRatio θ₀ n k 0 := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * pointLikelihoodRatio θ₀ n k 0 := by
        refine mul_le_mul_of_nonneg_right ?_ hLR0_nn
        calc μ.real (Set.Icc (0 : ℝ) 1) ≤ μ.real Set.univ :=
              measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
          _ = 1 := probReal_univ
    _ = pointLikelihoodRatio θ₀ n k 0 := one_mul _

/-- For every nonnegative integrable sub-probability density `f` on `(0, 1)`,
`densityLikelihoodRatio` is bounded above by `pointLikelihoodRatio θ₀ n k 0`. -/
theorem densityLikelihoodRatio_le_pointLikelihoodRatio_zero {θ₀ : ℝ} {n k : ℕ} {f : ℝ → ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hf_nn : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f θ)
    (hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (hf_mass : ∫ θ in Set.Ioo (0 : ℝ) 1, f θ ≤ 1) :
    densityLikelihoodRatio θ₀ n k f ≤ pointLikelihoodRatio θ₀ n k 0 := by
  let K : ℝ → ℝ := fun θ ↦ (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k)
  have hK_cont : Continuous K := by dsimp only [K]; fun_prop
  have hLR0_nn : 0 ≤ pointLikelihoodRatio θ₀ n k 0 :=
    (kernel_nonneg_and_le_zero hθ₀ hn hk ⟨zero_le_one, le_rfl⟩).1.trans
      (kernel_nonneg_and_le_zero hθ₀ hn hk ⟨zero_le_one, le_rfl⟩).2
  have hprod_int : IntegrableOn (fun θ ↦ f θ * K θ) (Set.Ioo (0 : ℝ) 1) volume := by
    refine (hf_int.const_mul (pointLikelihoodRatio θ₀ n k 0)).mono'
      (hf_int.aestronglyMeasurable.mul hK_cont.measurable.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun θ hθ ↦ by
      obtain ⟨hnn, hle⟩ := kernel_nonneg_and_le_zero hθ₀ hn hk ⟨hθ.1.le, hθ.2.le⟩
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn θ hθ) hnn), mul_comm]
      exact mul_le_mul_of_nonneg_right hle (hf_nn θ hθ)
  have hcongr_K : (∫ θ in Set.Ioo (0 : ℝ) 1,
      f θ * (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k)) =
      ∫ θ in Set.Ioo (0 : ℝ) 1, f θ * K θ :=
    setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by dsimp only [K]; ring
  rw [densityLikelihoodRatio_def, hcongr_K]
  calc
    ∫ θ in Set.Ioo (0 : ℝ) 1, f θ * K θ
      ≤ ∫ θ in Set.Ioo (0 : ℝ) 1, pointLikelihoodRatio θ₀ n k 0 * f θ :=
        setIntegral_mono_on hprod_int (hf_int.const_mul _) measurableSet_Ioo fun θ hθ ↦ by
          rw [mul_comm (f θ)]
          exact mul_le_mul_of_nonneg_right
            (kernel_nonneg_and_le_zero hθ₀ hn hk ⟨hθ.1.le, hθ.2.le⟩).2 (hf_nn θ hθ)
    _ = pointLikelihoodRatio θ₀ n k 0 * ∫ θ in Set.Ioo (0 : ℝ) 1, f θ := integral_const_mul _ _
    _ ≤ pointLikelihoodRatio θ₀ n k 0 * 1 := mul_le_mul_of_nonneg_left hf_mass hLR0_nn
    _ = pointLikelihoodRatio θ₀ n k 0 := mul_one _

/-- At `θ₀ = 1 / 2`, `pointStdDevScore` coincides with `fairStdDevScore`. -/
theorem pointStdDevScore_half_eq_fairStdDevScore (n k : ℕ) :
    pointStdDevScore (1 / 2) n k = fairStdDevScore n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pointStdDevScore_def, bernoulliStdDev_def, fairStdDevScore_def]
  · have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
    rw [pointStdDevScore_def, bernoulliStdDev_def, fairStdDevScore_def,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    field_simp [hsn]

/-- **Uniform `7.5` upper bound for point hypotheses at `θ₀ = 1/2`, `|u| ≤ 1.960`, `n ≥ 23`**
(Abstract, Section 2.2, and Table 2 of `arXiv:2408.12905v2`). -/
theorem pointLikelihoodRatio_half_le_seven_point_five {n k : ℕ} {x : ℝ}
    (hn : 23 ≤ n) (hk : k ≤ n) (hu : |fairStdDevScore n k| ≤ 196 / 100)
    (hx : pointHypothesisParam (1 / 2) n k x ∈ Set.Icc 0 1) :
    pointLikelihoodRatio (1 / 2) n k x ≤ 15 / 2 := by
  have hn1 : 1 ≤ n := by omega
  have hθ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine (pointLikelihoodRatio_le_zero hθ₀ hθ₁ hn1 hk hx).trans ?_
  have hpos_case : ∀ k' : ℕ, k' ≤ n → 0 < pointStdDevScore (1 / 2) n k' →
      pointStdDevScore (1 / 2) n k' ≤ 196 / 100 →
      pointLikelihoodRatio (1 / 2) n k' 0 ≤ 15 / 2 := by
    intro k' hk' hu_pos hu_le
    set u := pointStdDevScore (1 / 2) n k'
    set u₀ : ℝ := 196 / 100
    set σ := bernoulliStdDev (1 / 2) n
    set m₀ := max (1 / 2 : ℝ) (1 - 1 / 2)
    have hm0 : m₀ = 1 / 2 := by simp only [m₀]; norm_num
    have hσ_eq : σ = Real.sqrt n / 2 := by
      dsimp only [σ]; rw [bernoulliStdDev_def,
        show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    have hsq_gt4 : (4 : ℝ) < Real.sqrt n := by
      rw [Real.lt_sqrt (by norm_num)]; exact_mod_cast (by omega : 16 < n)
    have hσ_gt2 : 2 < σ := by rw [hσ_eq]; linarith
    set ε := m₀ * u / σ
    set ε₀ := m₀ * u₀ / σ
    have hε_pos : 0 < ε := div_pos (mul_pos (by linarith) hu_pos) (by linarith)
    have hε_le_ε₀ : ε ≤ ε₀ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu_le (by linarith)) (by linarith)
    have hε₀_lt1 : ε₀ < 1 := (div_lt_one (by linarith)).mpr (by rw [hm0]; dsimp only [u₀]; linarith)
    have hε_lt1 : ε < 1 := hε_le_ε₀.trans_lt hε₀_lt1
    have hbound : m₀ * u ≤ ε * σ := by
      dsimp only [ε]; rw [div_mul_cancel₀ _ (by linarith : σ ≠ 0)]
    have hx0 : pointHypothesisParam (1 / 2) n k' 0 ∈ Set.Icc 0 1 := by
      rw [pointHypothesisParam_zero]
      have hn_pos : (0 : ℝ) < n := by positivity
      exact ⟨div_nonneg (Nat.cast_nonneg k') hn_pos.le,
        (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk')⟩
    have hex := pointLikelihoodRatio_le_exp_max_exact hθ₀ hθ₁ hn1 hk' hu_pos hε_pos hε_lt1
      hbound hx0
    have hsharp := fair_nmin_twenty_three_sharp.2 n hn
    have hmono_rem : ε ^ 2 / (1 - ε) ≤ ε₀ ^ 2 / (1 - ε₀) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hε_lt1) (sub_pos.mpr hε₀_lt1)]
      have hdiff : ε₀ ^ 2 * (1 - ε) - ε ^ 2 * (1 - ε₀) =
          (ε₀ - ε) * (ε * (1 - ε₀) + ε₀) := by ring
      have h1mε₀ : 0 ≤ 1 - ε₀ := sub_nonneg.mpr hε₀_lt1.le
      have hε₀_nn : 0 ≤ ε₀ := hε_pos.le.trans hε_le_ε₀
      have hnn := mul_nonneg (sub_nonneg.mpr hε_le_ε₀)
        (add_nonneg (mul_nonneg hε_pos.le h1mε₀) hε₀_nn)
      linarith
    have hrem_eq : (u₀ ^ 2 / 12) * (ε₀ ^ 2 / (1 - ε₀)) =
        (1 / 12) * m₀ ^ 2 * u₀ ^ 4 / (σ ^ 2 - m₀ * u₀ * σ) := by
      have h1m : 1 - m₀ * u₀ / σ ≠ 0 := (sub_pos.mpr hε₀_lt1).ne'
      dsimp only [ε₀]
      have hσ_ne : σ ≠ 0 := by linarith
      have hden_ne : σ ^ 2 - m₀ * u₀ * σ ≠ 0 := by
        rw [show σ ^ 2 - m₀ * u₀ * σ = σ ^ 2 * (1 - m₀ * u₀ / σ) by field_simp [hσ_ne]]
        exact mul_ne_zero (pow_ne_zero 2 hσ_ne) h1m
      field_simp [hσ_ne, h1m, hden_ne]
    have hu2_le : u ^ 2 ≤ u₀ ^ 2 := pow_le_pow_left₀ hu_pos.le hu_le 2
    have hprod_le : (u ^ 2 / 12) * (ε ^ 2 / (1 - ε)) ≤
        (u₀ ^ 2 / 12) * (ε₀ ^ 2 / (1 - ε₀)) :=
      mul_le_mul (div_le_div_of_nonneg_right hu2_le (by norm_num)) hmono_rem
        (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hε_lt1.le))
        (div_nonneg (sq_nonneg _) (by norm_num))
    refine hex.trans ?_
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 15 / 2)]
    apply Real.exp_le_exp.mpr
    change u ^ 2 / 2 + (1 - 2 * (1 / 2 : ℝ)) * (u ^ 3 / (6 * σ)) +
      (u ^ 2 / 12) * (ε ^ 2 / (1 - ε)) ≤ Real.log (15 / 2)
    rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_mul, add_zero]
    rw [show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, zero_mul, zero_div, add_zero] at hsharp
    have hu2_half : u ^ 2 / 2 ≤ u₀ ^ 2 / 2 := div_le_div_of_nonneg_right hu2_le zero_le_two
    exact (add_le_add hu2_half (hprod_le.trans_eq hrem_eq)).trans hsharp.le
  set u := pointStdDevScore (1 / 2) n k
  have hu_abs : |u| ≤ 196 / 100 := by
    dsimp only [u]; rwa [pointStdDevScore_half_eq_fairStdDevScore]
  rcases lt_trichotomy u 0 with hneg | hzero | hpos
  · have hsymm := pointLikelihoodRatio_one_sub (θ₀ := (1 / 2 : ℝ)) 0 hn1 hk
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, neg_zero] at hsymm
    rw [← hsymm]
    have hscore_sub := pointStdDevScore_one_sub (θ₀ := (1 / 2 : ℝ)) hk
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hscore_sub
    exact hpos_case (n - k) (Nat.sub_le n k) (by rw [hscore_sub]; linarith)
      (by rw [hscore_sub]; linarith [(abs_le.mp hu_abs).1])
  · have hk_half : (k : ℝ) / n = 1 / 2 := by
      have h0 := natCast_eq_sub_pointStdDevScore_mul k hθ₀ hθ₁ hn1
      change (k : ℝ) = (1 / 2) * n - u * bernoulliStdDev (1 / 2) n at h0
      rw [hzero, zero_mul, sub_zero] at h0
      rw [h0, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    rw [pointLikelihoodRatio_def, pointHypothesisParam_zero, hk_half, div_self (by norm_num),
      div_self (by norm_num), one_pow, one_pow]; norm_num
  · exact hpos_case k hk hpos (abs_le.mp hu_abs).2

/-- **Headline Composite-Hypothesis Bound (Abstract, Lines 43–46 & 142–145)**: for $n \ge 23$,
any observed outcome $k \le n$ with $|u| \le 1.960$ (corresponding to two-sided $p \ge 0.05$ under
the fair-coin null $\theta_0 = 1/2$), and **every** probability measure $\mu$ on $\mathbb{R}$, the
Bayes factor against $\theta_0 = 1/2$ is at most $7.5$. -/
theorem measureLikelihoodRatio_half_le_seven_point_five {n k : ℕ}
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hn : 23 ≤ n) (hk : k ≤ n) (hu : |fairStdDevScore n k| ≤ 196 / 100) :
    measureLikelihoodRatio (1 / 2) n k μ ≤ 15 / 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (measureLikelihoodRatio_le_pointLikelihoodRatio_zero μ ⟨by norm_num, by norm_num⟩
    (by omega) hk).trans (pointLikelihoodRatio_half_le_seven_point_five hn hk hu
      (by rw [pointHypothesisParam_zero]
          exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
            (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩))

/-- Density specialization of the uniform `7.5` bound at `θ₀ = 1/2`, `|u| ≤ 1.960`, `n ≥ 23`. -/
theorem densityLikelihoodRatio_half_le_seven_point_five {n k : ℕ} {f : ℝ → ℝ}
    (hn : 23 ≤ n) (hk : k ≤ n) (hu : |fairStdDevScore n k| ≤ 196 / 100)
    (hf_nn : ∀ θ ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f θ)
    (hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (hf_mass : ∫ θ in Set.Ioo (0 : ℝ) 1, f θ ≤ 1) :
    densityLikelihoodRatio (1 / 2) n k f ≤ 15 / 2 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (densityLikelihoodRatio_le_pointLikelihoodRatio_zero ⟨by norm_num, by norm_num⟩
    (by omega) hk hf_nn hf_int hf_mass).trans
    (pointLikelihoodRatio_half_le_seven_point_five hn hk hu
      (by rw [pointHypothesisParam_zero]
          exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le,
            (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩))

/-- **Non-asymptotic sandwich between `densityLikelihoodRatio` and `gaussianApproxLR`** derived
from Theorem 2 (`\label{thm: LRx bounds}`, `LRvsPvalR2.tex` lines 519–525) for any nonnegative
integrable sub-probability density `f` supported on `(0, 1)`. -/
theorem densityLikelihoodRatio_bounds_gaussianApproxLR {θ₀ ε : ℝ} {n k : ℕ} {f : ℝ → ℝ}
    (hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε0 : 0 < ε) (hε : ε < 2 / 5)
    (hbound : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k ≤ ε * bernoulliStdDev θ₀ n)
    (hcond : θ₀ ≤ 1 - θ₀ ∨ 250 * (θ₀ - (1 - θ₀)) * ε ≤ 12 * max θ₀ (1 - θ₀))
    (hf_supp : ∀ θ, θ ∉ Set.Ioo (0 : ℝ) 1 → f θ = 0)
    (hf_nn : ∀ θ, 0 ≤ f θ) (hf_int : Integrable f volume) (hf_mass : ∫ θ, f θ ≤ 1) :
    let u := pointStdDevScore θ₀ n k
    let m₀ := max θ₀ (1 - θ₀)
    let δ_lo := |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * m₀)) +
      (297 / 32) * (u ^ 2 * ε ^ 2 / (2 - 5 * ε))
    let δ_hi := |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * m₀)) +
      (1 / 12) * (u ^ 2 * ε ^ 2 / (1 - ε))
    Real.exp (-δ_lo) * (gaussianApproxLR θ₀ n k f - Real.exp (-(5 / 8) * u ^ 2)) ≤
        densityLikelihoodRatio θ₀ n k f ∧
      densityLikelihoodRatio θ₀ n k f ≤
        Real.exp δ_hi * gaussianApproxLR θ₀ n k f + Real.exp (-(u ^ 2 / 2)) := by
  intro u m₀ δ_lo δ_hi
  set σ := bernoulliStdDev θ₀ n
  let xOf : ℝ → ℝ := fun θ ↦ ((k : ℝ) - n * θ) / σ
  let K : ℝ → ℝ := fun θ ↦ (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k)
  let W : ℝ → ℝ := fun θ ↦ Real.exp ((u ^ 2 - (xOf θ) ^ 2) / 2)
  have hK_cont : Continuous K := by dsimp only [K]; fun_prop
  have hW_cont : Continuous W := by dsimp only [W, xOf]; fun_prop
  have hsupp_int : ∀ g : ℝ → ℝ, ∫ θ : ℝ, f θ * g θ = ∫ θ in Set.Ioo (0 : ℝ) 1, f θ * g θ :=
    fun g ↦ by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      by_cases hθ : θ ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hθ]
      · rw [Set.indicator_of_notMem hθ]; dsimp only; rw [hf_supp θ hθ, zero_mul]
  have hf_mass_ioo : ∫ θ in Set.Ioo (0 : ℝ) 1, f θ ≤ 1 := by
    have h1 := hsupp_int (fun _ ↦ 1); simp only [mul_one] at h1; linarith
  have hgauss_ioo : gaussianApproxLR θ₀ n k f = ∫ θ in Set.Ioo (0 : ℝ) 1, f θ * W θ := by
    rw [← integral_exp_gaussianApprox_eq_gaussianApproxLR hθ₀ hn, ← hsupp_int]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only [W, xOf, u, σ]; rw [pointStdDevScore_def, bernoulliStdDev_def]
  have hfK_int : IntegrableOn (fun θ ↦ f θ * K θ) (Set.Ioo (0 : ℝ) 1) volume := by
    refine (hf_int.integrableOn.const_mul (pointLikelihoodRatio θ₀ n k 0)).mono'
      (hf_int.integrableOn.aestronglyMeasurable.mul hK_cont.measurable.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun θ hθ ↦ by
      obtain ⟨hnn, hle⟩ := kernel_nonneg_and_le_zero hθ₀ hn hk ⟨hθ.1.le, hθ.2.le⟩
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn θ) hnn), mul_comm]
      exact mul_le_mul_of_nonneg_right hle (hf_nn θ)
  have hfW_int : IntegrableOn (fun θ ↦ f θ * W θ) (Set.Ioo (0 : ℝ) 1) volume := by
    refine (hf_int.integrableOn.const_mul (Real.exp (u ^ 2 / 2))).mono'
      (hf_int.integrableOn.aestronglyMeasurable.mul hW_cont.measurable.aestronglyMeasurable) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun θ _ ↦ by
      have hW_le : W θ ≤ Real.exp (u ^ 2 / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (xOf θ)])
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn θ) (Real.exp_pos _).le), mul_comm]
      exact mul_le_mul_of_nonneg_right hW_le (hf_nn θ)
  have hcongr_K : (∫ θ in Set.Ioo (0 : ℝ) 1,
      f θ * (θ / θ₀) ^ k * ((1 - θ) / (1 - θ₀)) ^ (n - k)) =
      ∫ θ in Set.Ioo (0 : ℝ) 1, f θ * K θ :=
    setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by dsimp only [K]; ring
  rw [densityLikelihoodRatio_def, hcongr_K, hgauss_ioo]
  constructor
  · have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        Real.exp (-δ_lo) * (f θ * W θ - Real.exp (-(5 / 8) * u ^ 2) * f θ) ≤ f θ * K θ := by
      intro θ hθ
      obtain ⟨hp, heq⟩ := kernel_eq_pointLikelihoodRatio k θ hθ₀ hn
      change pointHypothesisParam θ₀ n k (xOf θ) = θ at hp
      change K θ = pointLikelihoodRatio θ₀ n k (xOf θ) at heq
      rw [heq]
      by_cases hx_in : xOf θ ∈ Set.Ioo (-(3 / 2) * u) ((3 / 2) * u)
      · have hlo := (pointLikelihoodRatio_bounds_Ioo hθ₀.1 hθ₀.2 hn hk hu hε0 hε hbound hx_in).1
        have hexp_eq : Real.exp ((u ^ 2 - (xOf θ) ^ 2) / 2 -
            |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * m₀)) -
            (297 / 32) * (u ^ 2 * ε ^ 2 / (2 - 5 * ε))) = Real.exp (-δ_lo) * W θ := by
          dsimp only [W, δ_lo]; rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq] at hlo
        have h1 : Real.exp (-δ_lo) * (f θ * W θ - Real.exp (-(5 / 8) * u ^ 2) * f θ) ≤
            f θ * (Real.exp (-δ_lo) * W θ) := by
          have : 0 ≤ Real.exp (-δ_lo) * (Real.exp (-(5 / 8) * u ^ 2) * f θ) :=
            mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hf_nn θ))
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left hlo (hf_nn θ))
      · have hx_sq : ((3 / 2 : ℝ) * u) ^ 2 ≤ (xOf θ) ^ 2 := by
          rcases le_or_gt (xOf θ) (-(3 / 2) * u) with hle | hgt
          · nlinarith
          · have hge : (3 / 2) * u ≤ xOf θ := by
              by_contra hlt; exact hx_in ⟨hgt, not_le.mp hlt⟩
            nlinarith
        have hW_le : W θ ≤ Real.exp (-(5 / 8) * u ^ 2) :=
          Real.exp_le_exp.mpr (by rw [mul_pow] at hx_sq; linarith)
        have hneg : Real.exp (-δ_lo) * (f θ * W θ - Real.exp (-(5 / 8) * u ^ 2) * f θ) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (by nlinarith [hf_nn θ])
        exact hneg.trans (mul_nonneg (hf_nn θ)
          (pointLikelihoodRatio_nonneg hθ₀.1 hθ₀.2 (hp.symm ▸ ⟨hθ.1.le, hθ.2.le⟩)))
    have hint_lhs : IntegrableOn (fun θ ↦ Real.exp (-δ_lo) *
        (f θ * W θ - Real.exp (-(5 / 8) * u ^ 2) * f θ)) (Set.Ioo (0 : ℝ) 1) volume :=
      (hfW_int.sub (hf_int.integrableOn.const_mul _)).const_mul _
    have hmono := setIntegral_mono_on hint_lhs hfK_int measurableSet_Ioo hpt
    rw [integral_const_mul, integral_sub hfW_int (hf_int.integrableOn.const_mul _),
      integral_const_mul] at hmono
    have hle_mass : Real.exp (-(5 / 8) * u ^ 2) * (∫ θ in Set.Ioo (0 : ℝ) 1, f θ) ≤
        Real.exp (-(5 / 8) * u ^ 2) :=
      mul_le_of_le_one_right (Real.exp_pos _).le hf_mass_ioo
    nlinarith [(Real.exp_pos (-δ_lo)).le]
  · have hpt : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        f θ * K θ ≤ Real.exp δ_hi * (f θ * W θ) + Real.exp (-(u ^ 2 / 2)) * f θ := by
      intro θ hθ
      obtain ⟨hp, heq⟩ := kernel_eq_pointLikelihoodRatio k θ hθ₀ hn
      change pointHypothesisParam θ₀ n k (xOf θ) = θ at hp
      change K θ = pointLikelihoodRatio θ₀ n k (xOf θ) at heq
      rw [heq]
      by_cases hx_in : xOf θ ∈ Set.Ioo (-(3 / 2) * u) ((3 / 2) * u)
      · have hhi := (pointLikelihoodRatio_bounds_Ioo hθ₀.1 hθ₀.2 hn hk hu hε0 hε hbound hx_in).2
        have hexp_eq : Real.exp ((u ^ 2 - (xOf θ) ^ 2) / 2 +
            |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * m₀)) +
            (1 / 12) * (u ^ 2 * ε ^ 2 / (1 - ε))) = Real.exp δ_hi * W θ := by
          dsimp only [W, δ_hi]; rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq] at hhi
        have h1 := mul_le_mul_of_nonneg_left hhi (hf_nn θ)
        have hnn : 0 ≤ Real.exp (-(u ^ 2 / 2)) * f θ :=
          mul_nonneg (Real.exp_pos _).le (hf_nn θ)
        linarith
      · have hout := pointLikelihoodRatio_le_exp_neg_sq_div_two hθ₀.1 hθ₀.2 hn hk hu hε0 hε hbound
          hcond hx_in (hp.symm ▸ ⟨hθ.1.le, hθ.2.le⟩)
        have h1 := mul_le_mul_of_nonneg_left hout (hf_nn θ)
        have hnn : 0 ≤ Real.exp δ_hi * (f θ * W θ) :=
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (hf_nn θ) (Real.exp_pos _).le)
        linarith
    have hint_rhs : IntegrableOn
        (fun θ ↦ Real.exp δ_hi * (f θ * W θ) + Real.exp (-(u ^ 2 / 2)) * f θ)
        (Set.Ioo (0 : ℝ) 1) volume :=
      (hfW_int.const_mul _).add (hf_int.integrableOn.const_mul _)
    have hmono := setIntegral_mono_on hfK_int hint_rhs measurableSet_Ioo hpt
    rw [integral_add (hfW_int.const_mul _) (hf_int.integrableOn.const_mul _),
      integral_const_mul, integral_const_mul] at hmono
    have hle_mass : Real.exp (-(u ^ 2 / 2)) * (∫ θ in Set.Ioo (0 : ℝ) 1, f θ) ≤
        Real.exp (-(u ^ 2 / 2)) :=
      mul_le_of_le_one_right (Real.exp_pos _).le hf_mass_ioo
    linarith

/-- **Researcher B five-sigma witness (`\label{t: 5sigma}`, Table 4, lines 613–649)**:
at $n = 10^{11}$ and $k = 49{,}999{,}214{,}176$, the standardized deviation satisfies
$u > 4.969$ with two-sided $p$-value $< 10^{-6}$, yet `uniformFairLR n k < 1` (evidence slightly
favoring the fair-coin null $\theta = 1/2$) while `edwardsBound u > 28000`. -/
theorem researcherB_five_sigma_witness :
    let n : ℕ := 100000000000
    let k : ℕ := 49999214176
    let u : ℝ := fairStdDevScore n k
    4969 / 1000 < u ∧
      twoSidedNormalPValue u < 1 / 1000000 ∧
      uniformFairLR n k < 1 ∧
      28000 < edwardsBound u := by
  intro n k u
  have hsn_lt : Real.sqrt (n : ℝ) < 316228 := by
    rw [Real.sqrt_lt' (by norm_num)]; dsimp only [n]; norm_num
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by dsimp only [n]; norm_num)
  have hu_num : (n : ℝ) - 2 * (k : ℝ) = 1571648 := by dsimp only [n, k]; norm_num
  have hu_gt : 4969 / 1000 < u := by
    dsimp only [u]; rw [fairStdDevScore_def, hu_num]
    exact (lt_div_iff₀ hsn_pos).mpr
      ((mul_lt_mul_of_pos_left hsn_lt (by norm_num : (0 : ℝ) < 4969 / 1000)).trans (by norm_num))
  have hu_pos : 0 < u := by linarith
  have hu2_eq : u ^ 2 = 2470077435904 / 100000000000 := by
    dsimp only [u]; rw [fairStdDevScore_def, hu_num, div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    dsimp only [n]; norm_num
  have hexp_quad : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := fun t ht ↦ by
    have h := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; linarith
  have hexp_u2_gt : (52803977936 : ℝ) < Real.exp (u ^ 2) := by
    have h35 : 35 * Real.log 2 + 44 / 100 < u ^ 2 := by rw [hu2_eq]; linarith [Real.log_two_lt_d9]
    have hmono := Real.exp_lt_exp.mpr h35
    rw [Real.exp_add, show (35 : ℝ) * Real.log 2 = (35 : ℕ) * Real.log 2 by norm_num,
      Real.exp_nat_mul, Real.exp_log two_pos] at hmono
    have hq := hexp_quad (44 / 100) (by norm_num)
    have hnum : (52803977936 : ℝ) < (2 : ℝ) ^ 35 * (1 + 44 / 100 + (44 / 100) ^ 2 / 2) := by
      norm_num
    nlinarith
  refine ⟨hu_gt, ?_, ?_, ?_⟩
  · have hlt_p := (sq_lt_lambertW_two_div_pi_mul_sq_twoSidedNormalPValue hu_pos.ne').1
    have hp_pos : 0 < twoSidedNormalPValue u := twoSidedNormalPValue_pos u
    have hp2_lt : (twoSidedNormalPValue u) ^ 2 < 2 / (Real.pi * (u ^ 2 * Real.exp (u ^ 2))) := by
      rw [lt_div_iff₀ (by positivity)]
      have := (lt_div_iff₀ (by positivity)).mp hlt_p; linarith
    have h12 : 2 / (Real.pi * (u ^ 2 * Real.exp (u ^ 2))) < (1 / 1000000 : ℝ) ^ 2 := by
      have hu2_lo : (24 : ℝ) < u ^ 2 := by rw [hu2_eq]; norm_num
      have hprod1 : 24 * 52803977936 < u ^ 2 * Real.exp (u ^ 2) :=
        mul_lt_mul'' hu2_lo hexp_u2_gt (by norm_num) (by norm_num)
      have hprod2 : 3 * (24 * 52803977936) < Real.pi * (u ^ 2 * Real.exp (u ^ 2)) :=
        mul_lt_mul'' Real.pi_gt_three hprod1 (by norm_num) (by norm_num)
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hsq_lt := hp2_lt.trans h12
    nlinarith
  · have hz : |u / Real.sqrt n| < 1 := by
      rw [abs_of_pos (div_pos hu_pos hsn_pos), div_lt_one hsn_pos]
      have hsn_gt : (316227 : ℝ) < Real.sqrt (n : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]; dsimp only [n]; norm_num
      have hu_lt5 : u < 5 := by
        dsimp only [u]; rw [fairStdDevScore_def, hu_num]
        exact (div_lt_iff₀ hsn_pos).mpr ((by norm_num : (1571648 : ℝ) < 5 * 316227).trans
          (mul_lt_mul_of_pos_left hsn_gt (by norm_num)))
      linarith
    have hup := (uniformFairLR_log_bounds_exact (n := n) (k := k) (by dsimp [n]; norm_num)
      (by dsimp [n, k]; norm_num) hz).2
    rw [show fairStdDevScore n k = u from rfl] at hup
    have hlog_ub :
        Real.log (uniformFairLR n k * Real.sqrt (2 * (n : ℝ) / Real.pi)) < 12351 / 1000 := by
      have hz2 : (u / Real.sqrt n) ^ 2 = u ^ 2 / (n : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hz4 : (u / Real.sqrt n) ^ 4 = (u ^ 2 / (n : ℝ)) ^ 2 := by
        rw [show (u / Real.sqrt n) ^ 4 = ((u / Real.sqrt n) ^ 2) ^ 2 by ring, hz2]
      rw [sub_le_iff_le_add, sub_le_iff_le_add] at hup
      refine hup.trans_lt ?_
      rw [hz2, hz4, hu2_eq]; dsimp only [n]; norm_num
    have h2n_pi : (2 : ℝ) ^ 35 * (9 / 5) < 2 * (n : ℝ) / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      have hpi_lt : Real.pi < 31416 / 10000 := Real.pi_lt_d4.trans_eq (by norm_num)
      refine (mul_lt_mul_of_pos_left hpi_lt (by norm_num)).trans_le ?_
      dsimp only [n]; norm_num
    have hlog_lb : (12351 / 1000 : ℝ) < Real.log (Real.sqrt (2 * (n : ℝ) / Real.pi)) := by
      rw [Real.log_sqrt (by positivity)]
      have h1 := Real.log_lt_log (by positivity) h2n_pi
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
      have h95 : 4 / 9 ≤ Real.log (9 / 5 : ℝ) := by
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 5)]
      push_cast at h1; linarith [Real.log_two_gt_d9]
    have hlr_pos : 0 < uniformFairLR n k := uniformFairLR_pos (by dsimp [n, k]; norm_num)
    rw [Real.log_mul hlr_pos.ne' (Real.sqrt_pos.mpr (by positivity)).ne'] at hlog_ub
    have hlog_neg : Real.log (uniformFairLR n k) < 0 := by linarith
    have hexp0 := (Real.log_lt_iff_lt_exp hlr_pos).mp hlog_neg
    rwa [Real.exp_zero] at hexp0
  · rw [edwardsBound_def]
    have hsq_lt : (28000 * Real.sqrt (Real.exp 1 * u ^ 2)) ^ 2 < (Real.exp (u ^ 2 / 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
        show (2 : ℕ) * (u ^ 2 / 2) = u ^ 2 by push_cast; ring]
      have he_lt : Real.exp 1 < 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
      have hu2_lt : u ^ 2 < 24701 / 1000 := by rw [hu2_eq]; norm_num
      have hprod : (28000 : ℝ) ^ 2 * (Real.exp 1 * u ^ 2) < 52803977936 := by nlinarith
      linarith
    have hlt : 28000 * Real.sqrt (Real.exp 1 * u ^ 2) < Real.exp (u ^ 2 / 2) :=
      lt_of_pow_lt_pow_left₀ 2 (Real.exp_pos _).le hsq_lt
    rwa [lt_inv_mul_iff₀' (Real.sqrt_pos.mpr (by positivity))]

end Papers.arxiv_2408_12905
end
end
