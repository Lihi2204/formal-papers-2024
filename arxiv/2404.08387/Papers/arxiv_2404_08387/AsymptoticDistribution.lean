
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira W. Herbst, Jesper Møller, Anne Marie
   Svane, "The asymptotic distribution of the scaled remainder for pseudo golden ratio
   expansions of a continuous random variable", arXiv:2404.08387,
   https://arxiv.org/abs/2404.08387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08387.UniformRate

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Asymptotic Distribution and Convergence Rates for the Scaled Remainder

This module formalizes the main results of `arXiv:2404.08387` (Theorem 1.1,
equations `\eqref{dTV}` and `\eqref{fm-fbeta}`, and the explicit rate corollaries in Sections 1
and 2):

* `Papers.arxiv_2404_08387.remainderMeasure`: the distribution $P_m(B) = P(t^m(X) \in B)$ of the
  $m$-step scaled remainder $t^m(X)$.
* `Papers.arxiv_2404_08387.exists_lipschitz_pdf_integral_sub_lt`: density of Lipschitz
  probability densities on $[0, 1)$ in $L^1([0, 1))$.
* `Papers.arxiv_2404_08387.tendsto_tvDistance_invariantMeasure`: Theorem 1.1(1) (`\eqref{dTV}`),
  $\lim_{m \to \infty} d_{TV}(P_m, P_\beta) = 0$ for every continuous random variable $X$ on
  $[0, 1)$.
* `Papers.arxiv_2404_08387.lipschitz_supNorm_rate`: Theorem 1.1(2) (`\eqref{fm-fbeta}`),
  $\|f_m - f_\beta\|_\infty \le C_1(n) \beta^{-m_1} L_f + C_2(n) (\beta^{-1}|\lambda_2|)^{m_2}$.
* `Papers.arxiv_2404_08387.lipschitz_rate_general`,
  `Papers.arxiv_2404_08387.lipschitz_rate_two`, and
  `Papers.arxiv_2404_08387.lipschitz_rate_three`: explicit rates $O(\beta^{-m/2})$
  (`\eqref{eq:bound_0.5}`), $O(\beta^{-2m/3})$ for $n = 2$, and $O(\beta^{-3m/5})$ for $n = 3$.
* `Papers.arxiv_2404_08387.optimalRateExponent` and
  `Papers.arxiv_2404_08387.optimalRateExponent_gt_half`: the optimal exponent $t / (1 + t) > 1/2$
  of Section 2.
* `Papers.arxiv_2404_08387.nonvacuity_theorem_one_one`: joint non-vacuity check on $n = 2$ and
  the uniform distribution on $[0, 1)$.
-/

@[expose] public section

open scoped BigOperators ENNReal Filter Topology
open MeasureTheory Filter

namespace Papers.arxiv_2404_08387

/-- The probability distribution $P_m(B) = P(t^m(X) \in B) = \int_B f_m(x)\,dx$ of the $m$-step
scaled remainder $t^m(X)$ on $[0, 1)$, as in Section 1 and `(2.2)` (`\eqref{PtmX}`). -/
noncomputable def remainderMeasure (n : ℕ) (f : ℝ → ℝ) (m : ℕ) : Measure ℝ :=
  (volume.restrict (Set.Ico 0 1)).withDensity fun x ↦ ENNReal.ofReal (iteratedDensity n f m x)

lemma remainderMeasure_real_apply {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf_nonneg : ∀ x ∈ Set.Ico 0 1, 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ico 0 1) volume) (m : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (remainderMeasure n f m).real B =
      ∫ x in (betaMap n)^[m] ⁻¹' B ∩ Set.Ico 0 1, f x := by
  have hfm_nn : ∀ x, 0 ≤ iteratedDensity n f m x := iteratedDensity_nonneg hn hf_nonneg m
  have hfm_int := integrableOn_iteratedDensity hn hf_int m
  rw [remainderMeasure, Measure.real, withDensity_apply _ hB, Measure.restrict_restrict hB]
  have hnn : 0 ≤ᵐ[volume.restrict (B ∩ Set.Ico 0 1)] iteratedDensity n f m :=
    Filter.Eventually.of_forall hfm_nn
  rw [← ofReal_integral_eq_lintegral_ofReal (hfm_int.mono_set Set.inter_subset_right) hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg (hB.inter measurableSet_Ico) fun x _ ↦ hfm_nn x),
    setIntegral_iteratedDensity_eq hn hf_int m hB]

lemma isProbabilityMeasure_remainderMeasure {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf_nonneg : ∀ x ∈ Set.Ico 0 1, 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ico 0 1) volume)
    (hf_one : ∫ x in Set.Ico 0 1, f x = 1) (m : ℕ) :
    IsProbabilityMeasure (remainderMeasure n f m) := by
  refine ⟨?_⟩
  rw [remainderMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ico 0 1)] iteratedDensity n f m :=
    Filter.Eventually.of_forall (iteratedDensity_nonneg hn hf_nonneg m)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_iteratedDensity hn hf_int m) hnn,
    integral_iteratedDensity_eq hn hf_int m, hf_one, ENNReal.ofReal_one]

/-- Approximation in $L^1([0, 1))$ of an arbitrary probability density $f$ on $[0, 1)$ by a
Lipschitz continuous probability density $g$ on $[0, 1)$, used in the proof of Theorem 1.1. -/
theorem exists_lipschitz_pdf_integral_sub_lt {f : ℝ → ℝ}
    (hf_nonneg : ∀ x ∈ Set.Ico 0 1, 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ico 0 1) volume)
    (hf_one : ∫ x in Set.Ico 0 1, f x = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : ℝ → ℝ) (L_g : ℝ),
      0 ≤ L_g ∧
      Measurable g ∧
      (∀ x ∈ Set.Ico 0 1, 0 ≤ g x) ∧
      (∀ x ∈ Set.Ico 0 1, ∀ y ∈ Set.Ico 0 1, |g x - g y| ≤ L_g * |x - y|) ∧
      (∫ x in Set.Ico 0 1, g x = 1) ∧
      ∫ x in Set.Ico 0 1, |f x - g x| < ε := by
  let δ : ℝ := min (ε / 5) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_eps : 4 * δ < ε := by
    have : δ ≤ ε / 5 := min_le_left _ _
    linarith
  have hδ_half : 2 * δ ≤ 1 / 2 := by
    have : δ ≤ 1 / 4 := min_le_right _ _
    linarith
  let f₀ : ℝ → ℝ := (Set.Ico (0 : ℝ) 1).indicator f
  have hf₀ : Integrable f₀ volume := hf_int.integrable_indicator measurableSet_Ico
  obtain ⟨h₀, hh₀_cs, hh₀_le, hh₀_cont, hh₀_int⟩ :=
    hf₀.exists_hasCompactSupport_integral_sub_le hδ_pos
  let h₁ : ℝ → ℝ := fun x ↦ max (h₀ x) 0
  have hh₁_cont : Continuous h₁ := hh₀_cont.max continuous_const
  have hh₁_int_Ico : IntegrableOn h₁ (Set.Ico 0 1) volume :=
    hh₁_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hfh₁_le : ∫ x in Set.Ico 0 1, |f x - h₁ x| ≤ δ := by
    have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1, |f x - h₁ x| ≤ |f₀ x - h₀ x| := by
      intro x hx
      have hf₀_eq : f₀ x = f x := Set.indicator_of_mem hx f
      rw [hf₀_eq]
      dsimp [h₁]
      by_cases hh0 : 0 ≤ h₀ x
      · rw [max_eq_left hh0]
      · push Not at hh0
        rw [max_eq_right hh0.le, sub_zero, abs_of_nonneg (hf_nonneg x hx),
          abs_of_nonneg (by linarith [hf_nonneg x hx])]
        linarith
    have h1 := setIntegral_mono_on (hf_int.sub hh₁_int_Ico).norm
      (hf₀.sub hh₀_int).norm.integrableOn measurableSet_Ico hpt
    have h2 : ∫ x in Set.Ico 0 1, |f₀ x - h₀ x| ≤ ∫ x : ℝ, |f₀ x - h₀ x| :=
      setIntegral_le_integral (hf₀.sub hh₀_int).norm
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    have h3 : ∫ x : ℝ, |f₀ x - h₀ x| ≤ δ := by
      simpa [Real.norm_eq_abs] using hh₀_le
    simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
    linarith
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 h₁
    hh₁_cont.continuousOn (δ / 2) (by positivity)
  let p : ℝ → ℝ := fun x ↦ P.eval x + δ / 2
  have hp_meas : Measurable p := P.continuous.measurable.add measurable_const
  have hp_int_Ico : IntegrableOn p (Set.Ico 0 1) volume :=
    (P.continuous.add continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ico_subset_Icc_self
  have hp_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ p x := by
    intro x hx
    have hPx := (abs_lt.mp (hP x hx)).1
    have hh₁_nn : 0 ≤ h₁ x := le_max_right _ _
    dsimp [p]
    linarith
  have hh₁p_le : ∫ x in Set.Ico 0 1, |h₁ x - p x| ≤ δ := by
    have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1, |h₁ x - p x| ≤ δ := by
      intro x hx
      have hPx := abs_lt.mp (hP x (Set.Ico_subset_Icc_self hx))
      dsimp [p]
      rw [abs_le]
      constructor <;> linarith
    calc ∫ x in Set.Ico 0 1, |h₁ x - p x|
        ≤ ∫ _x in Set.Ico (0 : ℝ) 1, δ :=
          setIntegral_mono_on (hh₁_int_Ico.sub hp_int_Ico).norm
            (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico hpt
      _ = δ := by
          rw [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
  have hfp_le : ∫ x in Set.Ico 0 1, |f x - p x| ≤ 2 * δ := by
    have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1, |f x - p x| ≤ |f x - h₁ x| + |h₁ x - p x| := by
      intro x _
      calc |f x - p x| = |(f x - h₁ x) + (h₁ x - p x)| := by ring_nf
        _ ≤ |f x - h₁ x| + |h₁ x - p x| := abs_add_le _ _
    have h1 := setIntegral_mono_on (hf_int.sub hp_int_Ico).norm
      ((hf_int.sub hh₁_int_Ico).norm.add (hh₁_int_Ico.sub hp_int_Ico).norm)
      measurableSet_Ico hpt
    have hadd := integral_add (hf_int.sub hh₁_int_Ico).norm (hh₁_int_Ico.sub hp_int_Ico).norm
    simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs] at h1 hadd
    linarith
  have hp_cd : ContDiff ℝ 1 p := by
    have hp_eq : p = fun x : ℝ ↦
        (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * x ^ i) + δ / 2 := by
      ext x
      dsimp [p]
      rw [Polynomial.eval_eq_sum_range]
    rw [hp_eq]
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)).add contDiff_const
  obtain ⟨K_p, hKp⟩ :=
    hp_cd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  let I_p : ℝ := ∫ x in Set.Ico 0 1, p x
  have hIp_diff : |1 - I_p| ≤ 2 * δ := by
    rw [← hf_one]
    dsimp [I_p]
    rw [← integral_sub hf_int hp_int_Ico]
    exact (abs_integral_le_integral_abs).trans hfp_le
  have hIp_ge : 1 / 2 ≤ I_p := by
    have := (abs_le.mp hIp_diff).2
    linarith
  have hIp_pos : 0 < I_p := by linarith
  refine ⟨fun x ↦ I_p⁻¹ * p x, I_p⁻¹ * (K_p : ℝ),
    mul_nonneg (inv_nonneg.mpr hIp_pos.le) K_p.coe_nonneg,
    measurable_const.mul hp_meas, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact mul_nonneg (inv_nonneg.mpr hIp_pos.le) (hp_nonneg x (Set.Ico_subset_Icc_self hx))
  · intro x hx y hy
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hIp_pos.le), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hIp_pos.le)
    have hdist := hKp.dist_le_mul x (Set.Ico_subset_Icc_self hx) y (Set.Ico_subset_Icc_self hy)
    simpa [Real.dist_eq] using hdist
  · rw [integral_const_mul, inv_mul_cancel₀ hIp_pos.ne']
  · have hg_int : IntegrableOn (fun x ↦ I_p⁻¹ * p x) (Set.Ico 0 1) volume :=
      hp_int_Ico.const_mul I_p⁻¹
    have hg_one : ∫ x in Set.Ico 0 1, I_p⁻¹ * p x = 1 := by
      rw [integral_const_mul, inv_mul_cancel₀ hIp_pos.ne']
    have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        |f x - I_p⁻¹ * p x| ≤ |f x - p x| + |I_p - 1| * (I_p⁻¹ * p x) := by
      intro x hx
      have hp_eq : p x = I_p * (I_p⁻¹ * p x) := by
        rw [← mul_assoc, mul_inv_cancel₀ hIp_pos.ne', one_mul]
      have hdecomp : f x - I_p⁻¹ * p x = (f x - p x) + (I_p - 1) * (I_p⁻¹ * p x) := by
        calc f x - I_p⁻¹ * p x
            = (f x - I_p * (I_p⁻¹ * p x)) + (I_p - 1) * (I_p⁻¹ * p x) := by ring
          _ = (f x - p x) + (I_p - 1) * (I_p⁻¹ * p x) := by rw [← hp_eq]
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg
        (mul_nonneg (inv_nonneg.mpr hIp_pos.le) (hp_nonneg x (Set.Ico_subset_Icc_self hx)))]
    have h1 := setIntegral_mono_on (hf_int.sub hg_int).norm
      ((hf_int.sub hp_int_Ico).norm.add (hg_int.const_mul |I_p - 1|))
      measurableSet_Ico hpt
    have hadd := integral_add (hf_int.sub hp_int_Ico).norm (hg_int.const_mul |I_p - 1|)
    simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, integral_const_mul,
      hg_one, mul_one, abs_sub_comm] at h1 hadd
    linarith

/-- Theorem 1.1(1) (`\label{mainthm}`, `\eqref{dTV}`): for any continuous random variable $X$ on
$[0, 1)$ with probability density function $f$, the distribution $P_m$ of the $m$-step scaled
remainder $t^m(X)$ converges in total variation distance to $P_\beta$ as $m \to \infty$:
$$\lim_{m \to \infty} d_{TV}(P_m, P_\beta) = 0.$$ -/
theorem tendsto_tvDistance_invariantMeasure {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf_meas : Measurable f)
    (hf_nonneg : ∀ x ∈ Set.Ico 0 1, 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ico 0 1) volume)
    (hf_one : ∫ x in Set.Ico 0 1, f x = 1) :
    Tendsto (fun m ↦ tvDistance (remainderMeasure n f m) (invariantMeasure n))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, L_g, hLg, hg_meas, hg_nn, hg_lip, hg_one, hfg_lt⟩ :=
    exists_lipschitz_pdf_integral_sub_lt hf_nonneg hf_int hf_one (half_pos hε)
  have hg_int : IntegrableOn g (Set.Ico 0 1) volume := by
    refine Integrable.mono' (g := fun _ ↦ |g 0| + L_g)
      (integrableOn_const (hs := measure_Ico_lt_top.ne))
      hg_meas.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ico]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [Real.norm_eq_abs]
    have hdiff := hg_lip x hx 0 ⟨le_rfl, zero_lt_one⟩
    rw [sub_zero, abs_of_nonneg hx.1] at hdiff
    have habs : |g x| ≤ |g 0| + |g x - g 0| := by
      have := abs_add_le (g 0) (g x - g 0)
      simpa using this
    nlinarith [hx.2]
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := lipschitz_iteratedDensity_sub_invariantDensity_bound hn
  have hβ_pos := pseudoGoldenMean_pos hn
  have hβ_gt1 := pseudoGoldenMean_gt_one hn
  have hl2_pos := secondRootModulus_pos hn
  have hl2_lt1 := secondRootModulus_lt_one hn
  have hr1_nn : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr hβ_pos.le
  have hr1_lt1 : (pseudoGoldenMean n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ_gt1
  have hr2_nn : 0 ≤ (pseudoGoldenMean n)⁻¹ * secondRootModulus hn :=
    mul_nonneg hr1_nn hl2_pos.le
  have hr2_lt1 : (pseudoGoldenMean n)⁻¹ * secondRootModulus hn < 1 := by
    nlinarith
  have ht1 : Tendsto (fun m : ℕ ↦ C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_g)
      atTop (nhds 0) := by
    have hdiv2 : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨2 * b, fun m hm ↦ by omega⟩
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr1_nn hr1_lt1).comp hdiv2
    simpa using (tendsto_const_nhds.mul hpow).mul tendsto_const_nhds
  have ht2 : Tendsto
      (fun m : ℕ ↦ C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2))
      atTop (nhds 0) := by
    have hsub_tendsto : Tendsto (fun m : ℕ ↦ m - m / 2) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨2 * b, fun m hm ↦ by omega⟩
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_nn hr2_lt1).comp hsub_tendsto
    simpa using tendsto_const_nhds.mul hpow
  have hsum_tendsto : Tendsto
      (fun m : ℕ ↦ C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_g +
        C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2))
      atTop (nhds 0) := by
    simpa using ht1.add ht2
  rw [Metric.tendsto_atTop] at hsum_tendsto
  obtain ⟨N₀, hN₀⟩ := hsum_tendsto (ε / 2) (half_pos hε)
  refine ⟨max N₀ (4 * n - 1), fun m hm ↦ ?_⟩
  have hm_N₀ : N₀ ≤ m := (le_max_left _ _).trans hm
  have hm_4n : 4 * n - 1 ≤ m := (le_max_right _ _).trans hm
  have hm₁ : n - 1 ≤ m / 2 := by omega
  have hm₂ : 2 * n ≤ m - m / 2 := by omega
  have hm_split : m / 2 + (m - m / 2) = m := Nat.add_sub_of_le (Nat.div_le_self m 2)
  have htv_eq :
      tvDistance (remainderMeasure n f m) (invariantMeasure n) =
        1 / 2 * ∫ x in Set.Ico 0 1, |iteratedDensity n f m x - invariantDensity n x| :=
    tvDistance_eq_half_integral_abs
      (measurable_iteratedDensity hf_meas n m) (measurable_invariantDensity n)
      (fun x _ ↦ iteratedDensity_nonneg hn hf_nonneg m x)
      (fun x _ ↦ invariantDensity_nonneg hn x)
      (integrableOn_iteratedDensity hn hf_int m) (integrableOn_invariantDensity hn)
      ((integral_iteratedDensity_eq hn hf_int m).trans hf_one) (integral_invariantDensity hn)
  have hl1_fg := integral_abs_iteratedDensity_sub_le hn hf_int hg_int m
  have hgm_int := integrableOn_iteratedDensity hn hg_int m
  have hfb_int := integrableOn_invariantDensity hn
  have hfm_int := integrableOn_iteratedDensity hn hf_int m
  have hl1_gf :
      ∫ x in Set.Ico 0 1, |iteratedDensity n g m x - invariantDensity n x| ≤
        C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_g +
          C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2) := by
    have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        |iteratedDensity n g m x - invariantDensity n x| ≤
          C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_g +
            C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2) := by
      intro x hx
      nth_rw 1 [← hm_split]
      exact hbound hLg hg_nn hg_lip hg_one hm₁ hm₂ x hx
    calc ∫ x in Set.Ico 0 1, |iteratedDensity n g m x - invariantDensity n x|
        ≤ ∫ _x in Set.Ico (0 : ℝ) 1,
            (C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_g +
              C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2)) :=
          setIntegral_mono_on (hgm_int.sub hfb_int).norm
            (integrableOn_const (hs := measure_Ico_lt_top.ne)) measurableSet_Ico hpt
      _ = C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_g +
            C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, one_mul]
  have htri_int :
      ∫ x in Set.Ico 0 1, |iteratedDensity n f m x - invariantDensity n x| ≤
        (∫ x in Set.Ico 0 1, |iteratedDensity n f m x - iteratedDensity n g m x|) +
          ∫ x in Set.Ico 0 1, |iteratedDensity n g m x - invariantDensity n x| := by
    have hpt : ∀ x ∈ Set.Ico (0 : ℝ) 1,
        |iteratedDensity n f m x - invariantDensity n x| ≤
          |iteratedDensity n f m x - iteratedDensity n g m x| +
            |iteratedDensity n g m x - invariantDensity n x| := by
      intro x _
      calc |iteratedDensity n f m x - invariantDensity n x|
          = |(iteratedDensity n f m x - iteratedDensity n g m x) +
              (iteratedDensity n g m x - invariantDensity n x)| := by ring_nf
        _ ≤ |iteratedDensity n f m x - iteratedDensity n g m x| +
              |iteratedDensity n g m x - invariantDensity n x| := abs_add_le _ _
    have h1 := setIntegral_mono_on (hfm_int.sub hfb_int).norm
      ((hfm_int.sub hgm_int).norm.add (hgm_int.sub hfb_int).norm) measurableSet_Ico hpt
    have hadd := integral_add (hfm_int.sub hgm_int).norm (hgm_int.sub hfb_int).norm
    simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs] at h1 hadd
    linarith
  have hsum_nonneg :
      0 ≤ C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_g +
        C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2) :=
    add_nonneg (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hr1_nn _)) hLg)
      (mul_nonneg hC₂ (pow_nonneg hr2_nn _))
  have hsum_lt :
      C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_g +
        C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2) < ε / 2 := by
    have hdist := hN₀ m hm_N₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nonneg] at hdist
    exact hdist
  have htv_nonneg : 0 ≤ tvDistance (remainderMeasure n f m) (invariantMeasure n) := by
    rw [htv_eq]
    exact mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htv_nonneg]
  linarith

/-- Theorem 1.1(2) (`\label{mainthm}`, `\eqref{fm-fbeta}`): if $f$ is a Lipschitz probability
density on $[0, 1)$ with $|f(x) - f(y)| \le L_f |x - y|$, then for every $m_1 \ge n - 1$ and
$m_2 \ge 2n$ ($m = m_1 + m_2 > 2n$),
$$\|f_m - f_\beta\|_\infty \le C_1(n) \beta^{-m_1} L_f + C_2(n) (\beta^{-1} |\lambda_2|)^{m_2}.$$ -/
theorem lipschitz_supNorm_rate {n : ℕ} (hn : 2 ≤ n) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {f : ℝ → ℝ} {L_f : ℝ},
        0 ≤ L_f →
        (∀ x ∈ Set.Ico 0 1, 0 ≤ f x) →
        (∀ x ∈ Set.Ico 0 1, ∀ y ∈ Set.Ico 0 1, |f x - f y| ≤ L_f * |x - y|) →
        (∫ x in Set.Ico 0 1, f x = 1) →
        ∀ {m₁ m₂ : ℕ}, n - 1 ≤ m₁ → 2 * n ≤ m₂ →
          ∀ x ∈ Set.Ico 0 1,
            |iteratedDensity n f (m₁ + m₂) x - invariantDensity n x| ≤
              C₁ * (pseudoGoldenMean n)⁻¹ ^ m₁ * L_f +
                C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ m₂ :=
  lipschitz_iteratedDensity_sub_invariantDensity_bound hn

/-- Equation `(1.7)` (`\eqref{eq:bound_0.5}`): for any $n \ge 2$ and any Lipschitz probability
density $f$ on $[0, 1)$, choosing $m_1 = \lfloor m / 2 \rfloor$ yields
$\|f_m - f_\beta\|_\infty = O(\beta^{-m/2})$. -/
theorem lipschitz_rate_general {n : ℕ} (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℝ → ℝ} {L_f : ℝ},
        0 ≤ L_f →
        (∀ x ∈ Set.Ico 0 1, 0 ≤ f x) →
        (∀ x ∈ Set.Ico 0 1, ∀ y ∈ Set.Ico 0 1, |f x - f y| ≤ L_f * |x - y|) →
        (∫ x in Set.Ico 0 1, f x = 1) →
        ∀ {m : ℕ}, 4 * n - 1 ≤ m →
          ∀ x ∈ Set.Ico 0 1,
            |iteratedDensity n f m x - invariantDensity n x| ≤
              C * (1 + L_f) * (pseudoGoldenMean n)⁻¹ ^ (m / 2) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := lipschitz_supNorm_rate hn
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro f L_f hLf hf_nn hf_lip hf_one m hm x hx
  have hm₁ : n - 1 ≤ m / 2 := by omega
  have hm₂ : 2 * n ≤ m - m / 2 := by omega
  have hsplit : m / 2 + (m - m / 2) = m := Nat.add_sub_of_le (Nat.div_le_self m 2)
  have hβ_pos := pseudoGoldenMean_pos hn
  have hβ_inv_nn : 0 ≤ (pseudoGoldenMean n)⁻¹ := inv_nonneg.mpr hβ_pos.le
  have hβ_inv_lt1 : (pseudoGoldenMean n)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (pseudoGoldenMean_gt_one hn)
  have hl2_nn : 0 ≤ secondRootModulus hn := (secondRootModulus_pos hn).le
  have hl2_le1 : secondRootModulus hn ≤ 1 := (secondRootModulus_lt_one hn).le
  have hprod_le : (pseudoGoldenMean n)⁻¹ * secondRootModulus hn ≤ (pseudoGoldenMean n)⁻¹ := by
    nlinarith
  have hpow_le :
      ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2) ≤
        (pseudoGoldenMean n)⁻¹ ^ (m / 2) := by
    calc ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2)
        ≤ (pseudoGoldenMean n)⁻¹ ^ (m - m / 2) :=
          pow_le_pow_left₀ (mul_nonneg hβ_inv_nn hl2_nn) hprod_le _
      _ ≤ (pseudoGoldenMean n)⁻¹ ^ (m / 2) :=
          pow_le_pow_of_le_one hβ_inv_nn hβ_inv_lt1.le (by omega)
  have hb := hbound hLf hf_nn hf_lip hf_one hm₁ hm₂ x hx
  rw [hsplit] at hb
  refine hb.trans ?_
  have hp := pow_nonneg hβ_inv_nn (m / 2)
  have h1 : C₁ * (pseudoGoldenMean n)⁻¹ ^ (m / 2) * L_f ≤
      C₁ * (1 + L_f) * (pseudoGoldenMean n)⁻¹ ^ (m / 2) := by
    nlinarith
  have hC₂_le : C₂ ≤ C₂ * (1 + L_f) := by nlinarith
  have h2 : C₂ * ((pseudoGoldenMean n)⁻¹ * secondRootModulus hn) ^ (m - m / 2) ≤
      C₂ * (1 + L_f) * (pseudoGoldenMean n)⁻¹ ^ (m / 2) :=
    (mul_le_mul_of_nonneg_left hpow_le hC₂).trans (mul_le_mul_of_nonneg_right hC₂_le hp)
  linarith

/-- Section 1 rate corollary for $n = 2$ (golden mean): since $|\lambda_2| = \beta^{-1}$,
choosing $m_1 = \lfloor 2m / 3 \rfloor$ gives $\|f_m - f_\beta\|_\infty = O(\beta^{-2m/3})$. -/
theorem lipschitz_rate_two :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℝ → ℝ} {L_f : ℝ},
        0 ≤ L_f →
        (∀ x ∈ Set.Ico 0 1, 0 ≤ f x) →
        (∀ x ∈ Set.Ico 0 1, ∀ y ∈ Set.Ico 0 1, |f x - f y| ≤ L_f * |x - y|) →
        (∫ x in Set.Ico 0 1, f x = 1) →
        ∀ {m : ℕ}, 12 ≤ m →
          ∀ x ∈ Set.Ico 0 1,
            |iteratedDensity 2 f m x - invariantDensity 2 x| ≤
              C * (1 + L_f) * (pseudoGoldenMean 2)⁻¹ ^ (2 * m / 3) := by
  have hn : 2 ≤ 2 := le_rfl
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := lipschitz_supNorm_rate hn
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro f L_f hLf hf_nn hf_lip hf_one m hm x hx
  have hm₁ : 2 - 1 ≤ 2 * m / 3 := by omega
  have hm₂ : 2 * 2 ≤ m - 2 * m / 3 := by omega
  have hsplit : 2 * m / 3 + (m - 2 * m / 3) = m := Nat.add_sub_of_le (by omega)
  have hβ_pos := pseudoGoldenMean_pos hn
  have hβ_inv_nn : 0 ≤ (pseudoGoldenMean 2)⁻¹ := inv_nonneg.mpr hβ_pos.le
  have hβ_inv_lt1 : (pseudoGoldenMean 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (pseudoGoldenMean_gt_one hn)
  have hl2 : secondRootModulus hn = (pseudoGoldenMean 2)⁻¹ := secondRootModulus_eq_two
  have hprod_eq : (pseudoGoldenMean 2)⁻¹ * secondRootModulus hn = (pseudoGoldenMean 2)⁻¹ ^ 2 := by
    rw [hl2, sq]
  have hpow_le :
      ((pseudoGoldenMean 2)⁻¹ * secondRootModulus hn) ^ (m - 2 * m / 3) ≤
        (pseudoGoldenMean 2)⁻¹ ^ (2 * m / 3) := by
    rw [hprod_eq, ← pow_mul]
    exact pow_le_pow_of_le_one hβ_inv_nn hβ_inv_lt1.le (by omega)
  have hb := hbound hLf hf_nn hf_lip hf_one hm₁ hm₂ x hx
  rw [hsplit] at hb
  refine hb.trans ?_
  have hp := pow_nonneg hβ_inv_nn (2 * m / 3)
  have h1 : C₁ * (pseudoGoldenMean 2)⁻¹ ^ (2 * m / 3) * L_f ≤
      C₁ * (1 + L_f) * (pseudoGoldenMean 2)⁻¹ ^ (2 * m / 3) := by nlinarith
  have hC₂_le : C₂ ≤ C₂ * (1 + L_f) := by nlinarith
  have h2 : C₂ * ((pseudoGoldenMean 2)⁻¹ * secondRootModulus hn) ^ (m - 2 * m / 3) ≤
      C₂ * (1 + L_f) * (pseudoGoldenMean 2)⁻¹ ^ (2 * m / 3) :=
    (mul_le_mul_of_nonneg_left hpow_le hC₂).trans (mul_le_mul_of_nonneg_right hC₂_le hp)
  linarith

/-- Section 1 rate corollary for $n = 3$: since $|\lambda_2| = \beta^{-1/2}$, choosing
$m_1 = \lfloor 3m / 5 \rfloor$ gives $\|f_m - f_\beta\|_\infty = O(\beta^{-3m/5})$. -/
theorem lipschitz_rate_three :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f : ℝ → ℝ} {L_f : ℝ},
        0 ≤ L_f →
        (∀ x ∈ Set.Ico 0 1, 0 ≤ f x) →
        (∀ x ∈ Set.Ico 0 1, ∀ y ∈ Set.Ico 0 1, |f x - f y| ≤ L_f * |x - y|) →
        (∫ x in Set.Ico 0 1, f x = 1) →
        ∀ {m : ℕ}, 15 ≤ m →
          ∀ x ∈ Set.Ico 0 1,
            |iteratedDensity 3 f m x - invariantDensity 3 x| ≤
              C * (1 + L_f) * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) := by
  have hn : 2 ≤ 3 := by omega
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := lipschitz_supNorm_rate hn
  refine ⟨C₁ + C₂ * pseudoGoldenMean 3,
    add_nonneg hC₁ (mul_nonneg hC₂ (pseudoGoldenMean_pos hn).le), ?_⟩
  intro f L_f hLf hf_nn hf_lip hf_one m hm x hx
  have hm₁ : 3 - 1 ≤ 3 * m / 5 := by omega
  have hm₂ : 2 * 3 ≤ m - 3 * m / 5 := by omega
  have hsplit : 3 * m / 5 + (m - 3 * m / 5) = m := Nat.add_sub_of_le (by omega)
  have hβ_pos := pseudoGoldenMean_pos hn
  have hβ_ne := pseudoGoldenMean_ne_zero hn
  have hβ_inv_nn : 0 ≤ (pseudoGoldenMean 3)⁻¹ := inv_nonneg.mpr hβ_pos.le
  have hβ_inv_lt1 : (pseudoGoldenMean 3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (pseudoGoldenMean_gt_one hn)
  have hl2_sq : secondRootModulus hn ^ 2 = (pseudoGoldenMean 3)⁻¹ := by
    rw [secondRootModulus_eq_three]
    have h1 : (2 : ℝ) * (-(1 / ((3 : ℝ) - 1))) = -1 := by norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ_pos.le]
    norm_num [h1, Real.rpow_neg_one]
  have hprod_sq :
      ((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ 2 = (pseudoGoldenMean 3)⁻¹ ^ 3 := by
    rw [mul_pow, hl2_sq]
    ring
  let m₂ := m - 3 * m / 5
  have hdiv_rem : 2 * (m₂ / 2) + m₂ % 2 = m₂ := Nat.div_add_mod m₂ 2
  have hrem_le1 : m₂ % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt m₂ (by omega))
  have hprod_nn : 0 ≤ (pseudoGoldenMean 3)⁻¹ * secondRootModulus hn :=
    mul_nonneg hβ_inv_nn (secondRootModulus_pos hn).le
  have hprod_le_one : (pseudoGoldenMean 3)⁻¹ * secondRootModulus hn ≤ 1 := by
    have := (secondRootModulus_lt_one hn).le
    nlinarith
  have hpow_le :
      ((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ m₂ ≤
        pseudoGoldenMean 3 * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) := by
    have hsplit_pow :
        ((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ m₂ =
          (((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ 2) ^ (m₂ / 2) *
            ((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ (m₂ % 2) := by
      rw [← pow_mul, ← pow_add, hdiv_rem]
    rw [hsplit_pow, hprod_sq, ← pow_mul]
    have hpart1 : (pseudoGoldenMean 3)⁻¹ ^ (3 * (m₂ / 2)) ≤
        pseudoGoldenMean 3 * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) := by
      have hexp : 3 * m / 5 ≤ 3 * (m₂ / 2) + 1 := by
        dsimp [m₂] at hdiv_rem ⊢
        omega
      calc (pseudoGoldenMean 3)⁻¹ ^ (3 * (m₂ / 2))
          = pseudoGoldenMean 3 * ((pseudoGoldenMean 3)⁻¹ *
              (pseudoGoldenMean 3)⁻¹ ^ (3 * (m₂ / 2))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hβ_ne, one_mul]
        _ = pseudoGoldenMean 3 * (pseudoGoldenMean 3)⁻¹ ^ (3 * (m₂ / 2) + 1) := by
            rw [pow_succ']
        _ ≤ pseudoGoldenMean 3 * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hβ_inv_nn hβ_inv_lt1.le hexp) hβ_pos.le
    have hpart2 : ((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ (m₂ % 2) ≤ 1 :=
      pow_le_one₀ hprod_nn hprod_le_one
    calc ((pseudoGoldenMean 3)⁻¹ ^ (3 * (m₂ / 2))) *
          (((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ (m₂ % 2))
        ≤ (pseudoGoldenMean 3 * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5)) * 1 :=
          mul_le_mul hpart1 hpart2 (pow_nonneg hprod_nn _)
            (mul_nonneg hβ_pos.le (pow_nonneg hβ_inv_nn _))
      _ = pseudoGoldenMean 3 * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) := mul_one _
  have hb := hbound hLf hf_nn hf_lip hf_one hm₁ hm₂ x hx
  rw [hsplit] at hb
  refine hb.trans ?_
  have hp := pow_nonneg hβ_inv_nn (3 * m / 5)
  have h1 : C₁ * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) * L_f ≤
      C₁ * (1 + L_f) * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) := by nlinarith
  have hC₂_le : C₂ * pseudoGoldenMean 3 ≤ C₂ * pseudoGoldenMean 3 * (1 + L_f) := by
    have : 0 ≤ C₂ * pseudoGoldenMean 3 := mul_nonneg hC₂ hβ_pos.le
    nlinarith
  have h2 : C₂ * ((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ m₂ ≤
      (C₂ * pseudoGoldenMean 3) * (1 + L_f) * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) := by
    have hstep1 : C₂ * ((pseudoGoldenMean 3)⁻¹ * secondRootModulus hn) ^ m₂ ≤
        (C₂ * pseudoGoldenMean 3) * (pseudoGoldenMean 3)⁻¹ ^ (3 * m / 5) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow_le hC₂
    exact hstep1.trans (mul_le_mul_of_nonneg_right hC₂_le hp)
  linarith

/-- The optimal continuous-relaxation exponent parameter
$t = \ln(\beta^{-1}|\lambda_2|) / \ln(\beta^{-1}) = 1 - \ln(|\lambda_2|) / \ln(\beta)$
from Section 2. -/
noncomputable def optimalRateParam {n : ℕ} (hn : 2 ≤ n) : ℝ :=
  1 - Real.log (secondRootModulus hn) / Real.log (pseudoGoldenMean n)

/-- In Section 2, since $|\lambda_2| < 1 < \beta$, the optimal rate exponent
$t / (1 + t)$ strictly exceeds the general lower bound $1 / 2$ of `\eqref{eq:bound_0.5}`. -/
theorem optimalRateExponent_gt_half {n : ℕ} (hn : 2 ≤ n) :
    1 / 2 < optimalRateParam hn / (1 + optimalRateParam hn) := by
  have hl2_pos := secondRootModulus_pos hn
  have hl2_lt1 := secondRootModulus_lt_one hn
  have hβ_gt1 := pseudoGoldenMean_gt_one hn
  have hlog_l2_neg : Real.log (secondRootModulus hn) < 0 := Real.log_neg hl2_pos hl2_lt1
  have hlog_β_pos : 0 < Real.log (pseudoGoldenMean n) := Real.log_pos hβ_gt1
  have hdiv_neg : Real.log (secondRootModulus hn) / Real.log (pseudoGoldenMean n) < 0 :=
    div_neg_of_neg_of_pos hlog_l2_neg hlog_β_pos
  have ht_gt1 : 1 < optimalRateParam hn := by
    unfold optimalRateParam
    linarith
  rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- Joint non-vacuity witness for Theorem 1.1 and `lipschitz_rate_two` on
$n = 2$ (golden mean $\beta = \varphi$) and the uniform probability density $f(x) = 1$ on
$[0, 1)$ (the $\alpha = 1$ case examined in Section 2). -/
theorem nonvacuity_theorem_one_one :
    Tendsto (fun m ↦ tvDistance (remainderMeasure 2 (fun _ ↦ 1) m) (invariantMeasure 2))
      atTop (nhds 0) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, 12 ≤ m →
      ∀ x ∈ Set.Ico 0 1,
        |iteratedDensity 2 (fun _ ↦ 1) m x - invariantDensity 2 x| ≤
          C * (pseudoGoldenMean 2)⁻¹ ^ (2 * m / 3) := by
  have hn : 2 ≤ 2 := le_rfl
  have hf_meas : Measurable (fun _ : ℝ ↦ (1 : ℝ)) := measurable_const
  have hf_nn : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ (fun _ : ℝ ↦ (1 : ℝ)) x := fun _ _ ↦ zero_le_one
  have hf_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ico 0 1) volume :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  have hf_one : ∫ _x in Set.Ico (0 : ℝ) 1, (1 : ℝ) = 1 := by
    rw [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one]
  have hf_lip : ∀ x ∈ Set.Ico (0 : ℝ) 1, ∀ y ∈ Set.Ico (0 : ℝ) 1,
      |(1 : ℝ) - 1| ≤ 0 * |x - y| := fun _ _ _ _ ↦ by simp
  refine ⟨tendsto_tvDistance_invariantMeasure hn hf_meas hf_nn hf_int hf_one, ?_⟩
  obtain ⟨C, hC, hrate⟩ := lipschitz_rate_two
  refine ⟨C, hC, fun {m} hm x hx ↦ ?_⟩
  have h := hrate le_rfl hf_nn hf_lip hf_one hm x hx
  simpa using h

end Papers.arxiv_2404_08387
