module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie J. Su, "A Statistical Viewpoint on
   Differential Privacy: Hypothesis Testing, Representation and Blackwell's Theorem",
   arXiv:2409.09558 (v2), https://arxiv.org/abs/2409.09558. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09558.DPSGDLLR

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Asymptotic Moments of DP-SGD Log-Likelihood Ratios

This module establishes $L^4$ integrability and asymptotic first-, second-, and fourth-moment
bounds for the single-step DP-SGD log-likelihood ratio `dpSgdLLR₁` under both the null
distribution $\mathcal{N}(0, 1)$ and the subsampled Gaussian alternative `dpSgdAlt (p T) σ` as
$p_T \sqrt{T} \to \nu > 0$, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_09558.integrable_dpSgdLLR₁_pow_four_null`: fourth-moment integrability of
  `dpSgdLLR₁ q σ` under $\mathcal{N}(0, 1)$.
- `Papers.arxiv_2409_09558.integrable_dpSgdLLR₁_pow_four_alt`: fourth-moment integrability of
  `dpSgdLLR₁ q σ` under `dpSgdAlt q σ`.
- `Papers.arxiv_2409_09558.tendsto_dpSgd_null_and_alt_moments`: asymptotic fourth-moment bounds
  and scaled mean/variance limits ($\mp \mu^2 / 2$ and $\mu^2$) under null and alternative.
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_09558

public section

section DPSGDCLTMomentsSection

private lemma hasDerivAt_sq_id (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
  have h : HasDerivAt (fun x : ℝ ↦ x * x) (1 * t + t * 1) t :=
    (hasDerivAt_id t).mul (hasDerivAt_id t)
  convert h using 1
  · ext x; ring
  · ring

private lemma hasDerivAt_cube_id (t : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 * x) ((2 * t) * t + t ^ 2 * 1) t :=
    (hasDerivAt_sq_id t).mul (hasDerivAt_id t)
  convert h using 1
  · ext x; ring
  · ring

private lemma log_one_add_sub_abs_le {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h1u : 0 < 1 + u := by linarith
  have hup : Real.log (1 + u) - u ≤ 2 * u ^ 2 := by
    linarith [Real.log_le_sub_one_of_pos h1u, sq_nonneg u]
  have hlow : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at hinv
    have hfrac : (1 + u)⁻¹ - 1 ≤ -u + 2 * u ^ 2 := by
      rw [inv_eq_one_div, div_sub_one h1u.ne', div_le_iff₀ h1u]
      have : u ^ 2 * (1 + 2 * u) ≥ 0 := mul_nonneg (sq_nonneg u) (by linarith)
      linarith
    linarith
  exact abs_le.mpr ⟨hlow, hup⟩

private lemma abs_log_one_add_le {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1u : 0 < 1 + u := by linarith
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg hu0]
    linarith [Real.log_le_sub_one_of_pos h1u]
  · rw [abs_of_nonpos (Real.log_nonpos h1u.le (by linarith)), abs_of_nonpos hu0]
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    rw [Real.log_inv] at hinv
    have hdiv : (1 + u)⁻¹ - 1 ≤ 2 * (-u) := by
      rw [inv_eq_one_div, div_sub_one h1u.ne', div_le_iff₀ h1u]
      nlinarith
    linarith

private lemma log_one_add_le_cubic {u : ℝ} (hu : -1 < u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hd : ∀ t ∈ Set.Icc (min 0 u) (max 0 u),
      HasDerivAt (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (t ^ 3 / (1 + t)) t := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith [ht.1, lt_min (by norm_num : (-1 : ℝ) < 0) hu]
    have hd1 : HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2 + x ^ 3 / 3) (1 - t + t ^ 2) t := by
      have h := ((hasDerivAt_id t).sub ((hasDerivAt_sq_id t).div_const 2)).add
        ((hasDerivAt_cube_id t).div_const 3)
      convert h using 1
      · ext x; simp [Pi.add_apply, Pi.sub_apply]
      · ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
    convert hd1.sub hd2 using 1
    field_simp [h1t.ne']; ring
  have hcont : ContinuousOn (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
      (Set.Icc (min 0 u) (max 0 u)) := by
    refine ContinuousOn.sub
      ((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).add
        ((continuousOn_id.pow 3).div_const 3))
      (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx ↦
        (by linarith [hx.1, lt_min (by norm_num : (-1 : ℝ) < 0) hu] : (0 : ℝ) < 1 + x).ne')
  rcases le_total 0 u with hu0 | hu0
  · have hcont' : ContinuousOn (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (Set.Icc 0 u) := by
      rwa [min_eq_left hu0, max_eq_right hu0] at hcont
    have hmono : MonotoneOn (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hcont' (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc (min 0 u) (max 0 u) := by
          rw [min_eq_left hu0, max_eq_right hu0]; exact ⟨hx.1.le, hx.2.le⟩
        exact (hd x hmem).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc (min 0 u) (max 0 u) := by
          rw [min_eq_left hu0, max_eq_right hu0]; exact ⟨hx.1.le, hx.2.le⟩
        rw [(hd x hmem).deriv]
        exact div_nonneg (pow_nonneg hx.1.le 3) (by linarith [hx.1])
    have hv := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, Real.log_one] at hv
    linarith
  · have hcont' : ContinuousOn (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (Set.Icc u 0) := by
      rwa [min_eq_right hu0, max_eq_left hu0] at hcont
    have hanti : AntitoneOn (fun x ↦ x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x))
        (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) hcont' (fun x hx ↦ ?_) (fun x hx ↦ ?_)
      · rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc (min 0 u) (max 0 u) := by
          rw [min_eq_right hu0, max_eq_left hu0]; exact ⟨hx.1.le, hx.2.le⟩
        exact (hd x hmem).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        have hmem : x ∈ Set.Icc (min 0 u) (max 0 u) := by
          rw [min_eq_right hu0, max_eq_left hu0]; exact ⟨hx.1.le, hx.2.le⟩
        rw [(hd x hmem).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (Odd.pow_nonpos (by decide) hx.2.le)
          (by linarith [hx.1, hu])
    have hv := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero, Real.log_one] at hv
    linarith

private lemma two_thirds_abs_cubic_le_log_one_add {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    u - u ^ 2 / 2 - 2 / 3 * |u| ^ 3 ≤ Real.log (1 + u) := by
  rcases le_total 0 u with hu0 | hu0
  · have hmono : MonotoneOn (fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2)) (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · exact (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx ↦
          (by linarith [hx.1] : (0 : ℝ) < 1 + x).ne').sub
          (continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2))
      · intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
        have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - x) x := by
          have h := (hasDerivAt_id x).sub ((hasDerivAt_sq_id x).div_const 2)
          convert h using 1
          · ext z; simp [Pi.sub_apply]
          · ring
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
        have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2) (1 - x) x := by
          have h := (hasDerivAt_id x).sub ((hasDerivAt_sq_id x).div_const 2)
          convert h using 1
          · ext z; simp [Pi.sub_apply]
          · ring
        have hsub : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z) - (z - z ^ 2 / 2))
            (1 / (1 + x) - (1 - x)) x := hd1.sub hd2
        rw [hsub.deriv]
        have hcalc : 1 / (1 + x) - (1 - x) = x ^ 2 / (1 + x) := by field_simp [h1x.ne']; ring
        rw [hcalc]
        exact div_nonneg (sq_nonneg x) h1x.le
    have hv := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div] at hv
    have hcub : (0 : ℝ) ≤ 2 / 3 * |u| ^ 3 := by positivity
    linarith [sub_nonneg.mp hv]
  · have hanti : AntitoneOn (fun x ↦ Real.log (1 + x) - (x - x ^ 2 / 2 + 2 / 3 * x ^ 3))
        (Set.Icc u 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) ?_ ?_ ?_
      · exact (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun x hx ↦
          (by linarith [hx.1, hu] : (0 : ℝ) < 1 + x).ne').sub
          ((continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2)).add
            (continuousOn_const.mul (continuousOn_id.pow 3)))
      · intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 + x := by linarith [hx.1, hu]
        have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
        have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2 + 2 / 3 * z ^ 3)
            (1 - x + 2 * x ^ 2) x := by
          have h := ((hasDerivAt_id x).sub ((hasDerivAt_sq_id x).div_const 2)).add
            ((hasDerivAt_cube_id x).const_mul (2 / 3))
          convert h using 1
          · ext z; simp [Pi.add_apply, Pi.sub_apply]
          · ring
        exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have h1x : 0 < 1 + x := by linarith [hx.1, hu]
        have hd1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + x)) x := by
          simpa using ((hasDerivAt_id x).const_add 1).log h1x.ne'
        have hd2 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 2 + 2 / 3 * z ^ 3)
            (1 - x + 2 * x ^ 2) x := by
          have h := ((hasDerivAt_id x).sub ((hasDerivAt_sq_id x).div_const 2)).add
            ((hasDerivAt_cube_id x).const_mul (2 / 3))
          convert h using 1
          · ext z; simp [Pi.add_apply, Pi.sub_apply]
          · ring
        have hsub : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z) - (z - z ^ 2 / 2 + 2 / 3 * z ^ 3))
            (1 / (1 + x) - (1 - x + 2 * x ^ 2)) x := hd1.sub hd2
        rw [hsub.deriv]
        have hcalc : 1 / (1 + x) - (1 - x + 2 * x ^ 2) =
            -(x ^ 2 * (1 + 2 * x)) / (1 + x) := by field_simp [h1x.ne']; ring
        rw [hcalc]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (sq_nonneg x) (by linarith [hx.1, hu]))) h1x.le
    have hv := hanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, mul_zero] at hv
    rw [abs_of_nonpos hu0]
    have hneg3 : (-u) ^ 3 = -(u ^ 3) := by ring
    linarith [sub_nonneg.mp hv]

private lemma abs_sq_log_one_add_sub_sq_le {u : ℝ} (hu : -(1 / 2 : ℝ) ≤ u) :
    |(Real.log (1 + u)) ^ 2 - u ^ 2| ≤ 6 * |u| ^ 3 := by
  have hlog := abs_log_one_add_le hu
  have hdiff : |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := log_one_add_sub_abs_le hu
  calc |(Real.log (1 + u)) ^ 2 - u ^ 2|
    _ = |Real.log (1 + u) - u| * |Real.log (1 + u) + u| := by
        rw [← abs_mul]; congr 1; ring
    _ ≤ (2 * u ^ 2) * (3 * |u|) := by
        refine mul_le_mul hdiff ?_ (abs_nonneg _) (by positivity)
        calc |Real.log (1 + u) + u| ≤ |Real.log (1 + u)| + |u| := abs_add_le _ _
          _ ≤ 2 * |u| + |u| := add_le_add_left hlog _
          _ = 3 * |u| := by ring
    _ = 6 * |u| ^ 3 := by rw [← sq_abs u]; ring

private noncomputable def dpSgdW (σ z : ℝ) : ℝ :=
  Real.exp ((1 / σ) * z - (1 / σ) ^ 2 / 2) - 1

private lemma continuous_dpSgdW (σ : ℝ) : Continuous (dpSgdW σ) :=
  (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).sub
    continuous_const

private lemma dpSgdLLR₁_eq_log_W {σ : ℝ} (_hσ : 0 < σ) (q z : ℝ) :
    dpSgdLLR₁ q σ z = Real.log (1 + q * dpSgdW σ z) := by
  rw [dpSgdLLR₁_def, dpSgdW]
  have hpow : (1 / σ) * z - (1 / σ) ^ 2 / 2 = z / σ - 1 / (2 * σ ^ 2) := by ring
  rw [hpow]
  congr 1
  ring

private lemma integrable_abs_dpSgdW_pow (σ : ℝ) (n : ℕ) :
    Integrable (fun z ↦ |dpSgdW σ z| ^ n) (gaussianReal 0 1) := by
  let μ₁ : ℝ := 1 / σ
  have hB : Integrable (fun z ↦
      (2 : ℝ) ^ n * (Real.exp (-(n : ℝ) * μ₁ ^ 2 / 2) * Real.exp (((n : ℝ) * μ₁) * z) + 1))
      (gaussianReal 0 1) :=
    (((integrable_exp_mul_gaussianReal ((n : ℝ) * μ₁)).const_mul _).add
      (integrable_const 1)).const_mul _
  refine Integrable.mono' hB (((continuous_dpSgdW σ).abs.pow n).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) n)]
  let a : ℝ := Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)
  have ha_nonneg : 0 ≤ a := by positivity
  have hW_abs : |dpSgdW σ z| ≤ a + 1 := by
    have hW : dpSgdW σ z = a - 1 := by
      dsimp only [dpSgdW, a, μ₁]
      rw [← Real.exp_add]
      congr 2; ring
    rw [hW]
    calc |a - 1| ≤ |a| + |1| := abs_sub _ _
      _ = a + 1 := by rw [abs_of_nonneg ha_nonneg, abs_one]
  have ha1 : a + 1 ≤ 2 * max a 1 := by
    rcases le_total a 1 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hpow : (a + 1) ^ n ≤ 2 ^ n * (a ^ n + 1) := by
    calc (a + 1) ^ n ≤ (2 * max a 1) ^ n := pow_le_pow_left₀ (by linarith) ha1 n
      _ = 2 ^ n * (max a 1) ^ n := mul_pow 2 (max a 1) n
      _ ≤ 2 ^ n * (a ^ n + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total a 1 with h | h
          · rw [max_eq_right h, one_pow]; linarith [pow_nonneg ha_nonneg n]
          · rw [max_eq_left h]; linarith
  have han : a ^ n = Real.exp (-(n : ℝ) * μ₁ ^ 2 / 2) * Real.exp (((n : ℝ) * μ₁) * z) := by
    dsimp only [a]
    rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 2 <;> ring
  calc |dpSgdW σ z| ^ n ≤ (a + 1) ^ n := pow_le_pow_left₀ (abs_nonneg _) hW_abs n
    _ ≤ 2 ^ n * (a ^ n + 1) := hpow
    _ = (2 : ℝ) ^ n * (Real.exp (-(n : ℝ) * μ₁ ^ 2 / 2) * Real.exp (((n : ℝ) * μ₁) * z) + 1) := by
        rw [han]

private lemma integral_dpSgdW (σ : ℝ) :
    ∫ z, dpSgdW σ z ∂(gaussianReal 0 1) = 0 := by
  let μ₁ : ℝ := 1 / σ
  have hfn : dpSgdW σ = fun z ↦ Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) - 1 := by
    ext z; dsimp only [dpSgdW, μ₁]; rw [← Real.exp_add]; congr 2; ring
  rw [hfn, integral_sub ((integrable_exp_mul_gaussianReal μ₁).const_mul _) (integrable_const 1),
    integral_const_mul, gaussian_exp_integral μ₁, integral_const, probReal_univ, smul_eq_mul,
    one_mul, ← Real.exp_add]
  have h0 : -μ₁ ^ 2 / 2 + μ₁ ^ 2 / 2 = 0 := by ring
  rw [h0, Real.exp_zero, sub_self]

private lemma integral_dpSgdW_sq {σ : ℝ} (hσ : 0 < σ) :
    ∫ z, dpSgdW σ z ^ 2 ∂(gaussianReal 0 1) = Real.exp (1 / σ ^ 2) - 1 := by
  let μ₁ : ℝ := 1 / σ
  have hfn : (fun z ↦ dpSgdW σ z ^ 2) = fun z ↦
      (Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) -
        2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)) + 1 := by
    ext z
    have hW : dpSgdW σ z = Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) - 1 := by
      dsimp only [dpSgdW, μ₁]; rw [← Real.exp_add]; congr 2; ring
    rw [hW]
    calc (Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) - 1) ^ 2
      _ = (Real.exp (-μ₁ ^ 2 / 2) * Real.exp (-μ₁ ^ 2 / 2)) *
            (Real.exp (μ₁ * z) * Real.exp (μ₁ * z)) -
            2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) + 1 := by ring
      _ = (Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) -
            2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)) + 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [hfn,
    integral_add (f := fun z ↦ Real.exp (-μ₁ ^ 2) * Real.exp ((2 * μ₁) * z) -
      2 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)) (g := fun _ ↦ (1 : ℝ))
      (((integrable_exp_mul_gaussianReal (2 * μ₁)).const_mul _).sub
        ((integrable_exp_mul_gaussianReal μ₁).const_mul _)) (integrable_const 1),
    integral_sub ((integrable_exp_mul_gaussianReal (2 * μ₁)).const_mul _)
      ((integrable_exp_mul_gaussianReal μ₁).const_mul _),
    integral_const_mul, integral_const_mul, gaussian_exp_integral (2 * μ₁),
    gaussian_exp_integral μ₁, integral_const, probReal_univ, smul_eq_mul, one_mul,
    mul_assoc 2, ← Real.exp_add, ← Real.exp_add]
  have h1 : -μ₁ ^ 2 + (2 * μ₁) ^ 2 / 2 = 1 / σ ^ 2 := by
    dsimp only [μ₁]; field_simp [hσ.ne']; ring
  have h2 : -μ₁ ^ 2 / 2 + μ₁ ^ 2 / 2 = 0 := by ring
  rw [h1, h2, Real.exp_zero]
  ring

private lemma dpSgdLLR₁_pow_four_le_bound {q σ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hσ : 0 < σ)
    (z : ℝ) :
    dpSgdLLR₁ q σ z ^ 4 ≤
      8 * (|Real.log (1 - q)| ^ 4 +
        Real.exp (-2 * (1 / σ) ^ 2) * Real.exp ((4 * (1 / σ)) * z)) := by
  let A : ℝ := |Real.log (1 - q)|
  let μ₁ : ℝ := 1 / σ
  let B : ℝ := Real.exp (z / σ - 1 / (2 * σ ^ 2))
  have hB_pos : 0 < B := Real.exp_pos _
  have hup : dpSgdLLR₁ q σ z ≤ B := by
    rw [dpSgdLLR₁_def]
    have hpos : 0 < 1 - q + q * B :=
      add_pos_of_pos_of_nonneg (sub_pos.mpr hq.2) (mul_nonneg hq.1.le hB_pos.le)
    calc Real.log (1 - q + q * B)
      _ ≤ (1 - q + q * B) - 1 := Real.log_le_sub_one_of_pos hpos
      _ = q * (B - 1) := by ring
      _ ≤ 1 * B := by nlinarith [hq.1, hq.2, hB_pos]
      _ = B := one_mul B
  have hlow : Real.log (1 - q) ≤ dpSgdLLR₁ q σ z := by
    rw [dpSgdLLR₁_def]
    exact Real.log_le_log (sub_pos.mpr hq.2) (by linarith [mul_nonneg hq.1.le hB_pos.le])
  have habs : |dpSgdLLR₁ q σ z| ≤ A + B := by
    rw [abs_le]
    have hA_low : -(A + B) ≤ Real.log (1 - q) := by linarith [neg_abs_le (Real.log (1 - q)), hB_pos]
    have hA_up : B ≤ A + B := by linarith [abs_nonneg (Real.log (1 - q))]
    exact ⟨hA_low.trans hlow, hup.trans hA_up⟩
  have hB4 : B ^ 4 = Real.exp (-2 * μ₁ ^ 2) * Real.exp ((4 * μ₁) * z) := by
    dsimp only [B, μ₁]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; field_simp [hσ.ne']; ring
  have h4 : (A + B) ^ 4 ≤ 8 * (A ^ 4 + B ^ 4) := by
    have h1 : (A + B) ^ 2 ≤ 2 * (A ^ 2 + B ^ 2) := by nlinarith [sq_nonneg (A - B)]
    have h2 : ((A + B) ^ 2) ^ 2 ≤ (2 * (A ^ 2 + B ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h1 2
    have h3 : (A ^ 2 + B ^ 2) ^ 2 ≤ 2 * (A ^ 4 + B ^ 4) := by nlinarith [sq_nonneg (A ^ 2 - B ^ 2)]
    linarith
  calc dpSgdLLR₁ q σ z ^ 4 = |dpSgdLLR₁ q σ z| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    _ ≤ (A + B) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
    _ ≤ 8 * (A ^ 4 + B ^ 4) := h4
    _ = 8 * (A ^ 4 + Real.exp (-2 * μ₁ ^ 2) * Real.exp ((4 * μ₁) * z)) := by rw [hB4]

/-- Fourth-moment integrability of `dpSgdLLR₁ q σ` under $\mathcal{N}(0, 1)$. -/
lemma integrable_dpSgdLLR₁_pow_four_null {q σ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hσ : 0 < σ) :
    Integrable (fun z ↦ dpSgdLLR₁ q σ z ^ 4) (gaussianReal 0 1) := by
  let A : ℝ := |Real.log (1 - q)|
  let μ₁ : ℝ := 1 / σ
  have hdom : Integrable (fun z ↦
      8 * (A ^ 4 + Real.exp (-2 * μ₁ ^ 2) * Real.exp ((4 * μ₁) * z))) (gaussianReal 0 1) :=
    ((integrable_const (A ^ 4)).add
      ((integrable_exp_mul_gaussianReal (4 * μ₁)).const_mul _)).const_mul 8
  refine Integrable.mono' hdom (((measurable_dpSgdLLR₁ q σ).pow_const 4).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _)]
  exact dpSgdLLR₁_pow_four_le_bound hq hσ z

private lemma integrable_dpSgdAlt_iff {q σ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hσ : 0 < σ)
    (g : ℝ → ℝ) :
    Integrable g (dpSgdAlt q σ) ↔
      Integrable (fun z ↦ (1 + q * dpSgdW σ z) * g z) (gaussianReal 0 1) := by
  let f : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (dpSgdLLR₁ q σ z))
  have hf_meas : Measurable f := (measurable_dpSgdLLR₁ q σ).exp.ennreal_ofReal
  have hf_top : ∀ᵐ z ∂(gaussianReal 0 1), f z < ⊤ :=
    Eventually.of_forall fun z ↦ ENNReal.ofReal_lt_top
  have htoReal : ∀ z, (f z).toReal = 1 + q * dpSgdW σ z := fun z ↦ by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, exp_dpSgdLLR₁ hq z, dpSgdW]
    field_simp [hσ.ne']; ring
  rw [dpSgdAlt_eq_withDensity hq hσ, integrable_withDensity_iff hf_meas hf_top]
  simp_rw [htoReal, mul_comm (g _)]

private lemma integral_dpSgdAlt_eq {q σ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hσ : 0 < σ) (g : ℝ → ℝ) :
    ∫ z, g z ∂(dpSgdAlt q σ) = ∫ z, (1 + q * dpSgdW σ z) * g z ∂(gaussianReal 0 1) := by
  let f : ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (Real.exp (dpSgdLLR₁ q σ z))
  have hf_meas : Measurable f := (measurable_dpSgdLLR₁ q σ).exp.ennreal_ofReal
  have hf_top : ∀ᵐ z ∂(gaussianReal 0 1), f z < ⊤ :=
    Eventually.of_forall fun z ↦ ENNReal.ofReal_lt_top
  rw [dpSgdAlt_eq_withDensity hq hσ, integral_withDensity_eq_integral_toReal_smul hf_meas hf_top g]
  congr 1 with z
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, exp_dpSgdLLR₁ hq z, dpSgdW]
  field_simp [hσ.ne']; ring

private lemma one_add_mul_dpSgdW_pos {q σ : ℝ} (hq : q ∈ Set.Ioo 0 1) (_hσ : 0 < σ) (z : ℝ) :
    0 < 1 + q * dpSgdW σ z := by
  have heq : 1 + q * dpSgdW σ z = (1 - q) + q * Real.exp (z / σ - 1 / (2 * σ ^ 2)) := by
    dsimp only [dpSgdW]
    have hinv : (1 / σ) * z - (1 / σ) ^ 2 / 2 = z / σ - 1 / (2 * σ ^ 2) := by ring
    rw [hinv]
    ring
  rw [heq]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr hq.2) (mul_nonneg hq.1.le (Real.exp_pos _).le)

/-- Fourth-moment integrability of `dpSgdLLR₁ q σ` under `dpSgdAlt q σ`. -/
lemma integrable_dpSgdLLR₁_pow_four_alt {q σ : ℝ} (hq : q ∈ Set.Ioo 0 1) (hσ : 0 < σ) :
    Integrable (fun z ↦ dpSgdLLR₁ q σ z ^ 4) (dpSgdAlt q σ) := by
  rw [integrable_dpSgdAlt_iff hq hσ]
  let A : ℝ := |Real.log (1 - q)|
  let μ₁ : ℝ := 1 / σ
  have hdom : Integrable (fun z ↦
      8 * A ^ 4 + (8 * Real.exp (-2 * μ₁ ^ 2)) * Real.exp ((4 * μ₁) * z) +
        (8 * A ^ 4 * Real.exp (-μ₁ ^ 2 / 2)) * Real.exp (μ₁ * z) +
        (8 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (-2 * μ₁ ^ 2)) * Real.exp ((5 * μ₁) * z))
      (gaussianReal 0 1) :=
    (((integrable_const _).add ((integrable_exp_mul_gaussianReal (4 * μ₁)).const_mul _)).add
      ((integrable_exp_mul_gaussianReal μ₁).const_mul _)).add
      ((integrable_exp_mul_gaussianReal (5 * μ₁)).const_mul _)
  refine Integrable.mono' hdom
    ((((continuous_const.add (continuous_const.mul (continuous_dpSgdW σ))).measurable).mul
      ((measurable_dpSgdLLR₁ q σ).pow_const 4)).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  have h1pos := one_add_mul_dpSgdW_pos hq hσ z
  have hl4_nonneg : 0 ≤ dpSgdLLR₁ q σ z ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg h1pos.le hl4_nonneg)]
  have hW_le : 1 + q * dpSgdW σ z ≤ 1 + Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) := by
    have hW_up : dpSgdW σ z ≤ Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) := by
      dsimp only [dpSgdW, μ₁]
      rw [← Real.exp_add, show -μ₁ ^ 2 / 2 + μ₁ * z = (1 / σ) * z - (1 / σ) ^ 2 / 2 by ring]
      linarith
    have hW_nn : 0 ≤ Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) := by positivity
    have hqW : q * dpSgdW σ z ≤ Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z) := by
      rcases le_total 0 (dpSgdW σ z) with hW0 | hW0
      · exact (mul_le_of_le_one_left hW0 hq.2.le).trans hW_up
      · exact (mul_nonpos_of_nonneg_of_nonpos hq.1.le hW0).trans hW_nn
    linarith
  have hprod : (1 + q * dpSgdW σ z) * dpSgdLLR₁ q σ z ^ 4 ≤
      (1 + Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)) *
        (8 * (A ^ 4 + Real.exp (-2 * μ₁ ^ 2) * Real.exp ((4 * μ₁) * z))) :=
    mul_le_mul hW_le (dpSgdLLR₁_pow_four_le_bound hq hσ z) hl4_nonneg (by positivity)
  have hexp : Real.exp (μ₁ * z) * Real.exp ((4 * μ₁) * z) = Real.exp ((5 * μ₁) * z) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + q * dpSgdW σ z) * dpSgdLLR₁ q σ z ^ 4
    _ ≤ (1 + Real.exp (-μ₁ ^ 2 / 2) * Real.exp (μ₁ * z)) *
          (8 * (A ^ 4 + Real.exp (-2 * μ₁ ^ 2) * Real.exp ((4 * μ₁) * z))) := hprod
    _ = 8 * A ^ 4 + (8 * Real.exp (-2 * μ₁ ^ 2)) * Real.exp ((4 * μ₁) * z) +
          (8 * A ^ 4 * Real.exp (-μ₁ ^ 2 / 2)) * Real.exp (μ₁ * z) +
          (8 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (-2 * μ₁ ^ 2)) * Real.exp ((5 * μ₁) * z) := by
        linear_combination (8 * Real.exp (-μ₁ ^ 2 / 2) * Real.exp (-2 * μ₁ ^ 2)) * hexp

/-- Asymptotic fourth-moment bounds and scaled mean/variance limits for `dpSgdLLR₁ (p T) σ`
under both the null distribution $\mathcal{N}(0, 1)$ and `dpSgdAlt (p T) σ`. -/
lemma tendsto_dpSgd_null_and_alt_moments {σ ν : ℝ} (hσ : 0 < σ) (_hν : 0 < ν)
    {p : ℕ → ℝ} (hp_mem : ∀ T : ℕ, p T ∈ Set.Ioo 0 1)
    (hp_lim : Tendsto (fun T : ℕ ↦ p T * √(T : ℝ)) atTop (𝓝 ν)) :
    let P₀ : Measure ℝ := gaussianReal 0 1
    let Q_m : ℕ → Measure ℝ := fun T ↦ dpSgdAlt (p T) σ
    let μ : ℝ := dpSgdCltMu ν σ
    (∃ C : ℝ, ∀ᶠ T in atTop, ∫ x, dpSgdLLR₁ (p T) σ x ^ 4 ∂P₀ ≤ C * (p T) ^ 4) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ∫ x, dpSgdLLR₁ (p T) σ x ∂P₀) atTop (𝓝 (-(μ ^ 2 / 2))) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * Var[dpSgdLLR₁ (p T) σ; P₀]) atTop (𝓝 (μ ^ 2)) ∧
    (∃ C : ℝ, ∀ᶠ T in atTop, ∫ x, dpSgdLLR₁ (p T) σ x ^ 4 ∂(Q_m T) ≤ C * (p T) ^ 4) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * ∫ x, dpSgdLLR₁ (p T) σ x ∂(Q_m T)) atTop (𝓝 (μ ^ 2 / 2)) ∧
    Tendsto (fun T : ℕ ↦ (T : ℝ) * Var[dpSgdLLR₁ (p T) σ; Q_m T]) atTop (𝓝 (μ ^ 2)) := by
  intro P₀ Q_m μ
  let c : ℝ := Real.exp (1 / σ ^ 2) - 1
  have hc_pos : 0 < c := by
    dsimp only [c]
    linarith [Real.one_lt_exp_iff.mpr (div_pos zero_lt_one (sq_pos_of_pos hσ))]
  have hμ2 : μ ^ 2 = ν ^ 2 * c := by
    dsimp only [μ, c]
    rw [dpSgdCltMu_def, mul_pow, Real.sq_sqrt hc_pos.le]
  let W : ℝ → ℝ := dpSgdW σ
  have hW_int1 : Integrable W P₀ := by
    simpa [pow_one] using (integrable_abs_dpSgdW_pow σ 1).mono'
      (continuous_dpSgdW σ).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by simp [Real.norm_eq_abs])
  have hW_int2 : Integrable (fun z ↦ W z ^ 2) P₀ := by
    refine (integrable_abs_dpSgdW_pow σ 2).mono'
      ((continuous_dpSgdW σ).pow 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq_abs]
  have hW_int3 : Integrable (fun z ↦ |W z| ^ 3) P₀ := integrable_abs_dpSgdW_pow σ 3
  have hW_int4 : Integrable (fun z ↦ |W z| ^ 4) P₀ := integrable_abs_dpSgdW_pow σ 4
  have hW_int5 : Integrable (fun z ↦ |W z| ^ 5) P₀ := integrable_abs_dpSgdW_pow σ 5
  let M3 : ℝ := ∫ z, |W z| ^ 3 ∂P₀
  let M4 : ℝ := ∫ z, |W z| ^ 4 ∂P₀
  let M5 : ℝ := ∫ z, |W z| ^ 5 ∂P₀
  have hW_mean : ∫ z, W z ∂P₀ = 0 := integral_dpSgdW σ
  have hW_var : ∫ z, W z ^ 2 ∂P₀ = c := integral_dpSgdW_sq hσ
  have hW_gt : ∀ z : ℝ, -1 < W z := fun z ↦ by
    dsimp only [W, dpSgdW]; linarith [Real.exp_pos ((1 / σ) * z - (1 / σ) ^ 2 / 2)]
  have hp_zero : Tendsto p atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun T : ℕ ↦ √(T : ℝ)) atTop atTop := by
      simp_rw [Real.sqrt_eq_rpow]
      exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    refine Tendsto.congr' ?_ (hp_lim.div_atTop hsqrt_top)
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    simp [(Real.sqrt_pos.mpr hT_pos).ne']
  have hp_ev : ∀ᶠ (T : ℕ) in atTop, p T ≤ 1 / 2 :=
    hp_zero.eventually (eventually_le_nhds (by norm_num))
  have hTp2_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) * (p T) ^ 2) atTop (𝓝 (ν ^ 2)) := by
    refine Tendsto.congr' ?_ (hp_lim.pow 2)
    filter_upwards [eventually_ge_atTop 1] with T _
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T), mul_comm]
  have hTp3_lim : Tendsto (fun T : ℕ ↦ (T : ℝ) * (p T) ^ 3) atTop (𝓝 0) := by
    have h : Tendsto (fun T : ℕ ↦ ((T : ℝ) * (p T) ^ 2) * p T) atTop (𝓝 (ν ^ 2 * 0)) :=
      hTp2_lim.mul hp_zero
    rw [mul_zero] at h
    refine h.congr (fun T ↦ by ring)
  have h_abs_small : ∀ {q : ℝ}, 0 < q → q ≤ 1 / 2 → ∀ z : ℝ,
      |dpSgdLLR₁ q σ z| ≤ 2 * q * |W z| := fun {q} hq0 hq12 z ↦ by
    rw [dpSgdLLR₁_eq_log_W hσ q z]
    have h12 : -(1 / 2 : ℝ) ≤ q * W z := by nlinarith [hW_gt z]
    calc |Real.log (1 + q * W z)| ≤ 2 * |q * W z| := abs_log_one_add_le h12
      _ = 2 * q * |W z| := by rw [abs_mul, abs_of_pos hq0]; ring
  have hm4_null : ∃ C : ℝ, ∀ᶠ T in atTop, ∫ x, dpSgdLLR₁ (p T) σ x ^ 4 ∂P₀ ≤ C * (p T) ^ 4 := by
    refine ⟨16 * M4, ?_⟩
    filter_upwards [hp_ev] with T hTp
    have hi4 := integrable_dpSgdLLR₁_pow_four_null (hp_mem T) hσ
    calc ∫ x, dpSgdLLR₁ (p T) σ x ^ 4 ∂P₀
      _ ≤ ∫ x, (16 * (p T) ^ 4) * |W x| ^ 4 ∂P₀ := by
          refine integral_mono hi4 (hW_int4.const_mul _) fun z ↦ ?_
          have habs := h_abs_small (hp_mem T).1 hTp z
          calc dpSgdLLR₁ (p T) σ z ^ 4 = |dpSgdLLR₁ (p T) σ z| ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
            _ ≤ (2 * p T * |W z|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
            _ = (16 * (p T) ^ 4) * |W z| ^ 4 := by ring
      _ = (16 * M4) * (p T) ^ 4 := by rw [integral_const_mul]; dsimp only [M4]; ring
  have hm4_alt : ∃ C : ℝ, ∀ᶠ T in atTop,
      ∫ x, dpSgdLLR₁ (p T) σ x ^ 4 ∂(Q_m T) ≤ C * (p T) ^ 4 := by
    refine ⟨16 * (M4 + M5), ?_⟩
    filter_upwards [hp_ev] with T hTp
    have hi4 := integrable_dpSgdLLR₁_pow_four_alt (hp_mem T) hσ
    rw [integral_dpSgdAlt_eq (hp_mem T) hσ]
    have hi4_P0 := (integrable_dpSgdAlt_iff (hp_mem T) hσ _).mp hi4
    calc ∫ z, (1 + p T * W z) * dpSgdLLR₁ (p T) σ z ^ 4 ∂P₀
      _ ≤ ∫ z, (16 * (p T) ^ 4) * (|W z| ^ 4 + |W z| ^ 5) ∂P₀ := by
          refine integral_mono hi4_P0 ((hW_int4.add hW_int5).const_mul _) fun z ↦ ?_
          have h1pos := one_add_mul_dpSgdW_pos (hp_mem T) hσ z
          have h1le : 1 + p T * W z ≤ 1 + |W z| := by
            have hpW : p T * W z ≤ |W z| := calc
              p T * W z ≤ p T * |W z| :=
                mul_le_mul_of_nonneg_left (le_abs_self _) (hp_mem T).1.le
              _ ≤ 1 * |W z| := mul_le_mul_of_nonneg_right (hp_mem T).2.le (abs_nonneg _)
              _ = |W z| := one_mul _
            linarith
          have hl4 : dpSgdLLR₁ (p T) σ z ^ 4 ≤ (16 * (p T) ^ 4) * |W z| ^ 4 := by
            have habs := h_abs_small (hp_mem T).1 hTp z
            calc dpSgdLLR₁ (p T) σ z ^ 4 = |dpSgdLLR₁ (p T) σ z| ^ 4 := by
                  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
              _ ≤ (2 * p T * |W z|) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
              _ = (16 * (p T) ^ 4) * |W z| ^ 4 := by ring
          calc (1 + p T * W z) * dpSgdLLR₁ (p T) σ z ^ 4
            _ ≤ (1 + |W z|) * ((16 * (p T) ^ 4) * |W z| ^ 4) :=
                mul_le_mul h1le hl4 (by positivity) (by positivity)
            _ = (16 * (p T) ^ 4) * (|W z| ^ 4 + |W z| ^ 5) := by ring
      _ = (16 * (M4 + M5)) * (p T) ^ 4 := by
          rw [integral_const_mul, integral_add hW_int4 hW_int5]; dsimp only [M4, M5]; ring
  have h_l1_of_l4 : ∀ {R : Measure ℝ} [IsProbabilityMeasure R] {g : ℝ → ℝ},
      Measurable g → Integrable (fun z ↦ g z ^ 4) R → Integrable g R := by
    intro R _ g hgm hg4
    refine Integrable.mono' (hg4.add (integrable_const (1 : ℝ))) hgm.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    change |g z| ≤ g z ^ 4 + 1
    nlinarith [sq_nonneg (|g z| - 1), sq_nonneg (g z ^ 2 - 1), sq_abs (g z)]
  have h_l2_of_l4 : ∀ {R : Measure ℝ} [IsProbabilityMeasure R] {g : ℝ → ℝ},
      Measurable g → Integrable (fun z ↦ g z ^ 4) R → MemLp g 2 R := by
    intro R _ g hgm hg4
    refine (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr ?_
    refine Integrable.mono' (hg4.add (integrable_const (1 : ℝ)))
      (hgm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change g z ^ 2 ≤ g z ^ 4 + 1
    nlinarith [sq_nonneg (g z ^ 2 - 1)]
  have hmean_null :
      Tendsto (fun T : ℕ ↦ (T : ℝ) * ∫ x, dpSgdLLR₁ (p T) σ x ∂P₀)
        atTop (𝓝 (-(μ ^ 2 / 2))) := by
    have h_est : ∀ᶠ T : ℕ in atTop,
        |∫ z, dpSgdLLR₁ (p T) σ z ∂P₀ + (1 / 2) * (p T) ^ 2 * c| ≤
          (2 / 3) * M3 * (p T) ^ 3 := by
      filter_upwards [hp_ev] with T hTp
      let q := p T
      have hq0 : 0 < q := (hp_mem T).1
      have hi1 := h_l1_of_l4 (measurable_dpSgdLLR₁ q σ)
        (integrable_dpSgdLLR₁_pow_four_null (hp_mem T) hσ)
      have hpoly_int : Integrable (fun z ↦ q * W z - (1 / 2) * q ^ 2 * W z ^ 2) P₀ :=
        (hW_int1.const_mul q).sub (hW_int2.const_mul ((1 / 2) * q ^ 2))
      have hpoly_val : ∫ z, (q * W z - (1 / 2) * q ^ 2 * W z ^ 2) ∂P₀ = -(1 / 2) * q ^ 2 * c := by
        rw [integral_sub (hW_int1.const_mul q) (hW_int2.const_mul _),
          integral_const_mul, integral_const_mul, hW_mean, hW_var]
        ring
      have hpt : ∀ z : ℝ,
          |dpSgdLLR₁ q σ z - (q * W z - (1 / 2) * q ^ 2 * W z ^ 2)| ≤
            (2 / 3) * q ^ 3 * |W z| ^ 3 := fun z ↦ by
        rw [dpSgdLLR₁_eq_log_W hσ q z]
        have h12 : -(1 / 2 : ℝ) ≤ q * W z := by nlinarith [hW_gt z]
        have hup := log_one_add_le_cubic (by linarith : -1 < q * W z)
        have hlow := two_thirds_abs_cubic_le_log_one_add h12
        rw [abs_mul, abs_of_pos hq0] at hlow
        rw [abs_le]
        rcases le_total 0 (W z) with hw0 | hw0
        · rw [abs_of_nonneg hw0] at hlow ⊢
          have hq3w3 : (q * W z) ^ 3 = q ^ 3 * W z ^ 3 := by ring
          have hw3 : 0 ≤ W z ^ 3 := pow_nonneg hw0 3
          have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0.le 3
          constructor <;> nlinarith
        · rw [abs_of_nonpos hw0] at hlow ⊢
          have hneg3 : (-W z) ^ 3 = -(W z ^ 3) := by ring
          have hq3w3 : (q * W z) ^ 3 = q ^ 3 * W z ^ 3 := by ring
          have hw3 : W z ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hw0
          have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0.le 3
          constructor <;> nlinarith
      calc |∫ z, dpSgdLLR₁ q σ z ∂P₀ + (1 / 2) * q ^ 2 * c|
        _ = |∫ z, (dpSgdLLR₁ q σ z - (q * W z - (1 / 2) * q ^ 2 * W z ^ 2)) ∂P₀| := by
            rw [integral_sub hi1 hpoly_int, hpoly_val]; congr 1; ring
        _ ≤ ∫ z, |dpSgdLLR₁ q σ z - (q * W z - (1 / 2) * q ^ 2 * W z ^ 2)| ∂P₀ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, (2 / 3) * q ^ 3 * |W z| ^ 3 ∂P₀ :=
            integral_mono (hi1.sub hpoly_int).abs (hW_int3.const_mul _) hpt
        _ = (2 / 3) * M3 * q ^ 3 := by rw [integral_const_mul]; dsimp only [M3]; ring
    have hmain : Tendsto (fun T : ℕ ↦ -((1 / 2) * ((T : ℝ) * (p T) ^ 2) * c))
        atTop (𝓝 (-(μ ^ 2 / 2))) := by
      have h := ((hTp2_lim.const_mul (1 / 2)).mul_const c).neg
      convert h using 2
      rw [hμ2]; ring
    have herr : Tendsto (fun T : ℕ ↦ ((2 / 3) * M3) * ((T : ℝ) * (p T) ^ 3)) atTop (𝓝 0) := by
      simpa using hTp3_lim.const_mul ((2 / 3) * M3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using hmain.sub herr) (by simpa using hmain.add herr) ?_ ?_
    · filter_upwards [h_est] with T hT
      have := mul_le_mul_of_nonneg_left (abs_le.mp hT).1 (Nat.cast_nonneg T)
      linarith
    · filter_upwards [h_est] with T hT
      have := mul_le_mul_of_nonneg_left (abs_le.mp hT).2 (Nat.cast_nonneg T)
      linarith
  have hvar_null :
      Tendsto (fun T : ℕ ↦ (T : ℝ) * Var[dpSgdLLR₁ (p T) σ; P₀]) atTop (𝓝 (μ ^ 2)) := by
    have h_est : ∀ᶠ T : ℕ in atTop,
        |∫ z, dpSgdLLR₁ (p T) σ z ^ 2 ∂P₀ - (p T) ^ 2 * c| ≤ 6 * M3 * (p T) ^ 3 := by
      filter_upwards [hp_ev] with T hTp
      let q := p T
      have hq0 : 0 < q := (hp_mem T).1
      have hi2 := (h_l2_of_l4 (measurable_dpSgdLLR₁ q σ)
        (integrable_dpSgdLLR₁_pow_four_null (hp_mem T) hσ)).integrable_sq
      have hq2_int : Integrable (fun z ↦ q ^ 2 * W z ^ 2) P₀ := hW_int2.const_mul _
      have hq2_val : ∫ z, q ^ 2 * W z ^ 2 ∂P₀ = q ^ 2 * c := by rw [integral_const_mul, hW_var]
      have hpt : ∀ z : ℝ, |dpSgdLLR₁ q σ z ^ 2 - q ^ 2 * W z ^ 2| ≤ 6 * q ^ 3 * |W z| ^ 3 :=
        fun z ↦ by
          rw [dpSgdLLR₁_eq_log_W hσ q z]
          have hb := abs_sq_log_one_add_sub_sq_le (by nlinarith [hW_gt z] : -(1 / 2 : ℝ) ≤ q * W z)
          rw [abs_mul, abs_of_pos hq0, mul_pow] at hb
          simpa [mul_pow, mul_assoc] using hb
      calc |∫ z, dpSgdLLR₁ q σ z ^ 2 ∂P₀ - q ^ 2 * c|
        _ = |∫ z, (dpSgdLLR₁ q σ z ^ 2 - q ^ 2 * W z ^ 2) ∂P₀| := by
            rw [integral_sub hi2 hq2_int, hq2_val]
        _ ≤ ∫ z, |dpSgdLLR₁ q σ z ^ 2 - q ^ 2 * W z ^ 2| ∂P₀ := abs_integral_le_integral_abs
        _ ≤ ∫ z, 6 * q ^ 3 * |W z| ^ 3 ∂P₀ :=
            integral_mono (hi2.sub hq2_int).abs (hW_int3.const_mul _) hpt
        _ = 6 * M3 * q ^ 3 := by rw [integral_const_mul]; dsimp only [M3]; ring
    have hsq_lim :
        Tendsto (fun T : ℕ ↦ (T : ℝ) * ∫ z, dpSgdLLR₁ (p T) σ z ^ 2 ∂P₀) atTop (𝓝 (μ ^ 2)) := by
      have hmain : Tendsto (fun T : ℕ ↦ ((T : ℝ) * (p T) ^ 2) * c) atTop (𝓝 (μ ^ 2)) := by
        simpa [hμ2] using hTp2_lim.mul_const c
      have herr : Tendsto (fun T : ℕ ↦ (6 * M3) * ((T : ℝ) * (p T) ^ 3)) atTop (𝓝 0) := by
        simpa using hTp3_lim.const_mul (6 * M3)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using hmain.sub herr) (by simpa using hmain.add herr) ?_ ?_
      · filter_upwards [h_est] with T hT
        have := mul_le_mul_of_nonneg_left (abs_le.mp hT).1 (Nat.cast_nonneg T)
        linarith
      · filter_upwards [h_est] with T hT
        have := mul_le_mul_of_nonneg_left (abs_le.mp hT).2 (Nat.cast_nonneg T)
        linarith
    have hm_zero : Tendsto (fun T : ℕ ↦ ∫ z, dpSgdLLR₁ (p T) σ z ∂P₀) atTop (𝓝 0) := by
      have h := hmean_null.div_atTop tendsto_natCast_atTop_atTop
      refine Tendsto.congr' ?_ h
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      field_simp [hT_pos.ne']
    have hcorr : Tendsto (fun T : ℕ ↦
        ((T : ℝ) * ∫ z, dpSgdLLR₁ (p T) σ z ∂P₀) * ∫ z, dpSgdLLR₁ (p T) σ z ∂P₀)
        atTop (𝓝 0) := by
      simpa using hmean_null.mul hm_zero
    have hcomb := hsq_lim.sub hcorr
    rw [sub_zero] at hcomb
    refine hcomb.congr fun T ↦ ?_
    have hl2 := h_l2_of_l4 (measurable_dpSgdLLR₁ (p T) σ)
      (integrable_dpSgdLLR₁_pow_four_null (hp_mem T) hσ)
    rw [variance_eq_sub hl2]
    simp only [Pi.pow_apply]
    ring
  have hmean_alt :
      Tendsto (fun T : ℕ ↦ (T : ℝ) * ∫ x, dpSgdLLR₁ (p T) σ x ∂(Q_m T))
        atTop (𝓝 (μ ^ 2 / 2)) := by
    have h_est : ∀ᶠ T : ℕ in atTop,
        |∫ z, dpSgdLLR₁ (p T) σ z ∂(Q_m T) - (1 / 2) * (p T) ^ 2 * c| ≤
          (8 / 3) * M3 * (p T) ^ 3 := by
      filter_upwards [hp_ev] with T hTp
      let q := p T
      have hq0 : 0 < q := (hp_mem T).1
      have hi1_alt : Integrable (dpSgdLLR₁ q σ) (Q_m T) :=
        have : IsProbabilityMeasure (Q_m T) :=
          isProbabilityMeasure_dpSgdAlt ⟨(hp_mem T).1.le, (hp_mem T).2.le⟩
        h_l1_of_l4 (measurable_dpSgdLLR₁ q σ) (integrable_dpSgdLLR₁_pow_four_alt (hp_mem T) hσ)
      have hi1_P0 := (integrable_dpSgdAlt_iff (hp_mem T) hσ _).mp hi1_alt
      have hpoly_int : Integrable (fun z ↦ q * W z + (1 / 2) * q ^ 2 * W z ^ 2) P₀ :=
        (hW_int1.const_mul q).add (hW_int2.const_mul ((1 / 2) * q ^ 2))
      have hpoly_val : ∫ z, (q * W z + (1 / 2) * q ^ 2 * W z ^ 2) ∂P₀ = (1 / 2) * q ^ 2 * c := by
        rw [integral_add (hW_int1.const_mul q) (hW_int2.const_mul _),
          integral_const_mul, integral_const_mul, hW_mean, hW_var]
        ring
      have hpt : ∀ z : ℝ,
          |(1 + q * W z) * dpSgdLLR₁ q σ z - (q * W z + (1 / 2) * q ^ 2 * W z ^ 2)| ≤
            (8 / 3) * q ^ 3 * |W z| ^ 3 := fun z ↦ by
        rw [dpSgdLLR₁_eq_log_W hσ q z]
        have h12 : -(1 / 2 : ℝ) ≤ q * W z := by nlinarith [hW_gt z]
        have h1 : |Real.log (1 + q * W z) - (q * W z - (1 / 2) * q ^ 2 * W z ^ 2)| ≤
            (2 / 3) * q ^ 3 * |W z| ^ 3 := by
          have hup := log_one_add_le_cubic (by linarith : -1 < q * W z)
          have hlow := two_thirds_abs_cubic_le_log_one_add h12
          rw [abs_mul, abs_of_pos hq0] at hlow
          rw [abs_le]
          rcases le_total 0 (W z) with hw0 | hw0
          · rw [abs_of_nonneg hw0] at hlow ⊢
            have hq3w3 : (q * W z) ^ 3 = q ^ 3 * W z ^ 3 := by ring
            have hw3 : 0 ≤ W z ^ 3 := pow_nonneg hw0 3
            have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0.le 3
            constructor <;> nlinarith
          · rw [abs_of_nonpos hw0] at hlow ⊢
            have hneg3 : (-W z) ^ 3 = -(W z ^ 3) := by ring
            have hq3w3 : (q * W z) ^ 3 = q ^ 3 * W z ^ 3 := by ring
            have hw3 : W z ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hw0
            have hq3 : 0 ≤ q ^ 3 := pow_nonneg hq0.le 3
            constructor <;> nlinarith
        have h2 : |(q * W z) * Real.log (1 + q * W z) - q ^ 2 * W z ^ 2| ≤
            2 * q ^ 3 * |W z| ^ 3 := by
          have hl1 := log_one_add_sub_abs_le h12
          calc |(q * W z) * Real.log (1 + q * W z) - q ^ 2 * W z ^ 2|
            _ = |q * W z| * |Real.log (1 + q * W z) - q * W z| := by
                rw [← abs_mul]; congr 1; ring
            _ ≤ |q * W z| * (2 * (q * W z) ^ 2) :=
                mul_le_mul_of_nonneg_left hl1 (abs_nonneg _)
            _ = 2 * q ^ 3 * |W z| ^ 3 := by
                rw [abs_mul, abs_of_pos hq0, mul_pow, ← sq_abs (W z)]; ring
        have hsplit : (1 + q * W z) * Real.log (1 + q * W z) -
              (q * W z + (1 / 2) * q ^ 2 * W z ^ 2) =
            (Real.log (1 + q * W z) - (q * W z - (1 / 2) * q ^ 2 * W z ^ 2)) +
              ((q * W z) * Real.log (1 + q * W z) - q ^ 2 * W z ^ 2) := by ring
        rw [hsplit]
        exact (abs_add_le _ _).trans (by linarith [add_le_add h1 h2])
      rw [integral_dpSgdAlt_eq (hp_mem T) hσ]
      calc |∫ z, (1 + q * W z) * dpSgdLLR₁ q σ z ∂P₀ - (1 / 2) * q ^ 2 * c|
        _ = |∫ z, ((1 + q * W z) * dpSgdLLR₁ q σ z -
              (q * W z + (1 / 2) * q ^ 2 * W z ^ 2)) ∂P₀| := by
            rw [integral_sub hi1_P0 hpoly_int, hpoly_val]
        _ ≤ ∫ z, |(1 + q * W z) * dpSgdLLR₁ q σ z -
              (q * W z + (1 / 2) * q ^ 2 * W z ^ 2)| ∂P₀ := abs_integral_le_integral_abs
        _ ≤ ∫ z, (8 / 3) * q ^ 3 * |W z| ^ 3 ∂P₀ :=
            integral_mono (hi1_P0.sub hpoly_int).abs (hW_int3.const_mul _) hpt
        _ = (8 / 3) * M3 * q ^ 3 := by rw [integral_const_mul]; dsimp only [M3]; ring
    have hmain : Tendsto (fun T : ℕ ↦ (1 / 2) * ((T : ℝ) * (p T) ^ 2) * c)
        atTop (𝓝 (μ ^ 2 / 2)) := by
      have h := (hTp2_lim.const_mul (1 / 2)).mul_const c
      convert h using 2
      rw [hμ2]; ring
    have herr : Tendsto (fun T : ℕ ↦ ((8 / 3) * M3) * ((T : ℝ) * (p T) ^ 3)) atTop (𝓝 0) := by
      simpa using hTp3_lim.const_mul ((8 / 3) * M3)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using hmain.sub herr) (by simpa using hmain.add herr) ?_ ?_
    · filter_upwards [h_est] with T hT
      have := mul_le_mul_of_nonneg_left (abs_le.mp hT).1 (Nat.cast_nonneg T)
      linarith
    · filter_upwards [h_est] with T hT
      have := mul_le_mul_of_nonneg_left (abs_le.mp hT).2 (Nat.cast_nonneg T)
      linarith
  have hvar_alt :
      Tendsto (fun T : ℕ ↦ (T : ℝ) * Var[dpSgdLLR₁ (p T) σ; Q_m T]) atTop (𝓝 (μ ^ 2)) := by
    have h_est : ∀ᶠ T : ℕ in atTop,
        |∫ z, dpSgdLLR₁ (p T) σ z ^ 2 ∂(Q_m T) - (p T) ^ 2 * c| ≤ 10 * M3 * (p T) ^ 3 := by
      filter_upwards [hp_ev] with T hTp
      let q := p T
      have hq0 : 0 < q := (hp_mem T).1
      have hi2_alt : Integrable (fun z ↦ dpSgdLLR₁ q σ z ^ 2) (Q_m T) :=
        have : IsProbabilityMeasure (Q_m T) :=
          isProbabilityMeasure_dpSgdAlt ⟨(hp_mem T).1.le, (hp_mem T).2.le⟩
        (h_l2_of_l4 (measurable_dpSgdLLR₁ q σ)
          (integrable_dpSgdLLR₁_pow_four_alt (hp_mem T) hσ)).integrable_sq
      have hi2_P0 := (integrable_dpSgdAlt_iff (hp_mem T) hσ _).mp hi2_alt
      have hq2_int : Integrable (fun z ↦ q ^ 2 * W z ^ 2) P₀ := hW_int2.const_mul _
      have hq2_val : ∫ z, q ^ 2 * W z ^ 2 ∂P₀ = q ^ 2 * c := by rw [integral_const_mul, hW_var]
      have hpt : ∀ z : ℝ,
          |(1 + q * W z) * dpSgdLLR₁ q σ z ^ 2 - q ^ 2 * W z ^ 2| ≤ 10 * q ^ 3 * |W z| ^ 3 :=
        fun z ↦ by
          rw [dpSgdLLR₁_eq_log_W hσ q z]
          have h12 : -(1 / 2 : ℝ) ≤ q * W z := by nlinarith [hW_gt z]
          have h1 := abs_sq_log_one_add_sub_sq_le h12
          rw [abs_mul, abs_of_pos hq0, mul_pow] at h1
          have h1' : |(Real.log (1 + q * W z)) ^ 2 - q ^ 2 * W z ^ 2| ≤
              6 * q ^ 3 * |W z| ^ 3 := by
            simpa [mul_pow, mul_assoc] using h1
          have h2 : |q * W z * (Real.log (1 + q * W z)) ^ 2| ≤ 4 * q ^ 3 * |W z| ^ 3 := by
            have hl := abs_log_one_add_le h12
            have hsq : (Real.log (1 + q * W z)) ^ 2 ≤ (2 * |q * W z|) ^ 2 := by
              rw [← sq_abs (Real.log (1 + q * W z))]
              exact pow_le_pow_left₀ (abs_nonneg _) hl 2
            rw [abs_mul, abs_mul, abs_of_pos hq0,
              abs_of_nonneg (sq_nonneg (Real.log (1 + q * W z)))]
            calc q * |W z| * (Real.log (1 + q * W z)) ^ 2
              _ ≤ q * |W z| * (2 * |q * W z|) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
              _ = 4 * q ^ 3 * |W z| ^ 3 := by
                  rw [abs_mul, abs_of_pos hq0, mul_pow, mul_pow]; ring
          have hsplit : (1 + q * W z) * (Real.log (1 + q * W z)) ^ 2 - q ^ 2 * W z ^ 2 =
              ((Real.log (1 + q * W z)) ^ 2 - q ^ 2 * W z ^ 2) +
                q * W z * (Real.log (1 + q * W z)) ^ 2 := by ring
          rw [hsplit]
          exact (abs_add_le _ _).trans (by linarith [add_le_add h1' h2])
      rw [integral_dpSgdAlt_eq (hp_mem T) hσ]
      calc |∫ z, (1 + q * W z) * dpSgdLLR₁ q σ z ^ 2 ∂P₀ - q ^ 2 * c|
        _ = |∫ z, ((1 + q * W z) * dpSgdLLR₁ q σ z ^ 2 - q ^ 2 * W z ^ 2) ∂P₀| := by
            rw [integral_sub hi2_P0 hq2_int, hq2_val]
        _ ≤ ∫ z, |(1 + q * W z) * dpSgdLLR₁ q σ z ^ 2 - q ^ 2 * W z ^ 2| ∂P₀ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z, 10 * q ^ 3 * |W z| ^ 3 ∂P₀ :=
            integral_mono (hi2_P0.sub hq2_int).abs (hW_int3.const_mul _) hpt
        _ = 10 * M3 * q ^ 3 := by rw [integral_const_mul]; dsimp only [M3]; ring
    have hsq_lim :
        Tendsto (fun T : ℕ ↦ (T : ℝ) * ∫ z, dpSgdLLR₁ (p T) σ z ^ 2 ∂(Q_m T))
          atTop (𝓝 (μ ^ 2)) := by
      have hmain : Tendsto (fun T : ℕ ↦ ((T : ℝ) * (p T) ^ 2) * c) atTop (𝓝 (μ ^ 2)) := by
        simpa [hμ2] using hTp2_lim.mul_const c
      have herr : Tendsto (fun T : ℕ ↦ (10 * M3) * ((T : ℝ) * (p T) ^ 3)) atTop (𝓝 0) := by
        simpa using hTp3_lim.const_mul (10 * M3)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (by simpa using hmain.sub herr) (by simpa using hmain.add herr) ?_ ?_
      · filter_upwards [h_est] with T hT
        have := mul_le_mul_of_nonneg_left (abs_le.mp hT).1 (Nat.cast_nonneg T)
        linarith
      · filter_upwards [h_est] with T hT
        have := mul_le_mul_of_nonneg_left (abs_le.mp hT).2 (Nat.cast_nonneg T)
        linarith
    have hm_zero : Tendsto (fun T : ℕ ↦ ∫ z, dpSgdLLR₁ (p T) σ z ∂(Q_m T)) atTop (𝓝 0) := by
      have h := hmean_alt.div_atTop tendsto_natCast_atTop_atTop
      refine Tendsto.congr' ?_ h
      filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
      field_simp [hT_pos.ne']
    have hcorr : Tendsto (fun T : ℕ ↦
        ((T : ℝ) * ∫ z, dpSgdLLR₁ (p T) σ z ∂(Q_m T)) *
          ∫ z, dpSgdLLR₁ (p T) σ z ∂(Q_m T)) atTop (𝓝 0) := by
      simpa using hmean_alt.mul hm_zero
    have hcomb := hsq_lim.sub hcorr
    rw [sub_zero] at hcomb
    refine hcomb.congr fun T ↦ ?_
    have : IsProbabilityMeasure (Q_m T) :=
      isProbabilityMeasure_dpSgdAlt ⟨(hp_mem T).1.le, (hp_mem T).2.le⟩
    have hl2 := h_l2_of_l4 (measurable_dpSgdLLR₁ (p T) σ)
      (integrable_dpSgdLLR₁_pow_four_alt (hp_mem T) hσ)
    rw [variance_eq_sub hl2]
    simp only [Pi.pow_apply]
    ring
  exact ⟨hm4_null, hmean_null, hvar_null, hm4_alt, hmean_alt, hvar_alt⟩

end DPSGDCLTMomentsSection

end

end Papers.arxiv_2409_09558
