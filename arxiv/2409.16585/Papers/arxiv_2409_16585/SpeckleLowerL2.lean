module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reihaneh Malekian, Hao Xing, Arian Maleki,
   "Is Speckle Noise More Challenging to Mitigate Than Additive Noise?", arXiv:2409.16585,
   https://arxiv.org/abs/2409.16585, DOI: https://doi.org/10.1109/tit.2025.3578430. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16585.BumpAndHypotheses

import PaperLib.Probability.GaussianTail.WeightedChiSquared
import PaperLib.Statistics.HighDimensional.LikelihoodFano
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Speckle Minimax $L^2$ Lower Bound

Complete minimax $L^2([0, 1])$ lower bound for the speckle regression model
`Y_i = f(i / n) ξ_i + τ_i` (`ξ_i ~ N(0, 1)`, `τ_i ~ N(0, σ^2)`) over the bounded `β`-Hölder
class `boundedHolderClass h_low β L` (`0 < h_low < 1`, `0 < β`, `0 < L`):

1. Elementary likelihood-ratio bounds on `[0, 1 / 2]`, uniform Riemann-sum moment bounds
   (`r = 2, 3, 4`), non-i.i.d. Berry–Esseen verification via `berryEsseen_non_iid_kappa_fin`,
   and the likelihood-ratio lower-tail lemma `likelihoodRatio_speckle_l2_prob_gt`.
2. Tsybakov Fano reduction (`tsybakov_likelihoodRatio_det_miss_ge`) via `l2BumpProjection` onto
   `EuclideanSpace ℝ (Fin m)` for `n ≥ N_0` and `δ_n ≤ c_*`, noise-level monotonicity transfer via
   `speckleMinimaxRiskL2_mono` for `n ≥ N_0` and `δ_n > c_*`, and a support-disjoint single-bump
   argument for `1 ≤ n < N_0`.
3. Uniform non-asymptotic lower bound `speckleMinimaxRiskL2_lower_uniform`, real-valued
   `speckleMinimaxRiskL2_toReal_lower_uniform`, and `Filter.atTop` asymptotic lower bound
   `speckleMinimaxRiskL2_lower_atTop`.

## Main declarations

* `Papers.arxiv_2409_16585.likelihoodRatio_speckle_l2_prob_gt`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_lower_uniform`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_toReal_lower_uniform`
* `Papers.arxiv_2409_16585.speckleMinimaxRiskL2_lower_atTop`

## Source correspondence & errata

Corresponds to `arXiv:2409.16585` (`ex_article_ReviewPhase2.tex`):
* `\label{l_2}` / `\label{current bounds}` (`L249–254`, lower bound):
  `speckleMinimaxRiskL2_lower_uniform`, `speckleMinimaxRiskL2_toReal_lower_uniform`,
  `speckleMinimaxRiskL2_lower_atTop`.
* `\label{roadmap:lb}` / `\label{thm1}` bridge (`L585–698`): internal lower-bound reduction.
* `\label{lem:likelihoodratio}` (`L668–678`, `L733–966`): `likelihoodRatio_speckle_l2_prob_gt`
  (using `λ_l / 6` via `Real.log_two_gt_d9`, avoiding the source's loose `λ_l / 5` which exceeds
  `(log 2) / 4`; `0 < h_low < 1` enforces the erratum repair from `Counterexamples.lean`).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2409_16585

/-! ### 1. Elementary Inequalities, Scaling Relations, and Standard Gaussian Moments -/

section ElementaryAndMoments

private lemma inv_one_sub_sub_one_ge {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    s + s ^ 2 ≤ 1 / (1 - s) - 1 := by
  rw [le_sub_iff_add_le, le_div_iff₀ (sub_pos.mpr hs1)]; nlinarith [sq_nonneg s]

private lemma neg_sub_two_sq_le_log_one_sub {s : ℝ} (hs1 : s ≤ 1 / 2) :
    -s - 2 * s ^ 2 ≤ Real.log (1 - s) := by
  have h1 : 0 < 1 - s := by linarith
  have hexp : 1 / (1 - s) ≤ Real.exp (s + 2 * s ^ 2) :=
    ((div_le_iff₀ h1).mpr (by nlinarith : (1 : ℝ) ≤ (1 + s + 2 * s ^ 2) * (1 - s))).trans
      (by linarith [Real.add_one_le_exp (s + 2 * s ^ 2)])
  have hrec : Real.exp (-(s + 2 * s ^ 2)) ≤ 1 - s := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (div_pos one_pos h1) hexp).trans_eq (by simp)
  simpa only [neg_add, ← sub_eq_add_neg] using (Real.le_log_iff_exp_le h1).mpr hrec

private lemma div_max_one_pow_four_ge_quarter (σ : ℝ) :
    1 / 4 ≤ max 1 (σ ^ 4) / (1 + σ ^ 2) ^ 2 := by
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  rcases le_or_gt (σ ^ 2) 1 with h | h <;> nlinarith [sq_nonneg (σ ^ 2),
    le_max_left (1 : ℝ) (σ ^ 4), le_max_right (1 : ℝ) (σ ^ 4)]

private lemma div_max_one_pow_four_le_one (σ : ℝ) :
    max 1 (σ ^ 4) / (1 + σ ^ 2) ^ 2 ≤ 1 :=
  (div_le_one (by positivity)).mpr
    (max_le (by nlinarith [sq_nonneg σ]) (by nlinarith [sq_nonneg σ]))

private lemma sum_delta_rpow_ge {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    (n : ℝ) ^ (2 * β / (2 * β + 1)) ≤ (n : ℝ) * speckleDeltaL2 n σ β := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrpow : (n : ℝ) ^ (-1 / (2 * β + 1)) ≤ speckleDeltaL2 n σ β := by
    rw [speckleDeltaL2_apply, show (-1 / (2 * β + 1) : ℝ) = -(1 / (2 * β + 1)) by ring,
      Real.rpow_neg hn_pos.le, ← Real.inv_rpow hn_pos.le, one_div]
    exact Real.rpow_le_rpow (inv_nonneg.mpr hn_pos.le)
      (by rw [← one_div]; exact div_le_div_of_nonneg_right (le_max_left _ _) hn_pos.le)
      (by positivity)
  have hexp : (1 : ℝ) + (-1 / (2 * β + 1)) = 2 * β / (2 * β + 1) := by
    field_simp [(by linarith : 2 * β + 1 ≠ 0)]; ring
  calc (n : ℝ) ^ (2 * β / (2 * β + 1)) = (n : ℝ) * (n : ℝ) ^ (-1 / (2 * β + 1)) := by
          nth_rw 2 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos, hexp]
    _ ≤ (n : ℝ) * speckleDeltaL2 n σ β := mul_le_mul_of_nonneg_left hrpow hn_pos.le

private lemma one_le_n_mul_delta {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : 0 < β) (σ : ℝ) :
    1 ≤ (n : ℝ) * speckleDeltaL2 n σ β :=
  (Real.one_le_rpow (by exact_mod_cast hn) (by positivity)).trans (sum_delta_rpow_ge hn hβ σ)

private lemma inv_two_mul_le_floor_inv {δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    1 / (2 * δ) ≤ (Nat.floor δ⁻¹ : ℝ) := by
  have hlt : δ⁻¹ < (Nat.floor δ⁻¹ : ℝ) + 1 := Nat.lt_floor_add_one δ⁻¹
  have hinv2 : 2 ≤ δ⁻¹ := (le_inv_comm₀ zero_lt_two hδ).mpr (by linarith)
  rw [one_div, mul_inv]; linarith

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow').mono'
    (by fun_prop) (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])

private lemma integral_sq_sub_one_gaussianReal :
    ∫ z : ℝ, (z ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  rw [integral_sub (integrable_pow_gaussianReal 2) (integrable_const 1),
    TauCeti.Probability.integral_sq_gaussianReal, NNReal.coe_one, zero_pow two_ne_zero, add_zero,
    integral_const, probReal_univ, one_smul, sub_self]

private lemma integral_sq_sub_one_sq_gaussianReal :
    ∫ z : ℝ, (z ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  have h4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa [Nat.doubleFactorial] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 2
  have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have h42 := (integrable_pow_gaussianReal 4).sub ((integrable_pow_gaussianReal 2).const_mul 2)
  rw [show (fun z : ℝ ↦ (z ^ 2 - 1) ^ 2) = fun z ↦ (z ^ 4 - 2 * z ^ 2) + 1 by ext z; ring,
    integral_add (f := fun z ↦ z ^ 4 - 2 * z ^ 2) (g := fun _ ↦ 1) h42 (integrable_const 1),
    integral_sub (f := fun z ↦ z ^ 4) (g := fun z ↦ 2 * z ^ 2) (integrable_pow_gaussianReal 4)
      ((integrable_pow_gaussianReal 2).const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul, h4, h2]; norm_num

private lemma integrable_and_integral_abs_sq_sub_one_cube_gaussianReal :
    Integrable (fun z : ℝ ↦ |z ^ 2 - 1| ^ 3) (gaussianReal 0 1) ∧
      ∫ z : ℝ, |z ^ 2 - 1| ^ 3 ∂gaussianReal 0 1 ≤ 28 := by
  let g1 : ℝ → ℝ := fun z ↦ z ^ 6 + 3 * z ^ 4
  let g2 : ℝ → ℝ := fun z ↦ g1 z + 3 * z ^ 2
  let g : ℝ → ℝ := fun z ↦ g2 z + 1
  have hg1 : Integrable g1 (gaussianReal 0 1) :=
    (integrable_pow_gaussianReal 6).add ((integrable_pow_gaussianReal 4).const_mul 3)
  have hg2 : Integrable g2 (gaussianReal 0 1) :=
    hg1.add ((integrable_pow_gaussianReal 2).const_mul 3)
  have hg_int : Integrable g (gaussianReal 0 1) := hg2.add (integrable_const 1)
  have hpt : ∀ z : ℝ, |z ^ 2 - 1| ^ 3 ≤ g z := fun z ↦
    (pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans_eq
      (by rw [abs_of_nonneg (sq_nonneg z), abs_neg, abs_one])) 3).trans_eq
      (by dsimp [g, g2, g1]; ring)
  have hint : Integrable (fun z : ℝ ↦ |z ^ 2 - 1| ^ 3) (gaussianReal 0 1) :=
    hg_int.mono' (by fun_prop) (ae_of_all _ fun z ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]; exact hpt z)
  have h6 : ∫ z : ℝ, z ^ 6 ∂gaussianReal 0 1 = 15 := by
    simpa [Nat.doubleFactorial] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 3
  have h4 : ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa [Nat.doubleFactorial] using
      TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 2
  have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hg_val : ∫ z : ℝ, g z ∂gaussianReal 0 1 = 28 := by
    rw [show g = fun z ↦ g2 z + 1 from rfl, integral_add hg2 (integrable_const 1),
      show g2 = fun z ↦ g1 z + 3 * z ^ 2 from rfl,
      integral_add hg1 ((integrable_pow_gaussianReal 2).const_mul 3),
      show g1 = fun z ↦ z ^ 6 + 3 * z ^ 4 from rfl,
      integral_add (integrable_pow_gaussianReal 6) ((integrable_pow_gaussianReal 4).const_mul 3),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, h6, h4, h2]
    norm_num
  exact ⟨hint, (integral_mono hint hg_int hpt).trans_eq hg_val⟩

private lemma cdf_gaussianReal_zero_one_le_quarter {x : ℝ} (hx : x ≤ -2) :
    cdf (gaussianReal 0 1) x ≤ 1 / 4 := by
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1)
    (ae_of_all _ fun z : ℝ ↦ sq_nonneg z) (integrable_pow_gaussianReal 2) 4
  have h2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  rw [h2] at hmarkov
  have hsub : Set.Iic x ⊆ {z : ℝ | (4 : ℝ) ≤ z ^ 2} := fun z hz ↦ by
    have hz2 : z ≤ -2 := (Set.mem_Iic.mp hz).trans hx
    change (4 : ℝ) ≤ z ^ 2; nlinarith [sq_nonneg (z + 2)]
  have hle : cdf (gaussianReal 0 1) x ≤ (gaussianReal 0 1).real {z : ℝ | (4 : ℝ) ≤ z ^ 2} := by
    rw [cdf_eq_real]; exact measureReal_mono hsub
  linarith

end ElementaryAndMoments

/-! ### 2. Hypercube Moment Bounds and Likelihood-Ratio Tail -/

section LikelihoodRatio

private lemma one_sub_hypercubePerturbedFn_bounds {m : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ) (ω : Fin m → ZMod 2) (x : ℝ) :
    0 ≤ 1 - hypercubePerturbedFn m β δ φ ω x ∧
      1 - hypercubePerturbedFn m β δ φ ω x ≤ δ ^ β * bumpSup φ := by
  rw [hypercubePerturbedFn_apply, sub_sub_cancel]
  refine ⟨Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by split_ifs <;> norm_num) (rescaledBump_nonneg hφ hδ.le j x), ?_⟩
  by_cases hex : ∃ j₀ : Fin m, rescaledBump β δ φ j₀ x ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hex
    have hsingle : ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j x =
        (if ω j₀ = 0 then (0 : ℝ) else 1) * rescaledBump β δ φ j₀ x :=
      Finset.sum_eq_single j₀ (fun j _ hne ↦ by
        rw [(mul_eq_zero.mp (rescaledBump_mul_eq_zero_of_ne hφ hδ
          (Fin.val_ne_of_ne hne) x)).resolve_right hj₀, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)
    rw [hsingle]; exact (mul_le_of_le_one_left (rescaledBump_nonneg hφ hδ.le j₀ x)
      (by split_ifs <;> norm_num)).trans (rescaledBump_le hφ hδ.le j₀ x)
  · push Not at hex; rw [Finset.sum_eq_zero fun j _ ↦ by rw [hex j, mul_zero]]
    exact mul_nonneg (Real.rpow_nonneg hδ.le _) (bumpSup_pos hφ).le

private lemma sum_ite_zmod_eq_hammingNorm {m : ℕ} (ω : Fin m → ZMod 2) :
    ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) = (hammingNorm ω : ℝ) := by
  have h1 : ∀ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) = if ω j ≠ 0 then 1 else 0 :=
    fun j ↦ by split_ifs <;> simp_all
  simp_rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; rfl

private lemma sum_hypercube_sub_const_one_pow_bounds {n m r : ℕ} {β L' δ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hr : 1 ≤ r) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hmδ : (m : ℝ) * δ ≤ 1) (hnδ : 1 ≤ (n : ℝ) * δ) (ω : Fin m → ZMod 2) :
    let err := ((r : ℝ) * bumpSup φ ^ (r - 1) * bumpDerivSup φ) * (3 / ((n : ℝ) * δ))
    (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) * ((∫ u : ℝ, φ u ^ r) - err) ≤
        ∑ i : Fin n, (1 - hypercubePerturbedFn m β δ φ ω (gridPoint n i)) ^ r ∧
      ∑ i : Fin n, (1 - hypercubePerturbedFn m β δ φ ω (gridPoint n i)) ^ r ≤
        (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) *
          ((∫ u : ℝ, φ u ^ r) + err) := by
  intro err
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_fac : ∀ j : Fin m,
      ∑ i : Fin n, rescaledBump β δ φ j (gridPoint n i) ^ r =
        ((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) *
          (((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, φ ((gridPoint n i - bumpCenter δ j) / δ) ^ r) :=
    fun j ↦ by
      have hterm : ∀ i : Fin n, rescaledBump β δ φ j (gridPoint n i) ^ r =
          δ ^ ((r : ℝ) * β) * φ ((gridPoint n i - bumpCenter δ j) / δ) ^ r := fun i ↦ by
        rw [rescaledBump_apply, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, mul_comm β]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Real.rpow_add hδ, Real.rpow_one]; field_simp [hn_pos.ne', hδ.ne']
  have hj_err : ∀ j : Fin m,
      (∫ u : ℝ, φ u ^ r) - err ≤
          ((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, φ ((gridPoint n i - bumpCenter δ j) / δ) ^ r ∧
        ((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, φ ((gridPoint n i - bumpCenter δ j) / δ) ^ r ≤
          (∫ u : ℝ, φ u ^ r) + err := fun j ↦ by
    have hj : (j : ℝ) * δ + δ ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt : (j : ℝ) + 1 ≤ m) hδ.le]
    have habs := abs_sub_le_iff.mp (riemannSum_rescaledBump_pow_error hφ hr hn hδ hj hnδ)
    dsimp only [err]; exact ⟨by linarith [habs.2], by linarith [habs.1]⟩
  have hfac_nn : 0 ≤ (n : ℝ) * δ ^ ((r : ℝ) * β + 1) := by positivity
  rw [hypercubePerturbedFn_sum_pow_sub_const_one hφ hδ hr ω]; simp_rw [hpow_fac]
  constructor
  · calc (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) * ((∫ u : ℝ, φ u ^ r) - err)
        = ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) *
            (((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) * ((∫ u : ℝ, φ u ^ r) - err)) := by
          rw [← Finset.sum_mul, sum_ite_zmod_eq_hammingNorm, mul_assoc]
      _ ≤ ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * (((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) *
            (((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, φ ((gridPoint n i - bumpCenter δ j) / δ) ^ r)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hj_err j).1 hfac_nn) (by split_ifs <;> norm_num)
  · calc ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) * (((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) *
            (((n : ℝ) * δ)⁻¹ * ∑ i : Fin n, φ ((gridPoint n i - bumpCenter δ j) / δ) ^ r))
        ≤ ∑ j : Fin m, (if ω j = 0 then (0 : ℝ) else 1) *
            (((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) * ((∫ u : ℝ, φ u ^ r) + err)) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hj_err j).2 hfac_nn) (by split_ifs <;> norm_num)
      _ = (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ ((r : ℝ) * β + 1)) * ((∫ u : ℝ, φ u ^ r) + err) := by
          rw [← Finset.sum_mul, sum_ite_zmod_eq_hammingNorm]; ring

private lemma speckle_s_coord_bounds {n m : ℕ} {β L' δ σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ)
    (hsmall : δ ^ β * bumpSup φ ≤ 1 / 4) (ω : Fin m → ZMod 2) (i : Fin n) :
    let ν := hypercubePerturbedFn m β δ φ ω
    let h := 1 - ν (gridPoint n i)
    let s := (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    0 ≤ s ∧ s ≤ 2 * δ ^ β * bumpSup φ ∧ s ≤ 1 / 2 ∧
      h / (1 + σ ^ 2) ≤ s ∧ s ≤ 2 * h / (1 + σ ^ 2) ∧
      1 - s = (σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1) := by
  intro ν h s
  obtain ⟨hh0, hh_bd⟩ := one_sub_hypercubePerturbedFn_bounds hφ hδ ω (gridPoint n i)
  have hh_q : h ≤ 1 / 4 := hh_bd.trans hsmall
  have h1s_den : 0 < σ ^ 2 + 1 := by positivity
  have hs_eq : s = h * (2 - h) / (1 + σ ^ 2) := by
    dsimp [s, h]; field_simp [h1s_den.ne', (by linarith : 1 + σ ^ 2 ≠ 0)]; ring
  have hs0 : 0 ≤ s := by
    rw [hs_eq]; exact div_nonneg (mul_nonneg hh0 (by linarith)) (by positivity)
  have hs_lo : h / (1 + σ ^ 2) ≤ s := by
    rw [hs_eq]; exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hh0 (by linarith))
      (by positivity)
  have hs_hi : s ≤ 2 * h / (1 + σ ^ 2) := by
    rw [hs_eq]; exact div_le_div_of_nonneg_right (by nlinarith [hh0, hh_q]) (by positivity)
  have hs_le_d : s ≤ 2 * δ ^ β * bumpSup φ := hs_hi.trans (by
    calc 2 * h / (1 + σ ^ 2) ≤ 2 * h := div_le_self (by positivity) (by linarith [sq_nonneg σ])
      _ ≤ 2 * (δ ^ β * bumpSup φ) := mul_le_mul_of_nonneg_left hh_bd zero_le_two
      _ = 2 * δ ^ β * bumpSup φ := by ring)
  have h1s : 1 - s = (σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1) := by
    dsimp [s]; field_simp [h1s_den.ne']; ring
  exact ⟨hs0, hs_le_d, hs_le_d.trans (by linarith), hs_lo, hs_hi, h1s⟩

private lemma speckle_s_sum_r_bounds {n m r : ℕ} {β L' δ σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hδ : 0 < δ)
    (hsmall : δ ^ β * bumpSup φ ≤ 1 / 4) (ω : Fin m → ZMod 2) :
    let ν := hypercubePerturbedFn m β δ φ ω
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    (1 / (1 + σ ^ 2) ^ r) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ r ≤ ∑ i : Fin n, s i ^ r ∧
      ∑ i : Fin n, s i ^ r ≤
        (2 ^ r / (1 + σ ^ 2) ^ r) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ r := by
  intro ν s
  have hpt : ∀ i : Fin n,
      (1 / (1 + σ ^ 2) ^ r) * (1 - ν (gridPoint n i)) ^ r ≤ s i ^ r ∧
        s i ^ r ≤ (2 ^ r / (1 + σ ^ 2) ^ r) * (1 - ν (gridPoint n i)) ^ r := fun i ↦ by
    obtain ⟨hs0, _, _, hlo, hhi, _⟩ := speckle_s_coord_bounds hφ hδ hsmall ω i (σ := σ)
    have hh0 : 0 ≤ 1 - ν (gridPoint n i) :=
      (one_sub_hypercubePerturbedFn_bounds hφ hδ ω (gridPoint n i)).1
    have hden : 0 ≤ 1 + σ ^ 2 := by positivity
    have heq : (1 / (1 + σ ^ 2) ^ r) * (1 - ν (gridPoint n i)) ^ r =
        ((1 - ν (gridPoint n i)) / (1 + σ ^ 2)) ^ r := by rw [div_pow, one_div]; ring
    exact ⟨heq ▸ pow_le_pow_left₀ (div_nonneg hh0 hden) hlo r,
      (pow_le_pow_left₀ hs0 hhi r).trans_eq (by rw [div_pow, mul_pow]; ring)⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ (hpt i).1, Finset.sum_le_sum fun i _ ↦ (hpt i).2⟩

private lemma speckleSampleMeasure_std_coords {n : ℕ} (hn : 1 ≤ n) (σ : ℝ) {h_low β L : ℝ}
    (hh : 0 < h_low) {ν : ℝ → ℝ} (hν : ν ∈ boundedHolderClass h_low β L) :
    let P := speckleSampleMeasure n σ ν
    let Z : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ y i / √(speckleVariance n σ ν i : ℝ)
    iIndepFun Z P ∧ ∀ i : Fin n, HasLaw (Z i) (gaussianReal 0 1) P := by
  intro P Z
  have hind_eval : iIndepFun (fun (i : Fin n) (y : Fin n → ℝ) ↦ y i) P := by
    change iIndepFun (fun i (y : Fin n → ℝ) ↦ id (y i))
      (Measure.pi fun i ↦ gaussianReal 0 (speckleVariance n σ ν i))
    exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  refine ⟨hind_eval.comp (fun i x ↦ x / √(speckleVariance n σ ν i : ℝ))
    fun _ ↦ by fun_prop, fun i ↦ ⟨(by fun_prop : Measurable (Z i)).aemeasurable, ?_⟩⟩
  have hev : P.map (fun y : Fin n → ℝ ↦ y i) = gaussianReal 0 (speckleVariance n σ ν i) := by
    change (Measure.pi fun j : Fin n ↦ gaussianReal 0 (speckleVariance n σ ν j)).map
      (Function.eval i) = _
    exact (measurePreserving_eval (fun j : Fin n ↦ gaussianReal 0 (speckleVariance n σ ν j))
      i).map_eq
  have hcomp : Z i = (fun x : ℝ ↦ (√(speckleVariance n σ ν i : ℝ))⁻¹ * x) ∘
      (fun y : Fin n → ℝ ↦ y i) := by ext y; simp [Z, div_eq_inv_mul]
  have hv_pos : 0 < (speckleVariance n σ ν i : ℝ) :=
    NNReal.coe_pos.mpr (speckleVariance_pos_of_mem hn σ hh hν i)
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hev, gaussianReal_map_const_mul,
    mul_zero]
  congr 1; apply NNReal.coe_injective
  rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow, Real.sq_sqrt hv_pos.le,
    inv_mul_cancel₀ hv_pos.ne']

private lemma measureReal_inter_compl_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (A B : Set Ω) : P.real A - P.real B ≤ P.real (A ∩ Bᶜ) := by
  have hsub : A ⊆ (A ∩ Bᶜ) ∪ B := fun x hx ↦ by
    by_cases hxB : x ∈ B <;> [exact Or.inr hxB; exact Or.inl ⟨hx, hxB⟩]
  have hmeas : P A ≤ P (A ∩ Bᶜ) + P B := (measure_mono hsub).trans (measure_union_le _ _)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨measure_ne_top P _, measure_ne_top P _⟩) hmeas
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at hreal
  simp only [Measure.real_def] at hreal ⊢; linarith

private lemma berryEsseen_threshold_le_neg_two {m : ℕ} {C_l I2 B : ℝ}
    (hm_ge : 160 ≤ m) (hC_pos : 0 < C_l) (hC_hi : C_l ≤ 1)
    (hI2_pos : 0 < I2) (hI2_lt : I2 < 1 / 144)
    (hB_pos : 0 < B) (hB_hi : B ≤ 10 * C_l * (m : ℝ) * I2) :
    (m : ℝ) * (9 * C_l * I2 - Real.sqrt (C_l / 2) / 6) / Real.sqrt B ≤ -2 := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hI2_rt : Real.sqrt I2 < 1 / 12 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hC_rt : Real.sqrt C_l ≤ 1 := Real.sqrt_le_one.mpr hC_hi
  have h54 : (5 / 4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hinv_rt2 : 5 / 4 < 1 / (6 * Real.sqrt 2 * Real.sqrt I2) := by
    have hden_lt : 6 * Real.sqrt 2 * Real.sqrt I2 < 1 / Real.sqrt 2 := by
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      have h1 : 6 * Real.sqrt 2 * Real.sqrt I2 < 6 * Real.sqrt 2 * (1 / 12) :=
        mul_lt_mul_of_pos_left hI2_rt (by positivity)
      have h2 : 6 * Real.sqrt 2 * (1 / 12) = 1 / Real.sqrt 2 := by
        field_simp [(Real.sqrt_pos.mpr two_pos).ne']; linarith
      linarith
    have hinv1 : Real.sqrt 2 < 1 / (6 * Real.sqrt 2 * Real.sqrt I2) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 := mul_lt_mul_of_pos_left hden_lt (Real.sqrt_pos.mpr two_pos)
      rwa [mul_one_div_cancel (Real.sqrt_pos.mpr two_pos).ne'] at h2
    linarith
  have hnum_fac : 9 * C_l * I2 - Real.sqrt (C_l / 2) / 6 =
      Real.sqrt C_l * Real.sqrt I2 *
        (9 * Real.sqrt C_l * Real.sqrt I2 - 1 / (6 * Real.sqrt 2 * Real.sqrt I2)) := by
    rw [Real.sqrt_div hC_pos.le 2]
    have hC_sq : Real.sqrt C_l ^ 2 = C_l := Real.sq_sqrt hC_pos.le
    have hI_sq : Real.sqrt I2 ^ 2 = I2 := Real.sq_sqrt hI2_pos.le
    have h1 : Real.sqrt C_l * Real.sqrt I2 *
        (9 * Real.sqrt C_l * Real.sqrt I2 - 1 / (6 * Real.sqrt 2 * Real.sqrt I2)) =
        9 * (Real.sqrt C_l ^ 2) * (Real.sqrt I2 ^ 2) -
          (Real.sqrt C_l / Real.sqrt 2) / 6 := by
      field_simp [(Real.sqrt_pos.mpr hC_pos).ne', (Real.sqrt_pos.mpr hI2_pos).ne',
        (Real.sqrt_pos.mpr two_pos).ne']
    rw [h1, hC_sq, hI_sq]
  have hnum_le : 9 * C_l * I2 - Real.sqrt (C_l / 2) / 6 ≤
      -(1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2 := by
    rw [hnum_fac]
    have h9 : 9 * Real.sqrt C_l * Real.sqrt I2 < 3 / 4 := by
      nlinarith [Real.sqrt_nonneg C_l, Real.sqrt_nonneg I2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg C_l) (Real.sqrt_nonneg I2)]
  have hden_hi : Real.sqrt B ≤ Real.sqrt 10 * Real.sqrt C_l * Real.sqrt (m : ℝ) * Real.sqrt I2 :=
    (Real.sqrt_le_sqrt hB_hi).trans_eq (by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)])
  have hstep1 : (m : ℝ) * (9 * C_l * I2 - Real.sqrt (C_l / 2) / 6) / Real.sqrt B ≤
      (m : ℝ) * (-(1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2) / Real.sqrt B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le hm_pos.le) (Real.sqrt_nonneg B)
  have hstep2 : (m : ℝ) * (-(1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2) / Real.sqrt B ≤
      (m : ℝ) * (-(1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2) /
        (Real.sqrt 10 * Real.sqrt C_l * Real.sqrt (m : ℝ) * Real.sqrt I2) := by
    rw [show (m : ℝ) * (-(1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2) =
        -((m : ℝ) * ((1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2)) by ring,
      neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hB_pos) hden_hi
  have hstep3 : (m : ℝ) * (-(1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2) /
      (Real.sqrt 10 * Real.sqrt C_l * Real.sqrt (m : ℝ) * Real.sqrt I2) =
      -(1 / 2 : ℝ) * Real.sqrt ((m : ℝ) / 10) := by
    rw [Real.sqrt_div hm_pos.le]
    have hm_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    calc (m : ℝ) * (-(1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2) /
          (Real.sqrt 10 * Real.sqrt C_l * Real.sqrt (m : ℝ) * Real.sqrt I2)
        = (Real.sqrt (m : ℝ) ^ 2) * (-(1 / 2 : ℝ) * Real.sqrt C_l * Real.sqrt I2) /
            (Real.sqrt 10 * Real.sqrt C_l * Real.sqrt (m : ℝ) * Real.sqrt I2) := by rw [hm_sq]
      _ = -(1 / 2 : ℝ) * (Real.sqrt (m : ℝ) / Real.sqrt 10) := by
            field_simp [(Real.sqrt_pos.mpr hC_pos).ne', (Real.sqrt_pos.mpr hI2_pos).ne',
              (Real.sqrt_pos.mpr hm_pos).ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 10)).ne']
  have hm16 : (4 : ℝ) ≤ Real.sqrt ((m : ℝ) / 10) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have h160 : (160 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  linarith [hstep1.trans (hstep2.trans_eq hstep3)]

private lemma berryEsseen_speckle_tail_ge {n m : ℕ} {h_low β L δ σ : ℝ} {φ : ℝ → ℝ}
    (hh0 : 0 < h_low) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hsmall : δ ^ β * bumpSup φ ≤ 1 / 4)
    (hC_BE : 27 * (28 * δ ^ β * bumpSup φ) /
      Real.sqrt ((1 / 256 : ℝ) * (m : ℝ) * bumpL2NormSq φ) ≤ 1 / 12)
    (hφ : IsBasicFunction β (L / 2) φ) (ω : Fin m → ZMod 2)
    (hν_mem : hypercubePerturbedFn m β δ φ ω ∈ boundedHolderClass h_low β L)
    (hsum_s2_lo : (1 / 8 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ ≤
      ∑ i : Fin n, ((1 - hypercubePerturbedFn m β δ φ ω (gridPoint n i) ^ 2) / (σ ^ 2 + 1)) ^ 2)
    (hsum_s2_hi : ∑ i : Fin n, ((1 - hypercubePerturbedFn m β δ φ ω (gridPoint n i) ^ 2) /
        (σ ^ 2 + 1)) ^ 2 ≤
      5 * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ)
    (hm_ge : 160 ≤ m) (hC_lo : (1 / 16 : ℝ) ≤ (hammingNorm ω : ℝ) / (m : ℝ))
    (hC_hi : (hammingNorm ω : ℝ) / (m : ℝ) ≤ 1) (hI2_lt : bumpL2NormSq φ < 1 / 144) :
    let ν := hypercubePerturbedFn m β δ φ ω
    let P := speckleSampleMeasure n σ ν
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    let C_l := (hammingNorm ω : ℝ) / (m : ℝ)
    let lam_l := Real.sqrt (C_l / 2)
    (2 / 3 : ℝ) ≤ P.real {y : Fin n → ℝ | (m : ℝ) * (9 * C_l * bumpL2NormSq φ - lam_l / 6) <
      ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)} := by
  intro ν P s C_l lam_l
  obtain ⟨hind_Z, hZ⟩ := speckleSampleMeasure_std_coords hn σ hh0 hν_mem
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ y i / √(speckleVariance n σ ν i : ℝ)
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)
  have hX_Z : ∀ i : Fin n, ∀ y : Fin n → ℝ, X i y = s i * (1 - s i) * (Z i y ^ 2 - 1) := by
    intro i y
    have hv_pos : 0 < (speckleVariance n σ ν i : ℝ) :=
      NNReal.coe_pos.mpr (speckleVariance_pos_of_mem hn σ hh0 hν_mem i)
    have h1s : 1 - s i = (σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1) :=
      (speckle_s_coord_bounds hφ hδ hsmall ω i (σ := σ)).2.2.2.2.2
    have hvar : (speckleVariance n σ ν i : ℝ) = (1 + σ ^ 2) * (1 - s i) := by
      rw [coe_speckleVariance, h1s]; field_simp [(by positivity : σ ^ 2 + 1 ≠ 0)]; ring
    have hdiv : Z i y ^ 2 = y i ^ 2 / (speckleVariance n σ ν i : ℝ) := by
      dsimp [Z]; rw [div_pow]; congr 1; exact Real.sq_sqrt hv_pos.le
    have h1s_pos : 0 < 1 - s i := by
      linarith [(speckle_s_coord_bounds hφ hδ hsmall ω i (σ := σ)).2.2.1]
    dsimp [X]; rw [hdiv, hvar]; field_simp [(by positivity : 1 + σ ^ 2 ≠ 0), h1s_pos.ne']; ring
  have hind_X : iIndepFun X P := by
    have heq : X = fun i y ↦ s i * (1 - s i) * (Z i y ^ 2 - 1) := funext fun i ↦ funext (hX_Z i)
    rw [heq]; exact hind_Z.comp (fun i z ↦ s i * (1 - s i) * (z ^ 2 - 1)) fun _ ↦ by fun_prop
  have hX_meas : ∀ i : Fin n, AEMeasurable (X i) P := fun i ↦
    (measurable_const.mul ((((measurable_pi_apply i).pow_const 2).div_const _ |>.sub_const
      1).add_const _)).aemeasurable
  have hcomp_mul : ∀ i : Fin n, ∀ y : Fin n → ℝ,
      |X i y| ^ 3 = |s i * (1 - s i)| ^ 3 * |Z i y ^ 2 - 1| ^ 3 := fun i y ↦ by
    rw [hX_Z i y, abs_mul, mul_pow]
  have hint3 : ∀ i : Fin n, Integrable (fun y ↦ |X i y| ^ 3) P := fun i ↦
    ((hZ i).integrable_comp
      integrable_and_integral_abs_sq_sub_one_cube_gaussianReal.1 |>.const_mul
        (|s i * (1 - s i)| ^ 3)).congr (ae_of_all _ fun y ↦ (hcomp_mul i y).symm)
  have hmean : ∀ i : Fin n, ∫ y, X i y ∂P = 0 := fun i ↦ by
    have hcomp : X i = fun y ↦ s i * (1 - s i) * (((fun z : ℝ ↦ z ^ 2 - 1) ∘ Z i) y) :=
      funext (hX_Z i)
    rw [hcomp, integral_const_mul, (hZ i).integral_comp (by fun_prop),
      integral_sq_sub_one_gaussianReal, mul_zero]
  have hvar_i : ∀ i : Fin n, ∫ y, X i y ^ 2 ∂P = 2 * s i ^ 2 * (1 - s i) ^ 2 := fun i ↦ by
    have hcomp : (fun y ↦ X i y ^ 2) =
        fun y ↦ (s i ^ 2 * (1 - s i) ^ 2) * (((fun z : ℝ ↦ (z ^ 2 - 1) ^ 2) ∘ Z i) y) :=
      funext fun y ↦ by dsimp only [Function.comp_def]; rw [hX_Z i y]; ring
    rw [hcomp, integral_const_mul, (hZ i).integral_comp (by fun_prop),
      integral_sq_sub_one_sq_gaussianReal]; ring
  set B := ∑ i : Fin n, ∫ y, X i y ^ 2 ∂P
  have hB_eq : B = 2 * ∑ i : Fin n, s i ^ 2 * (1 - s i) ^ 2 := by
    dsimp [B]; simp_rw [hvar_i]
    rw [show (fun x ↦ 2 * s x ^ 2 * (1 - s x) ^ 2) = fun x ↦ 2 * (s x ^ 2 * (1 - s x) ^ 2) by
      ext x; ring, ← Finset.mul_sum]
  have hI2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  have hB_lo : (1 / 256 : ℝ) * (m : ℝ) * bumpL2NormSq φ ≤ B := by
    have hterm_lo : (1 / 4 : ℝ) * ∑ i : Fin n, s i ^ 2 ≤ ∑ i : Fin n, s i ^ 2 * (1 - s i) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hs_half := (speckle_s_coord_bounds hφ hδ hsmall ω i (σ := σ)).2.2.1
      have hsq : 1 / 4 ≤ (1 - s i) ^ 2 := by nlinarith
      calc 1 / 4 * s i ^ 2 = s i ^ 2 * (1 / 4) := mul_comm _ _
        _ ≤ s i ^ 2 * (1 - s i) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have hB_lo1 : (1 / 2 : ℝ) * ∑ i : Fin n, s i ^ 2 ≤ B := by rw [hB_eq]; linarith
    have hm_nn : (0 : ℝ) ≤ m := by positivity
    calc (1 / 256 : ℝ) * (m : ℝ) * bumpL2NormSq φ
        = (1 / 2 : ℝ) * ((1 / 8 : ℝ) * (1 / 16 : ℝ) * (m : ℝ) * bumpL2NormSq φ) := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 8 : ℝ) * C_l * (m : ℝ) * bumpL2NormSq φ) := by gcongr
      _ ≤ (1 / 2 : ℝ) * ∑ i : Fin n, s i ^ 2 := mul_le_mul_of_nonneg_left hsum_s2_lo (by norm_num)
      _ ≤ B := hB_lo1
  have hB_pos : 0 < B :=
    (by positivity : (0 : ℝ) < (1 / 256 : ℝ) * (m : ℝ) * bumpL2NormSq φ).trans_le hB_lo
  have hB_hi : B ≤ 10 * C_l * (m : ℝ) * bumpL2NormSq φ := by
    have hterm_hi : ∑ i : Fin n, s i ^ 2 * (1 - s i) ^ 2 ≤ ∑ i : Fin n, s i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨hs0, _, hs_half, _, _, _⟩ := speckle_s_coord_bounds hφ hδ hsmall ω i (σ := σ)
        have hsq : (1 - s i) ^ 2 ≤ 1 := by nlinarith
        exact mul_le_of_le_one_right (sq_nonneg _) hsq
    rw [hB_eq]; linarith
  let κ := 28 * δ ^ β * bumpSup φ
  have hκ : ∀ i : Fin n, ∫ y, |X i y| ^ 3 ∂P ≤ κ * ∫ y, X i y ^ 2 ∂P := fun i ↦ by
    obtain ⟨hs0, hs_d, hs_half, _, _, _⟩ := speckle_s_coord_bounds hφ hδ hsmall ω i (σ := σ)
    have h1s0 : 0 ≤ 1 - s i := by linarith
    have hcomp : (fun y ↦ |X i y| ^ 3) =
        fun y ↦ (s i ^ 3 * (1 - s i) ^ 3) * (((fun z : ℝ ↦ |z ^ 2 - 1| ^ 3) ∘ Z i) y) :=
      funext fun y ↦ by
        dsimp only [Function.comp_def]
        rw [hcomp_mul i y, abs_mul, abs_of_nonneg hs0, abs_of_nonneg h1s0, mul_pow]
    rw [hcomp, integral_const_mul, (hZ i).integral_comp (by fun_prop), hvar_i i]
    have h2_nn : 0 ≤ 2 * (s i ^ 2 * (1 - s i) ^ 2) := by positivity
    calc s i ^ 3 * (1 - s i) ^ 3 * ∫ z : ℝ, |z ^ 2 - 1| ^ 3 ∂gaussianReal 0 1
        ≤ s i ^ 3 * (1 - s i) ^ 3 * 28 :=
          mul_le_mul_of_nonneg_left integrable_and_integral_abs_sq_sub_one_cube_gaussianReal.2
            (mul_nonneg (pow_nonneg hs0 3) (pow_nonneg h1s0 3))
      _ = (14 * (s i * (1 - s i))) * (2 * (s i ^ 2 * (1 - s i) ^ 2)) := by ring
      _ ≤ κ * (2 * (s i ^ 2 * (1 - s i) ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ h2_nn
          have h1 : s i * (1 - s i) ≤ 2 * δ ^ β * bumpSup φ :=
            (mul_le_of_le_one_right hs0 (by linarith)).trans hs_d
          dsimp [κ]; linarith
      _ = κ * (2 * s i ^ 2 * (1 - s i) ^ 2) := by ring
  set x_l := (m : ℝ) * (9 * C_l * bumpL2NormSq φ - lam_l / 6) / Real.sqrt B
  have hx_le : x_l ≤ -2 := berryEsseen_threshold_le_neg_two hm_ge
    (lt_of_lt_of_le (by norm_num) hC_lo) hC_hi hI2_pos hI2_lt hB_pos hB_hi
  have hbe := berryEsseen_non_iid_kappa_fin hX_meas hind_X hint3 hmean hB_pos hκ x_l
  have hbe_err : 27 * κ / Real.sqrt B ≤ 1 / 12 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hpos_den : 0 < Real.sqrt ((1 / 256 : ℝ) * (m : ℝ) * bumpL2NormSq φ) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hm_pos) hI2_pos)
    have hnum_nn : 0 ≤ 27 * κ :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num)
        (Real.rpow_nonneg hδ.le _)) (bumpSup_pos hφ).le)
    exact (div_le_div_of_nonneg_left hnum_nn hpos_den (Real.sqrt_le_sqrt hB_lo)).trans hC_BE
  have hcdf_le := cdf_gaussianReal_zero_one_le_quarter hx_le
  have hle_prob : P.real {y : Fin n → ℝ | (∑ i : Fin n, X i y) / Real.sqrt B ≤ x_l} ≤ 1 / 3 := by
    have habs := (abs_le.mp hbe).2; linarith
  have hcompl_eq : {y : Fin n → ℝ | x_l < (∑ i : Fin n, X i y) / Real.sqrt B} =
      ({y : Fin n → ℝ | (∑ i : Fin n, X i y) / Real.sqrt B ≤ x_l})ᶜ := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  have hmeas_le : MeasurableSet {y : Fin n → ℝ | (∑ i : Fin n, X i y) / Real.sqrt B ≤ x_l} :=
    measurableSet_le (Measurable.div_const (Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul ((((measurable_pi_apply i).pow_const 2).div_const _ |>.sub_const
        1).add_const _)) _) measurable_const
  have hgt_prob :
      (2 / 3 : ℝ) ≤ P.real {y : Fin n → ℝ | x_l < (∑ i : Fin n, X i y) / Real.sqrt B} := by
    rw [hcompl_eq, measureReal_compl hmeas_le, probReal_univ]; linarith
  refine hgt_prob.trans_eq ?_
  congr 1; ext y
  simp only [Set.mem_ofPred_eq, x_l, div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hB_pos), X]

private def likelihoodRatioThresholdC (h_low β : ℝ) (φ : ℝ → ℝ) : ℝ :=
  let I2 := bumpL2NormSq φ
  let I3 := ∫ u : ℝ, φ u ^ 3
  let I4 := ∫ u : ℝ, φ u ^ 4
  let C_BE := 27 * 28 * 16 * Real.sqrt 2 * bumpSup φ / Real.sqrt I2
  min (1 / 161 : ℝ)
    (min ((min (1 - h_low) (1 / 4) / bumpSup φ) ^ (1 / β))
      (min ((I2 / (32 * (I3 + 1))) ^ (1 / β))
        (min ((I2 / (64 * Real.sqrt (I4 + 1))) ^ (1 / β))
          ((1 / (12 * C_BE)) ^ (1 / (β + 1 / 2))))))

private def likelihoodRatioMinN (β : ℝ) (φ : ℝ → ℝ) (c_star : ℝ) : ℕ :=
  let I2 := bumpL2NormSq φ
  let A2 := (2 * bumpSup φ * bumpDerivSup φ) * 3 / (I2 / 16)
  let A3 := (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * 3
  let A4 := (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * 3
  let A0 := max 1 (max A2 (max A3 A4))
  max (Nat.ceil (A0 ^ ((2 * β + 1) / (2 * β))) + 1)
    (Nat.ceil (c_star ^ (-(2 * β + 1))) + 1)

private lemma likelihoodRatioThresholdC_pos {h_low β L' : ℝ} {φ : ℝ → ℝ}
    (hh1 : h_low < 1) (hφ : IsBasicFunction β L' φ) :
    0 < likelihoodRatioThresholdC h_low β φ := by
  have hI2 := bumpL2NormSq_pos hφ; have hsup := bumpSup_pos hφ
  have hI3 : 0 ≤ ∫ u : ℝ, φ u ^ 3 :=
    integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 3
  have hI4 : 0 ≤ ∫ u : ℝ, φ u ^ 4 :=
    integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 4
  have h1h : 0 < min (1 - h_low) (1 / 4) := lt_min (sub_pos.mpr hh1) (by norm_num)
  dsimp [likelihoodRatioThresholdC]; positivity

private lemma likelihoodRatioThresholdC_bounds {h_low β L' δ : ℝ} {φ : ℝ → ℝ}
    (hh1 : h_low < 1) (hβ : 0 < β) (hφ : IsBasicFunction β L' φ)
    (hδ0 : 0 < δ) (hδ : δ ≤ likelihoodRatioThresholdC h_low β φ) :
    δ ≤ 1 / 161 ∧ δ ^ β * bumpSup φ ≤ min (1 - h_low) (1 / 4) ∧
      8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1) ≤ bumpL2NormSq φ / 4 ∧
      16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) ≤ bumpL2NormSq φ / 4 ∧
      27 * (28 * δ ^ β * bumpSup φ) /
        Real.sqrt ((1 / 256 : ℝ) * (1 / (2 * δ)) * bumpL2NormSq φ) ≤ 1 / 12 := by
  have hI2 := bumpL2NormSq_pos hφ; have hsup := bumpSup_pos hφ
  have hI3 : 0 ≤ ∫ u : ℝ, φ u ^ 3 :=
    integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 3
  have hI4 : 0 ≤ ∫ u : ℝ, φ u ^ 4 :=
    integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 4
  have h1h : 0 < min (1 - h_low) (1 / 4) := lt_min (sub_pos.mpr hh1) (by norm_num)
  dsimp [likelihoodRatioThresholdC] at hδ
  have hrpow_b : ∀ {A : ℝ}, 0 ≤ A → δ ≤ A ^ (1 / β) → δ ^ β ≤ A := fun hA h ↦
    (Real.rpow_le_rpow hδ0.le h hβ.le).trans_eq
      (by rw [← Real.rpow_mul hA, one_div_mul_cancel hβ.ne', Real.rpow_one])
  refine ⟨hδ.trans (min_le_left _ _), ?_, ?_, ?_, ?_⟩
  · have hp := hrpow_b (div_nonneg h1h.le hsup.le) (hδ.trans ((min_le_right _ _).trans
      (min_le_left _ _)))
    calc δ ^ β * bumpSup φ ≤ (min (1 - h_low) (1 / 4) / bumpSup φ) * bumpSup φ :=
          mul_le_mul_of_nonneg_right hp hsup.le
      _ = min (1 - h_low) (1 / 4) := div_mul_cancel₀ _ hsup.ne'
  · have hI3_pos : 0 < (∫ u : ℝ, φ u ^ 3) + 1 := by linarith
    have hp := hrpow_b (div_nonneg hI2.le (by positivity))
      (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    calc 8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1)
        ≤ 8 * (bumpL2NormSq φ / (32 * ((∫ u : ℝ, φ u ^ 3) + 1))) *
            ((∫ u : ℝ, φ u ^ 3) + 1) := by gcongr
      _ = bumpL2NormSq φ / 4 := by field_simp [hI3_pos.ne']; ring
  · have hI4_pos : 0 < Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hp := hrpow_b (div_nonneg hI2.le (by positivity))
      (hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))))
    calc 16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1)
        ≤ 16 * (bumpL2NormSq φ / (64 * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1))) *
            Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := by gcongr
      _ = bumpL2NormSq φ / 4 := by field_simp [hI4_pos.ne']; ring
  · set C_BE := 27 * 28 * 16 * Real.sqrt 2 * bumpSup φ / Real.sqrt (bumpL2NormSq φ)
    have hCBE_pos : 0 < C_BE := by positivity
    have hbp : 0 < β + 1 / 2 := by positivity
    have h5 := hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    have h5p : δ ^ (β + 1 / 2) ≤ 1 / (12 * C_BE) :=
      (Real.rpow_le_rpow hδ0.le h5 hbp.le).trans_eq
        (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hbp.ne', Real.rpow_one])
    have hlhs_eq : 27 * (28 * δ ^ β * bumpSup φ) /
        Real.sqrt ((1 / 256 : ℝ) * (1 / (2 * δ)) * bumpL2NormSq φ) = C_BE * δ ^ (β + 1 / 2) := by
      have hrt : Real.sqrt ((1 / 256 : ℝ) * (1 / (2 * δ)) * bumpL2NormSq φ) =
          Real.sqrt (bumpL2NormSq φ) / (16 * Real.sqrt 2 * Real.sqrt δ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_div zero_le_one, Real.sqrt_one, show (256 : ℝ) = 16 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one,
          Real.sqrt_mul zero_le_two]
        field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr hδ0).ne']
      rw [hrt, Real.rpow_add hδ0, Real.sqrt_eq_rpow]; dsimp [C_BE]
      rw [← Real.sqrt_eq_rpow (bumpL2NormSq φ), ← Real.sqrt_eq_rpow δ]
      field_simp [(Real.sqrt_pos.mpr hI2).ne', (Real.sqrt_pos.mpr two_pos).ne',
        (Real.sqrt_pos.mpr hδ0).ne']
    rw [hlhs_eq]; calc C_BE * δ ^ (β + 1 / 2) ≤ C_BE * (1 / (12 * C_BE)) :=
          mul_le_mul_of_nonneg_left h5p hCBE_pos.le
      _ = 1 / 12 := by field_simp [hCBE_pos.ne']

private lemma likelihoodRatioMinN_props {β L' : ℝ} {φ : ℝ → ℝ}
    (hβ : 0 < β) (hφ : IsBasicFunction β L' φ) {c_star : ℝ} (hc : 0 < c_star) :
    let N0 := likelihoodRatioMinN β φ c_star
    1 ≤ N0 ∧ 1 ≤ c_star ^ (2 * β + 1) * (N0 : ℝ) ∧
      ∀ {n : ℕ}, N0 ≤ n → ∀ σ : ℝ,
        (2 * bumpSup φ * bumpDerivSup φ) * (3 / ((n : ℝ) * speckleDeltaL2 n σ β)) ≤
          bumpL2NormSq φ / 16 ∧
        (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * (3 / ((n : ℝ) * speckleDeltaL2 n σ β)) ≤ 1 ∧
        (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * (3 / ((n : ℝ) * speckleDeltaL2 n σ β)) ≤ 1 := by
  intro N0
  have hI2 := bumpL2NormSq_pos hφ; have hsup := bumpSup_pos hφ
  have hd_nn := (bumpDerivSup_pos hφ).le
  set A2 := (2 * bumpSup φ * bumpDerivSup φ) * 3 / (bumpL2NormSq φ / 16)
  set A3 := (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * 3
  set A4 := (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * 3
  set A0 := max 1 (max A2 (max A3 A4))
  have hA0_one : 1 ≤ A0 := le_max_left _ _
  have hN0_one : 1 ≤ N0 := (Nat.le_add_left 1 _).trans (le_max_left _ _)
  have hN0_c : 1 ≤ c_star ^ (2 * β + 1) * (N0 : ℝ) := by
    have hceil : c_star ^ (-(2 * β + 1)) ≤ (N0 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans (le_max_right _ _))
    have hmul := mul_le_mul_of_nonneg_left hceil (Real.rpow_pos_of_pos hc (2 * β + 1)).le
    rwa [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero] at hmul
  refine ⟨hN0_one, hN0_c, fun {n} hn σ ↦ ?_⟩
  have hn1 : 1 ≤ n := hN0_one.trans hn
  have hceilA : A0 ^ ((2 * β + 1) / (2 * β)) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast ((Nat.le_succ _).trans (le_max_left _ _)).trans hn)
  have hnd_ge : A0 ≤ (n : ℝ) * speckleDeltaL2 n σ β := by
    have hrp := Real.rpow_le_rpow (by positivity) hceilA (by positivity : 0 ≤ 2 * β / (2 * β + 1))
    rw [← Real.rpow_mul (by positivity),
      show (2 * β + 1) / (2 * β) * (2 * β / (2 * β + 1)) = 1 by
        field_simp [hβ.ne', (by linarith : 2 * β + 1 ≠ 0)], Real.rpow_one] at hrp
    exact hrp.trans (sum_delta_rpow_ge hn1 hβ σ)
  have hnd_pos : 0 < (n : ℝ) * speckleDeltaL2 n σ β :=
    (zero_lt_one.trans_le hA0_one).trans_le hnd_ge
  have hA2 : A2 ≤ (n : ℝ) * speckleDeltaL2 n σ β :=
    (le_max_left _ _).trans ((le_max_right 1 _).trans hnd_ge)
  have hA3 : A3 ≤ (n : ℝ) * speckleDeltaL2 n σ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right 1 _).trans hnd_ge)
  have hA4 : A4 ≤ (n : ℝ) * speckleDeltaL2 n σ β :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right 1 _).trans hnd_ge)
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ hnd_pos]
    calc (2 * bumpSup φ * bumpDerivSup φ) * 3 = (bumpL2NormSq φ / 16) * A2 := by
          dsimp [A2]; field_simp [hI2.ne']
      _ ≤ (bumpL2NormSq φ / 16) * ((n : ℝ) * speckleDeltaL2 n σ β) :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ = (bumpL2NormSq φ / 16) * ((n : ℝ) * speckleDeltaL2 n σ β) := rfl
  · rw [mul_div_assoc', div_le_one hnd_pos]; exact hA3
  · rw [mul_div_assoc', div_le_one hnd_pos]; exact hA4

private lemma speckle_s_sum_r34_bounds {n m : ℕ} {β L' δ σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hn : 1 ≤ n) (hδ_pos : 0 < δ)
    (hmδ : (m : ℝ) * δ ≤ 1) (hm_pos : 0 < (m : ℝ))
    (hdel_hi : (n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2 ≤ 1)
    (hsmall_q : δ ^ β * bumpSup φ ≤ 1 / 4)
    (hδ_3 : 8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1) ≤ bumpL2NormSq φ / 4)
    (hδ_4 : 16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) ≤ bumpL2NormSq φ / 4)
    (hE3 : (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ 1)
    (hE4 : (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ 1)
    (hnδ : 1 ≤ (n : ℝ) * δ) (ω : Fin m → ZMod 2) :
    let ν := hypercubePerturbedFn m β δ φ ω
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    ∑ i : Fin n, s i ^ 3 ≤
        (1 / 4 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ ∧
      2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4) ≤
        (1 / 4 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ := by
  intro ν s
  have hpow3 := sum_hypercube_sub_const_one_pow_bounds hφ (by decide : 1 ≤ 3) hn hδ_pos hmδ hnδ ω
  have hpow4 := sum_hypercube_sub_const_one_pow_bounds hφ (by decide : 1 ≤ 4) hn hδ_pos hmδ hnδ ω
  have hs3 := speckle_s_sum_r_bounds (n := n) (r := 3) hφ hδ_pos hsmall_q ω (σ := σ)
  have hs4 := speckle_s_sum_r_bounds (n := n) (r := 4) hφ hδ_pos hsmall_q ω (σ := σ)
  have hI3_nn : 0 ≤ (∫ u : ℝ, φ u ^ 3) + 1 :=
    add_nonneg (integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 3) zero_le_one
  have hI4_nn : 0 ≤ (∫ u : ℝ, φ u ^ 4) + 1 :=
    add_nonneg (integral_nonneg fun u ↦ pow_nonneg (nonneg_of_isBasicFunction hφ u) 4) zero_le_one
  have h1s_ge : (1 : ℝ) ≤ 1 + σ ^ 2 := by linarith [sq_nonneg σ]
  have h1s_sq : (1 : ℝ) ≤ (1 + σ ^ 2) ^ 2 := by nlinarith [sq_nonneg σ]
  have hm_canc : ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) = (hammingNorm ω : ℝ) :=
    div_mul_cancel₀ _ hm_pos.ne'
  refine ⟨?_, ?_⟩
  · have hpow3' : ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 3 ≤
        (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (3 * β + 1)) * ((∫ u : ℝ, φ u ^ 3) + 1) := by
      have hsub := hpow3.2; rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at hsub
      have hle : (∫ u : ℝ, φ u ^ 3) + 3 * bumpSup φ ^ (3 - 1) * bumpDerivSup φ *
          (3 / ((n : ℝ) * δ)) ≤ (∫ u : ℝ, φ u ^ 3) + 1 := by
        simpa [Nat.reduceSub] using add_le_add_right hE3 (∫ u : ℝ, φ u ^ 3)
      exact hsub.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have hfac3 : (n : ℝ) * δ ^ (3 * β + 1) / (1 + σ ^ 2) ^ 3 ≤ δ ^ β := by
      rw [show 3 * β + 1 = (2 * β + 1) + β by ring, Real.rpow_add hδ_pos]
      calc (n : ℝ) * (δ ^ (2 * β + 1) * δ ^ β) / (1 + σ ^ 2) ^ 3
          = ((n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2) * (δ ^ β / (1 + σ ^ 2)) := by
              rw [div_mul_div_comm, mul_assoc (n : ℝ), ← pow_succ]
        _ ≤ 1 * (δ ^ β / 1) := mul_le_mul hdel_hi (div_le_div_of_nonneg_left
            (Real.rpow_nonneg hδ_pos.le _) zero_lt_one h1s_ge) (by positivity) zero_le_one
        _ = δ ^ β := by rw [div_one, one_mul]
    calc ∑ i : Fin n, s i ^ 3
        ≤ (2 ^ 3 / (1 + σ ^ 2) ^ 3) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 3 := hs3.2
      _ ≤ (8 / (1 + σ ^ 2) ^ 3) * ((hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (3 * β + 1)) *
            ((∫ u : ℝ, φ u ^ 3) + 1)) := by rw [show (2 : ℝ) ^ 3 = 8 by norm_num]; gcongr
      _ = (hammingNorm ω : ℝ) * (8 * ((n : ℝ) * δ ^ (3 * β + 1) / (1 + σ ^ 2) ^ 3) *
            ((∫ u : ℝ, φ u ^ 3) + 1)) := by ring
      _ ≤ (hammingNorm ω : ℝ) * (8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1)) := by gcongr
      _ ≤ (hammingNorm ω : ℝ) * (bumpL2NormSq φ / 4) := by gcongr
      _ = (1 / 4 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ := by
          rw [mul_assoc (1 / 4 : ℝ), hm_canc]; ring
  · have hpow4' : ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 4 ≤
        (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (4 * β + 1)) * ((∫ u : ℝ, φ u ^ 4) + 1) := by
      have hsub := hpow4.2; rw [show ((4 : ℕ) : ℝ) = 4 by norm_num] at hsub
      have hle : (∫ u : ℝ, φ u ^ 4) + 4 * bumpSup φ ^ (4 - 1) * bumpDerivSup φ *
          (3 / ((n : ℝ) * δ)) ≤ (∫ u : ℝ, φ u ^ 4) + 1 := by
        simpa [Nat.reduceSub] using add_le_add_right hE4 (∫ u : ℝ, φ u ^ 4)
      exact hsub.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have hfac4 : (n : ℝ) * δ ^ (4 * β + 1) / (1 + σ ^ 2) ^ 4 ≤ δ ^ (2 * β) := by
      rw [show 4 * β + 1 = (2 * β + 1) + 2 * β by ring, Real.rpow_add hδ_pos]
      calc (n : ℝ) * (δ ^ (2 * β + 1) * δ ^ (2 * β)) / (1 + σ ^ 2) ^ 4
          = ((n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2) *
              (δ ^ (2 * β) / (1 + σ ^ 2) ^ 2) := by
              rw [div_mul_div_comm, mul_assoc (n : ℝ), ← pow_add]
        _ ≤ 1 * (δ ^ (2 * β) / 1) := mul_le_mul hdel_hi (div_le_div_of_nonneg_left
            (Real.rpow_nonneg hδ_pos.le _) zero_lt_one h1s_sq) (by positivity) zero_le_one
        _ = δ ^ (2 * β) := by rw [div_one, one_mul]
    have hsum_s4_hi : ∑ i : Fin n, s i ^ 4 ≤
        16 * (hammingNorm ω : ℝ) * δ ^ (2 * β) * ((∫ u : ℝ, φ u ^ 4) + 1) := by
      calc ∑ i : Fin n, s i ^ 4
          ≤ (2 ^ 4 / (1 + σ ^ 2) ^ 4) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 4 := hs4.2
        _ ≤ (16 / (1 + σ ^ 2) ^ 4) * ((hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (4 * β + 1)) *
              ((∫ u : ℝ, φ u ^ 4) + 1)) := by rw [show (2 : ℝ) ^ 4 = 16 by norm_num]; gcongr
        _ = 16 * (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (4 * β + 1) / (1 + σ ^ 2) ^ 4) *
              ((∫ u : ℝ, φ u ^ 4) + 1) := by ring
        _ ≤ 16 * (hammingNorm ω : ℝ) * δ ^ (2 * β) * ((∫ u : ℝ, φ u ^ 4) + 1) := by gcongr
    have hlog3_le : 2 * Real.sqrt (Real.log 3) ≤ 4 := by
      have hlog3 : Real.log 3 < 2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr
        (by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)])
      linarith [(Real.sqrt_lt' (by norm_num)).mpr (by linarith : Real.log 3 < 2 ^ 2)]
    have hrt_clm : Real.sqrt (hammingNorm ω : ℝ) ≤ (hammingNorm ω : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast Nat.le_self_pow (by decide) _⟩
    have hrt_del : Real.sqrt (δ ^ (2 * β)) = δ ^ β := by
      rw [show 2 * β = β + β by ring, Real.rpow_add hδ_pos,
        Real.sqrt_mul_self (Real.rpow_nonneg hδ_pos.le _)]
    have hrt_s4 : Real.sqrt (∑ i : Fin n, s i ^ 4) ≤
        4 * (hammingNorm ω : ℝ) * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := by
      calc Real.sqrt (∑ i : Fin n, s i ^ 4)
          ≤ Real.sqrt (16 * (hammingNorm ω : ℝ) * δ ^ (2 * β) * ((∫ u : ℝ, φ u ^ 4) + 1)) :=
            Real.sqrt_le_sqrt hsum_s4_hi
        _ = 4 * Real.sqrt (hammingNorm ω : ℝ) * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (by positivity), show (16 : ℝ) = 4 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num), hrt_del]
        _ ≤ 4 * (hammingNorm ω : ℝ) * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) := by gcongr
    calc 2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4)
        ≤ 4 * (4 * (hammingNorm ω : ℝ) * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1)) :=
          mul_le_mul hlog3_le hrt_s4 (Real.sqrt_nonneg _) (by norm_num)
      _ = (hammingNorm ω : ℝ) * (16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1)) := by ring
      _ ≤ (hammingNorm ω : ℝ) * (bumpL2NormSq φ / 4) := by gcongr
      _ = (1 / 4 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ := by
          rw [mul_assoc (1 / 4 : ℝ), hm_canc]; ring

private lemma speckle_s_sum_all_bounds {n m : ℕ} {β L' δ σ : ℝ} {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β L' φ) (hn : 1 ≤ n) (hδ_pos : 0 < δ)
    (hmδ : (m : ℝ) * δ ≤ 1) (hm_ge : 160 ≤ m)
    (hdel_rpow : (n : ℝ) * δ ^ (2 * β + 1) = max 1 (σ ^ 4))
    (hsmall_q : δ ^ β * bumpSup φ ≤ 1 / 4)
    (hδ_3 : 8 * δ ^ β * ((∫ u : ℝ, φ u ^ 3) + 1) ≤ bumpL2NormSq φ / 4)
    (hδ_4 : 16 * δ ^ β * Real.sqrt ((∫ u : ℝ, φ u ^ 4) + 1) ≤ bumpL2NormSq φ / 4)
    (hE2 : (2 * bumpSup φ * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ bumpL2NormSq φ / 16)
    (hE3 : (3 * bumpSup φ ^ 2 * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ 1)
    (hE4 : (4 * bumpSup φ ^ 3 * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤ 1)
    (hnδ : 1 ≤ (n : ℝ) * δ) (ω : Fin m → ZMod 2)
    (hCl_lo : (1 / 16 : ℝ) ≤ (hammingNorm ω : ℝ) / (m : ℝ)) :
    let ν := hypercubePerturbedFn m β δ φ ω
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    (1 / 8 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ ≤
      ∑ i : Fin n, s i ^ 2 ∧
      ∑ i : Fin n, s i ^ 2 ≤ 5 * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ ∧
      2 * ∑ i : Fin n, s i ^ 2 + ∑ i : Fin n, s i ^ 3 +
        2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4) ≤
          9 * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ := by
  intro ν s
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hI2_eq : ∫ u : ℝ, φ u ^ 2 = bumpL2NormSq φ := (bumpL2NormSq_def φ).symm
  have hI2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  have hClm_ge : 1 ≤ (hammingNorm ω : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hCl_lo hm_pos.le
    rw [div_mul_cancel₀ _ hm_pos.ne'] at h1
    have h160 : (160 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    linarith
  have hdel_lo : 1 / 4 ≤ (n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2 :=
    hdel_rpow ▸ div_max_one_pow_four_ge_quarter σ
  have hdel_hi : (n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2 ≤ 1 :=
    hdel_rpow ▸ div_max_one_pow_four_le_one σ
  have hpow2 := sum_hypercube_sub_const_one_pow_bounds hφ one_le_two hn hδ_pos hmδ hnδ ω
  have hs2 := speckle_s_sum_r_bounds (n := n) (r := 2) hφ hδ_pos hsmall_q ω (σ := σ)
  have hm_canc : ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) = (hammingNorm ω : ℝ) :=
    div_mul_cancel₀ _ hm_pos.ne'
  have hsum_s2_lo : (1 / 8 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ ≤
      ∑ i : Fin n, s i ^ 2 := by
    have hpow2' : (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (2 * β + 1)) *
        ((15 / 16 : ℝ) * bumpL2NormSq φ) ≤ ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 2 := by
      have hsub := hpow2.1
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hI2_eq, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
        at hsub
      exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hsub
    calc (1 / 8 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ
        = (hammingNorm ω : ℝ) * (1 / 8 * bumpL2NormSq φ) := by
            rw [mul_assoc (1 / 8 : ℝ), hm_canc]; ring
      _ ≤ (hammingNorm ω : ℝ) * ((1 / 4 : ℝ) * ((15 / 16 : ℝ) * bumpL2NormSq φ)) :=
            mul_le_mul_of_nonneg_left (by linarith [hI2_pos]) (Nat.cast_nonneg _)
      _ ≤ (hammingNorm ω : ℝ) * (((n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2) *
            ((15 / 16 : ℝ) * bumpL2NormSq φ)) := by gcongr
      _ = (1 / (1 + σ ^ 2) ^ 2) * ((hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (2 * β + 1)) *
            ((15 / 16 : ℝ) * bumpL2NormSq φ)) := by ring
      _ ≤ (1 / (1 + σ ^ 2) ^ 2) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow2' (by positivity)
      _ ≤ ∑ i : Fin n, s i ^ 2 := hs2.1
  have hsum_s2_hi : ∑ i : Fin n, s i ^ 2 ≤
      (17 / 4 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ := by
    have hpow2' : ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 2 ≤
        (hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (2 * β + 1)) *
          ((17 / 16 : ℝ) * bumpL2NormSq φ) := by
      have hsub := hpow2.2; rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, hI2_eq] at hsub
      refine hsub.trans ?_
      have hle : bumpL2NormSq φ +
          (2 * bumpSup φ ^ (2 - 1) * bumpDerivSup φ) * (3 / ((n : ℝ) * δ)) ≤
          (17 / 16 : ℝ) * bumpL2NormSq φ := by rw [pow_one]; linarith
      gcongr
    calc ∑ i : Fin n, s i ^ 2
        ≤ (2 ^ 2 / (1 + σ ^ 2) ^ 2) * ∑ i : Fin n, (1 - ν (gridPoint n i)) ^ 2 := hs2.2
      _ ≤ (4 / (1 + σ ^ 2) ^ 2) * ((hammingNorm ω : ℝ) * ((n : ℝ) * δ ^ (2 * β + 1)) *
            ((17 / 16 : ℝ) * bumpL2NormSq φ)) := by rw [show (2 : ℝ) ^ 2 = 4 by norm_num]; gcongr
      _ = 4 * (hammingNorm ω : ℝ) * (((n : ℝ) * δ ^ (2 * β + 1) / (1 + σ ^ 2) ^ 2) *
            ((17 / 16 : ℝ) * bumpL2NormSq φ)) := by ring
      _ ≤ 4 * (hammingNorm ω : ℝ) * (1 * ((17 / 16 : ℝ) * bumpL2NormSq φ)) := by gcongr
      _ = (17 / 4 : ℝ) * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ := by
            rw [mul_assoc (17 / 4 : ℝ), hm_canc]; ring
  have hsum_s2_5 : ∑ i : Fin n, s i ^ 2 ≤
      5 * ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ := by
    have : 0 ≤ ((hammingNorm ω : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ := by positivity
    linarith
  obtain ⟨hsum_s3_hi, hsum_s4_term⟩ := speckle_s_sum_r34_bounds hφ hn hδ_pos hmδ hm_pos
    hdel_hi hsmall_q hδ_3 hδ_4 hE3 hE4 hnδ ω
  exact ⟨hsum_s2_lo, hsum_s2_5, by linarith⟩

private lemma speckle_likelihoodRatio_event_subset {n m M : ℕ} {h_low β L δ σ : ℝ} {φ : ℝ → ℝ}
    (hh0 : 0 < h_low) (hn1 : 1 ≤ n) (hδ_pos : 0 < δ)
    (hsmall_q : δ ^ β * bumpSup φ ≤ 1 / 4) (hφ : IsBasicFunction β (L / 2) φ)
    (ω_l : Fin m → ZMod 2)
    (hν_mem : hypercubePerturbedFn m β δ φ ω_l ∈ boundedHolderClass h_low β L)
    (hMcard : (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (M : ℝ))
    (h9_bound :
      let s : Fin n → ℝ := fun i ↦ (1 - hypercubePerturbedFn m β δ φ ω_l (gridPoint n i) ^ 2) /
        (σ ^ 2 + 1)
      2 * ∑ i : Fin n, s i ^ 2 + ∑ i : Fin n, s i ^ 3 +
        2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4) ≤
          9 * ((hammingNorm ω_l : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ)
    (lam_l : ℝ) (hlam_nn : 0 ≤ lam_l) :
    let ν := hypercubePerturbedFn m β δ φ ω_l
    let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
    let Z : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ y i / √(speckleVariance n σ ν i : ℝ)
    let a : Fin n → ℝ := fun i ↦ s i ^ 2 * (1 - s i)
    {y : Fin n → ℝ |
        (m : ℝ) * (9 * ((hammingNorm ω_l : ℝ) / (m : ℝ)) * bumpL2NormSq φ - lam_l / 6) <
          ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)} ∩
      ({y : Fin n → ℝ | (∑ i : Fin n, a i * Z i y ^ 2) - ∑ i : Fin n, a i <
        -2 * Real.sqrt (∑ i : Fin n, a i ^ 2) * Real.sqrt (Real.log 3)})ᶜ ⊆
      {y : Fin n → ℝ | -(2 * lam_l * Real.log (M : ℝ)) <
        (∑ i : Fin n, y i ^ 2 / (1 + σ ^ 2) *
            ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1)) +
          ∑ i : Fin n, Real.log ((σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1))} := by
  intro ν s Z a y ⟨hy_clt, hy_nbad⟩
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy_clt hy_nbad ⊢
  have hlogM : (lam_l / 6) * (m : ℝ) ≤ 2 * lam_l * Real.log (M : ℝ) := by
    have hlog_le : ((m : ℝ) / 8) * Real.log 2 ≤ Real.log (M : ℝ) := by
      have hl := Real.log_le_log (Real.rpow_pos_of_pos two_pos _) hMcard
      rwa [Real.log_rpow two_pos] at hl
    have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogM_lo : (m : ℝ) / 12 ≤ Real.log (M : ℝ) := by nlinarith
    nlinarith
  have ha_sq_le : ∑ i : Fin n, a i ^ 2 ≤ ∑ i : Fin n, s i ^ 4 := Finset.sum_le_sum fun i _ ↦ by
    obtain ⟨_, _, hs_half, _, _, _⟩ := speckle_s_coord_bounds hφ hδ_pos hsmall_q ω_l i (σ := σ)
    have h1s_sq : (1 - s i) ^ 2 ≤ 1 := by nlinarith
    calc a i ^ 2 = s i ^ 4 * (1 - s i) ^ 2 := by dsimp [a]; ring
      _ ≤ s i ^ 4 := mul_le_of_le_one_right (by positivity) h1s_sq
  have hbad_ge : -(2 * Real.sqrt (Real.log 3) * Real.sqrt (∑ i : Fin n, s i ^ 4)) ≤
      (∑ i : Fin n, a i * Z i y ^ 2) - ∑ i : Fin n, a i := by
    have hrt := Real.sqrt_le_sqrt ha_sq_le; nlinarith [Real.sqrt_nonneg (Real.log 3)]
  have hquad_eq : ∑ i : Fin n, s i ^ 2 * (y i ^ 2 / (1 + σ ^ 2) - 2) =
      ((∑ i : Fin n, a i * Z i y ^ 2) - ∑ i : Fin n, a i) -
        (∑ i : Fin n, s i ^ 2 + ∑ i : Fin n, s i ^ 3) := by
    have hterm : ∀ i : Fin n, a i * Z i y ^ 2 = s i ^ 2 * (y i ^ 2 / (1 + σ ^ 2)) := fun i ↦ by
      have hv_pos : 0 < (speckleVariance n σ ν i : ℝ) :=
        NNReal.coe_pos.mpr (speckleVariance_pos_of_mem hn1 σ hh0 hν_mem i)
      have h1s : 1 - s i = (σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1) :=
        (speckle_s_coord_bounds hφ hδ_pos hsmall_q ω_l i (σ := σ)).2.2.2.2.2
      have hvar : (speckleVariance n σ ν i : ℝ) = (1 + σ ^ 2) * (1 - s i) := by
        rw [coe_speckleVariance, h1s]; field_simp [(by positivity : σ ^ 2 + 1 ≠ 0)]; ring
      have hdiv : Z i y ^ 2 = y i ^ 2 / (speckleVariance n σ ν i : ℝ) := by
        dsimp [Z]; rw [div_pow]; congr 1; exact Real.sq_sqrt hv_pos.le
      have h1s_pos : 0 < 1 - s i := by
        linarith [(speckle_s_coord_bounds hφ hδ_pos hsmall_q ω_l i (σ := σ)).2.2.1]
      dsimp [a]; rw [hdiv, hvar]; field_simp [(by positivity : 1 + σ ^ 2 ≠ 0), h1s_pos.ne']
    have hsub_sum : ∑ i : Fin n, s i ^ 2 * (y i ^ 2 / (1 + σ ^ 2) - 2) =
        ∑ i : Fin n, a i * Z i y ^ 2 - 2 * ∑ i : Fin n, s i ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hterm i]; ring
    have ha_sum : ∑ i : Fin n, a i = ∑ i : Fin n, s i ^ 2 - ∑ i : Fin n, s i ^ 3 := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [a]; ring
    linarith
  have hsum_ge : ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1) +
        ∑ i : Fin n, s i ^ 2 * (y i ^ 2 / (1 + σ ^ 2) - 2) ≤
      (∑ i : Fin n, y i ^ 2 / (1 + σ ^ 2) *
          ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1)) +
        ∑ i : Fin n, Real.log ((σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hs0, _, hs_half, _, _, h1s⟩ :=
      speckle_s_coord_bounds hφ hδ_pos hsmall_q ω_l i (σ := σ)
    have hinv_eq : (σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) = 1 / (1 - s i) := by
      rw [h1s, one_div_div]
    rw [hinv_eq, ← h1s]
    linarith [inv_one_sub_sub_one_ge hs0 (by linarith), neg_sub_two_sq_le_log_one_sub hs_half,
      mul_le_mul_of_nonneg_left (inv_one_sub_sub_one_ge hs0 (by linarith))
        (by positivity : 0 ≤ y i ^ 2 / (1 + σ ^ 2))]
  have hlin_eq : ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1) =
      (∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)) - ∑ i : Fin n, s i ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hmul9 : (m : ℝ) * (9 * ((hammingNorm ω_l : ℝ) / (m : ℝ)) * bumpL2NormSq φ - lam_l / 6) =
      9 * ((hammingNorm ω_l : ℝ) / (m : ℝ)) * (m : ℝ) * bumpL2NormSq φ -
        (lam_l / 6) * (m : ℝ) := by ring
  linarith

/-- **Likelihood ratio lower-tail bound**: for `0 < h_low < 1`,
`0 < β`, and any basic bump function `φ` for `Σ(β, L / 2)` with `‖φ‖_{L^2}^2 < 1 / 144`, there
exist `c_* > 0`, `N_0 ≥ 1` (with `1 ≤ c_* ^ (2 * β + 1) * N_0`), and `λ < 1` such that for all
`n ≥ N_0`, all `σ : ℝ` with `δ_n ≤ c_*`, and every binary Gilbert–Varshamov family `ω`, the
hypercube hypotheses belong to `boundedHolderClass h_low β L` and
`(speckleSampleMeasure n σ ν_l).real {y | ENNReal.ofReal (M ^ (-λ_l)) < Λ(ν_0, ν_l)(y)} > 1 / 6`.
-/
theorem likelihoodRatio_speckle_l2_prob_gt {h_low β L : ℝ} (hh0 : 0 < h_low) (hh1 : h_low < 1)
    (hβ : 0 < β) {φ : ℝ → ℝ} (hφ : IsBasicFunction β (L / 2) φ)
    (hφ_l2 : bumpL2NormSq φ < 1 / 144) :
    ∃ c_star > 0, ∃ N_0 : ℕ, 1 ≤ N_0 ∧ 1 ≤ c_star ^ (2 * β + 1) * (N_0 : ℝ) ∧
      ∃ lam < (1 : ℝ), ∀ n : ℕ, N_0 ≤ n → ∀ σ : ℝ,
        speckleDeltaL2 n σ β ≤ c_star →
        8 ≤ Nat.floor (speckleDeltaL2 n σ β)⁻¹ ∧
        (Nat.floor (speckleDeltaL2 n σ β)⁻¹ : ℝ) * speckleDeltaL2 n σ β ≤ 1 ∧
        ∀ {M : ℕ} (ω : Fin (M + 1) → (Fin (Nat.floor (speckleDeltaL2 n σ β)⁻¹) → ZMod 2)),
          2 ≤ M → (2 : ℝ) ^ ((Nat.floor (speckleDeltaL2 n σ β)⁻¹ : ℝ) / 8) ≤ (M : ℝ) →
          ω 0 = 0 →
          (∀ j : Fin (M + 1), j ≠ 0 →
            (Nat.floor (speckleDeltaL2 n σ β)⁻¹ : ℝ) / 16 ≤ (hammingNorm (ω j) : ℝ)) →
          (∀ j : Fin (M + 1),
            hypercubePerturbedFn (Nat.floor (speckleDeltaL2 n σ β)⁻¹) β
              (speckleDeltaL2 n σ β) φ (ω j) ∈ boundedHolderClass h_low β L) ∧
          ∃ lamj : Fin M → ℝ, (∀ j : Fin M, lamj j < lam) ∧
            ∀ j : Fin M, (1 / 6 : ℝ) <
              (speckleSampleMeasure n σ
                (hypercubePerturbedFn (Nat.floor (speckleDeltaL2 n σ β)⁻¹) β
                  (speckleDeltaL2 n σ β) φ (ω j.succ))).real
                {y | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) <
                  (speckleSampleMeasure n σ
                    (hypercubePerturbedFn (Nat.floor (speckleDeltaL2 n σ β)⁻¹) β
                      (speckleDeltaL2 n σ β) φ (ω 0))).rnDeriv
                    (speckleSampleMeasure n σ
                      (hypercubePerturbedFn (Nat.floor (speckleDeltaL2 n σ β)⁻¹) β
                        (speckleDeltaL2 n σ β) φ (ω j.succ))) y} := by
  let c_star := likelihoodRatioThresholdC h_low β φ
  have hc_pos : 0 < c_star := likelihoodRatioThresholdC_pos hh1 hφ
  let N_0 := likelihoodRatioMinN β φ c_star
  obtain ⟨hN0_one, hN0_c, hN0_errs⟩ := likelihoodRatioMinN_props hβ hφ hc_pos
  refine ⟨c_star, hc_pos, N_0, hN0_one, hN0_c, 3 / 4, by norm_num, fun n hn σ hδ_le ↦ ?_⟩
  have hn1 : 1 ≤ n := hN0_one.trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set δ := speckleDeltaL2 n σ β
  have hδ_pos : 0 < δ := speckleDeltaL2_pos hn1 σ β
  set m := Nat.floor δ⁻¹
  obtain ⟨hδ_161, hδ_sup, hδ_3, hδ_4, hδ_BE⟩ :=
    likelihoodRatioThresholdC_bounds hh1 hβ hφ hδ_pos hδ_le
  have hm_161 : 161 ≤ m := Nat.le_floor
    ((le_inv_comm₀ (by norm_num) hδ_pos).mpr (by linarith : δ ≤ (161 : ℝ)⁻¹))
  have hm_160 : 160 ≤ m := by omega
  have hm8 : 8 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmδ : (m : ℝ) * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (inv_pos.mpr hδ_pos).le) hδ_pos.le).trans_eq
      (inv_mul_cancel₀ hδ_pos.ne')
  have hm_lo : 1 / (2 * δ) ≤ (m : ℝ) := inv_two_mul_le_floor_inv hδ_pos (by linarith)
  have hBE_m : 27 * (28 * δ ^ β * bumpSup φ) /
      Real.sqrt ((1 / 256 : ℝ) * (m : ℝ) * bumpL2NormSq φ) ≤ 1 / 12 := by
    have hI2 : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
    have hsup_nn : 0 ≤ bumpSup φ := (bumpSup_pos hφ).le
    have hden_pos : 0 < Real.sqrt ((1 / 256 : ℝ) * (1 / (2 * δ)) * bumpL2NormSq φ) :=
      Real.sqrt_pos.mpr (by positivity)
    exact (div_le_div_of_nonneg_left (by positivity) hden_pos
      (Real.sqrt_le_sqrt (by gcongr))).trans hδ_BE
  refine ⟨hm8, hmδ, fun {M} ω hM2 hMcard hω0 hnorm ↦ ?_⟩
  have hν_mem : ∀ j : Fin (M + 1),
      hypercubePerturbedFn m β δ φ (ω j) ∈ boundedHolderClass h_low β L := fun j ↦
    hypercubePerturbedFn_mem_boundedHolderClass hφ hβ hδ_pos (hδ_sup.trans (min_le_left _ _)) (ω j)
  let lamj : Fin M → ℝ := fun j ↦ Real.sqrt ((hammingNorm (ω j.succ) : ℝ) / (2 * (m : ℝ)))
  have hlamj : ∀ j : Fin M, lamj j < 3 / 4 := fun j ↦ by
    have hle : (hammingNorm (ω j.succ) : ℝ) ≤ m := by
      exact_mod_cast (hammingNorm_le_card_fintype (x := ω j.succ) :
        hammingNorm (ω j.succ) ≤ Fintype.card (Fin m)).trans_eq (Fintype.card_fin m)
    have hdiv : (hammingNorm (ω j.succ) : ℝ) / (2 * (m : ℝ)) ≤ 1 / 2 :=
      (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
    dsimp [lamj]; rw [Real.sqrt_lt' (by norm_num)]; linarith
  refine ⟨hν_mem, lamj, hlamj, fun j ↦ ?_⟩
  let l : Fin (M + 1) := j.succ
  let ν := hypercubePerturbedFn m β δ φ (ω l)
  let P := speckleSampleMeasure n σ ν
  let s : Fin n → ℝ := fun i ↦ (1 - ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1)
  have hsmall_q : δ ^ β * bumpSup φ ≤ 1 / 4 := hδ_sup.trans (min_le_right _ _)
  have hCl_lo : (1 / 16 : ℝ) ≤ (hammingNorm (ω l) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]; exact (hnorm l (Fin.succ_ne_zero j)).trans_eq' (by ring)
  have hCl_hi : (hammingNorm (ω l) : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]
    exact_mod_cast (hammingNorm_le_card_fintype (x := ω l) :
      hammingNorm (ω l) ≤ Fintype.card (Fin m)).trans_eq (Fintype.card_fin m)
  have hdel_rpow : (n : ℝ) * δ ^ (2 * β + 1) = max 1 (σ ^ 4) := by
    rw [speckleDeltaL2_rpow hn1 hβ σ, mul_div_cancel₀ _ hn_pos.ne']
  obtain ⟨hE2, hE3, hE4⟩ := hN0_errs hn σ
  obtain ⟨hsum_s2_lo, hsum_s2_5, h9_bound⟩ := speckle_s_sum_all_bounds hφ hn1 hδ_pos hmδ
    hm_160 hdel_rpow hsmall_q hδ_3 hδ_4 hE2 hE3 hE4 (one_le_n_mul_delta hn1 hβ σ) (ω l) hCl_lo
  have hbe_tail := berryEsseen_speckle_tail_ge hh0 hn1 hδ_pos hsmall_q hBE_m hφ (ω l)
    (hν_mem l) hsum_s2_lo hsum_s2_5 hm_160 hCl_lo hCl_hi hφ_l2
  obtain ⟨hind_Z, hZ⟩ := speckleSampleMeasure_std_coords hn1 σ hh0 (hν_mem l)
  let Z : Fin n → (Fin n → ℝ) → ℝ := fun i y ↦ y i / √(speckleVariance n σ ν i : ℝ)
  let a : Fin n → ℝ := fun i ↦ s i ^ 2 * (1 - s i)
  have ha_nn : ∀ i ∈ Finset.univ, 0 ≤ a i := fun i _ ↦ by
    obtain ⟨_, _, hs_half, _, _, _⟩ := speckle_s_coord_bounds hφ hδ_pos hsmall_q (ω l) i (σ := σ)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hchi := hind_Z.measureReal_sum_mul_sq_sub_lt_gaussianReal_le hZ a Finset.univ ha_nn
    ((Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)).trans (Real.log_le_log zero_lt_two
      (by norm_num : (2 : ℝ) ≤ 3)))
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), inv_eq_one_div] at hchi
  let E_clt : Set (Fin n → ℝ) := {y : Fin n → ℝ |
    (m : ℝ) * (9 * ((hammingNorm (ω l) : ℝ) / (m : ℝ)) * bumpL2NormSq φ - lamj j / 6) <
      ∑ i : Fin n, s i * (y i ^ 2 / (1 + σ ^ 2) - 1 + s i)}
  let E_bad : Set (Fin n → ℝ) := {y : Fin n → ℝ |
    (∑ i : Fin n, a i * Z i y ^ 2) - ∑ i : Fin n, a i <
      -2 * Real.sqrt (∑ i : Fin n, a i ^ 2) * Real.sqrt (Real.log 3)}
  have hprob_inter : (1 / 3 : ℝ) ≤ P.real (E_clt ∩ E_badᶜ) := by
    have h1 : (2 / 3 : ℝ) ≤ P.real E_clt := by
      have hlam_eq : Real.sqrt (((hammingNorm (ω l) : ℝ) / (m : ℝ)) / 2) = lamj j := by
        dsimp [lamj, l]; congr 1; ring
      simpa only [E_clt, hlam_eq] using hbe_tail
    linarith [measureReal_inter_compl_ge P E_clt E_bad, hchi]
  have hsub_F := speckle_likelihoodRatio_event_subset hh0 hn1 hδ_pos hsmall_q hφ (ω l)
    (hν_mem l) hMcard h9_bound (lamj j) (Real.sqrt_nonneg _)
  let F_exp : Set (Fin n → ℝ) := {y : Fin n → ℝ | -(2 * lamj j * Real.log (M : ℝ)) <
    (∑ i : Fin n, y i ^ 2 / (1 + σ ^ 2) *
        ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1)) +
      ∑ i : Fin n, Real.log ((σ ^ 2 + ν (gridPoint n i) ^ 2) / (σ ^ 2 + 1))}
  have hP_F : (1 / 3 : ℝ) ≤ P.real F_exp := hprob_inter.trans (measureReal_mono hsub_F)
  have hP0_eq : hypercubePerturbedFn m β δ φ (ω 0) = fun _ ↦ 1 := by
    rw [hω0, hypercubePerturbedFn_zero]
  have hae_mem : ∀ᵐ y ∂P, y ∈ F_exp →
      ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) <
        (speckleSampleMeasure n σ (hypercubePerturbedFn m β δ φ (ω 0))).rnDeriv P y := by
    filter_upwards [rnDeriv_speckleSampleMeasure_const_one_ae hn1 σ hh0 (hν_mem l)]
      with y hy hyF
    rw [hP0_eq, hy, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)]
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    simp only [F_exp, Set.mem_ofPred_eq] at hyF
    rw [Real.rpow_def_of_pos hM_pos, Real.exp_lt_exp]
    have hrewrite : (∑ i : Fin n, y i ^ 2 / (2 * (1 + σ ^ 2)) *
          ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1)) =
        (1 / 2 : ℝ) * ∑ i : Fin n, y i ^ 2 / (1 + σ ^ 2) *
          ((σ ^ 2 + 1) / (σ ^ 2 + ν (gridPoint n i) ^ 2) - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show 2 * (1 + σ ^ 2) = (1 + σ ^ 2) * 2 by ring, div_mul_eq_div_div]; ring
    rw [hrewrite, ← mul_add]; linarith
  have hP_rn : P.real F_exp ≤ P.real {y | ENNReal.ofReal ((M : ℝ) ^ (-lamj j)) <
      (speckleSampleMeasure n σ (hypercubePerturbedFn m β δ φ (ω 0))).rnDeriv P y} :=
    ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hae_mem)
  exact lt_of_lt_of_le (by norm_num) (hP_F.trans hP_rn)

end LikelihoodRatio

/-! ### 3. Minimax $L^2$ Lower Bound -/

section MinimaxLowerL2

private lemma speckleMinimaxRiskL2_lower_large_n_small_delta {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β (L / 2) φ) (hφ_l2 : bumpL2NormSq φ < 1 / 144) :
    ∃ c_star > 0, ∃ N_0 : ℕ, 1 ≤ N_0 ∧ 1 ≤ c_star ^ (2 * β + 1) * (N_0 : ℝ) ∧
      ∀ {n : ℕ}, N_0 ≤ n → ∀ {σ : ℝ}, speckleDeltaL2 n σ β ≤ c_star →
        ENNReal.ofReal ((bumpL2NormSq φ / 1536) * speckleDeltaL2 n σ β ^ (2 * β)) ≤
          speckleMinimaxRiskL2 n σ h_low β L := by
  obtain ⟨c_star, hc_pos, N_0, hN0_one, hN0_c, lam, hlam, hLR⟩ :=
    likelihoodRatio_speckle_l2_prob_gt hh0 hh1 hβ hφ hφ_l2
  refine ⟨c_star, hc_pos, N_0, hN0_one, hN0_c, fun {n} hn {σ} hδ_le ↦ ?_⟩
  have hn1 : 1 ≤ n := hN0_one.trans hn; set δ := speckleDeltaL2 n σ β
  have hδ_pos : 0 < δ := speckleDeltaL2_pos hn1 σ β; set m := Nat.floor δ⁻¹
  obtain ⟨hm8, hmδ, hLR_fam⟩ := hLR n hn σ hδ_le
  obtain ⟨M, ω, hM2, hMcard, hω0, hnorm, hdist⟩ := exists_gv_hypercube_family hm8
  obtain ⟨hν_mem, lamj, hlamj, hpStar⟩ := hLR_fam ω hM2 hMcard hω0 hnorm
  have hm_lo : 1 / (2 * δ) ≤ (m : ℝ) := inv_two_mul_le_floor_inv hδ_pos (by
    have h8δ : (8 : ℝ) * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hm8 : (8 : ℝ) ≤ m) hδ_pos.le).trans hmδ
    linarith)
  let ν : Fin (M + 1) → ℝ → ℝ := fun q ↦ hypercubePerturbedFn m β δ φ (ω q)
  let P : Fin (M + 1) → Measure (Fin n → ℝ) := fun q ↦ speckleSampleMeasure n σ (ν q)
  let θ : Fin (M + 1) → EuclideanSpace ℝ (Fin m) := fun q ↦ l2BumpProjection m β δ φ (ν q)
  have hI2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  let s : ℝ := Real.sqrt (bumpL2NormSq φ / 128) * δ ^ β; have hs_nn : 0 ≤ s := by positivity
  have hsep : ∀ j k : Fin (M + 1), j ≠ k → 2 * s ≤ dist (θ j) (θ k) := fun j k hjk ↦ by
    have hsep_sq := dist_sq_l2BumpProjection_hypercube_ge hφ hδ_pos hmδ hω0 hnorm hdist hjk
    have hs2 : (2 * s) ^ 2 ≤ dist (θ j) (θ k) ^ 2 := by
      have hm_fac : δ ^ (2 * β) * bumpL2NormSq φ / 32 ≤
          (m : ℝ) / 16 * δ ^ (2 * β + 1) * bumpL2NormSq φ := by
        have hstep : 1 / (32 : ℝ) * δ ^ (2 * β) ≤ (m : ℝ) / 16 * δ ^ (2 * β + 1) := by
          rw [Real.rpow_add hδ_pos, Real.rpow_one]
          calc 1 / (32 : ℝ) * δ ^ (2 * β)
              = (1 / (2 * δ)) / 16 * (δ ^ (2 * β) * δ) := by field_simp [hδ_pos.ne']; ring
            _ ≤ (m : ℝ) / 16 * (δ ^ (2 * β) * δ) := by gcongr
        nlinarith [hI2_pos]
      have h4s : (2 * s) ^ 2 = δ ^ (2 * β) * bumpL2NormSq φ / 32 := by
        dsimp [s]; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          ← Real.rpow_natCast (δ ^ β) 2, ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat, mul_comm β 2]
        ring
      exact h4s.symm ▸ hm_fac.trans hsep_sq
    exact (Real.le_sqrt_of_sq_le hs2).trans (by simp [dist_nonneg])
  rw [speckleMinimaxRiskL2_def]; refine le_iInf₂ fun νHat hν ↦ ?_
  let θHat : (Fin n → ℝ) → EuclideanSpace ℝ (Fin m) := fun y ↦
    l2BumpProjection m β δ φ (fun x ↦ max 0 (min 1 (νHat y x)))
  have hθHat_meas : Measurable θHat :=
    measurable_l2BumpProjection_clamp m β δ hφ.1.continuous.measurable hν
  have hdist_meas : ∀ q : Fin (M + 1), Measurable fun y ↦ dist (θHat y) (θ q) := fun q ↦
    (continuous_id.dist continuous_const).measurable.comp hθHat_meas
  have hmiss := PaperLib.ProbabilityTheory.tsybakov_likelihoodRatio_det_miss_ge
    (by omega : 1 ≤ M) (P := P) hsep hlam hlamj hpStar θHat hdist_meas
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciSup_of_finite (f := fun q : Fin (M + 1) ↦
    (P q).real {y : Fin n → ℝ | s ≤ dist (θHat y) (θ q)})
  rw [← hj₀] at hmiss
  let A : Set (Fin n → ℝ) := {y : Fin n → ℝ | s ≤ dist (θHat y) (θ j₀)}
  have hA : MeasurableSet A := measurableSet_le measurable_const (hdist_meas j₀)
  have hν_ae : AEStronglyMeasurable (ν j₀) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (hν_mem j₀).1.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_Icc
  have hν_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ν j₀ x ∧ ν j₀ x ≤ 1 := fun x hx ↦
    ⟨hh0.le.trans ((hν_mem j₀).2 x hx).1, ((hν_mem j₀).2 x hx).2⟩
  have hs2_eq : (1 / 12 : ℝ) * s ^ 2 = (bumpL2NormSq φ / 1536) * δ ^ (2 * β) := by
    dsimp [s]; rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (δ ^ β) 2,
      ← Real.rpow_mul hδ_pos.le, Nat.cast_ofNat, mul_comm β 2]; ring
  have hmul : (bumpL2NormSq φ / 1536) * δ ^ (2 * β) ≤ s ^ 2 * (P j₀).real A := by
    have h1 : (1 / 12 : ℝ) ≤ (P j₀).real A := by linarith
    rw [← hs2_eq, mul_comm (s ^ 2) _]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
  refine ((ENNReal.ofReal_le_ofReal hmul).trans ?_).trans
    (le_iSup₂ (f := fun f (_ : f ∈ boundedHolderClass h_low β L) ↦
      l2RiskOnUnit (speckleSampleMeasure n σ f) νHat f) (ν j₀) (hν_mem j₀))
  rw [ENNReal.ofReal_mul (sq_nonneg s), ofReal_measureReal (measure_ne_top (P j₀) A),
    ← lintegral_indicator_const hA, l2RiskOnUnit_def]
  exact lintegral_mono fun y ↦ by
    by_cases hy : y ∈ A
    · simp only [Set.indicator_of_mem hy]
      exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs_nn hy 2)).trans
        (dist_sq_l2BumpProjection_clamp_le hφ hδ_pos hmδ hν hν_ae hν_bd y)
    · simp only [Set.indicator_of_notMem hy, zero_le]

private lemma speckleMinimaxRiskL2_lower_large_n {h_low β L : ℝ}
    (hh0 : 0 < h_low) (hh1 : h_low < 1) (hβ : 0 < β) {φ : ℝ → ℝ}
    (hφ : IsBasicFunction β (L / 2) φ) (hφ_l2 : bumpL2NormSq φ < 1 / 144) :
    ∃ c_star > 0, ∃ N_0 : ℕ, 1 ≤ N_0 ∧
      ∀ {n : ℕ}, N_0 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
        ENNReal.ofReal (((bumpL2NormSq φ / 1536) * min 1 (c_star ^ (2 * β))) *
            min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) ≤
          speckleMinimaxRiskL2 n σ h_low β L := by
  obtain ⟨c_star, hc_pos, N_0, hN0_one, hN0_c, hsmall⟩ :=
    speckleMinimaxRiskL2_lower_large_n_small_delta hh0 hh1 hβ hφ hφ_l2
  refine ⟨c_star, hc_pos, N_0, hN0_one, fun {n} hn {σ} hσ ↦ ?_⟩
  have hn1 : 1 ≤ n := hN0_one.trans hn; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hI2_pos : 0 < bumpL2NormSq φ := bumpL2NormSq_pos hφ
  have hrate_eq : speckleDeltaL2 n σ β ^ (2 * β) =
      (max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)) := by
    rw [speckleDeltaL2_apply, ← Real.rpow_mul (div_nonneg (by positivity) hn_pos.le),
      one_div_mul_eq_div]
  rcases le_or_gt (speckleDeltaL2 n σ β) c_star with hδ_le | hδ_gt
  · refine (ENNReal.ofReal_le_ofReal ?_).trans (hsmall hn hδ_le); rw [← hrate_eq]
    have hmin_r_nn : 0 ≤ min 1 (speckleDeltaL2 n σ β ^ (2 * β)) :=
      le_min zero_le_one (Real.rpow_nonneg (speckleDeltaL2_pos hn1 σ β).le _)
    calc ((bumpL2NormSq φ / 1536) * min 1 (c_star ^ (2 * β))) *
          min 1 (speckleDeltaL2 n σ β ^ (2 * β))
        ≤ ((bumpL2NormSq φ / 1536) * 1) * min 1 (speckleDeltaL2 n σ β ^ (2 * β)) := by
            gcongr; exact min_le_left _ _
      _ ≤ (bumpL2NormSq φ / 1536) * speckleDeltaL2 n σ β ^ (2 * β) := by
            rw [mul_one]; gcongr; exact min_le_right _ _
  · let σ_star : ℝ := (c_star ^ (2 * β + 1) * (n : ℝ)) ^ (1 / 4 : ℝ)
    have hσ_star_pos : 0 < σ_star := Real.rpow_pos_of_pos (by positivity) _
    have hσ_star_pow4 : σ_star ^ 4 = c_star ^ (2 * β + 1) * (n : ℝ) := by
      dsimp [σ_star]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hσ_star_ge1 : 1 ≤ σ_star ^ 4 := by
      rw [hσ_star_pow4]; exact hN0_c.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hn)
        (Real.rpow_nonneg hc_pos.le _))
    have hdelta_star : speckleDeltaL2 n σ_star β = c_star := by
      rw [speckleDeltaL2_apply, max_eq_right hσ_star_ge1, hσ_star_pow4,
        mul_div_cancel_right₀ _ hn_pos.ne', ← Real.rpow_mul hc_pos.le,
        mul_one_div_cancel (by linarith : 2 * β + 1 ≠ 0), Real.rpow_one]
    have hσ_lt : σ_star < σ := by
      have hrp : c_star ^ (2 * β + 1) < speckleDeltaL2 n σ β ^ (2 * β + 1) :=
        Real.rpow_lt_rpow hc_pos.le hδ_gt (by positivity)
      rw [speckleDeltaL2_rpow hn1 hβ σ, lt_div_iff₀ hn_pos, ← hσ_star_pow4] at hrp
      have hmax_σ : max 1 (σ ^ 4) = σ ^ 4 := by
        rcases le_or_gt (σ ^ 4) 1 with h | h
        · exfalso; linarith [max_eq_left h]
        · exact max_eq_right h.le
      rw [hmax_σ] at hrp; exact lt_of_pow_lt_pow_left₀ 4 hσ hrp
    have hmono := speckleMinimaxRiskL2_mono (n := n) (h_low := h_low) (β := β) (L := L)
      hσ_star_pos.le hσ_lt.le
    have hbound := hsmall hn (σ := σ_star) hdelta_star.le; rw [hdelta_star] at hbound
    refine (ENNReal.ofReal_le_ofReal ?_).trans (hbound.trans hmono)
    have hmin_c_nn : 0 ≤ min 1 (c_star ^ (2 * β)) :=
      le_min zero_le_one (Real.rpow_nonneg hc_pos.le _)
    calc ((bumpL2NormSq φ / 1536) * min 1 (c_star ^ (2 * β))) *
          min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))
        ≤ ((bumpL2NormSq φ / 1536) * min 1 (c_star ^ (2 * β))) * 1 := by
            gcongr; exact min_le_left _ _
      _ ≤ (bumpL2NormSq φ / 1536) * c_star ^ (2 * β) := by
            rw [mul_one]; gcongr; exact min_le_right _ _

private lemma speckleMinimaxRiskL2_lower_small_n {h_low β L : ℝ} (hh0 : 0 < h_low) (hh1 : h_low < 1)
    (hβ : 0 < β) (hL : 0 < L) {φ : ℝ → ℝ} (hφ : IsBasicFunction β (L / 2) φ)
    {N_0 : ℕ} (hN0 : 1 ≤ N_0) :
    ∃ c_0 > 0, ∀ {n : ℕ}, 1 ≤ n → n < N_0 → ∀ σ : ℝ,
      ENNReal.ofReal (c_0 * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) ≤
        speckleMinimaxRiskL2 n σ h_low β L := by
  have hsup := bumpSup_pos hφ; have hI2 := bumpL2NormSq_pos hφ
  let δ_0 : ℝ := min (1 / (2 * (N_0 : ℝ))) (((1 - h_low) / bumpSup φ) ^ (1 / β))
  have hδ0_pos : 0 < δ_0 := by
    have hN0_pos : (0 : ℝ) < N_0 := Nat.cast_pos.mpr hN0
    have h1h : 0 < 1 - h_low := sub_pos.mpr hh1
    exact lt_min (by positivity) (Real.rpow_pos_of_pos (div_pos h1h hsup) _)
  have hδ0_small : δ_0 ^ β * bumpSup φ ≤ 1 - h_low := by
    have hp := Real.rpow_le_rpow hδ0_pos.le (min_le_right _ _ :
      δ_0 ≤ ((1 - h_low) / bumpSup φ) ^ (1 / β)) hβ.le
    rw [← Real.rpow_mul (div_nonneg (sub_pos.mpr hh1).le hsup.le),
      one_div_mul_cancel hβ.ne', Real.rpow_one] at hp
    exact (mul_le_mul_of_nonneg_right hp hsup.le).trans_eq (div_mul_cancel₀ _ hsup.ne')
  have hδ0_le_one : ((0 : ℕ) : ℝ) * δ_0 + δ_0 ≤ 1 := by
    have hN0_ge : (1 : ℝ) ≤ N_0 := by exact_mod_cast hN0
    have hle := (min_le_left (1 / (2 * (N_0 : ℝ))) (((1 - h_low) / bumpSup φ) ^ (1 / β))).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * N_0))
    simp only [Nat.cast_zero, zero_mul, zero_add]; linarith
  let ν_0 : ℝ → ℝ := fun _ ↦ 1
  let ν_1 : ℝ → ℝ := singleBumpHypothesis β δ_0 φ 0
  have hν0_mem : ν_0 ∈ boundedHolderClass h_low β L :=
    const_one_mem_boundedHolderClass hh1.le hL.le
  have hν1_mem : ν_1 ∈ boundedHolderClass h_low β L :=
    singleBumpHypothesis_mem_boundedHolderClass hφ hβ hδ0_pos hδ0_small 0
  let c_0 : ℝ := δ_0 ^ (2 * β + 1) * bumpL2NormSq φ / 4
  refine ⟨c_0, by positivity, fun {n} hn1 hnN σ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hν1_grid : ∀ i : Fin n, ν_1 (gridPoint n i) = 1 := fun i ↦ by
    have hδ0_lt : δ_0 < gridPoint n i := by
      have hn_lt : (n : ℝ) < N_0 := by exact_mod_cast hnN
      have hN0_1 : (1 : ℝ) ≤ N_0 := by exact_mod_cast hN0
      have h1 : 1 / (2 * (N_0 : ℝ)) < 1 / (n : ℝ) := one_div_lt_one_div_of_lt hn_pos (by linarith)
      have h2 : 1 / (n : ℝ) ≤ gridPoint n i := by
        rw [gridPoint_apply, div_le_div_iff_of_pos_right hn_pos]; linarith
      linarith [min_le_left (1 / (2 * (N_0 : ℝ))) (((1 - h_low) / bumpSup φ) ^ (1 / β))]
    have hnot : gridPoint n i ∉ Set.Ioo (((0 : ℕ) : ℝ) * δ_0) ((((0 : ℕ) : ℝ) + 1) * δ_0) := by
      rw [Nat.cast_zero, zero_mul, zero_add, one_mul]; exact fun hm ↦ hm.2.not_ge hδ0_lt.le
    change singleBumpHypothesis β δ_0 φ 0 (gridPoint n i) = 1
    rw [singleBumpHypothesis_apply, rescaledBump_eq_zero_of_notMem hφ hδ0_pos 0 hnot, sub_zero]
  have hmeas_eq : speckleSampleMeasure n σ ν_1 = speckleSampleMeasure n σ ν_0 := by
    rw [speckleSampleMeasure_def, speckleSampleMeasure_def]
    refine congrArg Measure.pi (funext fun i ↦ congrArg (gaussianReal 0) (NNReal.coe_injective ?_))
    simp only [coe_speckleVariance, hν1_grid i, ν_0]
  have hlint_diff : ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((ν_0 x - ν_1 x) ^ 2) =
      ENNReal.ofReal (δ_0 ^ (2 * β + 1) * bumpL2NormSq φ) := by
    have hint : ∫ x in Set.Icc (0 : ℝ) 1, (ν_0 x - ν_1 x) ^ 2 =
        δ_0 ^ (2 * β + 1) * bumpL2NormSq φ := by
      rw [show (fun x : ℝ ↦ (ν_0 x - ν_1 x) ^ 2) = fun x ↦ rescaledBump β δ_0 φ 0 x ^ 2 from
        funext fun x ↦ by
          change (1 - singleBumpHypothesis β δ_0 φ 0 x) ^ 2 = _
          rw [singleBumpHypothesis_apply, sub_sub_cancel]]
      exact integral_sq_rescaledBump_on_unit hφ hδ0_pos hδ0_le_one
    have hcont : Continuous (fun x : ℝ ↦ (ν_0 x - ν_1 x) ^ 2) := by
      rw [show (fun x : ℝ ↦ (ν_0 x - ν_1 x) ^ 2) =
          fun x ↦ (δ_0 ^ β * φ ((x - bumpCenter δ_0 0) / δ_0)) ^ 2 from funext fun x ↦ by
        change (1 - singleBumpHypothesis β δ_0 φ 0 x) ^ 2 = _
        rw [singleBumpHypothesis_apply, sub_sub_cancel, rescaledBump_apply]]
      exact (continuous_const.mul (hφ.1.continuous.comp
        ((continuous_id.sub continuous_const).div_const δ_0))).pow 2
    rw [← hint, ofReal_integral_eq_lintegral_ofReal hcont.continuousOn.integrableOn_Icc
      (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hrisk_ge : ENNReal.ofReal c_0 ≤ speckleMinimaxRiskL2 n σ h_low β L := by
    rw [speckleMinimaxRiskL2_def]; refine le_iInf₂ fun νHat hν ↦ ?_
    let P := speckleSampleMeasure n σ ν_0
    let S := ⨆ f ∈ boundedHolderClass h_low β L, l2RiskOnUnit (speckleSampleMeasure n σ f) νHat f
    have h0 : l2RiskOnUnit P νHat ν_0 ≤ S := le_iSup₂ (f := fun f (_ :
      f ∈ boundedHolderClass h_low β L) ↦ l2RiskOnUnit (speckleSampleMeasure n σ f) νHat f)
      ν_0 hν0_mem
    have h1 : l2RiskOnUnit P νHat ν_1 ≤ S := by
      dsimp only [P]; rw [← hmeas_eq]
      exact le_iSup₂ (f := fun f (_ : f ∈ boundedHolderClass h_low β L) ↦
        l2RiskOnUnit (speckleSampleMeasure n σ f) νHat f) ν_1 hν1_mem
    have hpt_xy : ∀ y : Fin n → ℝ, ∀ x : ℝ, ENNReal.ofReal ((ν_0 x - ν_1 x) ^ 2) ≤
        2 * ENNReal.ofReal ((νHat y x - ν_0 x) ^ 2) +
          2 * ENNReal.ofReal ((νHat y x - ν_1 x) ^ 2) := fun y x ↦ by
      have hsq : (ν_0 x - ν_1 x) ^ 2 ≤
          2 * (νHat y x - ν_0 x) ^ 2 + 2 * (νHat y x - ν_1 x) ^ 2 := by
        have h1 : 0 ≤ ((νHat y x - ν_0 x) + (νHat y x - ν_1 x)) ^ 2 := sq_nonneg _
        nlinarith
      exact (ENNReal.ofReal_le_ofReal hsq).trans_eq (by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])
    have hν1_meas : Measurable ν_1 := by
      rw [show ν_1 = fun x ↦ 1 - δ_0 ^ β * φ ((x - bumpCenter δ_0 0) / δ_0) from funext fun x ↦ by
        change singleBumpHypothesis β δ_0 φ 0 x = _; rw [singleBumpHypothesis_apply,
          rescaledBump_apply]]
      exact measurable_const.sub (measurable_const.mul
        (hφ.1.continuous.measurable.comp ((measurable_id.sub_const _).div_const _)))
    have hinner_m : ∀ (g : ℝ → ℝ), Measurable g → ∀ y : Fin n → ℝ,
        Measurable fun x ↦ ENNReal.ofReal ((νHat y x - g x) ^ 2) := fun g hg y ↦
      ENNReal.measurable_ofReal.comp (((hν.comp measurable_prodMk_left).sub hg).pow_const 2)
    have houter_m : ∀ (g : ℝ → ℝ), Measurable g →
        Measurable fun y ↦ ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - g x) ^ 2) :=
      fun g hg ↦ (ENNReal.measurable_ofReal.comp
        ((hν.sub (hg.comp measurable_snd)).pow_const 2)).lintegral_prod_right'
    have h4S : ENNReal.ofReal (δ_0 ^ (2 * β + 1) * bumpL2NormSq φ) ≤ 4 * S := calc
      ENNReal.ofReal (δ_0 ^ (2 * β + 1) * bumpL2NormSq φ)
          = ∫⁻ _, ENNReal.ofReal (δ_0 ^ (2 * β + 1) * bumpL2NormSq φ) ∂P := by simp
      _ ≤ ∫⁻ y, (2 * (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - ν_0 x) ^ 2)) +
              2 * (∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal ((νHat y x - ν_1 x) ^ 2))) ∂P := by
            refine lintegral_mono fun y ↦ (hlint_diff ▸ lintegral_mono (hpt_xy y)).trans_eq ?_
            rw [lintegral_add_left ((hinner_m ν_0 measurable_const y).const_mul 2),
              lintegral_const_mul _ (hinner_m ν_0 measurable_const y),
              lintegral_const_mul _ (hinner_m ν_1 hν1_meas y)]
      _ = 2 * l2RiskOnUnit P νHat ν_0 + 2 * l2RiskOnUnit P νHat ν_1 := by
            rw [lintegral_add_left ((houter_m ν_0 measurable_const).const_mul 2),
              lintegral_const_mul _ (houter_m ν_0 measurable_const),
              lintegral_const_mul _ (houter_m ν_1 hν1_meas), l2RiskOnUnit_def, l2RiskOnUnit_def]
      _ ≤ 2 * S + 2 * S := add_le_add (mul_le_mul_of_nonneg_left h0 zero_le)
            (mul_le_mul_of_nonneg_left h1 zero_le)
      _ = 4 * S := by rw [← add_mul, show (2 : ℝ≥0∞) + 2 = 4 by norm_num]
    rw [show δ_0 ^ (2 * β + 1) * bumpL2NormSq φ = 4 * c_0 by dsimp [c_0]; ring,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat] at h4S
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h4S
  exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) (min_le_left _ _))).trans
    hrisk_ge

/-- **Uniform $L^2$ speckle minimax lower bound**:
for `0 < h_low < 1`, `0 < β`, and `0 < L`, there exists `c > 0` such that uniformly for all
`n ≥ 1` and all `σ ≥ 0`,
`ENNReal.ofReal (c * min 1 ((max 1 (σ ^ 4) / n) ^ (2 * β / (2 * β + 1)))) ≤
  speckleMinimaxRiskL2 n σ h_low β L`. -/
theorem speckleMinimaxRiskL2_lower_uniform {h_low β L : ℝ} (hh0 : 0 < h_low) (hh1 : h_low < 1)
    (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      ENNReal.ofReal (c * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) ≤
        speckleMinimaxRiskL2 n σ h_low β L := by
  obtain ⟨c_φ, hc_φ, hφ_l2⟩ := exists_scaledBasicBump_l2NormSq_lt (β := β) hL
    (by norm_num : (0 : ℝ) < 1 / 144)
  let φ := scaledBasicBump β L c_φ
  have hφ : IsBasicFunction β (L / 2) φ := isBasicFunction_scaledBasicBump hL hc_φ
  obtain ⟨c_star, hc_pos, N_0, hN0_one, hlarge⟩ :=
    speckleMinimaxRiskL2_lower_large_n hh0 hh1 hβ hφ hφ_l2
  obtain ⟨c_0, hc0_pos, hsmall⟩ :=
    speckleMinimaxRiskL2_lower_small_n hh0 hh1 hβ hL hφ hN0_one
  let c_1 := (bumpL2NormSq φ / 1536) * min 1 (c_star ^ (2 * β))
  have hc1_pos : 0 < c_1 := mul_pos (div_pos (bumpL2NormSq_pos hφ) (by norm_num))
    (lt_min zero_lt_one (Real.rpow_pos_of_pos hc_pos _))
  refine ⟨min c_1 c_0, lt_min hc1_pos hc0_pos, fun n hn σ hσ ↦ ?_⟩
  have hr_nn : 0 ≤ min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) :=
    le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
  rcases lt_or_ge n N_0 with hn_lt | hn_ge
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hr_nn)).trans
      (hsmall hn hn_lt σ)
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hr_nn)).trans
      (hlarge hn_ge hσ)

/-- **Real-valued uniform $L^2$ speckle minimax lower bound**:
for `0 < h_low < 1`, `0 < β`, and `0 < L`, there exists `c > 0` such that uniformly for all
`n ≥ 1` and all `σ ≥ 0`,
`c * min 1 ((max 1 (σ ^ 4) / n) ^ (2 * β / (2 * β + 1))) ≤
  (speckleMinimaxRiskL2 n σ h_low β L).toReal`. -/
theorem speckleMinimaxRiskL2_toReal_lower_uniform {h_low β L : ℝ} (hh0 : 0 < h_low)
    (hh1 : h_low < 1) (hβ : 0 < β) (hL : 0 < L) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → ∀ σ : ℝ, 0 ≤ σ →
      c * min 1 ((max 1 (σ ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1))) ≤
        (speckleMinimaxRiskL2 n σ h_low β L).toReal := by
  obtain ⟨c, hc_pos, hbound⟩ := speckleMinimaxRiskL2_lower_uniform hh0 hh1 hβ hL
  refine ⟨c, hc_pos, fun n hn σ hσ ↦ ?_⟩
  have hle := ENNReal.toReal_mono
    ((speckleMinimaxRiskL2_le_one n σ hh0.le).trans_lt ENNReal.one_lt_top).ne (hbound n hn σ hσ)
  rwa [ENNReal.toReal_ofReal (mul_nonneg hc_pos.le (le_min zero_le_one
    (Real.rpow_nonneg (by positivity) _)))] at hle

/-- **Asymptotic `Filter.atTop` $L^2$ speckle minimax lower bound**:
for any `0 < h_low < 1`, `0 < β`, `0 < L`, and noise sequence `σ : ℕ → ℝ` with `∀ n, 0 ≤ σ n`,
the minimax risk `(speckleMinimaxRiskL2 n (σ n) h_low β L).toReal` dominates
`min 1 ((max 1 (σ n ^ 4) / n) ^ (2 * β / (2 * β + 1)))` along `Filter.atTop`. -/
theorem speckleMinimaxRiskL2_lower_atTop {h_low β L : ℝ} (hh0 : 0 < h_low) (hh1 : h_low < 1)
    (hβ : 0 < β) (hL : 0 < L) {σ : ℕ → ℝ} (hσ : ∀ n, 0 ≤ σ n) :
    (fun n : ℕ ↦ min 1 ((max 1 (σ n ^ 4) / (n : ℝ)) ^ (2 * β / (2 * β + 1)))) =O[Filter.atTop]
      (fun n : ℕ ↦ (speckleMinimaxRiskL2 n (σ n) h_low β L).toReal) := by
  obtain ⟨c, hc_pos, hbound⟩ := speckleMinimaxRiskL2_toReal_lower_uniform hh0 hh1 hβ hL
  refine Asymptotics.IsBigO.of_bound c⁻¹ (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  rw [Real.norm_of_nonneg (le_min zero_le_one (Real.rpow_nonneg (by positivity) _)),
    Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (le_inv_mul_iff₀ hc_pos).mpr (hbound n hn (σ n) (hσ n))

end MinimaxLowerL2
end Papers.arxiv_2409_16585
end
