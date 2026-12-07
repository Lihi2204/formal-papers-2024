module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Shixiang Chen, Alfredo Garcia,
   Shahin Shahrampour, "Retraction-Free Decentralized Non-convex Optimization with Orthogonal
   Constraints", arXiv:2405.11590 (v2), https://arxiv.org/abs/2405.11590. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11590.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2405_11590.MeritCalculus

/-!
# Counterexample for Locally Lipschitz Hessian in `prop_L` (`arXiv:2405.11590v2`)

Concrete counterexample on `Matrix (Fin 1) (Fin 1) ℝ` satisfying all stated hypotheses of
`assump:Lip` (`HasSmoothLocalObjectives 1 0 (1 / 2)`), showing that without local Lipschitz
continuity of the Hessian (`HasLocallyLipschitzHessian`), neither `f + h` nor `meritFunc γ f` is
Lipschitz smooth on `safetyRegion 1 1 (1 / 2)` (`prop_L` item 1 in `root.tex:355`).

## Main declarations

* `Papers.arxiv_2405_11590.omittedLocallyLipschitzHessianCounterexample`: a global `C²`
  objective with `1`-Lipschitz gradient satisfying `HasSmoothLocalObjectives 1 0 (1 / 2)` on
  `St(1, 1)` whose Hessian fails to be locally Lipschitz, so neither `f + h` nor `meritFunc γ f` is
  Lipschitz smooth on `safetyRegion 1 1 (1 / 2)` for any `γ` or `K`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_11590

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Shared 1×1 Matrix & 2-Agent Mixing Helpers -/

private theorem frob_inner_eq {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]

private theorem frob_norm_sq_eq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frob_inner_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def twoMix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)

private theorem twoMix_singularValue_one : mixingSecondSingularValue twoMix = 0 := by
  rw [mixingSecondSingularValue_def]
  refine Matrix.singularValue_eq_zero_of_rank_le ?_
  have hmul : twoMix = (Matrix.of fun _ _ : _ ↦ (1 : ℝ)) *
      (Matrix.of fun _ _ : _ ↦ (1 / 2 : ℝ) : Matrix (Fin 1) (Fin 2) ℝ) := by
    ext i j; simp [twoMix, Matrix.mul_apply]
  rw [hmul]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans (by simp))

private theorem twoMix_connected : IsConnectedMixingNetwork (⊤ : SimpleGraph (Fin 2)) twoMix := by
  rw [isConnectedMixingNetwork_def]
  refine ⟨SimpleGraph.connected_top, by ext i j; rfl, ?_,
    fun _ _ hij hadj ↦ False.elim (hadj (by simpa using hij)), ?_⟩
  · rw [mem_doublyStochastic_iff_sum]
    exact ⟨fun _ _ ↦ by norm_num [twoMix], fun _ ↦ by simp [twoMix], fun _ ↦ by simp [twoMix]⟩
  · rw [twoMix_singularValue_one]; norm_num

/-! ### 2. `C²` Non-`C^{2,1}` Scalar Primitive via Piecewise Antiderivatives of `min 1 √|u|` -/

private def s2 (u : ℝ) : ℝ := min 1 (Real.sqrt |u|)

private def s1Plus (t : ℝ) : ℝ :=
  if t ≤ 1 then (2 / 3 : ℝ) * t * Real.sqrt t else t - 1 / 3

private def s1 (u : ℝ) : ℝ :=
  if 0 ≤ u then s1Plus u else -s1Plus (-u)

private def s0Plus (t : ℝ) : ℝ :=
  if t ≤ 1 then (4 / 15 : ℝ) * t ^ 2 * Real.sqrt t else 1 / 2 * t ^ 2 - 1 / 3 * t + 1 / 10

private def s0 (u : ℝ) : ℝ :=
  if 0 ≤ u then s0Plus u else s0Plus (-u)

private theorem s2_nonneg (u : ℝ) : 0 ≤ s2 u := le_min zero_le_one (Real.sqrt_nonneg _)
private theorem s2_le_one (u : ℝ) : s2 u ≤ 1 := min_le_left _ _
private theorem s2_neg (u : ℝ) : s2 (-u) = s2 u := by simp [s2]
private theorem continuous_s2 : Continuous s2 := continuous_const.min continuous_abs.sqrt

private theorem s1_neg (u : ℝ) : s1 (-u) = -s1 u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp [s1, (by linarith : 0 ≤ -u), hu.not_ge]
  · simp [s1, s1Plus]
  · simp [s1, hu.le, (by linarith : ¬ 0 ≤ -u)]

private theorem s0_neg (u : ℝ) : s0 (-u) = s0 u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp [s0, (by linarith : 0 ≤ -u), hu.not_ge]
  · simp
  · simp [s0, hu.le, (by linarith : ¬ 0 ≤ -u)]

private theorem hasDerivAt_piecewise_one {f : ℝ → ℝ} (fL fR : ℝ → ℝ) {d : ℝ}
    (hL : ∀ t ≤ (1 : ℝ), f t = fL t) (hR : ∀ t, (1 : ℝ) ≤ t → f t = fR t)
    (hdL : HasDerivAt fL d 1) (hdR : HasDerivAt fR d 1) : HasDerivAt f d 1 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have oL := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hdL) hc
  have oR := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hdR) hc
  filter_upwards [oL, oR] with y hyL hyR
  by_cases hy : y ≤ 1
  · simpa only [hL y hy, hL 1 le_rfl] using hyL
  · have hy1 : 1 ≤ y := (lt_of_not_ge hy).le
    simpa only [hR y hy1, hR 1 le_rfl] using hyR

private theorem hasDerivAt_mul_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ x * Real.sqrt x) ((3 / 2 : ℝ) * Real.sqrt t) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  refine ((hasDerivAt_id t).mul (Real.hasDerivAt_sqrt ht.ne')).congr_deriv ?_
  simp only [id_eq, one_mul, mul_one_div]
  calc Real.sqrt t + t / (2 * Real.sqrt t)
      = (2 * (Real.sqrt t * Real.sqrt t) + t) / (2 * Real.sqrt t) := by
        rw [add_div' _ _ _ (by positivity)]; ring
    _ = (2 * t + t) / (2 * Real.sqrt t) := by rw [Real.mul_self_sqrt ht.le]
    _ = (3 / 2 : ℝ) * (Real.sqrt t * Real.sqrt t / Real.sqrt t) := by
        rw [Real.mul_self_sqrt ht.le]; ring
    _ = (3 / 2 : ℝ) * Real.sqrt t := by rw [mul_div_cancel_right₀ _ hs.ne']

private theorem hasDerivAt_sq_mul_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x ↦ x ^ 2 * Real.sqrt x) ((5 / 2 : ℝ) * t * Real.sqrt t) t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  refine ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_sqrt ht.ne')).congr_deriv ?_
  have h21 : (2 - 1 : ℕ) = 1 := rfl
  simp only [Nat.cast_ofNat, h21, pow_one, mul_one_div]
  calc 2 * t * Real.sqrt t + t ^ 2 / (2 * Real.sqrt t)
      = (4 * t * (Real.sqrt t * Real.sqrt t) + t ^ 2) / (2 * Real.sqrt t) := by
        rw [add_div' _ _ _ (by positivity)]; ring
    _ = (4 * t * t + t ^ 2) / (2 * Real.sqrt t) := by rw [Real.mul_self_sqrt ht.le]
    _ = (5 / 2 : ℝ) * t * (Real.sqrt t * Real.sqrt t / Real.sqrt t) := by
        rw [Real.mul_self_sqrt ht.le]; ring
    _ = (5 / 2 : ℝ) * t * Real.sqrt t := by rw [mul_div_cancel_right₀ _ hs.ne']

private theorem hasDerivAt_s1_nonneg {u : ℝ} (hu : 0 ≤ u) : HasDerivAt s1 (s2 u) u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds 0 (lt_min one_pos (mul_pos hc hc))] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have hy1 : |y| ≤ 1 := (hy.trans_le (min_le_left _ _)).le
    have hyc : |y| ≤ c * c := (hy.trans_le (min_le_right _ _)).le
    have hsqrt : Real.sqrt |y| ≤ c := by
      simpa [Real.sqrt_mul_self hc.le] using Real.sqrt_le_sqrt hyc
    have hs1y : |s1 y| ≤ (2 / 3 : ℝ) * |y| * Real.sqrt |y| := by
      by_cases hy0 : 0 ≤ y
      · have hle : y ≤ 1 := by linarith [abs_of_nonneg hy0]
        simp only [s1, hy0, ↓reduceIte, s1Plus, hle, abs_of_nonneg hy0]
        rw [abs_of_nonneg (by positivity)]
      · have hy_neg : y < 0 := lt_of_not_ge hy0
        have hny0 : 0 ≤ -y := by linarith
        have hny : -y ≤ 1 := by linarith [abs_of_neg hy_neg]
        simp only [s1, hy0, ↓reduceIte, s1Plus, hny, abs_neg, abs_of_neg hy_neg]
        rw [abs_of_nonneg (by positivity)]
    have hs10 : s1 0 = 0 := by simp [s1, s1Plus]
    have hs20 : s2 0 = 0 := by simp [s2]
    rw [hs10, hs20, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [sub_zero] using calc
      |s1 y| ≤ (2 / 3 : ℝ) * |y| * Real.sqrt |y| := hs1y
      _ ≤ 1 * |y| * c := by gcongr; norm_num
      _ = c * |y| := by ring
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hev : s1 =ᶠ[𝓝 u] fun t ↦ (2 / 3 : ℝ) * (t * Real.sqrt t) := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨hu_pos, hu1⟩ : Ioo (0 : ℝ) 1 ∈ 𝓝 u)] with t ht
        simp [s1, ht.1.le, s1Plus, ht.2.le, mul_assoc]
      have hs2u : s2 u = Real.sqrt u := by
        simp [s2, abs_of_pos hu_pos, Real.sqrt_le_one.mpr hu1.le]
      have hd := (hasDerivAt_mul_sqrt hu_pos).const_mul (2 / 3 : ℝ)
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [hs2u]; ring)
    · have hplus : HasDerivAt s1Plus 1 1 := by
        refine hasDerivAt_piecewise_one (fun t ↦ (2 / 3 : ℝ) * (t * Real.sqrt t))
          (fun t ↦ t - 1 / 3)
          (fun t ht ↦ by simp [s1Plus, ht, mul_assoc])
          (fun t ht ↦ by
            rcases eq_or_lt_of_le ht with rfl | hgt
            · simp [s1Plus]; norm_num
            · simp [s1Plus, hgt.not_ge]) ?_ ?_
        · exact ((hasDerivAt_mul_sqrt zero_lt_one).const_mul (2 / 3 : ℝ)).congr_deriv
            (by norm_num)
        · simpa using (hasDerivAt_id (1 : ℝ)).sub_const (1 / 3 : ℝ)
      have hev : s1 =ᶠ[𝓝 (1 : ℝ)] s1Plus := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
        simp [s1, (ht : 0 < t).le]
      simpa [s2] using hplus.congr_of_eventuallyEq hev
    · have hev : s1 =ᶠ[𝓝 u] fun t ↦ t - 1 / 3 := by
        filter_upwards [Ioi_mem_nhds hu1] with t ht
        have ht1 : 1 < t := ht
        have ht0 : 0 ≤ t := (zero_lt_one.trans ht1).le
        simp [s1, ht0, s1Plus, ht1.not_ge]
      have hs2u : s2 u = 1 := by
        simp [s2, abs_of_pos hu_pos, Real.one_le_sqrt.mpr hu1.le]
      simpa [hs2u] using ((hasDerivAt_id u).sub_const (1 / 3 : ℝ)).congr_of_eventuallyEq hev

private theorem hasDerivAt_s1 (u : ℝ) : HasDerivAt s1 (s2 u) u := by
  by_cases hu : 0 ≤ u
  · exact hasDerivAt_s1_nonneg hu
  · have hd := ((hasDerivAt_s1_nonneg (by linarith : 0 ≤ -u)).comp u (hasDerivAt_neg u)).neg
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      simp [s1_neg])).congr_deriv (by rw [mul_neg_one, neg_neg, s2_neg])

private theorem hasDerivAt_s0_nonneg {u : ℝ} (hu : 0 ≤ u) : HasDerivAt s0 (s1 u) u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds 0 (lt_min one_pos hc)] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have hy1 : |y| ≤ 1 := (hy.trans_le (min_le_left _ _)).le
    have hyc : |y| ≤ c := (hy.trans_le (min_le_right _ _)).le
    have hsq : Real.sqrt |y| ≤ 1 := Real.sqrt_le_one.mpr hy1
    have hs0y : |s0 y| ≤ |y| ^ 2 := by
      by_cases hy0 : 0 ≤ y
      · have hle : y ≤ 1 := by linarith [abs_of_nonneg hy0]
        simp only [s0, hy0, ↓reduceIte, s0Plus, hle, abs_of_nonneg hy0]
        rw [abs_of_nonneg (by positivity)]
        calc (4 / 15 : ℝ) * y ^ 2 * Real.sqrt y ≤ 1 * y ^ 2 * 1 := by
              gcongr
              · norm_num
              · simpa [abs_of_nonneg hy0] using hsq
          _ = y ^ 2 := by ring
      · have hy_neg : y < 0 := lt_of_not_ge hy0
        have hny0 : 0 ≤ -y := by linarith
        have hny : -y ≤ 1 := by linarith [abs_of_neg hy_neg]
        simp only [s0, hy0, ↓reduceIte, s0Plus, hny, abs_of_neg hy_neg]
        rw [abs_of_nonneg (by positivity)]
        calc (4 / 15 : ℝ) * (-y) ^ 2 * Real.sqrt (-y) ≤ 1 * (-y) ^ 2 * 1 := by
              gcongr
              · norm_num
              · simpa [abs_of_neg hy_neg] using hsq
          _ = (-y) ^ 2 := by ring
    have hs00 : s0 0 = 0 := by simp [s0, s0Plus]
    have hs10 : s1 0 = 0 := by simp [s1, s1Plus]
    rw [hs00, hs10, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    simpa only [sub_zero] using calc
      |s0 y| ≤ |y| ^ 2 := hs0y
      _ = |y| * |y| := sq _
      _ ≤ c * |y| := mul_le_mul_of_nonneg_right hyc (abs_nonneg _)
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hev : s0 =ᶠ[𝓝 u] fun t ↦ (4 / 15 : ℝ) * (t ^ 2 * Real.sqrt t) := by
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨hu_pos, hu1⟩ : Ioo (0 : ℝ) 1 ∈ 𝓝 u)] with t ht
        simp [s0, ht.1.le, s0Plus, ht.2.le, mul_assoc]
      have hs1u : s1 u = (2 / 3 : ℝ) * u * Real.sqrt u := by
        simp [s1, hu_pos.le, s1Plus, hu1.le]
      have hd := (hasDerivAt_sq_mul_sqrt hu_pos).const_mul (4 / 15 : ℝ)
      exact (hd.congr_of_eventuallyEq hev).congr_deriv (by rw [hs1u]; ring)
    · have hplus : HasDerivAt s0Plus (2 / 3 : ℝ) 1 := by
        refine hasDerivAt_piecewise_one (fun t ↦ (4 / 15 : ℝ) * (t ^ 2 * Real.sqrt t))
          (fun t ↦ 1 / 2 * t ^ 2 - 1 / 3 * t + 1 / 10)
          (fun t ht ↦ by simp [s0Plus, ht, mul_assoc])
          (fun t ht ↦ by
            rcases eq_or_lt_of_le ht with rfl | hgt
            · simp [s0Plus]; norm_num
            · simp [s0Plus, hgt.not_ge]) ?_ ?_
        · exact ((hasDerivAt_sq_mul_sqrt zero_lt_one).const_mul (4 / 15 : ℝ)).congr_deriv
            (by norm_num)
        · have hq := (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 : ℝ)).sub
            ((hasDerivAt_id (1 : ℝ)).const_mul (1 / 3 : ℝ))).add_const (1 / 10 : ℝ)
          exact hq.congr_deriv (by norm_num)
      have hev : s0 =ᶠ[𝓝 (1 : ℝ)] s0Plus := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
        simp [s0, (ht : 0 < t).le]
      have hs11 : s1 1 = 2 / 3 := by simp [s1, s1Plus]
      simpa [hs11] using hplus.congr_of_eventuallyEq hev
    · have hev : s0 =ᶠ[𝓝 u] fun t ↦ 1 / 2 * t ^ 2 - 1 / 3 * t + 1 / 10 := by
        filter_upwards [Ioi_mem_nhds hu1] with t ht
        have ht1 : 1 < t := ht
        have ht0 : 0 ≤ t := (zero_lt_one.trans ht1).le
        simp [s0, ht0, s0Plus, ht1.not_ge]
      have hs1u : s1 u = u - 1 / 3 := by simp [s1, hu_pos.le, s1Plus, hu1.not_ge]
      have hq := (((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ)).sub
        ((hasDerivAt_id u).const_mul (1 / 3 : ℝ))).add_const (1 / 10 : ℝ)
      exact (hq.congr_of_eventuallyEq hev).congr_deriv (by rw [hs1u]; norm_num; ring)

private theorem hasDerivAt_s0 (u : ℝ) : HasDerivAt s0 (s1 u) u := by
  by_cases hu : 0 ≤ u
  · exact hasDerivAt_s0_nonneg hu
  · have hd := (hasDerivAt_s0_nonneg (by linarith : 0 ≤ -u)).comp u (hasDerivAt_neg u)
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (s0_neg y).symm)).congr_deriv
      (by rw [mul_neg_one, s1_neg]; ring)

private theorem contDiff_two_s0 : ContDiff ℝ 2 s0 := by
  have hd1 : Differentiable ℝ s1 := fun u ↦ (hasDerivAt_s1 u).differentiableAt
  have hderiv1 : deriv s1 = s2 := funext fun u ↦ (hasDerivAt_s1 u).deriv
  have hcd1 : ContDiff ℝ 1 s1 :=
    contDiff_one_iff_deriv.mpr ⟨hd1, by rw [hderiv1]; exact continuous_s2⟩
  have hd0 : Differentiable ℝ s0 := fun u ↦ (hasDerivAt_s0 u).differentiableAt
  have hderiv0 : deriv s0 = s1 := funext fun u ↦ (hasDerivAt_s0 u).deriv
  exact (contDiff_succ_iff_deriv (n := (1 : ℕ∞))).mpr ⟨hd0, by simp, by rw [hderiv0]; exact hcd1⟩

private theorem s1_lip (u v : ℝ) : |s1 u - s1 v| ≤ |u - v| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1)
    (fun t _ ↦ (hasDerivAt_s1 t).hasDerivWithinAt)
    (fun t _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (s2_nonneg t)]; exact s2_le_one t)
    (mem_univ v) (mem_univ u)
  simpa only [Real.norm_eq_abs, one_mul] using h

/-! ### 3. 1×1 Matrix Objective and Non-Smoothness of `f + h` and `meritFunc γ f` -/

private def ofScalar (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ t

@[simp]
private theorem ofScalar_apply (t : ℝ) (i j : Fin 1) : ofScalar t i j = t := rfl

private theorem norm_mat1 (A : Matrix (Fin 1) (Fin 1) ℝ) : ‖A‖ = |A 0 0| := by
  have hsq : ‖A‖ ^ 2 = (A 0 0) ^ 2 := by rw [frob_norm_sq_eq]; simp
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using congr_arg Real.sqrt hsq

private def scalarCLM : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ x 0 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun x ↦ by change |x 0 0| ≤ 1 * ‖x‖; rw [one_mul, norm_mat1])

@[simp]
private theorem scalarCLM_apply (x : Matrix (Fin 1) (Fin 1) ℝ) : scalarCLM x = x 0 0 := rfl

private def scalarObj : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ → ℝ :=
  fun _ x ↦ s0 (x 0 0 - 4 / 5)

private theorem globalObj_scalarObj : globalObj scalarObj = scalarObj 0 := by
  ext x; simp [globalObj_def, scalarObj]

private theorem hasGradientAt_scalarSingle (x : Matrix (Fin 1) (Fin 1) ℝ) :
    HasGradientAt (scalarObj 0) (ofScalar (s1 (x 0 0 - 4 / 5))) x := by
  have hcont : Continuous fun y : Matrix (Fin 1) (Fin 1) ℝ ↦ y 0 0 - 4 / 5 :=
    scalarCLM.continuous.sub continuous_const
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(hcont.continuousAt (x := x)).tendsto.eventually
    (Asymptotics.isLittleO_iff.mp (hasDerivAt_s0 (x 0 0 - 4 / 5)).isLittleO hc)] with y hy
  have heq1 : scalarObj 0 y - scalarObj 0 x - ⟪ofScalar (s1 (x 0 0 - 4 / 5)), y - x⟫_ℝ =
      s0 (y 0 0 - 4 / 5) - s0 (x 0 0 - 4 / 5) -
        ((y 0 0 - 4 / 5) - (x 0 0 - 4 / 5)) • s1 (x 0 0 - 4 / 5) := by
    simp only [scalarObj, frob_inner_eq, Fin.sum_univ_one, ofScalar_apply, Matrix.sub_apply,
      smul_eq_mul]
    ring
  have heq2 : ‖y - x‖ = ‖(y 0 0 - 4 / 5) - (x 0 0 - 4 / 5)‖ := by
    rw [Real.norm_eq_abs, sub_sub_sub_cancel_right, ← Matrix.sub_apply, ← norm_mat1]
  simpa only [heq1, heq2] using hy

private theorem gradient_scalarObj (i : Fin 2) (x : Matrix (Fin 1) (Fin 1) ℝ) :
    gradient (scalarObj i) x = ofScalar (s1 (x 0 0 - 4 / 5)) := by
  have hi : scalarObj i = scalarObj 0 := rfl
  rw [hi]; exact (hasGradientAt_scalarSingle x).gradient

private theorem gradient_globalObj_scalarObj (x : Matrix (Fin 1) (Fin 1) ℝ) :
    gradient (globalObj scalarObj) x = ofScalar (s1 (x 0 0 - 4 / 5)) := by
  rw [globalObj_scalarObj]; exact gradient_scalarObj 0 x

private theorem fderiv_gradient_scalarObj (x : Matrix (Fin 1) (Fin 1) ℝ) :
    fderiv ℝ (gradient (globalObj scalarObj)) x (ofScalar 1) =
      ofScalar (s2 (x 0 0 - 4 / 5)) := by
  have hd : HasFDerivAt (gradient (globalObj scalarObj))
      (((s2 (x 0 0 - 4 / 5)) • scalarCLM).smulRight (ofScalar 1)) x :=
    (((hasDerivAt_s1 (x 0 0 - 4 / 5)).comp_hasFDerivAt x
      (scalarCLM.hasFDerivAt.sub_const (4 / 5 : ℝ))).smul_const
        (ofScalar 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by
        ext a b; rw [gradient_globalObj_scalarObj]; simp [ofScalar])
  rw [hd.fderiv]
  ext a b; simp [ofScalar]

private theorem scalarObj_smooth : HasSmoothLocalObjectives 1 0 (1 / 2) scalarObj := by
  rw [hasSmoothLocalObjectives_def]
  refine ⟨by norm_num, le_rfl, fun i ↦ ?_, ?_, fun i x _ ↦ ?_⟩
  · rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hi : scalarObj i = scalarObj 0 := rfl
      rw [gradient_scalarObj, hi]
      exact hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_scalarSingle x)
    · rw [gradient_scalarObj, gradient_scalarObj, norm_mat1, norm_mat1, one_mul]
      simpa [ofScalar, sub_sub_sub_cancel_right] using s1_lip (x 0 0 - 4 / 5) (y 0 0 - 4 / 5)
  · rw [globalObj_scalarObj]
    exact contDiff_two_s0.comp (scalarCLM.contDiff.sub contDiff_const)
  · have hzero : relGrad (scalarObj i) x = 0 := by
      ext a b; fin_cases a; fin_cases b
      simp [relGrad_def, Matrix.mul_apply, Matrix.skewPart_apply]
    simp [hzero]

private theorem ofScalar_mem_safetyRegion_half {t : ℝ} (ht_pos : 0 ≤ t) (ht_le : t ≤ 1 / 10) :
    ofScalar (4 / 5 + t) ∈ safetyRegion 1 1 (1 / 2) := by
  rw [mem_safetyRegion_iff, norm_mat1]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one,
    Matrix.one_apply, ↓reduceIte, ofScalar_apply]
  rw [abs_le]; constructor <;> nlinarith

private theorem gradient_meritFunc_scalarObj_at_four_fifths (γ : ℝ) :
    gradient (meritFunc γ (globalObj scalarObj)) (ofScalar (4 / 5)) 0 0 =
      γ * ((4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ 2 - 1)) := by
  have hg_c2 : ContDiff ℝ 2 (globalObj scalarObj) :=
    ((hasSmoothLocalObjectives_def 1 0 (1 / 2) scalarObj).mp scalarObj_smooth).2.2.2.1
  let x₀ := ofScalar (4 / 5)
  rw [gradient_meritFunc γ hg_c2 x₀]
  have hq : quarticPenaltyGrad x₀ = ((4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ 2 - 1)) • ofScalar 1 := by
    ext a b; fin_cases a; fin_cases b
    simp [quarticPenaltyGrad_def, x₀, ofScalar, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply]
    ring
  have hfd0 : fderiv ℝ (gradient (globalObj scalarObj)) x₀ (quarticPenaltyGrad x₀) = 0 := by
    rw [hq, map_smul, fderiv_gradient_scalarObj]
    ext a b; simp [s2, x₀, ofScalar]
  have hg0 : gradient (globalObj scalarObj) x₀ = 0 := by
    ext a b; rw [gradient_globalObj_scalarObj]; simp [x₀, s1, s1Plus, ofScalar]
  have hq0 : quarticPenaltyGrad x₀ 0 0 = (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ 2 - 1) := by
    rw [hq]; simp [ofScalar]
  simp [hg0, hfd0, hq0]

private theorem gradient_meritFunc_scalarObj_diff_ge (γ : ℝ) {t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ 1 / 10) :
    (19 / 250 : ℝ) * Real.sqrt t - 4 * |γ| * t ≤
      (gradient (meritFunc γ (globalObj scalarObj)) (ofScalar (4 / 5 + t)) -
        gradient (meritFunc γ (globalObj scalarObj)) (ofScalar (4 / 5))) 0 0 := by
  have hg_c2 : ContDiff ℝ 2 (globalObj scalarObj) :=
    ((hasSmoothLocalObjectives_def 1 0 (1 / 2) scalarObj).mp scalarObj_smooth).2.2.2.1
  let u : ℝ := 4 / 5 + t
  let xt := ofScalar u
  have hu_lo : 4 / 5 ≤ u := by dsimp [u]; linarith
  have hu_hi : u ≤ 9 / 10 := by dsimp [u]; linarith
  have hq : quarticPenaltyGrad xt = (u * (u ^ 2 - 1)) • ofScalar 1 := by
    ext a b; fin_cases a; fin_cases b
    simp only [quarticPenaltyGrad_def, xt, u, ofScalar_apply, Matrix.mul_apply, Fin.sum_univ_one,
      Fin.isValue, Fin.zero_eta, Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply,
      ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    ring
  have hq00 : quarticPenaltyGrad xt 0 0 = u * (u ^ 2 - 1) := by
    rw [hq]; simp [ofScalar]
  have hs2t : s2 (xt 0 0 - 4 / 5) = Real.sqrt t := by
    have hxt : xt 0 0 - 4 / 5 = t := by simp [xt, u, ofScalar]
    rw [hxt, s2, abs_of_pos ht_pos]
    exact min_eq_right (Real.sqrt_le_one.mpr (by linarith))
  have hfd_t : fderiv ℝ (gradient (globalObj scalarObj)) xt (quarticPenaltyGrad xt) =
      ofScalar (u * (u ^ 2 - 1) * Real.sqrt t) := by
    rw [hq, map_smul, fderiv_gradient_scalarObj, hs2t]
    ext a b; simp [ofScalar]
  have hgt : gradient (globalObj scalarObj) xt = ofScalar (s1 t) := by
    rw [gradient_globalObj_scalarObj, show xt 0 0 - 4 / 5 = t by simp [xt, u, ofScalar]]
  have hs1_nn : 0 ≤ s1 t := by
    have ht1 : t ≤ 1 := by linarith
    simp only [s1, ht_pos.le, ↓reduceIte, s1Plus, ht1]
    positivity
  have h1 : (xt * (xtᵀ * ofScalar (s1 t)).symPart) 0 0 = u ^ 2 * s1 t := by
    simp [xt, Matrix.mul_apply, Matrix.symPart_apply, Matrix.transpose_apply]; ring
  have h2 : (ofScalar (s1 t) * (xtᵀ * xt - 1)) 0 0 = s1 t * (u ^ 2 - 1) := by
    simp only [xt, Matrix.mul_apply, Fin.sum_univ_one, Fin.isValue, ofScalar_apply,
      Matrix.sub_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte]
    ring
  rw [Matrix.sub_apply, gradient_meritFunc_scalarObj_at_four_fifths γ,
    gradient_meritFunc γ hg_c2 xt]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    hfd_t, hgt, hq00, h1, h2, ofScalar_apply]
  have hfirst : 0 ≤ (3 / 2 : ℝ) * (1 - u ^ 2) * s1 t := by
    have h1u : 0 ≤ (3 / 2 : ℝ) * (1 - u ^ 2) := by nlinarith
    exact mul_nonneg h1u hs1_nn
  have hhess_lo : (19 / 250 : ℝ) * Real.sqrt t ≤
      -(1 / 2 : ℝ) * (u * (u ^ 2 - 1) * Real.sqrt t) := by
    have hc : (19 / 250 : ℝ) ≤ (1 / 2 : ℝ) * u * (1 - u ^ 2) := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg t)
    linarith
  have hgam_abs : |γ * (u * (u ^ 2 - 1)) - γ * ((4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ 2 - 1))| ≤
      4 * |γ| * t := by
    have hid : γ * (u * (u ^ 2 - 1)) - γ * ((4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ 2 - 1)) =
        γ * t * (u ^ 2 + 4 / 5 * u + (4 / 5 : ℝ) ^ 2 - 1) := by
      have ht_u : t = u - 4 / 5 := by dsimp [u]; ring
      rw [ht_u]; ring
    have hpoly : |u ^ 2 + 4 / 5 * u + (4 / 5 : ℝ) ^ 2 - 1| ≤ 4 := by
      rw [abs_le]; constructor <;> nlinarith
    rw [hid, abs_mul, abs_mul, abs_of_pos ht_pos]
    calc |γ| * t * |u ^ 2 + 4 / 5 * u + (4 / 5 : ℝ) ^ 2 - 1|
        ≤ |γ| * t * 4 := by gcongr
      _ = 4 * |γ| * t := by ring
  have hgam_lo : -(4 * |γ| * t) ≤
      γ * (u * (u ^ 2 - 1)) - γ * ((4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ 2 - 1)) :=
    (abs_le.mp hgam_abs).1
  linarith

private theorem not_isSmoothOnWith_meritFunc_scalarObj (γ K : ℝ) :
    ¬ IsSmoothOnWith K (safetyRegion 1 1 (1 / 2)) (meritFunc γ (globalObj scalarObj)) := by
  intro hK
  obtain ⟨-, -, hlip, -⟩ := (isSmoothOnWith_def K (safetyRegion 1 1 (1 / 2)) _).mp hK
  let N : ℕ := max (Nat.ceil ((4 * |γ| + max K 0 + 1) * (250 / 19))) 4
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ 4)
  have hN_gt : (4 * |γ| + max K 0 + 1) * (250 / 19) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ 4))
  let t : ℝ := 1 / (N : ℝ) ^ 2
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 10 := by
    have h10 : (10 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by nlinarith)
  have hx₀_safe : ofScalar (4 / 5) ∈ safetyRegion 1 1 (1 / 2) := by
    simpa only [add_zero] using ofScalar_mem_safetyRegion_half le_rfl (by norm_num)
  have hxt_safe : ofScalar (4 / 5 + t) ∈ safetyRegion 1 1 (1 / 2) :=
    ofScalar_mem_safetyRegion_half ht_pos.le ht_le
  have hbound := hlip (ofScalar (4 / 5 + t)) hxt_safe (ofScalar (4 / 5)) hx₀_safe
  have hdiff_norm : ‖ofScalar (4 / 5 + t) - ofScalar (4 / 5)‖ = t := by
    rw [norm_mat1, Matrix.sub_apply, ofScalar_apply, ofScalar_apply, add_sub_cancel_left]
    exact abs_of_pos ht_pos
  have hgrad_le :=
    ((gradient_meritFunc_scalarObj_diff_ge γ ht_pos ht_le).trans (le_abs_self _)).trans
      ((norm_mat1 _).symm.le.trans (hbound.trans_eq (by rw [hdiff_norm])))
  have hsqrt_t : Real.sqrt t = 1 / (N : ℝ) := by
    rw [show t = (1 / (N : ℝ)) ^ 2 by dsimp [t]; ring, Real.sqrt_sq (by positivity)]
  have hK_lt : 4 * |γ| + K < (19 / 250 : ℝ) * (N : ℝ) := by
    have : 4 * |γ| + max K 0 + 1 ≤ (19 / 250 : ℝ) * (N : ℝ) := by linarith
    linarith [le_max_left K 0]
  have hlt : (4 * |γ| + K) * t < (19 / 250 : ℝ) * Real.sqrt t := by
    rw [hsqrt_t]
    calc (4 * |γ| + K) * t < ((19 / 250 : ℝ) * (N : ℝ)) * (1 / (N : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_right hK_lt ht_pos
      _ = (19 / 250 : ℝ) * (1 / (N : ℝ)) := by field_simp
  linarith

/-- Genuine-carrier counterexample showing that Proposition 3.5 item 1 (`\label{prop_L}`,
`root.tex:355`) and smoothness of `f + h` fail under the stated assumptions of `assump:Lip`
(`root.tex:293-302`, `f` is `C²` with `L`-Lipschitz gradient and bounded relative gradients) unless
the Hessian `x ↦ D(∇f)(x)` is locally Lipschitz (`HasLocallyLipschitzHessian`). On `1 × 1`
matrices (`d = r = 1`, `n = 2`, `ε = 1 / 2`, `L = 1`, `G = 0`), a global `C²` objective whose
second derivative behaves as `√|x - 4/5|` near `x₀ = 4 / 5 ∈ safetyRegion 1 1 (1 / 2)` violates
both `auxSmoothConst` smoothness of `f + h` and `meritSmoothConst` smoothness of `meritFunc γ f`
for every `γ : ℝ` and every `K : ℝ`. -/
theorem omittedLocallyLipschitzHessianCounterexample :
    ∃ (G_net : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ)
      (f : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ → ℝ),
      IsConnectedMixingNetwork G_net W ∧
      HasSmoothLocalObjectives 1 0 (1 / 2) f ∧
      ¬ HasLocallyLipschitzHessian (globalObj f) ∧
      (∀ K : ℝ, ¬ IsSmoothOnWith K (safetyRegion 1 1 (1 / 2))
        (fun x ↦ globalObj f x + meritAux (globalObj f) x)) ∧
      (∀ (γ K : ℝ), ¬ IsSmoothOnWith K (safetyRegion 1 1 (1 / 2))
        (meritFunc γ (globalObj f))) := by
  refine ⟨⊤, twoMix, scalarObj, twoMix_connected, scalarObj_smooth, ?_, ?_, ?_⟩
  · rw [hasLocallyLipschitzHessian_def]
    rintro ⟨-, -, hhess⟩
    obtain ⟨M, -, hM⟩ := hhess 1
    let N : ℕ := max (Nat.ceil M + 1) 4
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ 4)
    have hNM : M < (N : ℝ) :=
      (Nat.le_ceil M).trans_lt (Nat.cast_lt.mpr
        ((Nat.lt_succ_self _).trans_le (le_max_left _ 4)))
    let t : ℝ := 1 / (N : ℝ) ^ 2
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 / 10 := by
      have h10 : (10 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
      exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by nlinarith)
    have hsqrt_t : Real.sqrt t = 1 / (N : ℝ) := by
      rw [show t = (1 / (N : ℝ)) ^ 2 by dsimp [t]; ring, Real.sqrt_sq (by positivity)]
    have hx₀_ball : ofScalar (4 / 5) ∈ Metric.closedBall (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mat1]; norm_num [ofScalar]
    have hxt_ball : ofScalar (4 / 5 + t) ∈ Metric.closedBall (0 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_mat1, ofScalar_apply,
        abs_of_nonneg (by linarith)]
      linarith
    have hbd := hM (ofScalar (4 / 5 + t)) hxt_ball (ofScalar (4 / 5)) hx₀_ball (ofScalar 1)
    rw [fderiv_gradient_scalarObj, fderiv_gradient_scalarObj] at hbd
    have hdiff_norm : ‖ofScalar (4 / 5 + t) - ofScalar (4 / 5)‖ = t := by
      rw [norm_mat1, Matrix.sub_apply, ofScalar_apply, ofScalar_apply, add_sub_cancel_left]
      exact abs_of_pos ht_pos
    have h1_norm : ‖ofScalar (1 : ℝ)‖ = 1 := by rw [norm_mat1]; simp [ofScalar]
    have hs2t : s2 (ofScalar (4 / 5 + t) 0 0 - 4 / 5) = Real.sqrt t := by
      have hsub : ofScalar (4 / 5 + t) 0 0 - 4 / 5 = t := by simp [ofScalar]
      rw [hsub, s2, abs_of_pos ht_pos]
      exact min_eq_right (Real.sqrt_le_one.mpr (by linarith))
    have hs20 : s2 (ofScalar (4 / 5) 0 0 - 4 / 5) = 0 := by simp [s2, ofScalar]
    rw [hs2t, hs20, hdiff_norm, h1_norm, mul_one] at hbd
    have hlhs : ‖ofScalar (Real.sqrt t) - ofScalar (0 : ℝ)‖ = 1 / (N : ℝ) := by
      rw [norm_mat1]; simp [ofScalar, hsqrt_t]
    rw [hlhs] at hbd
    have hlt : M * t < 1 / (N : ℝ) := by
      calc M * t < (N : ℝ) * (1 / (N : ℝ) ^ 2) := mul_lt_mul_of_pos_right hNM ht_pos
        _ = 1 / (N : ℝ) := by field_simp
    linarith
  · intro K hK
    have hmerit0 : (fun x ↦ globalObj scalarObj x + meritAux (globalObj scalarObj) x) =
        meritFunc 0 (globalObj scalarObj) := funext fun x ↦ by simp [meritFunc_def]
    rw [hmerit0] at hK
    exact not_isSmoothOnWith_meritFunc_scalarObj 0 K hK
  · intro γ K hK
    exact not_isSmoothOnWith_meritFunc_scalarObj γ K hK

end Papers.arxiv_2405_11590

end

end
