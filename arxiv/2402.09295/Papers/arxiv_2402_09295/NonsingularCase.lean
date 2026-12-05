module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, Sara Pollock, Leo G. Rebholz,
   "Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with Applications
   to Fluid Problems", arXiv:2402.09295, https://arxiv.org/abs/2402.09295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09295.Defs
public import PaperLib.Analysis.Calculus.SecondOrderTaylor

import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Local Quadratic Convergence of Adaptive Safeguarded Newton-Anderson in the Nonsingular Case

This module formalizes the local nonsingular convergence analysis of the adaptive
$\gamma$-safeguarded depth-$1$ Newton-Anderson algorithm $\gamma\mathrm{NAA}(\hat{r})$ from
Section 3 of *Analysis of an Adaptive Safeguarded Newton-Anderson Algorithm of Depth One with
Applications to Fluid Problems* (`arXiv:2402.09295`), using only standard Lean axioms.

## Main declarations

- `local_nonsingular_newton_bounds`: local invertibility of $f'(x)$, quadratic Newton residual
  bound $\|x + w(x) - x^*\| \le C_2 \|x - x^*\|^2$, and two-sided Newton step norm bounds
  $\frac{1}{2}\|x - x^*\| \le \|w(x)\| \le \frac{3}{2}\|x - x^*\|$ near a nonsingular root $x^*$.
- `stepNormRatio_le_of_step_bounds`: local step-norm ratio bound
  $\eta_{k+1} = \|w_{k+1}\| / \|w_k\| \le 3 \|e_k\| / \|e_{k-1}\|$.
- `lemma_gammabound_eq_one`, `lemma_gammabound_lt_one_eq`, `lemma_gammabound_lt_one`,
  `lemma_gammabound_unified`: sharp bounds on $|\lambda_{k+1}\gamma_{k+1}|$ in Algorithm 6
  (Lemma 3.1, `\label{lem:gammabound}`).
- `theorem_nonsing_case`, `theorem_nonsing_case_unified`: local proximity of the safeguarded
  iterate $x_{k+1}^{\mathrm{NA}}$ to the standard Newton iterate $x_{k+1}^{\mathrm{Newt}}$
  (Theorem 3.2, `\label{thm:nonsing-case}`).
- `corollary_localquad`: recovery of local quadratic convergence
  $\|e_{k+1}\| \le \left(\frac{C_1}{1 - \hat{r}^2} + C_2\right)\|e_k\|^2$ when
  $\|e_k\| < \|e_{k-1}\|$ and $\eta_{k+1} < \hat{r}$ (Corollary 3.1, `\label{cor:localquad}`).
- `exists_nonsingular_localquad_witness`: explicit non-vacuity witness on $\mathbb{R}^2$.

## Source correspondence

- Lemma 3.1 (`\label{lem:gammabound}`, `\label{eq:gammabound1}`, `\label{eq:gammabound2}`,
  `DaPoRe24_ACSE.tex:776-826`): `lemma_gammabound_eq_one`, `lemma_gammabound_lt_one_eq`,
  `lemma_gammabound_lt_one`, `lemma_gammabound_unified`.
- Theorem 3.2 (`\label{thm:nonsing-case}`, `DaPoRe24_ACSE.tex:832-867`): `theorem_nonsing_case`,
  `theorem_nonsing_case_unified`.
- Corollary 3.1 (`\label{cor:localquad}`, `DaPoRe24_ACSE.tex:873-894`): `corollary_localquad`.
-/

open scoped ContDiff

public section

namespace Papers.arxiv_2402_09295

section LocalNewton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma isUnit_inverse_apply_self {A : E →L[ℝ] E} (hA : IsUnit A) (v : E) :
    A.inverse (A v) = v := by
  rcases hA with ⟨u, rfl⟩
  rw [← ContinuousLinearMap.ringInverse_eq_inverse, Ring.inverse_unit]
  exact congrArg (fun T : E →L[ℝ] E ↦ T v) u.inv_mul

private lemma isUnit_apply_inverse {A : E →L[ℝ] E} (hA : IsUnit A) (v : E) :
    A (A.inverse v) = v := by
  rcases hA with ⟨u, rfl⟩
  rw [← ContinuousLinearMap.ringInverse_eq_inverse, Ring.inverse_unit]
  exact congrArg (fun T : E →L[ℝ] E ↦ T v) u.mul_inv

private lemma exists_ball_isUnit_and_inverse_norm_le [CompleteSpace E] {f : E → E} {xStar : E}
    (hf : ContDiff ℝ 3 f) (hunit : IsUnit (fderiv ℝ f xStar)) :
    ∃ ρ₁ > 0, ∀ x ∈ Metric.ball xStar ρ₁,
      IsUnit (fderiv ℝ f x) ∧ ‖(fderiv ℝ f x).inverse‖ ≤ ‖(fderiv ℝ f xStar).inverse‖ + 1 := by
  rcases hunit with ⟨uStar, huStar⟩
  have hopen : {A : E →L[ℝ] E | IsUnit A} ∈ nhds (fderiv ℝ f xStar) :=
    Units.isOpen.mem_nhds ⟨uStar, huStar⟩
  have hinv_cont : ContinuousAt ContinuousLinearMap.inverse (fderiv ℝ f xStar) := by
    rw [← ContinuousLinearMap.ringInverse_eq_inverse, ← huStar]
    exact NormedRing.inverse_continuousAt uStar
  have hnorm_nhds :
      {A : E →L[ℝ] E | ‖A.inverse‖ < ‖(fderiv ℝ f xStar).inverse‖ + 1} ∈
        nhds (fderiv ℝ f xStar) :=
    (continuous_norm.continuousAt.comp hinv_cont).eventually
      (gt_mem_nhds (by dsimp only [Function.comp_def]; linarith))
  have hf'_cont : ContinuousAt (fderiv ℝ f) xStar :=
    ((hf.fderiv_right (m := 1) (by norm_num)).continuous).continuousAt
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff.mp
    (hf'_cont.eventually (Filter.inter_mem hopen hnorm_nhds))
  refine ⟨ρ₁, hρ₁, fun x hx ↦ ?_⟩
  obtain ⟨hu, hn⟩ := hball (Metric.mem_ball.mp hx)
  exact ⟨hu, hn.le⟩

private lemma exists_ball_first_order_taylor_le [CompleteSpace E] {f : E → E} {xStar : E}
    (hf : ContDiff ℝ 3 f) :
    ∃ ρ₂ > 0, ∃ L > 0, ∀ x ∈ Metric.ball xStar ρ₂,
      ‖f xStar - f x - fderiv ℝ f x (xStar - x)‖ ≤ L * ‖x - xStar‖ ^ 2 := by
  have hf₂ : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((hf₂.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont2.continuousAt 1 zero_lt_one
  let M₂ : ℝ := ‖fderiv ℝ (fderiv ℝ f) xStar‖ + 1
  have hM₂_pos : 0 < M₂ := by positivity
  let L : ℝ := 1 + (1 / 2 : ℝ) * M₂
  refine ⟨ρ₂, hρ₂, L, by positivity, fun x hx ↦ ?_⟩
  have hx_dist : ‖x - xStar‖ < ρ₂ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hx_hess_diff : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar‖ ≤ 1 := by
    have hd := hball₂ hx
    rw [dist_eq_norm] at hd
    exact hd.le
  have hx_hess : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M₂ := by
    have htri := norm_le_insert' (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) xStar)
    linarith
  have hosc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + t • (xStar - x)) - fderiv ℝ (fderiv ℝ f) x‖ ≤ 2 := fun t ht ↦ by
    have hseg_sub : (x + t • (xStar - x)) - xStar = (1 - t) • (x - xStar) := by module
    have hseg_dist : dist (x + t • (xStar - x)) xStar < ρ₂ := by
      rw [dist_eq_norm, hseg_sub, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      calc (1 - t) * ‖x - xStar‖ ≤ 1 * ‖x - xStar‖ :=
            mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)
        _ < ρ₂ := by linarith
    have hd := hball₂ (Metric.mem_ball.mpr hseg_dist)
    rw [dist_eq_norm] at hd
    calc ‖fderiv ℝ (fderiv ℝ f) (x + t • (xStar - x)) - fderiv ℝ (fderiv ℝ f) x‖
        ≤ ‖fderiv ℝ (fderiv ℝ f) (x + t • (xStar - x)) - fderiv ℝ (fderiv ℝ f) xStar‖ +
            ‖fderiv ℝ (fderiv ℝ f) xStar - fderiv ℝ (fderiv ℝ f) x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖fderiv ℝ (fderiv ℝ f) (x + t • (xStar - x)) - fderiv ℝ (fderiv ℝ f) xStar‖ +
            ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) xStar‖ := by
          rw [norm_sub_rev (fderiv ℝ (fderiv ℝ f) xStar)]
      _ ≤ 1 + 1 := add_le_add hd.le hx_hess_diff
      _ = 2 := by norm_num
  have hrem : ‖ContDiff.taylorRemainder2 f x (xStar - x)‖ ≤ ‖x - xStar‖ ^ 2 := by
    have hb := ContDiff.norm_taylorRemainder2_le_of_norm_fderiv_two_sub_le hf₂ hosc
    rw [norm_sub_rev] at hb
    linarith
  have hident : f xStar - f x - fderiv ℝ f x (xStar - x) =
      ContDiff.taylorRemainder2 f x (xStar - x) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x (xStar - x) (xStar - x) := by
    rw [ContDiff.taylorRemainder2_def, add_sub_cancel]
    abel
  have hquad : ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x (xStar - x) (xStar - x)‖ ≤
      (1 / 2 : ℝ) * M₂ * ‖x - xStar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hb1 : ‖fderiv ℝ (fderiv ℝ f) x (xStar - x) (xStar - x)‖ ≤
        ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖xStar - x‖ ^ 2 := by
      calc ‖fderiv ℝ (fderiv ℝ f) x (xStar - x) (xStar - x)‖
          ≤ ‖fderiv ℝ (fderiv ℝ f) x (xStar - x)‖ * ‖xStar - x‖ :=
            (fderiv ℝ (fderiv ℝ f) x (xStar - x)).le_opNorm _
        _ ≤ (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖xStar - x‖) * ‖xStar - x‖ :=
            mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) x).le_opNorm _) (norm_nonneg _)
        _ = ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖xStar - x‖ ^ 2 := by ring
    rw [norm_sub_rev] at hb1
    calc (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ f) x (xStar - x) (xStar - x)‖
        ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ f) x‖ * ‖x - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ ≤ (1 / 2 : ℝ) * (M₂ * ‖x - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hx_hess (sq_nonneg _))
            (by positivity)
      _ = (1 / 2 : ℝ) * M₂ * ‖x - xStar‖ ^ 2 := by ring
  rw [hident]
  calc ‖ContDiff.taylorRemainder2 f x (xStar - x) +
          (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x (xStar - x) (xStar - x)‖
      ≤ ‖ContDiff.taylorRemainder2 f x (xStar - x)‖ +
          ‖(1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) x (xStar - x) (xStar - x)‖ := norm_add_le _ _
    _ ≤ ‖x - xStar‖ ^ 2 + (1 / 2 : ℝ) * M₂ * ‖x - xStar‖ ^ 2 := add_le_add hrem hquad
    _ = L * ‖x - xStar‖ ^ 2 := by dsimp [L]; ring

/-- Local nonsingular Newton bounds near a root `xStar` where `fderiv ℝ f xStar` is invertible:
there exist `ρ > 0` and `C₂ > 0` such that on `Metric.ball xStar ρ`, `fderiv ℝ f x` is invertible,
`‖newtonNext f x - xStar‖ ≤ C₂ * ‖x - xStar‖ ^ 2`, and
`(1 / 2) * ‖x - xStar‖ ≤ ‖newtonStep f x‖ ≤ (3 / 2) * ‖x - xStar‖`. -/
theorem local_nonsingular_newton_bounds [CompleteSpace E] {f : E → E} {xStar : E}
    (hf : ContDiff ℝ 3 f) (hxStar : f xStar = 0) (hunit : IsUnit (fderiv ℝ f xStar)) :
    ∃ ρ > 0, ∃ C₂ > 0, ∀ x ∈ Metric.ball xStar ρ,
      IsUnit (fderiv ℝ f x) ∧
      ‖newtonNext f x - xStar‖ ≤ C₂ * ‖x - xStar‖ ^ 2 ∧
      (1 / 2 : ℝ) * ‖x - xStar‖ ≤ ‖newtonStep f x‖ ∧
      ‖newtonStep f x‖ ≤ (3 / 2 : ℝ) * ‖x - xStar‖ := by
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := exists_ball_isUnit_and_inverse_norm_le hf hunit
  obtain ⟨ρ₂, hρ₂, L, hL, hball₂⟩ := exists_ball_first_order_taylor_le hf
  let B : ℝ := ‖(fderiv ℝ f xStar).inverse‖ + 1
  have hB : 0 < B := by positivity
  let C₂ : ℝ := B * L
  have hC₂ : 0 < C₂ := mul_pos hB hL
  let ρ : ℝ := min (min ρ₁ ρ₂) (1 / (2 * C₂))
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) (by positivity)
  refine ⟨ρ, hρ, C₂, hC₂, fun x hx ↦ ?_⟩
  have hx_dist : ‖x - xStar‖ < ρ := by simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hx₁ : x ∈ Metric.ball xStar ρ₁ := Metric.mem_ball.mpr
    ((Metric.mem_ball.mp hx).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hx₂ : x ∈ Metric.ball xStar ρ₂ := Metric.mem_ball.mpr
    ((Metric.mem_ball.mp hx).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hu, hinv⟩ := hball₁ x hx₁
  have htay := hball₂ x hx₂
  have herr_eq : newtonNext f x - xStar =
      (fderiv ℝ f x).inverse (f xStar - f x - fderiv ℝ f x (xStar - x)) := by
    have hlin : f xStar - f x - fderiv ℝ f x (xStar - x) =
        fderiv ℝ f x (x - xStar) - f x := by
      have hneg : xStar - x = -(x - xStar) := (neg_sub x xStar).symm
      rw [hxStar, hneg, map_neg]
      abel
    rw [hlin, map_sub, isUnit_inverse_apply_self hu, newtonNext_apply, newtonStep_apply]
    abel
  have hquad : ‖newtonNext f x - xStar‖ ≤ C₂ * ‖x - xStar‖ ^ 2 := by
    rw [herr_eq]
    calc ‖(fderiv ℝ f x).inverse (f xStar - f x - fderiv ℝ f x (xStar - x))‖
        ≤ ‖(fderiv ℝ f x).inverse‖ * ‖f xStar - f x - fderiv ℝ f x (xStar - x)‖ :=
          (fderiv ℝ f x).inverse.le_opNorm _
      _ ≤ B * (L * ‖x - xStar‖ ^ 2) :=
          mul_le_mul hinv htay (norm_nonneg _) hB.le
      _ = C₂ * ‖x - xStar‖ ^ 2 := by dsimp [C₂]; ring
  have hhalf_step : ‖newtonNext f x - xStar‖ ≤ (1 / 2 : ℝ) * ‖x - xStar‖ := by
    have hsmall : C₂ * ‖x - xStar‖ ≤ 1 / 2 := by
      have hle : ‖x - xStar‖ ≤ 1 / (2 * C₂) := hx_dist.le.trans (min_le_right _ _)
      calc C₂ * ‖x - xStar‖ ≤ C₂ * (1 / (2 * C₂)) := mul_le_mul_of_nonneg_left hle hC₂.le
        _ = 1 / 2 := by field_simp [hC₂.ne']
    calc ‖newtonNext f x - xStar‖ ≤ C₂ * ‖x - xStar‖ ^ 2 := hquad
      _ = (C₂ * ‖x - xStar‖) * ‖x - xStar‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x - xStar‖ := mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)
  have hstep_decomp : newtonStep f x = (newtonNext f x - xStar) - (x - xStar) := by
    rw [newtonNext_apply]; abel
  have hstep_upper : ‖newtonStep f x‖ ≤ (3 / 2 : ℝ) * ‖x - xStar‖ := by
    rw [hstep_decomp]
    have hsub := norm_sub_le (newtonNext f x - xStar) (x - xStar)
    linarith
  have hstep_lower : (1 / 2 : ℝ) * ‖x - xStar‖ ≤ ‖newtonStep f x‖ := by
    have htri : ‖x - xStar‖ ≤ ‖newtonStep f x‖ + ‖newtonNext f x - xStar‖ := by
      have heq : x - xStar = (newtonNext f x - xStar) - newtonStep f x := by
        rw [hstep_decomp]; abel
      rw [heq]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    linarith
  exact ⟨hu, hquad, hstep_lower, hstep_upper⟩

/-- Local step-norm ratio estimate `η_{k+1} = ‖w_{k+1}‖ / ‖w_k‖ ≤ 3 * (‖e_k‖ / ‖e_{k-1}‖)`
from two-sided Newton step norm bounds. -/
theorem stepNormRatio_le_of_step_bounds {f : E → E} {xStar x₁ x₀ : E}
    (h₁ : ‖newtonStep f x₁‖ ≤ (3 / 2 : ℝ) * ‖x₁ - xStar‖)
    (h₀_low : (1 / 2 : ℝ) * ‖x₀ - xStar‖ ≤ ‖newtonStep f x₀‖)
    (h₀_high : ‖newtonStep f x₀‖ ≤ (3 / 2 : ℝ) * ‖x₀ - xStar‖) :
    stepNormRatio (newtonStep f x₁) (newtonStep f x₀) ≤
      3 * (‖x₁ - xStar‖ / ‖x₀ - xStar‖) := by
  rw [stepNormRatio_apply]
  by_cases hx₀ : x₀ = xStar
  · rw [hx₀] at h₀_high ⊢
    have hw₀ : ‖newtonStep f xStar‖ = 0 := by
      have : ‖newtonStep f xStar‖ ≤ 0 := by simpa using h₀_high
      exact le_antisymm this (norm_nonneg _)
    rw [hw₀]
    simp
  · have he₀_pos : 0 < ‖x₀ - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx₀)
    have hw₀_pos : 0 < ‖newtonStep f x₀‖ := by linarith
    calc ‖newtonStep f x₁‖ / ‖newtonStep f x₀‖
        ≤ ((3 / 2 : ℝ) * ‖x₁ - xStar‖) / ((1 / 2 : ℝ) * ‖x₀ - xStar‖) :=
          div_le_div₀ (by positivity) h₁ (by positivity) h₀_low
      _ = 3 * (‖x₁ - xStar‖ / ‖x₀ - xStar‖) := by ring

end LocalNewton

section SafeguardBounds

variable {E : Type*} [NormedAddCommGroup E]

private lemma adaptiveBeta_nonneg {rHat : ℝ} (hrHat : 0 < rHat) (w₂ w₁ : E) :
    0 ≤ adaptiveBeta rHat w₂ w₁ := by
  rw [adaptiveBeta_apply, adaptiveTol_apply, stepNormRatio_apply]
  exact mul_nonneg (le_min (div_nonneg (norm_nonneg _) (norm_nonneg _)) hrHat.le)
    (div_nonneg (norm_nonneg _) (norm_nonneg _))

private lemma adaptiveBeta_lt_one {rHat : ℝ} (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1)
    {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ < 1) :
    adaptiveBeta rHat w₂ w₁ < 1 := by
  have hη0 : 0 ≤ stepNormRatio w₂ w₁ := by
    rw [stepNormRatio_apply]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hr_le : adaptiveTol rHat w₂ w₁ ≤ rHat := min_le_right _ _
  have hr0 : 0 ≤ adaptiveTol rHat w₂ w₁ := le_min hη0 hrHat0.le
  rw [adaptiveBeta_apply]
  calc adaptiveTol rHat w₂ w₁ * stepNormRatio w₂ w₁
      ≤ rHat * stepNormRatio w₂ w₁ := mul_le_mul_of_nonneg_right hr_le hη0
    _ ≤ rHat * 1 := mul_le_mul_of_nonneg_left hη.le hrHat0.le
    _ < 1 := by linarith

private lemma one_sub_adaptiveBeta_le_one_add_sign_mul {rHat : ℝ} (hrHat : 0 < rHat)
    (w₂ w₁ : E) (γ : ℝ) :
    1 - adaptiveBeta rHat w₂ w₁ ≤ 1 + realSign γ * adaptiveBeta rHat w₂ w₁ := by
  have hβ0 : 0 ≤ adaptiveBeta rHat w₂ w₁ := adaptiveBeta_nonneg hrHat w₂ w₁
  have hs : -1 ≤ realSign γ := by
    rw [realSign_def]
    split_ifs <;> norm_num
  nlinarith

private lemma adaptiveGammaSafeguardFactor_eq_ite {rHat : ℝ} (w₂ w₁ : E) (γ : ℝ) :
    adaptiveGammaSafeguardFactor rHat w₂ w₁ γ =
      if γ = 0 ∨ 1 ≤ γ then 0
      else if adaptiveBeta rHat w₂ w₁ < |γ| / |1 - γ| then
        adaptiveBeta rHat w₂ w₁ / (γ * (adaptiveBeta rHat w₂ w₁ + realSign γ))
      else 1 := by
  rw [adaptiveGammaSafeguardFactor_apply, gammaSafeguardFactor_apply, adaptiveBeta_apply,
    stepNormRatio_apply]

private lemma adaptiveGammaSafeguardFactor_lt_one_of_trig {rHat : ℝ} (hrHat0 : 0 < rHat)
    (hrHat1 : rHat < 1) {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ < 1) {γ : ℝ}
    (hγ0 : γ ≠ 0) (hγ1 : γ < 1)
    (htrig : adaptiveBeta rHat w₂ w₁ < |γ| / |1 - γ|) :
    adaptiveGammaSafeguardFactor rHat w₂ w₁ γ =
      adaptiveBeta rHat w₂ w₁ / (γ * (adaptiveBeta rHat w₂ w₁ + realSign γ)) ∧
    adaptiveGammaSafeguardFactor rHat w₂ w₁ γ < 1 := by
  have hβ0 : 0 ≤ adaptiveBeta rHat w₂ w₁ := adaptiveBeta_nonneg hrHat0 w₂ w₁
  have hβ1 : adaptiveBeta rHat w₂ w₁ < 1 := adaptiveBeta_lt_one hrHat0 hrHat1 hη
  have hnotbad : ¬(γ = 0 ∨ 1 ≤ γ) := by push Not; exact ⟨hγ0, hγ1⟩
  have hlam : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ =
      adaptiveBeta rHat w₂ w₁ / (γ * (adaptiveBeta rHat w₂ w₁ + realSign γ)) := by
    rw [adaptiveGammaSafeguardFactor_eq_ite,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnotbad h),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h htrig)]
  refine ⟨hlam, ?_⟩
  rw [hlam]
  have h1γ : 0 < |1 - γ| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hγ1))
  rw [lt_div_iff₀ h1γ] at htrig
  rcases lt_or_gt_of_ne hγ0 with hγneg | hγpos
  · have hs : realSign γ = -1 := realSign_of_neg hγneg
    rw [abs_of_neg hγneg, abs_of_pos (sub_pos.mpr hγ1)] at htrig
    have hden : 0 < γ * (adaptiveBeta rHat w₂ w₁ + realSign γ) := by rw [hs]; nlinarith
    rw [div_lt_one hden, hs]
    nlinarith
  · have hs : realSign γ = 1 := realSign_of_pos hγpos
    rw [abs_of_pos hγpos, abs_of_pos (sub_pos.mpr hγ1)] at htrig
    have hden : 0 < γ * (adaptiveBeta rHat w₂ w₁ + realSign γ) := by rw [hs]; positivity
    rw [div_lt_one hden, hs]
    nlinarith

/-- Lemma 3.1 (`\label{lem:gammabound}`, `\label{eq:gammabound1}`): when `λ_{k+1} = 1` and
`η_{k+1} < 1`, `|λ_{k+1} γ_{k+1}| ≤ β_{k+1} / (1 - β_{k+1})`. -/
theorem lemma_gammabound_eq_one {rHat : ℝ} (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1)
    {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ < 1) {γ : ℝ}
    (hlam : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ = 1) :
    |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| ≤
      adaptiveBeta rHat w₂ w₁ / (1 - adaptiveBeta rHat w₂ w₁) := by
  by_cases hbad : γ = 0 ∨ 1 ≤ γ
  · exfalso
    rw [adaptiveGammaSafeguardFactor_eq_ite,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hbad)] at hlam
    norm_num at hlam
  · push Not at hbad
    by_cases htrig : adaptiveBeta rHat w₂ w₁ < |γ| / |1 - γ|
    · have hlt :=
        (adaptiveGammaSafeguardFactor_lt_one_of_trig hrHat0 hrHat1 hη hbad.1 hbad.2 htrig).2
      linarith
    · push Not at htrig
      rw [hlam, one_mul]
      have hβ0 : 0 ≤ adaptiveBeta rHat w₂ w₁ := adaptiveBeta_nonneg hrHat0 w₂ w₁
      have hβ1 : adaptiveBeta rHat w₂ w₁ < 1 := adaptiveBeta_lt_one hrHat0 hrHat1 hη
      have h1γ : 0 < |1 - γ| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hbad.2))
      have htri : |γ| ≤ adaptiveBeta rHat w₂ w₁ * (1 + |γ|) := by
        calc |γ| ≤ adaptiveBeta rHat w₂ w₁ * |1 - γ| := (div_le_iff₀ h1γ).mp htrig
          _ ≤ adaptiveBeta rHat w₂ w₁ * (|1| + |γ|) :=
              mul_le_mul_of_nonneg_left (abs_sub 1 γ) hβ0
          _ = adaptiveBeta rHat w₂ w₁ * (1 + |γ|) := by simp
      rw [le_div_iff₀ (sub_pos.mpr hβ1)]
      nlinarith

/-- Lemma 3.1 (`\label{lem:gammabound}`, `\label{eq:gammabound2}`): when `λ_{k+1} < 1`,
`γ_{k+1} ≠ 0`, `γ_{k+1} < 1`, and `η_{k+1} < 1`,
`|λ_{k+1} γ_{k+1}| = β_{k+1} / (1 + sign(γ_{k+1}) β_{k+1})`. -/
theorem lemma_gammabound_lt_one_eq {rHat : ℝ} (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1)
    {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ < 1) {γ : ℝ} (hγ0 : γ ≠ 0) (hγ1 : γ < 1)
    (hlam : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ < 1) :
    |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| =
      adaptiveBeta rHat w₂ w₁ / (1 + realSign γ * adaptiveBeta rHat w₂ w₁) := by
  have hnotbad : ¬(γ = 0 ∨ 1 ≤ γ) := by push Not; exact ⟨hγ0, hγ1⟩
  by_cases htrig : adaptiveBeta rHat w₂ w₁ < |γ| / |1 - γ|
  · obtain ⟨hlam_eq, _⟩ :=
      adaptiveGammaSafeguardFactor_lt_one_of_trig hrHat0 hrHat1 hη hγ0 hγ1 htrig
    rw [hlam_eq]
    set β := adaptiveBeta rHat w₂ w₁
    have hβ0 : 0 ≤ β := adaptiveBeta_nonneg hrHat0 w₂ w₁
    have hβ1 : β < 1 := adaptiveBeta_lt_one hrHat0 hrHat1 hη
    rcases lt_or_gt_of_ne hγ0 with hγneg | hγpos
    · have hs : realSign γ = -1 := realSign_of_neg hγneg
      have hden1 : γ * (β + -1) ≠ 0 := mul_ne_zero hγ0 (by linarith)
      have hden2 : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'
      have hprod : β / (γ * (β + realSign γ)) * γ = -(β / (1 - β)) := by
        rw [hs, div_mul_eq_mul_div, div_eq_iff hden1, ← neg_div, div_mul_eq_mul_div,
          eq_div_iff hden2]
        ring
      rw [hprod, abs_neg, abs_of_nonneg (div_nonneg hβ0 (sub_pos.mpr hβ1).le), hs]
      ring
    · have hs : realSign γ = 1 := realSign_of_pos hγpos
      have hprod : β / (γ * (β + realSign γ)) * γ = β / (1 + β) := by
        rw [hs]
        field_simp [hγ0, (by linarith : (0 : ℝ) < 1 + β).ne']
        ring
      rw [hprod, abs_of_nonneg (div_nonneg hβ0 (by linarith)), hs]
      ring
  · exfalso
    rw [adaptiveGammaSafeguardFactor_eq_ite,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hnotbad h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (htrig h)] at hlam
    linarith

/-- Unified inequality version of Lemma 3.1 (`\label{eq:gammabound2}`) for all `λ_{k+1} < 1`
(including boundary values `γ_{k+1} = 0` or `γ_{k+1} ≥ 1` where `λ_{k+1} = 0`):
`|λ_{k+1} γ_{k+1}| ≤ β_{k+1} / (1 + sign(γ_{k+1}) β_{k+1})`. -/
theorem lemma_gammabound_lt_one {rHat : ℝ} (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1)
    {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ < 1) {γ : ℝ}
    (hlam : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ < 1) :
    |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| ≤
      adaptiveBeta rHat w₂ w₁ / (1 + realSign γ * adaptiveBeta rHat w₂ w₁) := by
  by_cases hbad : γ = 0 ∨ 1 ≤ γ
  · have hlam0 : adaptiveGammaSafeguardFactor rHat w₂ w₁ γ = 0 := by
      rw [adaptiveGammaSafeguardFactor_eq_ite,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hbad)]
    rw [hlam0, zero_mul, abs_zero]
    have hβ0 : 0 ≤ adaptiveBeta rHat w₂ w₁ := adaptiveBeta_nonneg hrHat0 w₂ w₁
    have hβ1 : adaptiveBeta rHat w₂ w₁ < 1 := adaptiveBeta_lt_one hrHat0 hrHat1 hη
    have hden : 0 < 1 + realSign γ * adaptiveBeta rHat w₂ w₁ :=
      lt_of_lt_of_le (sub_pos.mpr hβ1) (one_sub_adaptiveBeta_le_one_add_sign_mul hrHat0 w₂ w₁ γ)
    exact div_nonneg hβ0 hden.le
  · push Not at hbad
    exact (lemma_gammabound_lt_one_eq hrHat0 hrHat1 hη hbad.1 hbad.2 hlam).le

private lemma adaptiveGammaSafeguardFactor_le_one {rHat : ℝ} (hrHat0 : 0 < rHat)
    (hrHat1 : rHat < 1) {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ < 1) (γ : ℝ) :
    adaptiveGammaSafeguardFactor rHat w₂ w₁ γ ≤ 1 := by
  by_cases hbad : γ = 0 ∨ 1 ≤ γ
  · rw [adaptiveGammaSafeguardFactor_eq_ite,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h hbad)]
    exact zero_le_one
  · push Not at hbad
    by_cases htrig : adaptiveBeta rHat w₂ w₁ < |γ| / |1 - γ|
    · exact (adaptiveGammaSafeguardFactor_lt_one_of_trig hrHat0 hrHat1 hη hbad.1 hbad.2 htrig).2.le
    · rw [adaptiveGammaSafeguardFactor_eq_ite,
        ite_eq_right_iff.mpr fun h ↦ False.elim (not_or.mpr ⟨hbad.1, not_le.mpr hbad.2⟩ h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (htrig h)]

/-- Combined bound from Lemma 3.1: whenever `η_{k+1} < 1` and `0 < rHat < 1`,
`|λ_{k+1} γ_{k+1}| ≤ β_{k+1} / (1 - β_{k+1})` unconditionally for every `γ_{k+1} : ℝ`. -/
theorem lemma_gammabound_unified {rHat : ℝ} (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1)
    {w₂ w₁ : E} (hη : stepNormRatio w₂ w₁ < 1) (γ : ℝ) :
    |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| ≤
      adaptiveBeta rHat w₂ w₁ / (1 - adaptiveBeta rHat w₂ w₁) := by
  rcases eq_or_lt_of_le (adaptiveGammaSafeguardFactor_le_one hrHat0 hrHat1 hη γ) with
    hlam_eq | hlam_lt
  · exact lemma_gammabound_eq_one hrHat0 hrHat1 hη hlam_eq
  · have h1 := lemma_gammabound_lt_one hrHat0 hrHat1 hη hlam_lt
    have hβ0 : 0 ≤ adaptiveBeta rHat w₂ w₁ := adaptiveBeta_nonneg hrHat0 w₂ w₁
    have hβ1 : adaptiveBeta rHat w₂ w₁ < 1 := adaptiveBeta_lt_one hrHat0 hrHat1 hη
    have hden_le := one_sub_adaptiveBeta_le_one_add_sign_mul hrHat0 w₂ w₁ γ
    exact h1.trans (div_le_div_of_nonneg_left hβ0 (sub_pos.mpr hβ1) hden_le)

end SafeguardBounds

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma adaptiveGammaSafeguardStep_sub_newtonNext (f : E → E) (rHat : ℝ) (x₁ x₀ : E) :
    let w₂ := newtonStep f x₁
    let w₁ := newtonStep f x₀
    let γ := na1Gamma w₂ w₁
    adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ - newtonNext f x₁ =
      -((adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ) •
        (newtonNext f x₁ - newtonNext f x₀)) := by
  dsimp only
  rw [adaptiveGammaSafeguardStep_apply, newtonNext_apply, newtonNext_apply]
  have hdiff : x₁ - x₀ + newtonStep f x₁ - newtonStep f x₀ =
      (x₁ + newtonStep f x₁) - (x₀ + newtonStep f x₀) := by abel
  rw [hdiff]
  abel

/-- Theorem 3.2 (`\label{thm:nonsing-case}`, `DaPoRe24_ACSE.tex:832-846`): if `f'(x^*)` is
nonsingular and `0 < rHat < 1`, there exist `ρ > 0` and `C > 0` such that for all
`x_k, x_{k-1} ∈ Metric.ball xStar ρ` with `η_{k+1} < 1`,
- when `λ_{k+1} = 1`,
  `‖x_{k+1}^{NA} - x_{k+1}^{Newt}‖ ≤ C (β_{k+1} / (1 - β_{k+1})) max{‖e_k‖^2, ‖e_{k-1}‖^2}`;
- when `λ_{k+1} < 1`,
  `‖x_{k+1}^{NA} - x_{k+1}^{Newt}‖ ≤
    C (β_{k+1} / (1 + sign(γ_{k+1}) β_{k+1})) max{‖e_k‖^2, ‖e_{k-1}‖^2}`. -/
theorem theorem_nonsing_case [CompleteSpace E] {f : E → E} {xStar : E} {rHat : ℝ}
    (hf : ContDiff ℝ 3 f) (hxStar : f xStar = 0) (hunit : IsUnit (fderiv ℝ f xStar))
    (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ x₁ x₀ : E,
      x₁ ∈ Metric.ball xStar ρ →
      x₀ ∈ Metric.ball xStar ρ →
      stepNormRatio (newtonStep f x₁) (newtonStep f x₀) < 1 →
        let w₂ := newtonStep f x₁
        let w₁ := newtonStep f x₀
        let γ := na1Gamma w₂ w₁
        let lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
        let β := adaptiveBeta rHat w₂ w₁
        let xNext := adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ
        (lam = 1 →
          ‖xNext - newtonNext f x₁‖ ≤
            C * (β / (1 - β)) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2)) ∧
        (lam < 1 →
          ‖xNext - newtonNext f x₁‖ ≤
            C * (β / (1 + realSign γ * β)) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2)) := by
  obtain ⟨ρ, hρ, C₂, hC₂, hball⟩ := local_nonsingular_newton_bounds hf hxStar hunit
  refine ⟨ρ, hρ, 2 * C₂, by positivity, fun x₁ x₀ hx₁ hx₀ hη ↦ ?_⟩
  dsimp only
  set w₂ := newtonStep f x₁
  set w₁ := newtonStep f x₀
  set γ := na1Gamma w₂ w₁
  set lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
  set β := adaptiveBeta rHat w₂ w₁
  set xNext := adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ
  obtain ⟨_, hquad₁, _, _⟩ := hball x₁ hx₁
  obtain ⟨_, hquad₀, _, _⟩ := hball x₀ hx₀
  have hnewt_diff : ‖newtonNext f x₁ - newtonNext f x₀‖ ≤
      (2 * C₂) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) := by
    have hsub : newtonNext f x₁ - newtonNext f x₀ =
        (newtonNext f x₁ - xStar) - (newtonNext f x₀ - xStar) := by abel
    rw [hsub]
    calc ‖(newtonNext f x₁ - xStar) - (newtonNext f x₀ - xStar)‖
        ≤ ‖newtonNext f x₁ - xStar‖ + ‖newtonNext f x₀ - xStar‖ := norm_sub_le _ _
      _ ≤ C₂ * ‖x₁ - xStar‖ ^ 2 + C₂ * ‖x₀ - xStar‖ ^ 2 := add_le_add hquad₁ hquad₀
      _ ≤ C₂ * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) +
            C₂ * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hC₂.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₂.le)
      _ = (2 * C₂) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) := by ring
  have hnorm_eq : ‖xNext - newtonNext f x₁‖ =
      |lam * γ| * ‖newtonNext f x₁ - newtonNext f x₀‖ := by
    have hid := adaptiveGammaSafeguardStep_sub_newtonNext f rHat x₁ x₀
    dsimp only at hid
    rw [hid, norm_neg, norm_smul, Real.norm_eq_abs]
  refine ⟨fun hlam ↦ ?_, fun hlam ↦ ?_⟩
  · have hgb := lemma_gammabound_eq_one hrHat0 hrHat1 hη hlam
    rw [hnorm_eq]
    calc |lam * γ| * ‖newtonNext f x₁ - newtonNext f x₀‖
        ≤ (β / (1 - β)) * ((2 * C₂) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2)) :=
          mul_le_mul hgb hnewt_diff (norm_nonneg _)
            (div_nonneg (adaptiveBeta_nonneg hrHat0 w₂ w₁)
              (sub_pos.mpr (adaptiveBeta_lt_one hrHat0 hrHat1 hη)).le)
      _ = (2 * C₂) * (β / (1 - β)) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) := by ring
  · have hgb := lemma_gammabound_lt_one hrHat0 hrHat1 hη hlam
    have hβ0 : 0 ≤ β := adaptiveBeta_nonneg hrHat0 w₂ w₁
    have hβ1 : β < 1 := adaptiveBeta_lt_one hrHat0 hrHat1 hη
    have hden : 0 < 1 + realSign γ * β :=
      lt_of_lt_of_le (sub_pos.mpr hβ1) (one_sub_adaptiveBeta_le_one_add_sign_mul hrHat0 w₂ w₁ γ)
    rw [hnorm_eq]
    calc |lam * γ| * ‖newtonNext f x₁ - newtonNext f x₀‖
        ≤ (β / (1 + realSign γ * β)) *
            ((2 * C₂) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2)) :=
          mul_le_mul hgb hnewt_diff (norm_nonneg _) (div_nonneg hβ0 hden.le)
      _ = (2 * C₂) * (β / (1 + realSign γ * β)) *
            max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) := by ring

/-- Unified form of Theorem 3.2 (`\label{thm:nonsing-case}`): for all `x_k, x_{k-1} ∈ B_ρ(x^*)`
with `η_{k+1} < 1`,
`‖x_{k+1}^{NA} - x_{k+1}^{Newt}‖ ≤ C (β_{k+1} / (1 - β_{k+1})) max{‖e_k‖^2, ‖e_{k-1}‖^2}`. -/
theorem theorem_nonsing_case_unified [CompleteSpace E] {f : E → E} {xStar : E} {rHat : ℝ}
    (hf : ContDiff ℝ 3 f) (hxStar : f xStar = 0) (hunit : IsUnit (fderiv ℝ f xStar))
    (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ x₁ x₀ : E,
      x₁ ∈ Metric.ball xStar ρ →
      x₀ ∈ Metric.ball xStar ρ →
      stepNormRatio (newtonStep f x₁) (newtonStep f x₀) < 1 →
        let w₂ := newtonStep f x₁
        let w₁ := newtonStep f x₀
        let γ := na1Gamma w₂ w₁
        let β := adaptiveBeta rHat w₂ w₁
        let xNext := adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ
        ‖xNext - newtonNext f x₁‖ ≤
          C * (β / (1 - β)) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) := by
  obtain ⟨ρ, hρ, C, hC, hmain⟩ := theorem_nonsing_case hf hxStar hunit hrHat0 hrHat1
  refine ⟨ρ, hρ, C, hC, fun x₁ x₀ hx₁ hx₀ hη ↦ ?_⟩
  dsimp only
  set w₂ := newtonStep f x₁
  set w₁ := newtonStep f x₀
  set γ := na1Gamma w₂ w₁
  set lam := adaptiveGammaSafeguardFactor rHat w₂ w₁ γ
  set β := adaptiveBeta rHat w₂ w₁
  obtain ⟨h1, h2⟩ := hmain x₁ x₀ hx₁ hx₀ hη
  have hβ0 : 0 ≤ β := adaptiveBeta_nonneg hrHat0 w₂ w₁
  have hβ1 : β < 1 := adaptiveBeta_lt_one hrHat0 hrHat1 hη
  have hden_le := one_sub_adaptiveBeta_le_one_add_sign_mul hrHat0 w₂ w₁ γ
  rcases eq_or_lt_of_le (adaptiveGammaSafeguardFactor_le_one hrHat0 hrHat1 hη γ) with
    hlam_eq | hlam_lt
  · exact h1 hlam_eq
  · calc ‖adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ - newtonNext f x₁‖
        ≤ C * (β / (1 + realSign γ * β)) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) :=
          h2 hlam_lt
      _ ≤ C * (β / (1 - β)) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) := by
          gcongr

/-- Corollary 3.1 (`\label{cor:localquad}`, `DaPoRe24_ACSE.tex:873-879`): if `f'(x^*)` is
nonsingular, `0 < rHat < 1`, `‖e_k‖ < ‖e_{k-1}‖`, and `η_{k+1} < rHat`, then there exist `ρ > 0`
and constants `C₁, C₂ > 0` depending only on `f` such that for all `x_k, x_{k-1} ∈ B_ρ(x^*)`,
`‖e_{k+1}‖ ≤ (C₁ / (1 - rHat^2) + C₂) ‖e_k‖^2`. -/
theorem corollary_localquad [CompleteSpace E] {f : E → E} {xStar : E} {rHat : ℝ}
    (hf : ContDiff ℝ 3 f) (hxStar : f xStar = 0) (hunit : IsUnit (fderiv ℝ f xStar))
    (hrHat0 : 0 < rHat) (hrHat1 : rHat < 1) :
    ∃ ρ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∀ x₁ x₀ : E,
      x₁ ∈ Metric.ball xStar ρ →
      x₀ ∈ Metric.ball xStar ρ →
      ‖x₁ - xStar‖ < ‖x₀ - xStar‖ →
      stepNormRatio (newtonStep f x₁) (newtonStep f x₀) < rHat →
        let w₂ := newtonStep f x₁
        let w₁ := newtonStep f x₀
        let γ := na1Gamma w₂ w₁
        let xNext := adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ
        ‖xNext - xStar‖ ≤ (C₁ / (1 - rHat ^ 2) + C₂) * ‖x₁ - xStar‖ ^ 2 := by
  obtain ⟨ρ, hρ, C₂, hC₂, hball⟩ := local_nonsingular_newton_bounds hf hxStar hunit
  refine ⟨ρ, hρ, 18 * C₂, by positivity, C₂, hC₂, fun x₁ x₀ hx₁ hx₀ herr_lt hη_lt ↦ ?_⟩
  dsimp only
  set w₂ := newtonStep f x₁
  set w₁ := newtonStep f x₀
  set γ := na1Gamma w₂ w₁
  set β := adaptiveBeta rHat w₂ w₁
  set xNext := adaptiveGammaSafeguardStep rHat x₁ x₀ w₂ w₁ γ
  obtain ⟨_, hquad₁, _, hstep₁_high⟩ := hball x₁ hx₁
  obtain ⟨_, hquad₀, hstep₀_low, hstep₀_high⟩ := hball x₀ hx₀
  have hη_lt1 : stepNormRatio w₂ w₁ < 1 := hη_lt.trans hrHat1
  have hη_nonneg : 0 ≤ stepNormRatio w₂ w₁ := by
    rw [stepNormRatio_apply]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hβ_eq : β = stepNormRatio w₂ w₁ ^ 2 := by
    rw [show β = adaptiveBeta rHat w₂ w₁ from rfl, adaptiveBeta_apply, adaptiveTol_apply,
      min_eq_left hη_lt.le]
    ring
  have hβ_le_rHat2 : β ≤ rHat ^ 2 := by
    rw [hβ_eq]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hη_nonneg, abs_of_pos hrHat0]; exact hη_lt.le)
  have hrHat2_lt1 : rHat ^ 2 < 1 := by nlinarith
  have hmax : max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) = ‖x₀ - xStar‖ ^ 2 :=
    max_eq_right (sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
      exact herr_lt.le))
  have hη_bound := stepNormRatio_le_of_step_bounds hstep₁_high hstep₀_low hstep₀_high
  have he₀_pos : 0 < ‖x₀ - xStar‖ := lt_of_le_of_lt (norm_nonneg _) herr_lt
  have hβ_max : β * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) ≤ 9 * ‖x₁ - xStar‖ ^ 2 := by
    rw [hmax, hβ_eq]
    have hsq : stepNormRatio w₂ w₁ ^ 2 ≤ (3 * (‖x₁ - xStar‖ / ‖x₀ - xStar‖)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg hη_nonneg, abs_of_nonneg (by positivity)]
        exact hη_bound)
    calc stepNormRatio w₂ w₁ ^ 2 * ‖x₀ - xStar‖ ^ 2
        ≤ (3 * (‖x₁ - xStar‖ / ‖x₀ - xStar‖)) ^ 2 * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = 9 * ‖x₁ - xStar‖ ^ 2 := by field_simp [he₀_pos.ne']; ring
  have hgb := lemma_gammabound_unified hrHat0 hrHat1 hη_lt1 γ
  have hnewt_diff : ‖newtonNext f x₁ - newtonNext f x₀‖ ≤
      (2 * C₂) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) := by
    have hsub : newtonNext f x₁ - newtonNext f x₀ =
        (newtonNext f x₁ - xStar) - (newtonNext f x₀ - xStar) := by abel
    rw [hsub]
    calc ‖(newtonNext f x₁ - xStar) - (newtonNext f x₀ - xStar)‖
        ≤ ‖newtonNext f x₁ - xStar‖ + ‖newtonNext f x₀ - xStar‖ := norm_sub_le _ _
      _ ≤ C₂ * ‖x₁ - xStar‖ ^ 2 + C₂ * ‖x₀ - xStar‖ ^ 2 := add_le_add hquad₁ hquad₀
      _ ≤ C₂ * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) +
            C₂ * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hC₂.le)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₂.le)
      _ = (2 * C₂) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2) := by ring
  have hna_diff : ‖xNext - newtonNext f x₁‖ ≤
      (18 * C₂ / (1 - rHat ^ 2)) * ‖x₁ - xStar‖ ^ 2 := by
    have hid := adaptiveGammaSafeguardStep_sub_newtonNext f rHat x₁ x₀
    dsimp only at hid
    have hnorm : ‖xNext - newtonNext f x₁‖ =
        |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| *
          ‖newtonNext f x₁ - newtonNext f x₀‖ := by
      rw [hid, norm_neg, norm_smul, Real.norm_eq_abs]
    have hβ0 : 0 ≤ β := adaptiveBeta_nonneg hrHat0 w₂ w₁
    have hβ1 : β < 1 := adaptiveBeta_lt_one hrHat0 hrHat1 hη_lt1
    rw [hnorm]
    calc |adaptiveGammaSafeguardFactor rHat w₂ w₁ γ * γ| *
            ‖newtonNext f x₁ - newtonNext f x₀‖
        ≤ (β / (1 - β)) * ((2 * C₂) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2)) :=
          mul_le_mul hgb hnewt_diff (norm_nonneg _) (div_nonneg hβ0 (sub_pos.mpr hβ1).le)
      _ ≤ (β / (1 - rHat ^ 2)) * ((2 * C₂) * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2)) := by
          gcongr
      _ = (2 * C₂) * (β * max (‖x₁ - xStar‖ ^ 2) (‖x₀ - xStar‖ ^ 2)) / (1 - rHat ^ 2) := by ring
      _ ≤ (2 * C₂) * (9 * ‖x₁ - xStar‖ ^ 2) / (1 - rHat ^ 2) := by gcongr
      _ = (18 * C₂ / (1 - rHat ^ 2)) * ‖x₁ - xStar‖ ^ 2 := by ring
  have htri : xNext - xStar = (xNext - newtonNext f x₁) + (newtonNext f x₁ - xStar) := by abel
  rw [htri]
  calc ‖(xNext - newtonNext f x₁) + (newtonNext f x₁ - xStar)‖
      ≤ ‖xNext - newtonNext f x₁‖ + ‖newtonNext f x₁ - xStar‖ := norm_add_le _ _
    _ ≤ (18 * C₂ / (1 - rHat ^ 2)) * ‖x₁ - xStar‖ ^ 2 + C₂ * ‖x₁ - xStar‖ ^ 2 :=
        add_le_add hna_diff hquad₁
    _ = (18 * C₂ / (1 - rHat ^ 2) + C₂) * ‖x₁ - xStar‖ ^ 2 := by ring

end MainTheorems

section NonVacuityWitness

/-- Concrete non-vacuity witness for Corollary 3.1 (`\label{cor:localquad}`) on
`f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` given by `f x = x` at `x^* = 0`
with `rHat = 1 / 2`, exhibiting both the local constants `ρ, C₁, C₂ > 0` and an inhabited
pair `(x₁, x₀)` in `Metric.ball 0 ρ` satisfying all hypotheses and the quadratic bound. -/
theorem exists_nonsingular_localquad_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
    ∃ ρ > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ x₁ x₀ : EuclideanSpace ℝ (Fin 2),
      x₁ ∈ Metric.ball 0 ρ ∧
      x₀ ∈ Metric.ball 0 ρ ∧
      ‖x₁ - 0‖ < ‖x₀ - 0‖ ∧
      stepNormRatio (newtonStep f x₁) (newtonStep f x₀) < (1 / 2 : ℝ) ∧
      ‖adaptiveGammaSafeguardStep (1 / 2 : ℝ) x₁ x₀ (newtonStep f x₁) (newtonStep f x₀)
          (na1Gamma (newtonStep f x₁) (newtonStep f x₀)) - 0‖ ≤
        (C₁ / (1 - (1 / 2 : ℝ) ^ 2) + C₂) * ‖x₁ - 0‖ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
  have hf : ContDiff ℝ 3 f := contDiff_id
  have hxStar : f 0 = 0 := rfl
  have hfderiv0 : fderiv ℝ f 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))).fderiv
  have hunit : IsUnit (fderiv ℝ f 0) := by
    rw [hfderiv0]
    exact isUnit_one
  obtain ⟨ρ, hρ, C₁, hC₁, C₂, hC₂, hcor⟩ :=
    corollary_localquad hf hxStar hunit (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨ρ₀, hρ₀, _, _, hball₀⟩ := local_nonsingular_newton_bounds hf hxStar hunit
  let δ : ℝ := min ρ ρ₀ / 2
  have hδ : 0 < δ := by positivity
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let x₀ : EuclideanSpace ℝ (Fin 2) := δ • e₀
  let x₁ : EuclideanSpace ℝ (Fin 2) := (δ / 12) • e₀
  have hx₀_norm : ‖x₀ - 0‖ = δ := by
    simp only [sub_zero, x₀, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, he₀_norm, mul_one]
  have hx₁_norm : ‖x₁ - 0‖ = δ / 12 := by
    have hpos12 : 0 < δ / 12 := by positivity
    simp only [sub_zero, x₁, norm_smul, Real.norm_eq_abs, abs_of_pos hpos12, he₀_norm, mul_one]
  have hx₀_mem : x₀ ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball, dist_eq_norm, hx₀_norm]
    dsimp [δ]
    linarith [min_le_left ρ ρ₀]
  have hx₁_mem : x₁ ∈ Metric.ball 0 ρ := by
    rw [Metric.mem_ball, dist_eq_norm, hx₁_norm]
    dsimp [δ]
    linarith [min_le_left ρ ρ₀]
  have hx₀_mem₀ : x₀ ∈ Metric.ball 0 ρ₀ := by
    rw [Metric.mem_ball, dist_eq_norm, hx₀_norm]
    dsimp [δ]
    linarith [min_le_right ρ ρ₀]
  have hx₁_mem₀ : x₁ ∈ Metric.ball 0 ρ₀ := by
    rw [Metric.mem_ball, dist_eq_norm, hx₁_norm]
    dsimp [δ]
    linarith [min_le_right ρ ρ₀]
  obtain ⟨_, _, _, hstep₁_high⟩ := hball₀ x₁ hx₁_mem₀
  obtain ⟨_, _, hstep₀_low, hstep₀_high⟩ := hball₀ x₀ hx₀_mem₀
  have hη : stepNormRatio (newtonStep f x₁) (newtonStep f x₀) < (1 / 2 : ℝ) := by
    have hb := stepNormRatio_le_of_step_bounds hstep₁_high hstep₀_low hstep₀_high
    rw [hx₁_norm, hx₀_norm] at hb
    have hval : 3 * ((δ / 12) / δ) = 1 / 4 := by field_simp [hδ.ne']; ring
    linarith
  refine ⟨ρ, hρ, C₁, hC₁, C₂, hC₂, x₁, x₀, hx₁_mem, hx₀_mem, ?_, hη,
    hcor x₁ x₀ hx₁_mem hx₀_mem (by linarith) hη⟩
  linarith

end NonVacuityWitness

end Papers.arxiv_2402_09295
