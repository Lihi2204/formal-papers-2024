module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahao Zhang, Christian Moya, Guang Lin,
   "An Energy-Based Self-Adaptive Learning Rate for Stochastic Gradient Descent: Enhancing
   Unconstrained Optimization with VAV method", arXiv:2411.06573 (v1),
   https://arxiv.org/abs/2411.06573. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2411_06573.Convergence

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stage II High-Probability Convergence Bound for SG-SAV

Formalization of the Stage II Hölder `(3/2, 3)` bound and Markov high-probability convergence
rate (Theorem 4.2 `\label{thm:SG-SAV-convergence-main}` and Theorem A.3
`\label{thm:SG-SAV-convergence}`, lines 237–249, 470–479, and 544–574 of `arXiv:2411.06573v1`)
for the Stochastic Gradient Scalar Auxiliary Variable (SG-SAV) algorithm of Zhang, Moya, and Lin.

## Main declarations

* `Papers.«arxiv-2411.06573».sgSav_holder_grad_norm_rpow`:
  Stage II `(3/2, 3)` Hölder bound
  `(𝔼[‖∇f(x_t)‖^{4/3}])^{3/2} ≤ 𝔼[r_t ‖∇f(x_t)‖^2] (𝔼[1/r_T^2])^{1/2}`.
* `Papers.«arxiv-2411.06573».sgSavConvCN`:
  normalization constant `C_N = (√B / T) * (𝔼[1 / r_T^2])^{1/2} * C_F`.
* `Papers.«arxiv-2411.06573».sgSav_convergence_prob_bound`:
  Theorem 4.2 (`\label{thm:SG-SAV-convergence-main}`) and Theorem A.3
  (`\label{thm:SG-SAV-convergence}`): `ℙ(min_{t < T} ‖∇f(x_t)‖^2 ≥ C_N / δ^{3/2}) ≤ δ`.

## Source correspondence

From `arXiv_version.tex` (`arXiv:2411.06573v1`):

* Stage II Hölder and Markov bounds, Theorem 4.2 (`\label{thm:SG-SAV-convergence-main}`) and
  Theorem A.3 (`\label{thm:SG-SAV-convergence}`) (lines 237–249, 470–479, 544–574):
  `sgSav_holder_grad_norm_rpow`, `sgSavConvCN`, `sgSav_convergence_prob_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06573

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Stage II Hölder `(3/2, 3)` and Markov high-probability convergence (Theorem 4.2 / A.3) -/

section StageIIHolderMarkov

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem holder_rpow_three_halves_three {μ : Measure Ω} {X Y : Ω → ℝ}
    (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hXY_int : Integrable (fun ω ↦ X ω * Y ω) μ)
    (hX_int : Integrable (fun ω ↦ X ω ^ ((3 : ℝ) / 2)) μ)
    (hY_int : Integrable (fun ω ↦ Y ω ^ (3 : ℝ)) μ) :
    ∫ ω, X ω * Y ω ∂μ ≤
      (∫ ω, X ω ^ ((3 : ℝ) / 2) ∂μ) ^ ((2 : ℝ) / 3) *
        (∫ ω, Y ω ^ (3 : ℝ) ∂μ) ^ ((1 : ℝ) / 3) := by
  set IU := ∫ ω, X ω ^ ((3 : ℝ) / 2) ∂μ
  set IV := ∫ ω, Y ω ^ (3 : ℝ) ∂μ
  have hIU_nn : 0 ≤ IU := integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nn ω) _
  have hIV_nn : 0 ≤ IV := integral_nonneg fun ω ↦ Real.rpow_nonneg (hY_nn ω) _
  have hyoung : ∀ {s : ℝ}, 0 < s →
      ∫ ω, X ω * Y ω ∂μ ≤ (2 / 3) * s ^ ((3 : ℝ) / 2) * IU + (1 / 3) * (s⁻¹) ^ (3 : ℝ) * IV := by
    intro s hs
    have hpt : ∀ ω, X ω * Y ω ≤
        (2 / 3) * (s ^ ((3 : ℝ) / 2) * X ω ^ ((3 : ℝ) / 2)) +
          (1 / 3) * ((s⁻¹) ^ (3 : ℝ) * Y ω ^ (3 : ℝ)) := by
      intro ω
      have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (Real.rpow_nonneg (mul_nonneg hs.le (hX_nn ω)) ((3 : ℝ) / 2))
        (Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 hs.le) (hY_nn ω)) (3 : ℝ))
        (by norm_num)
      have h1 : ((s * X ω) ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = s * X ω := by
        rw [← Real.rpow_mul (mul_nonneg hs.le (hX_nn ω))]; norm_num
      have h2 : ((s⁻¹ * Y ω) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) = s⁻¹ * Y ω := by
        rw [← Real.rpow_mul (mul_nonneg (inv_nonneg.2 hs.le) (hY_nn ω))]; norm_num
      have h3 : (s * X ω) ^ ((3 : ℝ) / 2) = s ^ ((3 : ℝ) / 2) * X ω ^ ((3 : ℝ) / 2) :=
        Real.mul_rpow hs.le (hX_nn ω)
      have h4 : (s⁻¹ * Y ω) ^ (3 : ℝ) = (s⁻¹) ^ (3 : ℝ) * Y ω ^ (3 : ℝ) :=
        Real.mul_rpow (inv_nonneg.2 hs.le) (hY_nn ω)
      rw [h1, h2, h3, h4] at hgm
      have hprod : (s * X ω) * (s⁻¹ * Y ω) = X ω * Y ω := by
        calc (s * X ω) * (s⁻¹ * Y ω) = (s * s⁻¹) * (X ω * Y ω) := by ring
          _ = X ω * Y ω := by rw [mul_inv_cancel₀ hs.ne', one_mul]
      linarith
    have hint := integral_mono hXY_int
      ((hX_int.const_mul (s ^ ((3 : ℝ) / 2))).const_mul (2 / 3) |>.add
        ((hY_int.const_mul ((s⁻¹) ^ (3 : ℝ))).const_mul (1 / 3))) hpt
    dsimp only [Pi.add_apply] at hint
    rw [integral_add ((hX_int.const_mul (s ^ ((3 : ℝ) / 2))).const_mul (2 / 3))
        ((hY_int.const_mul ((s⁻¹) ^ (3 : ℝ))).const_mul (1 / 3)),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul] at hint
    linarith
  rcases hIU_nn.eq_or_lt with hIU0 | hIUpos
  · rw [← hIU0, Real.zero_rpow (by norm_num), zero_mul]
    by_contra! hIpos
    obtain ⟨n, hn⟩ := exists_nat_gt (IV / (3 * ∫ ω, X ω * Y ω ∂μ))
    have hs_pos : 0 < (n : ℝ) + 1 := by positivity
    have hs_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := hyoung hs_pos
    rw [← hIU0, mul_zero, zero_add] at h1
    have hpow : (((n : ℝ) + 1)⁻¹) ^ (3 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by
      have hle1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
      calc (((n : ℝ) + 1)⁻¹) ^ (3 : ℝ) ≤ (((n : ℝ) + 1)⁻¹) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (inv_pos.2 hs_pos) hle1 (by norm_num)
        _ = ((n : ℝ) + 1)⁻¹ := Real.rpow_one _
    have h2 : IV < 3 * (∫ ω, X ω * Y ω ∂μ) * ((n : ℝ) + 1) := by
      rw [div_lt_iff₀ (by linarith)] at hn; linarith
    have h3 : (1 / 3) * (((n : ℝ) + 1)⁻¹) ^ (3 : ℝ) * IV ≤
        (1 / 3) * (((n : ℝ) + 1)⁻¹ * IV) := by
      nlinarith [mul_le_mul_of_nonneg_right hpow hIV_nn]
    have h4 : ((n : ℝ) + 1)⁻¹ * IV < 3 * ∫ ω, X ω * Y ω ∂μ := by
      rw [inv_mul_lt_iff₀ hs_pos]; linarith
    linarith
  · rcases hIV_nn.eq_or_lt with hIV0 | hIVpos
    · rw [← hIV0, Real.zero_rpow (by norm_num), mul_zero]
      by_contra! hIpos
      obtain ⟨n, hn⟩ := exists_nat_gt (IU / ((3 / 2) * ∫ ω, X ω * Y ω ∂μ))
      have hk_pos : 0 < (n : ℝ) + 1 := by positivity
      have hk_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hs_pos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 hk_pos
      have hs_le1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk_ge1
      have h1 := hyoung hs_pos
      rw [← hIV0, mul_zero, add_zero] at h1
      have hpow : (((n : ℝ) + 1)⁻¹) ^ ((3 : ℝ) / 2) ≤ ((n : ℝ) + 1)⁻¹ := by
        calc (((n : ℝ) + 1)⁻¹) ^ ((3 : ℝ) / 2) ≤ (((n : ℝ) + 1)⁻¹) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hs_pos hs_le1 (by norm_num)
          _ = ((n : ℝ) + 1)⁻¹ := Real.rpow_one _
      have h2 : IU < (3 / 2) * (∫ ω, X ω * Y ω ∂μ) * ((n : ℝ) + 1) := by
        rw [div_lt_iff₀ (by linarith)] at hn; linarith
      have h3 : (2 / 3) * (((n : ℝ) + 1)⁻¹) ^ ((3 : ℝ) / 2) * IU ≤
          (2 / 3) * (((n : ℝ) + 1)⁻¹ * IU) := by
        nlinarith [mul_le_mul_of_nonneg_right hpow hIU_nn]
      have h4 : ((n : ℝ) + 1)⁻¹ * IU < (3 / 2) * ∫ ω, X ω * Y ω ∂μ := by
        rw [inv_mul_lt_iff₀ hk_pos]; linarith
      linarith
    · set s := IV ^ ((2 : ℝ) / 9) / IU ^ ((2 : ℝ) / 9)
      have hs_pos : 0 < s :=
        div_pos (Real.rpow_pos_of_pos hIVpos _) (Real.rpow_pos_of_pos hIUpos _)
      have h1 := hyoung hs_pos
      have hs_32 : s ^ ((3 : ℝ) / 2) = IV ^ ((1 : ℝ) / 3) / IU ^ ((1 : ℝ) / 3) := by
        rw [Real.div_rpow (Real.rpow_nonneg hIV_nn _) (Real.rpow_nonneg hIU_nn _),
          ← Real.rpow_mul hIV_nn, ← Real.rpow_mul hIU_nn]
        norm_num
      have hs_inv3 : (s⁻¹) ^ (3 : ℝ) = IU ^ ((2 : ℝ) / 3) / IV ^ ((2 : ℝ) / 3) := by
        rw [inv_div, Real.div_rpow (Real.rpow_nonneg hIU_nn _) (Real.rpow_nonneg hIV_nn _),
          ← Real.rpow_mul hIU_nn, ← Real.rpow_mul hIV_nn]
        norm_num
      have hIU_split : IU ^ ((1 : ℝ) / 3) * IU ^ ((2 : ℝ) / 3) = IU := by
        rw [← Real.rpow_add hIUpos]; norm_num
      have hIV_split : IV ^ ((2 : ℝ) / 3) * IV ^ ((1 : ℝ) / 3) = IV := by
        rw [← Real.rpow_add hIVpos]; norm_num
      have hterm1 : s ^ ((3 : ℝ) / 2) * IU = IU ^ ((2 : ℝ) / 3) * IV ^ ((1 : ℝ) / 3) := by
        calc s ^ ((3 : ℝ) / 2) * IU
          _ = (IV ^ ((1 : ℝ) / 3) / IU ^ ((1 : ℝ) / 3)) * IU := by rw [hs_32]
          _ = (IV ^ ((1 : ℝ) / 3) / IU ^ ((1 : ℝ) / 3)) *
                (IU ^ ((1 : ℝ) / 3) * IU ^ ((2 : ℝ) / 3)) :=
                congrArg ((IV ^ ((1 : ℝ) / 3) / IU ^ ((1 : ℝ) / 3)) * ·) hIU_split.symm
          _ = IU ^ ((2 : ℝ) / 3) * IV ^ ((1 : ℝ) / 3) := by
                have hne : IU ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hIUpos _).ne'
                field_simp [hne]
      have hterm2 : (s⁻¹) ^ (3 : ℝ) * IV = IU ^ ((2 : ℝ) / 3) * IV ^ ((1 : ℝ) / 3) := by
        calc (s⁻¹) ^ (3 : ℝ) * IV
          _ = (IU ^ ((2 : ℝ) / 3) / IV ^ ((2 : ℝ) / 3)) * IV := by rw [hs_inv3]
          _ = (IU ^ ((2 : ℝ) / 3) / IV ^ ((2 : ℝ) / 3)) *
                (IV ^ ((2 : ℝ) / 3) * IV ^ ((1 : ℝ) / 3)) :=
                congrArg ((IU ^ ((2 : ℝ) / 3) / IV ^ ((2 : ℝ) / 3)) * ·) hIV_split.symm
          _ = IU ^ ((2 : ℝ) / 3) * IV ^ ((1 : ℝ) / 3) := by
                have hne : IV ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hIVpos _).ne'
                field_simp [hne]
      have h1' : ∫ ω, X ω * Y ω ∂μ ≤
          (2 / 3) * (s ^ ((3 : ℝ) / 2) * IU) + (1 / 3) * ((s⁻¹) ^ (3 : ℝ) * IV) := by
        linarith
      rw [hterm1, hterm2] at h1'
      linarith

/-- **Stage II Hölder `(3/2, 3)` bound** (line 555 of `arXiv:2411.06573v1`):
`(𝔼[‖∇f(x_t)‖^{4/3}])^{3/2} ≤ 𝔼[r_t ‖∇f(x_t)‖^2] * (𝔼[1 / r_T^2])^{1/2}`. -/
theorem sgSav_holder_grad_norm_rpow {μ : Measure Ω} {r_t r_T gNorm : Ω → ℝ}
    (hr_pos : ∀ ω, 0 < r_T ω) (hr_le : ∀ ω, r_T ω ≤ r_t ω) (hg_nn : ∀ ω, 0 ≤ gNorm ω)
    (hg43_int : Integrable (fun ω ↦ gNorm ω ^ ((4 : ℝ) / 3)) μ)
    (hrg2_int : Integrable (fun ω ↦ r_t ω * gNorm ω ^ 2) μ)
    (hr_t_inv2_int : Integrable (fun ω ↦ 1 / r_t ω ^ 2) μ)
    (hr_T_inv2_int : Integrable (fun ω ↦ 1 / r_T ω ^ 2) μ) :
    (∫ ω, gNorm ω ^ ((4 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 2) ≤
      (∫ ω, r_t ω * gNorm ω ^ 2 ∂μ) * (∫ ω, 1 / r_T ω ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
  let X : Ω → ℝ := fun ω ↦ (r_t ω * gNorm ω ^ 2) ^ ((2 : ℝ) / 3)
  let Y : Ω → ℝ := fun ω ↦ (1 / r_t ω) ^ ((2 : ℝ) / 3)
  have hrt_pos : ∀ ω, 0 < r_t ω := fun ω ↦ (hr_pos ω).trans_le (hr_le ω)
  have hXY_eq : (fun ω ↦ X ω * Y ω) = fun ω ↦ gNorm ω ^ ((4 : ℝ) / 3) := by
    ext ω
    have h1 : 0 ≤ r_t ω * gNorm ω ^ 2 := mul_nonneg (hrt_pos ω).le (sq_nonneg _)
    have h2 : 0 ≤ 1 / r_t ω := div_nonneg zero_le_one (hrt_pos ω).le
    calc X ω * Y ω = ((r_t ω * gNorm ω ^ 2) * (1 / r_t ω)) ^ ((2 : ℝ) / 3) :=
          (Real.mul_rpow h1 h2).symm
      _ = (gNorm ω ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) := by
          rw [mul_one_div, mul_div_cancel_left₀ _ (hrt_pos ω).ne', Real.rpow_two]
      _ = gNorm ω ^ ((4 : ℝ) / 3) := by
          rw [← Real.rpow_mul (hg_nn ω)]; norm_num
  have hX32_eq : (fun ω ↦ X ω ^ ((3 : ℝ) / 2)) = fun ω ↦ r_t ω * gNorm ω ^ 2 := by
    ext ω
    rw [← Real.rpow_mul (mul_nonneg (hrt_pos ω).le (sq_nonneg _))]; norm_num
  have hY3_eq : (fun ω ↦ Y ω ^ (3 : ℝ)) = fun ω ↦ 1 / r_t ω ^ 2 := by
    ext ω
    rw [← Real.rpow_mul (div_nonneg zero_le_one (hrt_pos ω).le)]; norm_num
  have hhold := holder_rpow_three_halves_three (μ := μ)
    (fun ω ↦ Real.rpow_nonneg (mul_nonneg (hrt_pos ω).le (sq_nonneg _)) _)
    (fun ω ↦ Real.rpow_nonneg (div_nonneg zero_le_one (hrt_pos ω).le) _)
    (hXY_eq ▸ hg43_int) (hX32_eq ▸ hrg2_int) (hY3_eq ▸ hr_t_inv2_int)
  rw [hXY_eq, hX32_eq, hY3_eq] at hhold
  have hinv_mono : ∫ ω, 1 / r_t ω ^ 2 ∂μ ≤ ∫ ω, 1 / r_T ω ^ 2 ∂μ :=
    integral_mono hr_t_inv2_int hr_T_inv2_int fun ω ↦
      one_div_le_one_div_of_le (sq_pos_of_pos (hr_pos ω))
        (pow_le_pow_left₀ (hr_pos ω).le (hr_le ω) 2)
  have hpow32 := Real.rpow_le_rpow
    (integral_nonneg fun ω ↦ Real.rpow_nonneg (hg_nn ω) _) hhold (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have hrhs_pow : ((∫ ω, r_t ω * gNorm ω ^ 2 ∂μ) ^ ((2 : ℝ) / 3) *
      (∫ ω, 1 / r_t ω ^ 2 ∂μ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      (∫ ω, r_t ω * gNorm ω ^ 2 ∂μ) * (∫ ω, 1 / r_t ω ^ 2 ∂μ) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (integral_nonneg fun ω ↦
          mul_nonneg (hrt_pos ω).le (sq_nonneg _)) _)
        (Real.rpow_nonneg (integral_nonneg fun ω ↦ by positivity) _),
      ← Real.rpow_mul (integral_nonneg fun ω ↦ mul_nonneg (hrt_pos ω).le (sq_nonneg _)),
      ← Real.rpow_mul (integral_nonneg fun ω ↦ by positivity)]
    norm_num
  rw [hrhs_pow] at hpow32
  exact hpow32.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (integral_nonneg fun ω ↦ by positivity) hinv_mono (by norm_num))
    (integral_nonneg fun ω ↦ mul_nonneg (hrt_pos ω).le (sq_nonneg _)))

/-- Normalization constant `C_N = (√B / T) * (𝔼[1 / r_T^2])^{1/2} * C_F` in Theorem 4.2 and
Theorem A.3 (`arXiv:2411.06573v1`, lines 247 and 564). -/
noncomputable def sgSavConvCN (B : ℝ) (T : ℕ) (invRSqExp cF : ℝ) : ℝ :=
  (Real.sqrt B / (T : ℝ)) * invRSqExp ^ ((1 : ℝ) / 2) * cF

/-- **High-probability convergence rate of SG-SAV**
(Theorem 4.2 `\label{thm:SG-SAV-convergence-main}` and Theorem A.3
`\label{thm:SG-SAV-convergence}` of `arXiv:2411.06573v1`):
under Assumptions (A.1)–(A.6) and pathwise positivity `0 < r_T`, for every `T ≥ 1` and `δ > 0`,
`ℙ(min_{t < T} ‖∇f(x_t)‖^2 ≥ C_N / δ^{3/2}) ≤ δ`. -/
theorem sgSav_convergence_prob_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ω}
    {η c a B γ σ₀ L fStar δ : ℝ} (hη : 0 < η) (ha : 0 < a) (hγ : 0 ≤ γ) (hσ : 0 ≤ σ₀)
    (hδ : 0 < δ) (x₀ : E) (f : E → ℝ) (gradF : E → E) (fEval : E → Ξ → ℝ) (gEval : E → Ξ → E)
    (hfEval : Measurable (Function.uncurry fEval))
    (hgEval : Measurable (Function.uncurry gEval))
    (hfa : ∀ x z, a ≤ fEval x z + c) (hfB : ∀ x z, fEval x z + c ≤ B)
    (hfStar : ∀ x, fStar ≤ f x) (hgrad : ∀ x, ‖gradF x‖ ^ 2 ≤ γ ^ 2)
    (hfSmooth : TauCeti.HasLipschitzGrad L f gradF)
    {ξ : ℕ → Ω → Ξ} (hIndep : iIndepFun ξ μ) (hξ : ∀ t, Measurable (ξ t))
    (hfUnbiased : ∀ t x, ∫ ω, fEval x (ξ t ω) ∂μ = f x)
    (hgUnbiased : ∀ t x, ∫ ω, gEval x (ξ t ω) ∂μ = gradF x)
    (hgInt : ∀ t x, Integrable (fun ω ↦ gEval x (ξ t ω)) μ)
    (hgVarInt : ∀ t x, Integrable (fun ω ↦ ‖gEval x (ξ t ω) - gradF x‖ ^ 2) μ)
    (hgVar : ∀ t x, ∫ ω, ‖gEval x (ξ t ω) - gradF x‖ ^ 2 ∂μ ≤ σ₀ ^ 2)
    {T : ℕ} (hT : 0 < T)
    (hrT_pos : ∀ ω, 0 < sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω))
      (fun s x ↦ gEval x (ξ s ω)) T)
    (hrT_inv2_int : Integrable (fun ω ↦
      1 / sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) T ^ 2) μ) :
    let xTraj : ℕ → Ω → E := fun t ω ↦
      sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
    let rTraj : ℕ → Ω → ℝ := fun t ω ↦
      sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
    let cN := sgSavConvCN B T (∫ ω, 1 / rTraj T ω ^ 2 ∂μ)
      (sgSavConvCF η c a B γ σ₀ L (f x₀) fStar T)
    μ.real {ω | cN / δ ^ ((3 : ℝ) / 2) ≤
      (Finset.range T).inf' ⟨0, Finset.mem_range.2 hT⟩ (fun t ↦ ‖gradF (xTraj t ω)‖ ^ 2)} ≤ δ := by
  have : IsProbabilityMeasure μ := hIndep.isProbabilityMeasure
  have huniv : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hm := measure_univ (μ := μ)
    rw [h, measure_empty] at hm
    exact zero_ne_one hm
  obtain ⟨ω₀, _⟩ := huniv
  have hBpos : 0 < B := ha.trans_le ((hfa x₀ (ξ 0 ω₀)).trans (hfB x₀ (ξ 0 ω₀)))
  have haB : a ≤ B := (hfa x₀ (ξ 0 ω₀)).trans (hfB x₀ (ξ 0 ω₀))
  have hgradMeas : Measurable gradF := hfSmooth.continuous_grad.measurable
  set xTraj : ℕ → Ω → E := fun t ω ↦
    sgSavTrajX η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set rTraj : ℕ → Ω → ℝ := fun t ω ↦
    sgSavTrajR η c x₀ (fun s x ↦ fEval x (ξ s ω)) (fun s x ↦ gEval x (ξ s ω)) t
  set cF := sgSavConvCF η c a B γ σ₀ L (f x₀) fStar T
  set invR2 := ∫ ω, 1 / rTraj T ω ^ 2 ∂μ
  set cN := sgSavConvCN B T invR2 cF
  have hx_meas : ∀ t, Measurable (xTraj t) := fun t ↦
    (measurable_sgSavTrajX_and_surrogateRho η c x₀ fEval gEval hfEval hgEval hξ t).1
  have hr_meas : ∀ t, Measurable (rTraj t) := fun t ↦
    measurable_sgSavTrajR η c x₀ fEval gEval hfEval hgEval hξ t
  have hr_bound : ∀ t ω, 0 ≤ rTraj t ω ∧ rTraj t ω ≤ Real.sqrt B := fun t ω ↦
    ⟨sgSavTrajR_nonneg hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le) t,
      (sgSavTrajR_le_of_le hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le)
        (Nat.zero_le t)).trans (Real.sqrt_le_sqrt (hfB x₀ (ξ 0 ω)))⟩
  have hgrad_norm : ∀ x, ‖gradF x‖ ≤ γ := fun x ↦ by
    have hsq := hgrad x; nlinarith [norm_nonneg (gradF x)]
  have hf₀_ge : a ≤ f x₀ + c := by
    have hint0 : Integrable (fun ω ↦ fEval x₀ (ξ 0 ω)) μ := by
      refine Integrable.of_bound
        (hfEval.comp (measurable_const.prodMk (hξ 0))).aestronglyMeasurable
        (max |a - c| |B - c|) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have h1 := hfa x₀ (ξ 0 ω); have h2 := hfB x₀ (ξ 0 ω)
      have h3 := neg_abs_le (a - c); have h4 := le_abs_self (B - c)
      have h5 : |a - c| ≤ max |a - c| |B - c| := le_max_left _ _
      have h6 : |B - c| ≤ max |a - c| |B - c| := le_max_right _ _
      constructor <;> linarith
    have hm := integral_mono (integrable_const (a - c)) hint0
      (fun ω ↦ by linarith [hfa x₀ (ξ 0 ω)])
    rw [hfUnbiased 0 x₀, integral_const, probReal_univ, smul_eq_mul, one_mul] at hm
    linarith
  have hcF_pos : 0 < cF :=
    sgSavConvCF_pos hη ha hf₀_ge haB (hfStar x₀) hγ hσ hfSmooth.nonneg T
  have hinvR2_pos : 0 < invR2 := by
    have hlow : ∀ ω, 1 / B ≤ 1 / rTraj T ω ^ 2 := fun ω ↦ by
      have hsq : rTraj T ω ^ 2 ≤ B := by
        calc rTraj T ω ^ 2 ≤ Real.sqrt B ^ 2 :=
              pow_le_pow_left₀ (hr_bound T ω).1 (hr_bound T ω).2 2
          _ = B := Real.sq_sqrt hBpos.le
      exact one_div_le_one_div_of_le (sq_pos_of_pos (hrT_pos ω)) hsq
    have h1 := integral_mono (integrable_const (1 / B)) hrT_inv2_int hlow
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
    exact lt_of_lt_of_le (one_div_pos.2 hBpos) h1
  have hcN_pos : 0 < cN := by
    unfold cN sgSavConvCN
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
    exact mul_pos (mul_pos (div_pos (Real.sqrt_pos.2 hBpos) hTpos)
      (Real.rpow_pos_of_pos hinvR2_pos _)) hcF_pos
  have hstage1 := sgSav_sum_weighted_grad_norm_sq_le hη ha hγ hσ x₀ f gradF fEval gEval
    hfEval hgEval hfa hfB hfStar hgrad hfSmooth hIndep hξ hfUnbiased hgUnbiased hgInt
    hgVarInt hgVar T
  have hsum_rg : (∑ t ∈ Finset.range T, ∫ ω, rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ) ≤
      Real.sqrt B * cF := by
    have h1 : (η / Real.sqrt B) *
        (∑ t ∈ Finset.range T, ∫ ω, rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ) ≤ η * cF := hstage1
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Real.sqrt B / η)
    have hcancel : (Real.sqrt B / η) * ((η / Real.sqrt B) *
        (∑ t ∈ Finset.range T, ∫ ω, rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ)) =
        ∑ t ∈ Finset.range T, ∫ ω, rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ := by
      field_simp [hη.ne', (Real.sqrt_pos.2 hBpos).ne']
    have hcancel2 : (Real.sqrt B / η) * (η * cF) = Real.sqrt B * cF := by
      field_simp [hη.ne']
    linarith
  let minSq : Ω → ℝ := fun ω ↦
    (Finset.range T).inf' ⟨0, Finset.mem_range.2 hT⟩ (fun t ↦ ‖gradF (xTraj t ω)‖ ^ 2)
  have hminSq_meas : Measurable minSq := by
    have hgen : ∀ (s : Finset ℕ) (hs : s.Nonempty),
        Measurable (fun ω ↦ s.inf' hs (fun t ↦ ‖gradF (xTraj t ω)‖ ^ 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hs'
        · simpa using (hgradMeas.comp (hx_meas a)).norm.pow_const 2
        · have hfn : (fun ω ↦ (insert a s).inf' (Finset.insert_nonempty a s)
              (fun t ↦ ‖gradF (xTraj t ω)‖ ^ 2)) =
              fun ω ↦ min (‖gradF (xTraj a ω)‖ ^ 2)
                (s.inf' hs' (fun t ↦ ‖gradF (xTraj t ω)‖ ^ 2)) := by
            ext ω; rw [Finset.inf'_insert]
          rw [hfn]
          exact ((hgradMeas.comp (hx_meas a)).norm.pow_const 2).min (ih hs')
    exact hgen (Finset.range T) ⟨0, Finset.mem_range.2 hT⟩
  have hminSq_nn : ∀ ω, 0 ≤ minSq ω := fun ω ↦
    (Finset.le_inf'_iff ⟨0, Finset.mem_range.2 hT⟩ _).2 fun t _ ↦ sq_nonneg _
  have hminSq_le_γ2 : ∀ ω, minSq ω ≤ γ ^ 2 := fun ω ↦
    (Finset.inf'_le _ (Finset.mem_range.2 hT)).trans (hgrad _)
  have hmin43_int : Integrable (fun ω ↦ minSq ω ^ ((2 : ℝ) / 3)) μ := by
    refine Integrable.of_bound (hminSq_meas.pow_const ((2 : ℝ) / 3)).aestronglyMeasurable
      ((γ ^ 2) ^ ((2 : ℝ) / 3)) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hminSq_nn ω) _)]
    exact Real.rpow_le_rpow (hminSq_nn ω) (hminSq_le_γ2 ω) (by norm_num)
  have hmin43_le_cN23 : ∫ ω, minSq ω ^ ((2 : ℝ) / 3) ∂μ ≤ cN ^ ((2 : ℝ) / 3) := by
    have hper_t : ∀ t ∈ Finset.range T,
        (∫ ω, minSq ω ^ ((2 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 2) ≤
          (∫ ω, rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ) * invR2 ^ ((1 : ℝ) / 2) := by
      intro t ht
      have hg43_int : Integrable (fun ω ↦ ‖gradF (xTraj t ω)‖ ^ ((4 : ℝ) / 3)) μ := by
        refine Integrable.of_bound
          ((hgradMeas.comp (hx_meas t)).norm.pow_const _).aestronglyMeasurable
          (γ ^ ((4 : ℝ) / 3)) (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (hgrad_norm _) (by norm_num)
      have hrg2_int : Integrable (fun ω ↦ rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2) μ := by
        refine Integrable.of_bound
          ((hr_meas t).mul ((hgradMeas.comp (hx_meas t)).norm.pow_const 2)).aestronglyMeasurable
          (Real.sqrt B * γ ^ 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hr_bound t ω).1 (sq_nonneg _))]
        exact mul_le_mul (hr_bound t ω).2 (hgrad _) (sq_nonneg _) (Real.sqrt_nonneg _)
      have hrt_inv2_int : Integrable (fun ω ↦ 1 / rTraj t ω ^ 2) μ := by
        refine hrT_inv2_int.mono'
          ((measurable_const.div ((hr_meas t).pow_const 2))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : rTraj T ω ≤ rTraj t ω :=
          sgSavTrajR_le_of_le hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le)
            (Nat.le_of_lt (Finset.mem_range.1 ht))
        exact one_div_le_one_div_of_le (sq_pos_of_pos (hrT_pos ω))
          (pow_le_pow_left₀ (hrT_pos ω).le hle 2)
      have hmin_le_t : ∫ ω, minSq ω ^ ((2 : ℝ) / 3) ∂μ ≤
          ∫ ω, ‖gradF (xTraj t ω)‖ ^ ((4 : ℝ) / 3) ∂μ := by
        refine integral_mono hmin43_int hg43_int fun ω ↦ ?_
        have h1 : minSq ω ≤ ‖gradF (xTraj t ω)‖ ^ 2 := Finset.inf'_le _ ht
        calc minSq ω ^ ((2 : ℝ) / 3) ≤ (‖gradF (xTraj t ω)‖ ^ (2 : ℝ)) ^ ((2 : ℝ) / 3) := by
              rw [Real.rpow_two]
              exact Real.rpow_le_rpow (hminSq_nn ω) h1 (by norm_num)
          _ = ‖gradF (xTraj t ω)‖ ^ ((4 : ℝ) / 3) := by
              rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
      have hmin_pow := Real.rpow_le_rpow
        (integral_nonneg fun ω ↦ Real.rpow_nonneg (hminSq_nn ω) _) hmin_le_t
        (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hhold := sgSav_holder_grad_norm_rpow (μ := μ)
        (fun ω ↦ hrT_pos ω)
        (fun ω ↦ sgSavTrajR_le_of_le hη.le x₀ _ _ (fun _ x ↦ (ha.trans_le (hfa x _)).le)
          (Nat.le_of_lt (Finset.mem_range.1 ht)))
        (fun ω ↦ norm_nonneg _) hg43_int hrg2_int hrt_inv2_int hrT_inv2_int
      exact hmin_pow.trans hhold
    have hsum_t := Finset.sum_le_sum hper_t
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul] at hsum_t
    have hmul_inv : (∑ t ∈ Finset.range T, ∫ ω, rTraj t ω * ‖gradF (xTraj t ω)‖ ^ 2 ∂μ) *
        invR2 ^ ((1 : ℝ) / 2) ≤ (Real.sqrt B * cF) * invR2 ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right hsum_rg (Real.rpow_nonneg hinvR2_pos.le _)
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
    have hle_cN : (∫ ω, minSq ω ^ ((2 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 2) ≤ cN := by
      have h1 : (T : ℝ) * (∫ ω, minSq ω ^ ((2 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 2) ≤
          (T : ℝ) * cN := by
        calc (T : ℝ) * (∫ ω, minSq ω ^ ((2 : ℝ) / 3) ∂μ) ^ ((3 : ℝ) / 2)
          _ ≤ (Real.sqrt B * cF) * invR2 ^ ((1 : ℝ) / 2) := hsum_t.trans hmul_inv
          _ = (T : ℝ) * cN := by
              unfold cN sgSavConvCN; field_simp [hTpos.ne']
      exact le_of_mul_le_mul_left h1 hTpos
    have hpow23 := Real.rpow_le_rpow
      (Real.rpow_nonneg (integral_nonneg fun ω ↦ Real.rpow_nonneg (hminSq_nn ω) _) _)
      hle_cN (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rw [← Real.rpow_mul (integral_nonneg fun ω ↦ Real.rpow_nonneg (hminSq_nn ω) _)] at hpow23
    norm_num at hpow23
    exact hpow23
  -- Apply Markov's inequality to `minSq ^ (2/3)` at threshold `cN ^ (2/3) / δ`
  set ε := cN ^ ((2 : ℝ) / 3) / δ
  have hε_pos : 0 < ε := div_pos (Real.rpow_pos_of_pos hcN_pos _) hδ
  have hsub : {ω | cN / δ ^ ((3 : ℝ) / 2) ≤ minSq ω} ⊆
      {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (minSq ω ^ ((2 : ℝ) / 3))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ cN / δ ^ ((3 : ℝ) / 2)) hω
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h2 : (cN / δ ^ ((3 : ℝ) / 2)) ^ ((2 : ℝ) / 3) = ε := by
      rw [Real.div_rpow hcN_pos.le (Real.rpow_nonneg hδ.le _),
        ← Real.rpow_mul hδ.le]
      norm_num [ε]
    rwa [h2] at h1
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := μ)
    (hminSq_meas.pow_const ((2 : ℝ) / 3)).ennreal_ofReal.aemeasurable (ENNReal.ofReal ε)
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (minSq ω ^ ((2 : ℝ) / 3)) ∂μ =
      ENNReal.ofReal (∫ ω, minSq ω ^ ((2 : ℝ) / 3) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hmin43_int
      (Filter.Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hminSq_nn ω) _)).symm
  rw [hlint_eq] at hmarkov
  have hmeas_le : ENNReal.ofReal ε * μ {ω | cN / δ ^ ((3 : ℝ) / 2) ≤ minSq ω} ≤
      ENNReal.ofReal (cN ^ ((2 : ℝ) / 3)) :=
    (mul_le_mul_right (measure_mono hsub) _).trans
      (hmarkov.trans (ENNReal.ofReal_le_ofReal hmin43_le_cN23))
  have hreal : ε * μ.real {ω | cN / δ ^ ((3 : ℝ) / 2) ≤ minSq ω} ≤ cN ^ ((2 : ℝ) / 3) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmeas_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε_pos.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hcN_pos.le _)] at h1
    exact h1
  have hgoal : μ.real {ω | cN / δ ^ ((3 : ℝ) / 2) ≤ minSq ω} ≤ δ := by
    have hmul := mul_le_mul_of_nonneg_left hreal
      (div_nonneg hδ.le (Real.rpow_pos_of_pos hcN_pos ((2 : ℝ) / 3)).le)
    have hcancel : (δ / cN ^ ((2 : ℝ) / 3)) *
        (ε * μ.real {ω | cN / δ ^ ((3 : ℝ) / 2) ≤ minSq ω}) =
        μ.real {ω | cN / δ ^ ((3 : ℝ) / 2) ≤ minSq ω} := by
      unfold ε; field_simp [hδ.ne', (Real.rpow_pos_of_pos hcN_pos _).ne']
    have hcancel2 : (δ / cN ^ ((2 : ℝ) / 3)) * cN ^ ((2 : ℝ) / 3) = δ := by
      field_simp [(Real.rpow_pos_of_pos hcN_pos _).ne']
    linarith
  dsimp only
  exact hgoal

end StageIIHolderMarkov

end Papers.arxiv_2411_06573

end
