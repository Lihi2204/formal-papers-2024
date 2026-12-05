module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou, "Adaptive Gradient Normalization
and Independent Sampling for (Stochastic) Generalized-Smooth Optimization", arXiv:2410.14054 (TMLR
07/2025 camera-ready source), https://arxiv.org/abs/2410.14054. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_14054.Foundations

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Nonconvex Phase Retrieval Generalized Smoothness (Appendix C)

Formalization of Appendix C of Yang, Tripp, Sun, Zou, and Zhou, *Adaptive Gradient Normalization
and Independent Sampling for (Stochastic) Generalized-Smooth Optimization* (`arXiv:2410.14054`,
TMLR 07/2025 camera-ready source): the per-sample loss
`f_ξ(w) = (1 / 4) * (y_ξ - ⟪a_ξ, w⟫ ^ 2) ^ 2` and empirical objective
`F(w) = (2 / m) * ∑ ξ, f_ξ(w)` for real nonconvex phase retrieval on any real Hilbert space `E`
(in particular `EuclideanSpace ℝ (Fin d)`), their exact Fréchet gradients, the gradient-norm lower
bound, and the averaged symmetric `(L₀, L₁, 2 / 3)`-generalized smoothness inequalities.

## Main declarations

- `Optimization.phaseRetrievalSampleLoss`: per-sample phase retrieval loss
  `w ↦ (1 / 4) * (y - ⟪a, w⟫ ^ 2) ^ 2`, with `hasGradientAt_phaseRetrievalSampleLoss` and
  `gradient_phaseRetrievalSampleLoss`.
- `Optimization.phaseRetrievalEmpiricalLoss`: empirical objective
  `w ↦ (2 / m) * ∑ i, phaseRetrievalSampleLoss (a i) (y i) w`, with exact gradient formula.
- `Optimization.phaseRetrieval_norm_gradient_rpow_ge`: lower bound
  `(2 / 3) * (|⟪a, w⟫| ^ 2 - |y|) * ‖a‖ ^ (2 / 3) ≤ ‖∇ f_ξ(w)‖ ^ (2 / 3)` (eq. `\ref{PRgradient}`).
- `Optimization.phaseRetrievalSample_isSymGenSmooth`: exact symmetric generalized smoothness of
  each sample loss with `α = 2 / 3`, `L₀ = 4 * |y| * ‖a‖ ^ 2`, `L₁ = (9 / 2) * ‖a‖ ^ (4 / 3)`
  (and uniform bounds with `y_max`, `a_max`).
- `Optimization.phaseRetrievalEmpirical_norm_gradient_sub_le`: finite-sum symmetric generalized
  smoothness of the empirical objective (eq. `\ref{symmetric gs stochastic}`) with `α = 2 / 3`,
  `L₀ = 8 * y_max * a_max ^ 2`, and `L₁ = 9 * a_max ^ (4 / 3)`.

## Source correspondence

Read against `main.tex` (compiled section numbering):
- Section 4 & Section 7.1 (line 244, eq. `\ref{noncvxphaseretrieval}` line 573) and Appendix C
  (, , lines 888–950):
  - Eq. `\ref{phase retrieval objective}`: `phaseRetrievalSampleLoss`,
    `phaseRetrievalEmpiricalLoss`.
  - Eq. `\ref{PRgradient}`: `phaseRetrieval_norm_gradient_rpow_ge`.
  - Eq. `\ref{technical ineq}`: `abs_sq_inner_sub_sq_inner_le`.
  - Eq. `\ref{symmetric gs}` (per-sample): `phaseRetrievalSample_isSymGenSmooth`,
    `phaseRetrievalSample_isSymGenSmooth_of_le`.
  - Eq. `\ref{symmetric gs stochastic}` (empirical finite-sum):
    `phaseRetrievalEmpirical_sum_norm_gradient_sub_le`,
    `phaseRetrievalEmpirical_norm_gradient_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Gradient RealInnerProductSpace

namespace Optimization

section PhaseRetrievalDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Per-sample nonconvex phase retrieval loss `f_ξ(w) = (1 / 4) * (y - ⟪a, w⟫ ^ 2) ^ 2`. -/
noncomputable def phaseRetrievalSampleLoss (a : E) (y : ℝ) (w : E) : ℝ :=
  (1 / 4 : ℝ) * (y - ⟪a, w⟫ ^ 2) ^ 2

/-- Definitional unfolding of `Optimization.phaseRetrievalSampleLoss`. -/
theorem phaseRetrievalSampleLoss_def (a : E) (y : ℝ) (w : E) :
    phaseRetrievalSampleLoss a y w = (1 / 4 : ℝ) * (y - ⟪a, w⟫ ^ 2) ^ 2 := rfl

@[simp, grind =]
theorem phaseRetrievalSampleLoss_apply (a : E) (y : ℝ) (w : E) :
    phaseRetrievalSampleLoss a y w = (1 / 4 : ℝ) * (y - ⟪a, w⟫ ^ 2) ^ 2 := rfl

/-- Auxiliary difference-of-squares bound:
`|⟪a, w'⟫ ^ 2 - ⟪a, w⟫ ^ 2| ≤ ‖a‖ * (|⟪a, w'⟫| + |⟪a, w⟫|) * ‖w' - w‖`. -/
theorem abs_sq_inner_sub_sq_inner_le (a w w' : E) :
    |⟪a, w'⟫ ^ 2 - ⟪a, w⟫ ^ 2| ≤ ‖a‖ * (|⟪a, w'⟫| + |⟪a, w⟫|) * ‖w' - w‖ := by
  have hfac : ⟪a, w'⟫ ^ 2 - ⟪a, w⟫ ^ 2 = (⟪a, w'⟫ + ⟪a, w⟫) * ⟪a, w' - w⟫ := by
    rw [inner_sub_right]; ring
  rw [hfac, abs_mul]
  have h1 : |⟪a, w'⟫ + ⟪a, w⟫| ≤ |⟪a, w'⟫| + |⟪a, w⟫| := abs_add_le _ _
  have h2 : |⟪a, w' - w⟫| ≤ ‖a‖ * ‖w' - w‖ := abs_real_inner_le_norm a (w' - w)
  calc |⟪a, w'⟫ + ⟪a, w⟫| * |⟪a, w' - w⟫|
      ≤ (|⟪a, w'⟫| + |⟪a, w⟫|) * (‖a‖ * ‖w' - w‖) :=
        mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = ‖a‖ * (|⟪a, w'⟫| + |⟪a, w⟫|) * ‖w' - w‖ := by ring

/-- Empirical nonconvex phase retrieval objective:
`F(w) = (2 / m) * ∑ i ∈ s, f_i(w) = (1 / (2 m)) * ∑ i ∈ s, (y_i - ⟪a_i, w⟫ ^ 2) ^ 2`. -/
noncomputable def phaseRetrievalEmpiricalLoss {ι : Type*} (s : Finset ι) (a : ι → E) (y : ι → ℝ)
    (w : E) : ℝ :=
  (2 / (s.card : ℝ)) * ∑ i ∈ s, phaseRetrievalSampleLoss (a i) (y i) w

/-- Definitional unfolding of `Optimization.phaseRetrievalEmpiricalLoss`. -/
theorem phaseRetrievalEmpiricalLoss_def {ι : Type*} (s : Finset ι) (a : ι → E) (y : ι → ℝ)
    (w : E) :
    phaseRetrievalEmpiricalLoss s a y w =
      (2 / (s.card : ℝ)) * ∑ i ∈ s, phaseRetrievalSampleLoss (a i) (y i) w := rfl

end PhaseRetrievalDefs

section PhaseRetrieval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact gradient of the per-sample phase retrieval loss:
`∇ f_ξ(w) = ((⟪a, w⟫ ^ 2 - y) * ⟪a, w⟫) • a`. -/
theorem hasGradientAt_phaseRetrievalSampleLoss (a : E) (y : ℝ) (w : E) :
    HasGradientAt (phaseRetrievalSampleLoss a y) (((⟪a, w⟫ ^ 2 - y) * ⟪a, w⟫) • a) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hlin : HasFDerivAt (fun x : E ↦ ⟪a, x⟫) (innerSL ℝ a) w := (innerSL ℝ a).hasFDerivAt
  have hsq : HasFDerivAt (fun x : E ↦ ⟪a, x⟫ ^ 2) ((2 * ⟪a, w⟫) • innerSL ℝ a) w := by
    have h1 := ((hasDerivAt_pow 2 ⟪a, w⟫).comp_hasFDerivAt w hlin)
    exact h1.congr_fderiv (by ext v; simp [pow_one, smul_eq_mul])
  have hsub : HasFDerivAt (fun x : E ↦ y - ⟪a, x⟫ ^ 2) (-((2 * ⟪a, w⟫) • innerSL ℝ a)) w := by
    have h1 := (hasFDerivAt_const y w).fun_sub hsq
    exact h1.congr_fderiv (by ext v; simp)
  have hquad : HasFDerivAt (fun x : E ↦ (y - ⟪a, x⟫ ^ 2) ^ 2)
      ((2 * (y - ⟪a, w⟫ ^ 2)) • (-((2 * ⟪a, w⟫) • innerSL ℝ a))) w := by
    have h1 := (hasDerivAt_pow 2 (y - ⟪a, w⟫ ^ 2)).comp_hasFDerivAt w hsub
    exact h1.congr_fderiv (by ext v; simp [pow_one, smul_eq_mul])
  have hfull := hquad.const_mul (1 / 4 : ℝ)
  refine hfull.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply, Pi.neg_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
  ring

/-- The per-sample phase retrieval loss is everywhere differentiable. -/
theorem differentiable_phaseRetrievalSampleLoss (a : E) (y : ℝ) :
    Differentiable ℝ (phaseRetrievalSampleLoss a y) := fun w ↦
  (hasGradientAt_phaseRetrievalSampleLoss a y w).differentiableAt

/-- Explicit formula for `∇ (phaseRetrievalSampleLoss a y) w`. -/
@[simp, grind =]
theorem gradient_phaseRetrievalSampleLoss (a : E) (y : ℝ) (w : E) :
    ∇ (phaseRetrievalSampleLoss a y) w = ((⟪a, w⟫ ^ 2 - y) * ⟪a, w⟫) • a :=
  (hasGradientAt_phaseRetrievalSampleLoss a y w).gradient

/-- Subadditivity of `t ↦ t ^ (2 / 3)` on `[0, ∞)`:
`|u - v| ^ (2 / 3) ≥ |u| ^ (2 / 3) - |v| ^ (2 / 3)`. -/
private lemma rpow_two_thirds_sub_ge (u v : ℝ) :
    |u| ^ (2 / 3 : ℝ) - |v| ^ (2 / 3 : ℝ) ≤ |u - v| ^ (2 / 3 : ℝ) := by
  have hsub : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
      (p + q) ^ (2 / 3 : ℝ) ≤ p ^ (2 / 3 : ℝ) + q ^ (2 / 3 : ℝ) := by
    intro p q hp hq
    rcases eq_or_lt_of_le (add_nonneg hp hq) with h0 | hpos
    · have hp0 : p = 0 := by linarith
      have hq0 : q = 0 := by linarith
      simp [hp0, hq0]
    · have hle_one : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ (2 / 3 : ℝ) := by
        intro t ht0 ht1
        rcases eq_or_lt_of_le ht0 with rfl | htpos
        · simp
        · simpa [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
      have h1 : p / (p + q) ≤ (p / (p + q)) ^ (2 / 3 : ℝ) :=
        hle_one _ (div_nonneg hp hpos.le) ((div_le_one hpos).2 (by linarith))
      have h2 : q / (p + q) ≤ (q / (p + q)) ^ (2 / 3 : ℝ) :=
        hle_one _ (div_nonneg hq hpos.le) ((div_le_one hpos).2 (by linarith))
      have hsum : 1 ≤ (p / (p + q)) ^ (2 / 3 : ℝ) + (q / (p + q)) ^ (2 / 3 : ℝ) := by
        have : p / (p + q) + q / (p + q) = 1 := by field_simp [hpos.ne']
        linarith
      rw [Real.div_rpow hp hpos.le, Real.div_rpow hq hpos.le, ← add_div,
        one_le_div (Real.rpow_pos_of_pos hpos _)] at hsum
      exact hsum
  have htri : |u| ≤ |u - v| + |v| := by
    simpa [sub_add_cancel] using abs_add_le (u - v) v
  have hmono : |u| ^ (2 / 3 : ℝ) ≤ (|u - v| + |v|) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow (abs_nonneg _) htri (by norm_num)
  linarith [hsub |u - v| |v| (abs_nonneg _) (abs_nonneg _)]

/-- Young's inequality for `(p, q) = (3, 3 / 2)`:
`r ^ (2 / 3) * s ^ (2 / 3) ≤ (1 / 3) * r ^ 2 + (2 / 3) * s` for `r, s ≥ 0`. -/
private lemma rpow_two_thirds_mul_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r ^ (2 / 3 : ℝ) * s ^ (2 / 3 : ℝ) ≤ (1 / 3 : ℝ) * r ^ 2 + (2 / 3 : ℝ) * s := by
  have hy := Real.young_inequality_of_nonneg (a := r ^ (2 / 3 : ℝ)) (b := s ^ (2 / 3 : ℝ))
    (p := 3) (q := 3 / 2) (Real.rpow_nonneg hr _) (Real.rpow_nonneg hs _)
    (by constructor <;> norm_num)
  have h1 : (r ^ (2 / 3 : ℝ)) ^ (3 : ℝ) = r ^ 2 := by
    rw [← Real.rpow_mul hr]; norm_num
  have h2 : (s ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = s := by
    rw [← Real.rpow_mul hs]; norm_num
  rw [h1, h2] at hy
  linarith

/-- Gradient-norm lower bound for nonconvex phase retrieval:
`(2 / 3) * (|⟪a, w⟫| ^ 2 - |y|) * ‖a‖ ^ (2 / 3) ≤ ‖∇ f_ξ(w)‖ ^ (2 / 3)`. -/
theorem phaseRetrieval_norm_gradient_rpow_ge (a : E) (y : ℝ) (w : E) :
    (2 / 3 : ℝ) * (|⟪a, w⟫| ^ 2 - |y|) * ‖a‖ ^ (2 / 3 : ℝ) ≤
      ‖∇ (phaseRetrievalSampleLoss a y) w‖ ^ (2 / 3 : ℝ) := by
  rw [gradient_phaseRetrievalSampleLoss, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  set t : ℝ := |⟪a, w⟫|
  have ht : 0 ≤ t := abs_nonneg _
  have hfactor : |(⟪a, w⟫ ^ 2 - y) * ⟪a, w⟫| = |t ^ 3 - y * t| := by
    rw [abs_mul, mul_comm |⟪a, w⟫ ^ 2 - y| |⟪a, w⟫|]
    have hsq : ⟪a, w⟫ ^ 2 = t ^ 2 := (sq_abs ⟪a, w⟫).symm
    have h1 : t * |⟪a, w⟫ ^ 2 - y| = |t| * |t ^ 2 - y| := by
      rw [abs_of_nonneg ht, hsq]
    rw [h1, ← abs_mul]
    congr 1; ring
  rw [hfactor]
  have hsub := rpow_two_thirds_sub_ge (t ^ 3) (y * t)
  have hpow3 : |t ^ 3| ^ (2 / 3 : ℝ) = t ^ 2 := by
    rw [abs_of_nonneg (pow_nonneg ht 3), show (t ^ 3 : ℝ) = t ^ (3 : ℝ) by norm_cast,
      ← Real.rpow_mul ht]
    norm_num
  have hprod : |y * t| ^ (2 / 3 : ℝ) = t ^ (2 / 3 : ℝ) * |y| ^ (2 / 3 : ℝ) := by
    rw [abs_mul, abs_of_nonneg ht, Real.mul_rpow (abs_nonneg _) ht, mul_comm]
  rw [hpow3, hprod] at hsub
  have hyoung := rpow_two_thirds_mul_le ht (abs_nonneg y)
  have hinner : (2 / 3 : ℝ) * (t ^ 2 - |y|) ≤ |t ^ 3 - y * t| ^ (2 / 3 : ℝ) := by
    linarith
  exact mul_le_mul_of_nonneg_right hinner (Real.rpow_nonneg (norm_nonneg _) _)

/-- Exact per-sample symmetric generalized smoothness:
each sample loss `f_ξ(w) = (1 / 4) * (y - ⟪a, w⟫ ^ 2) ^ 2` satisfies `IsSymGenSmooth` with
`L₀ = 4 * |y| * ‖a‖ ^ 2`, `L₁ = (9 / 2) * ‖a‖ ^ (4 / 3)`, and `α = 2 / 3`. -/
theorem phaseRetrievalSample_isSymGenSmooth (a : E) (y : ℝ) :
    IsSymGenSmooth (4 * |y| * ‖a‖ ^ 2) ((9 / 2 : ℝ) * ‖a‖ ^ (4 / 3 : ℝ)) (2 / 3 : ℝ)
      (phaseRetrievalSampleLoss a y) := by
  refine ⟨differentiable_phaseRetrievalSampleLoss a y, by positivity, by positivity,
    by norm_num, by norm_num, fun w w' ↦ ?_⟩
  have hdiff_eq : ‖∇ (phaseRetrievalSampleLoss a y) w - ∇ (phaseRetrievalSampleLoss a y) w'‖ =
      (1 / 2 : ℝ) *
        |((⟪a, w⟫ ^ 2 + ⟪a, w'⟫ ^ 2 - 2 * y) * (⟪a, w⟫ - ⟪a, w'⟫) +
          (⟪a, w⟫ ^ 2 - ⟪a, w'⟫ ^ 2) * (⟪a, w⟫ + ⟪a, w'⟫))| * ‖a‖ := by
    rw [gradient_phaseRetrievalSampleLoss, gradient_phaseRetrievalSampleLoss, ← sub_smul, norm_smul,
      Real.norm_eq_abs]
    have hid : (⟪a, w⟫ ^ 2 - y) * ⟪a, w⟫ - (⟪a, w'⟫ ^ 2 - y) * ⟪a, w'⟫ =
        (1 / 2 : ℝ) * ((⟪a, w⟫ ^ 2 + ⟪a, w'⟫ ^ 2 - 2 * y) * (⟪a, w⟫ - ⟪a, w'⟫) +
          (⟪a, w⟫ ^ 2 - ⟪a, w'⟫ ^ 2) * (⟪a, w⟫ + ⟪a, w'⟫)) := by ring
    rw [hid, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [hdiff_eq]
  set u := ⟪a, w⟫
  set v := ⟪a, w'⟫
  have htri : |(u ^ 2 + v ^ 2 - 2 * y) * (u - v) + (u ^ 2 - v ^ 2) * (u + v)| ≤
      |u ^ 2 + v ^ 2 - 2 * y| * |u - v| + |u ^ 2 - v ^ 2| * |u + v| := by
    calc |(u ^ 2 + v ^ 2 - 2 * y) * (u - v) + (u ^ 2 - v ^ 2) * (u + v)|
        ≤ |(u ^ 2 + v ^ 2 - 2 * y) * (u - v)| + |(u ^ 2 - v ^ 2) * (u + v)| := abs_add_le _ _
      _ = |u ^ 2 + v ^ 2 - 2 * y| * |u - v| + |u ^ 2 - v ^ 2| * |u + v| := by
          rw [abs_mul, abs_mul]
  have hterm1_a : |u ^ 2 + v ^ 2 - 2 * y| ≤ |u| ^ 2 + |v| ^ 2 + 2 * |y| := by
    calc |u ^ 2 + v ^ 2 - 2 * y| ≤ |u ^ 2 + v ^ 2| + |2 * y| := abs_sub _ _
      _ ≤ |u ^ 2| + |v ^ 2| + |2 * y| := by linarith [abs_add_le (u ^ 2) (v ^ 2)]
      _ = |u| ^ 2 + |v| ^ 2 + 2 * |y| := by
          rw [abs_pow, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hterm1_b : |u - v| ≤ ‖a‖ * ‖w - w'‖ := by
    simpa [u, v, inner_sub_right] using abs_real_inner_le_norm a (w - w')
  have hterm1 : |u ^ 2 + v ^ 2 - 2 * y| * |u - v| ≤
      (|u| ^ 2 + |v| ^ 2 + 2 * |y|) * (‖a‖ * ‖w - w'‖) :=
    mul_le_mul hterm1_a hterm1_b (abs_nonneg _) (by positivity)
  have hterm2_a : |u ^ 2 - v ^ 2| ≤ ‖a‖ * (|u| + |v|) * ‖w - w'‖ :=
    abs_sq_inner_sub_sq_inner_le a w' w
  have hterm2_b : |u + v| ≤ |u| + |v| := abs_add_le u v
  have hterm2 : |u ^ 2 - v ^ 2| * |u + v| ≤ (|u| + |v|) ^ 2 * (‖a‖ * ‖w - w'‖) := by
    calc |u ^ 2 - v ^ 2| * |u + v|
        ≤ (‖a‖ * (|u| + |v|) * ‖w - w'‖) * (|u| + |v|) :=
          mul_le_mul hterm2_a hterm2_b (abs_nonneg _) (by positivity)
      _ = (|u| + |v|) ^ 2 * (‖a‖ * ‖w - w'‖) := by ring
  have hsq_sum : (|u| + |v|) ^ 2 ≤ 2 * |u| ^ 2 + 2 * |v| ^ 2 := by
    nlinarith [sq_nonneg (|u| - |v|)]
  have hcomb : (1 / 2 : ℝ) * |(u ^ 2 + v ^ 2 - 2 * y) * (u - v) + (u ^ 2 - v ^ 2) * (u + v)| *
      ‖a‖ ≤
      (1 / 2 : ℝ) * ‖w - w'‖ * ‖a‖ ^ 2 * (3 * |u| ^ 2 + 3 * |v| ^ 2 + 2 * |y|) := by
    have hinner : |(u ^ 2 + v ^ 2 - 2 * y) * (u - v) + (u ^ 2 - v ^ 2) * (u + v)| ≤
        (3 * |u| ^ 2 + 3 * |v| ^ 2 + 2 * |y|) * (‖a‖ * ‖w - w'‖) := by
      have h2' : (|u| + |v|) ^ 2 * (‖a‖ * ‖w - w'‖) ≤
          (2 * |u| ^ 2 + 2 * |v| ^ 2) * (‖a‖ * ‖w - w'‖) :=
        mul_le_mul_of_nonneg_right hsq_sum (by positivity)
      linarith
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 1 / 2)) (norm_nonneg a)
    linarith
  have ha_split : ‖a‖ ^ 2 = ‖a‖ ^ (4 / 3 : ℝ) * ‖a‖ ^ (2 / 3 : ℝ) := by
    rcases eq_or_lt_of_le (norm_nonneg a) with h0 | hpos
    · simp [← h0]
    · rw [← Real.rpow_add hpos]; norm_num
  have hgw := phaseRetrieval_norm_gradient_rpow_ge a y w
  have hgw' := phaseRetrieval_norm_gradient_rpow_ge a y w'
  have hbound : (1 / 2 : ℝ) * ‖a‖ ^ 2 * (3 * |u| ^ 2 + 3 * |v| ^ 2 + 2 * |y|) ≤
      4 * |y| * ‖a‖ ^ 2 +
        (9 / 2 : ℝ) * ‖a‖ ^ (4 / 3 : ℝ) *
          ((‖∇ (phaseRetrievalSampleLoss a y) w‖ ^ (2 / 3 : ℝ) +
            ‖∇ (phaseRetrievalSampleLoss a y) w'‖ ^ (2 / 3 : ℝ)) / 2) := by
    have hrew : (1 / 2 : ℝ) * ‖a‖ ^ 2 * (3 * |u| ^ 2 + 3 * |v| ^ 2 + 2 * |y|) =
        4 * |y| * ‖a‖ ^ 2 +
          (9 / 4 : ℝ) * ‖a‖ ^ (4 / 3 : ℝ) *
            ((2 / 3 : ℝ) * (|u| ^ 2 - |y|) * ‖a‖ ^ (2 / 3 : ℝ) +
              (2 / 3 : ℝ) * (|v| ^ 2 - |y|) * ‖a‖ ^ (2 / 3 : ℝ)) := by
      rw [ha_split]; ring
    rw [hrew]
    have hsum : (2 / 3 : ℝ) * (|u| ^ 2 - |y|) * ‖a‖ ^ (2 / 3 : ℝ) +
        (2 / 3 : ℝ) * (|v| ^ 2 - |y|) * ‖a‖ ^ (2 / 3 : ℝ) ≤
        ‖∇ (phaseRetrievalSampleLoss a y) w‖ ^ (2 / 3 : ℝ) +
          ‖∇ (phaseRetrievalSampleLoss a y) w'‖ ^ (2 / 3 : ℝ) := add_le_add hgw hgw'
    have hmul := mul_le_mul_of_nonneg_left hsum
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) (Real.rpow_nonneg (norm_nonneg a) (4 / 3 : ℝ)))
    linarith
  calc (1 / 2 : ℝ) * |(u ^ 2 + v ^ 2 - 2 * y) * (u - v) + (u ^ 2 - v ^ 2) * (u + v)| * ‖a‖
      ≤ (1 / 2 : ℝ) * ‖w - w'‖ * ‖a‖ ^ 2 * (3 * |u| ^ 2 + 3 * |v| ^ 2 + 2 * |y|) := hcomb
    _ = ((1 / 2 : ℝ) * ‖a‖ ^ 2 * (3 * |u| ^ 2 + 3 * |v| ^ 2 + 2 * |y|)) * ‖w - w'‖ := by ring
    _ ≤ (4 * |y| * ‖a‖ ^ 2 +
          (9 / 2 : ℝ) * ‖a‖ ^ (4 / 3 : ℝ) *
            ((‖∇ (phaseRetrievalSampleLoss a y) w‖ ^ (2 / 3 : ℝ) +
              ‖∇ (phaseRetrievalSampleLoss a y) w'‖ ^ (2 / 3 : ℝ)) / 2)) * ‖w - w'‖ :=
        mul_le_mul_of_nonneg_right hbound (norm_nonneg _)

/-- Uniform per-sample symmetric generalized smoothness under upper bounds `|y| ≤ yMax` and
`‖a‖ ≤ aMax`: `L₀ = 4 * yMax * aMax ^ 2`, `L₁ = (9 / 2) * aMax ^ (4 / 3)`, `α = 2 / 3`. -/
theorem phaseRetrievalSample_isSymGenSmooth_of_le (a : E) (y aMax yMax : ℝ)
    (ha : ‖a‖ ≤ aMax) (hy : |y| ≤ yMax) :
    IsSymGenSmooth (4 * yMax * aMax ^ 2) ((9 / 2 : ℝ) * aMax ^ (4 / 3 : ℝ)) (2 / 3 : ℝ)
      (phaseRetrievalSampleLoss a y) := by
  have h := phaseRetrievalSample_isSymGenSmooth a y
  have ha0 : 0 ≤ aMax := (norm_nonneg a).trans ha
  have hy0 : 0 ≤ yMax := (abs_nonneg y).trans hy
  refine ⟨h.1, by positivity, by positivity, by norm_num, by norm_num, fun w w' ↦ ?_⟩
  have hle := h.2.2.2.2.2 w w'
  have hL0 : 4 * |y| * ‖a‖ ^ 2 ≤ 4 * yMax * aMax ^ 2 := by
    have hsq : ‖a‖ ^ 2 ≤ aMax ^ 2 := pow_le_pow_left₀ (norm_nonneg a) ha 2
    nlinarith [mul_le_mul hy hsq (sq_nonneg ‖a‖) hy0]
  have hL1 : (9 / 2 : ℝ) * ‖a‖ ^ (4 / 3 : ℝ) ≤ (9 / 2 : ℝ) * aMax ^ (4 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg a) ha (by norm_num)) (by norm_num)
  have havg_nn : 0 ≤ (‖∇ (phaseRetrievalSampleLoss a y) w‖ ^ (2 / 3 : ℝ) +
      ‖∇ (phaseRetrievalSampleLoss a y) w'‖ ^ (2 / 3 : ℝ)) / 2 := by positivity
  exact hle.trans (mul_le_mul_of_nonneg_right
    (add_le_add hL0 (mul_le_mul_of_nonneg_right hL1 havg_nn)) (norm_nonneg _))

/-- Exact gradient of the empirical phase retrieval objective. -/
theorem hasGradientAt_phaseRetrievalEmpiricalLoss {ι : Type*} (s : Finset ι) (a : ι → E)
    (y : ι → ℝ) (w : E) :
    HasGradientAt (phaseRetrievalEmpiricalLoss s a y)
      ((2 / (s.card : ℝ)) • ∑ i ∈ s, ∇ (phaseRetrievalSampleLoss (a i) (y i)) w) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun x ↦ ∑ i ∈ s, phaseRetrievalSampleLoss (a i) (y i) x)
      (∑ i ∈ s, innerSL ℝ (∇ (phaseRetrievalSampleLoss (a i) (y i)) w)) w :=
    HasFDerivAt.fun_sum fun i _ ↦
      hasGradientAt_iff_hasFDerivAt.1 (by
        rw [gradient_phaseRetrievalSampleLoss]
        exact hasGradientAt_phaseRetrievalSampleLoss (a i) (y i) w)
  have hmul := hsum.const_mul (2 / (s.card : ℝ))
  refine hmul.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, sum_inner, RCLike.conj_to_real, smul_eq_mul]

/-- Explicit gradient formula for the empirical phase retrieval objective. -/
theorem gradient_phaseRetrievalEmpiricalLoss {ι : Type*} (s : Finset ι) (a : ι → E) (y : ι → ℝ)
    (w : E) :
    ∇ (phaseRetrievalEmpiricalLoss s a y) w =
      (2 / (s.card : ℝ)) • ∑ i ∈ s, ∇ (phaseRetrievalSampleLoss (a i) (y i)) w :=
  (hasGradientAt_phaseRetrievalEmpiricalLoss s a y w).gradient

/-- Finite-sum symmetric generalized smoothness for nonconvex phase retrieval: for a nonempty
dataset `s` with `‖a_i‖ ≤ aMax` and `|y_i| ≤ yMax`, the averaged sample gradient differences
satisfy the finite-sum symmetric bound with `α = 2 / 3`, `L₀ = 8 * yMax * aMax ^ 2`, and
`L₁ = 9 * aMax ^ (4 / 3)`. -/
theorem phaseRetrievalEmpirical_sum_norm_gradient_sub_le {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (a : ι → E) (y : ι → ℝ) (aMax yMax : ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ aMax) (hy : ∀ i ∈ s, |y i| ≤ yMax) (w w' : E) :
    (2 / (s.card : ℝ)) *
        ∑ i ∈ s, ‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w -
          ∇ (phaseRetrievalSampleLoss (a i) (y i)) w'‖ ≤
      ‖w - w'‖ *
        (8 * yMax * aMax ^ 2 +
          (9 * aMax ^ (4 / 3 : ℝ) / (s.card : ℝ)) *
            ∑ i ∈ s,
              (‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w‖ ^ (2 / 3 : ℝ) +
                ‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w'‖ ^ (2 / 3 : ℝ)) / 2) := by
  have hm : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  have hsum_le :
      ∑ i ∈ s, ‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w -
          ∇ (phaseRetrievalSampleLoss (a i) (y i)) w'‖ ≤
        ∑ i ∈ s,
          (4 * yMax * aMax ^ 2 +
            (9 / 2 : ℝ) * aMax ^ (4 / 3 : ℝ) *
              ((‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w‖ ^ (2 / 3 : ℝ) +
                ‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w'‖ ^ (2 / 3 : ℝ)) / 2)) *
            ‖w - w'‖ :=
    Finset.sum_le_sum fun i hi ↦
      (phaseRetrievalSample_isSymGenSmooth_of_le (a i) (y i) aMax yMax (ha i hi)
        (hy i hi)).2.2.2.2.2 w w'
  have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm.le)
  refine hmul.trans_eq ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hm.ne']
  ring

/-- Empirical gradient difference bound for nonconvex phase retrieval (immediate triangle-inequality
corollary of `phaseRetrievalEmpirical_sum_norm_gradient_sub_le`). -/
theorem phaseRetrievalEmpirical_norm_gradient_sub_le {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (a : ι → E) (y : ι → ℝ) (aMax yMax : ℝ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ aMax) (hy : ∀ i ∈ s, |y i| ≤ yMax) (w w' : E) :
    ‖∇ (phaseRetrievalEmpiricalLoss s a y) w - ∇ (phaseRetrievalEmpiricalLoss s a y) w'‖ ≤
      ‖w - w'‖ *
        (8 * yMax * aMax ^ 2 +
          (9 * aMax ^ (4 / 3 : ℝ) / (s.card : ℝ)) *
            ∑ i ∈ s,
              (‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w‖ ^ (2 / 3 : ℝ) +
                ‖∇ (phaseRetrievalSampleLoss (a i) (y i)) w'‖ ^ (2 / 3 : ℝ)) / 2) := by
  have hm : (0 : ℝ) < s.card := Nat.cast_pos.2 hs.card_pos
  rw [gradient_phaseRetrievalEmpiricalLoss, gradient_phaseRetrievalEmpiricalLoss, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hm)]
  exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (div_nonneg (by norm_num) hm.le)).trans
    (phaseRetrievalEmpirical_sum_norm_gradient_sub_le hs a y aMax yMax ha hy w w')

end PhaseRetrieval

end Optimization
