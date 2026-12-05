module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Difeng Cai, Edmond Chow, Yuanzhe Xi,
   "Posterior Covariance Structures in Gaussian Processes", arXiv:2408.07379 (v1),
   https://arxiv.org/abs/2408.07379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2408_07379.Defs

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Posterior Covariance Structures in Gaussian Processes: Counterexamples for Compiled-Source
Discrepancies

This module records two compiling Lean 4 counterexamples on the canonical one-dimensional
Euclidean space `EuclideanSpace ℝ (Fin 1)` with observation set $S = \{0\}$ and unit bandwidth
$\rho = 1$, documenting an argument-asymmetry discrepancy in the $\mathrm{dist}(y, S)$ branch of
two intermediate estimates in `main.tex` (`arXiv:2408.07379v1`).

## Source correspondence

- `\label{thm:error1}`, `\eqref{eq:RxyCase1far}` (lines 534–539): Under the disjunctive assumption
  $\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
  $\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ together with
  $\|x - y\| \ge \sqrt{2}\omega\rho$, the bound
  $|R_{S,\rho}(x, y)| \le e^{-\omega^2} + e^{-\hat{\omega}^2}\sqrt{r}\|K_{SS}^{-1} K_{Sy}\|_2$
  holds in the $\mathrm{dist}(x, S)$ branch, whereas swapping $x$ and $y$ in the
  $\mathrm{dist}(y, S)$ branch produces $\|K_{SS}^{-1} K_{Sx}\|_2$ rather than
  $\|K_{SS}^{-1} K_{Sy}\|_2$. The witness $S = \{0\}$, $\rho = 1$, $x = -e_0$, $y = 2 e_0$,
  $\omega = 3/\sqrt{2}$, $\hat{\omega} = \sqrt{2}$ refutes the literal $\mathrm{dist}(y, S)$
  statement (`counterexample_thm_error1_dist_right`, `not_thm_error1_literal`).
- `\label{thm:lowerbound}`, `\eqref{eq:RxyCase1near}` (lines 656–660): Under the same disjunctive
  assumption, the lower bound
  $|R_{S,\rho}(x, y)| \ge \kappa_\rho(x, y) - \sqrt{r}e^{-\hat{\omega}^2}\|K_{SS}^{-1} K_{Sy}\|_2$
  holds in the $\mathrm{dist}(x, S)$ branch, while the $\mathrm{dist}(y, S)$ branch requires
  $\|K_{SS}^{-1} K_{Sx}\|_2$. The witness $S = \{0\}$, $\rho = 1$, $x = e_0$, $y = 2 e_0$,
  $\hat{\omega} = \sqrt{2}$ refutes the literal $\mathrm{dist}(y, S)$ statement
  (`counterexample_thm_lowerbound_dist_right`, `not_thm_lowerbound_literal`).

In both theorems, the subsequent $\Gamma_2$ bounds `\eqref{eq:RxyCase1Gamma}` and
`\eqref{eq:RxyLower}` remain valid under the full disjunction since both
$\|K_{SS}^{-1} K_{Sx}\|_2 \le \Gamma_2$ and $\|K_{SS}^{-1} K_{Sy}\|_2 \le \Gamma_2$.

## Main declarations

- `Papers.arxiv_2408_07379.counterexample_thm_error1_dist_right`
- `Papers.arxiv_2408_07379.not_thm_error1_literal`
- `Papers.arxiv_2408_07379.counterexample_thm_lowerbound_dist_right`
- `Papers.arxiv_2408_07379.not_thm_lowerbound_literal`

## Formalization Notes

This module supplies the compiling counterexamples for the two asymmetric-branch statement
discrepancies recorded in `README.md#formalization-notes` (`\eqref{eq:RxyCase1far}` in
`\label{thm:error1}` and `\eqref{eq:RxyCase1near}` in `\label{thm:lowerbound}`).
-/

public section

namespace Papers.arxiv_2408_07379

section OneDimWitness

private def errataPt1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ a)

private lemma norm_errataPt1 (a : ℝ) : ‖errataPt1 a‖ = |a| := by
  rw [errataPt1, PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq_eq_abs]

private lemma errataPt1_sub (a b : ℝ) : errataPt1 a - errataPt1 b = errataPt1 (a - b) := by
  ext i
  rfl

private lemma norm_errataPt1_sub (a b : ℝ) : ‖errataPt1 a - errataPt1 b‖ = |a - b| := by
  rw [errataPt1_sub, norm_errataPt1]

private lemma errata_pointSetDist_zero (a : ℝ) :
    pointSetDist (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) (errataPt1 a) = |a| := by
  have hrange : Set.range (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) = {0} := by
    ext z
    simp
  rw [pointSetDist_def, hrange, Metric.infDist_singleton, dist_zero_right, norm_errataPt1]

private lemma errata_kernelMatrix_zero_one :
    kernelMatrix (gaussianCov 1)
        (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1)))
        (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) =
      (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp

private lemma errata_krigingWeights_zero_one (a : ℝ) :
    krigingWeights (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) 1 (errataPt1 a) =
      fun _ ↦ Real.exp (-(a ^ 2 / 2)) := by
  rw [krigingWeights_def, errata_kernelMatrix_zero_one, inv_one, Matrix.one_mulVec]
  ext i
  rw [gaussianCov_eq_exp, zero_sub, norm_neg, norm_errataPt1, sq_abs]
  ring_nf

private lemma errata_norm_krigingWeights_zero_one (a : ℝ) :
    ‖WithLp.toLp 2
        (krigingWeights (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) 1 (errataPt1 a))‖ =
      Real.exp (-(a ^ 2 / 2)) := by
  rw [errata_krigingWeights_zero_one, PiLp.norm_eq_of_L2]
  simp [Real.sqrt_sq (Real.exp_pos _).le]

private lemma errata_posteriorCov_zero_one (a b : ℝ) :
    posteriorCov (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) 1 (errataPt1 a) (errataPt1 b) =
      Real.exp (-((a - b) ^ 2 / 2)) - Real.exp (-(a ^ 2 / 2) - b ^ 2 / 2) := by
  rw [posteriorCov_eq_sub_dotProduct_krigingWeights, errata_krigingWeights_zero_one]
  simp only [dotProduct, Fin.sum_univ_one]
  rw [gaussianCov_eq_exp, gaussianCov_eq_exp, norm_errataPt1_sub, sub_zero, norm_errataPt1,
    sq_abs, sq_abs, ← Real.exp_add]
  congr 2 <;> ring

private lemma two_add_exp_half_lt_exp_two :
    2 + Real.exp (1 / 2 : ℝ) < Real.exp 2 := by
  have h1_gt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h1_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hhalf_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hhalf_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith

end OneDimWitness

section Counterexamples

/-- Concrete one-dimensional counterexample showing that the asymmetric upper bound
$|R_{S,\rho}(x, y)| \le e^{-\omega^2} + e^{-\hat{\omega}^2}\sqrt{r}\|K_{SS}^{-1} K_{Sy}\|_2$
fails in the $\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ branch when
$\|K_{SS}^{-1} K_{Sy}\|_2$ is not swapped to $\|K_{SS}^{-1} K_{Sx}\|_2$. -/
theorem counterexample_thm_error1_dist_right :
    ∃ (s : Fin 1 → EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin 1))
      (ω ωhat : ℝ),
      0 < ρ ∧ Function.Injective s ∧ 0 < ω ∧ 0 < ωhat ∧
      Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y ∧
      Real.sqrt 2 * ω * ρ ≤ ‖x - y‖ ∧
      Real.exp (-ω ^ 2) +
        Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card (Fin 1)) *
          ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ <
        |posteriorCov s ρ x y| := by
  refine ⟨fun _ ↦ 0, 1, errataPt1 (-1), errataPt1 2, 3 / Real.sqrt 2, Real.sqrt 2,
    by norm_num, Function.injective_of_subsingleton _, by positivity, by positivity, ?_, ?_, ?_⟩
  · rw [errata_pointSetDist_zero]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsq]
    norm_num
  · rw [norm_errataPt1_sub]
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hmul : Real.sqrt 2 * (3 / Real.sqrt 2) * 1 = 3 := by field_simp [hne]
    rw [hmul]
    norm_num
  · rw [errata_posteriorCov_zero_one, errata_norm_krigingWeights_zero_one]
    have hω : -((3 / Real.sqrt 2) ^ 2) = -(9 / 2 : ℝ) := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hωhat : -(Real.sqrt 2 ^ 2) = (-2 : ℝ) := by
      rw [Real.sq_sqrt (by norm_num)]
    have hcard : Real.sqrt (Fintype.card (Fin 1) : ℝ) = 1 := by norm_num
    have hlhs : Real.exp (-((3 / Real.sqrt 2) ^ 2)) +
        Real.exp (-(Real.sqrt 2 ^ 2)) * Real.sqrt (Fintype.card (Fin 1) : ℝ) *
          Real.exp (-(2 ^ 2 / 2 : ℝ)) =
        Real.exp (-(9 / 2 : ℝ)) + Real.exp (-4 : ℝ) := by
      rw [hω, hωhat, hcard, mul_one, ← Real.exp_add]
      congr 2
      norm_num
    have hrhs_arg1 : -((-1 - 2 : ℝ) ^ 2 / 2) = -(9 / 2 : ℝ) := by norm_num
    have hrhs_arg2 : -((-1 : ℝ) ^ 2 / 2) - 2 ^ 2 / 2 = -(5 / 2 : ℝ) := by norm_num
    have hrhs_neg : Real.exp (-(9 / 2 : ℝ)) - Real.exp (-(5 / 2 : ℝ)) < 0 := by
      have hlt : Real.exp (-(9 / 2 : ℝ)) < Real.exp (-(5 / 2 : ℝ)) :=
        Real.exp_lt_exp.mpr (by norm_num)
      linarith
    rw [hlhs, hrhs_arg1, hrhs_arg2, abs_of_neg hrhs_neg, neg_sub]
    have hmul := mul_lt_mul_of_pos_right two_add_exp_half_lt_exp_two (Real.exp_pos (-(9 / 2 : ℝ)))
    rw [add_mul, ← Real.exp_add, ← Real.exp_add] at hmul
    have h1 : (1 / 2 : ℝ) + -(9 / 2) = -4 := by norm_num
    have h2 : (2 : ℝ) + -(9 / 2) = -(5 / 2) := by norm_num
    rw [h1, h2] at hmul
    linarith

/-- Negation of the universally quantified literal upper-bound claim under the disjunctive
condition $\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
$\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$. -/
theorem not_thm_error1_literal :
    ¬ ∀ (d r : ℕ) [NeZero r] (s : Fin r → EuclideanSpace ℝ (Fin d))
        (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (ω ωhat : ℝ),
        0 < ρ → Function.Injective s → 0 < ω → 0 < ωhat →
        (Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x ∨
          Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y) →
        Real.sqrt 2 * ω * ρ ≤ ‖x - y‖ →
        |posteriorCov s ρ x y| ≤
          Real.exp (-ω ^ 2) +
            Real.exp (-ωhat ^ 2) * Real.sqrt (Fintype.card (Fin r)) *
              ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ := by
  intro hall
  obtain ⟨s, ρ, x, y, ω, ωhat, hρ, hs, hω, hωhat, hdist_y, hxy, hlt⟩ :=
    counterexample_thm_error1_dist_right
  have hle := hall 1 1 s ρ x y ω ωhat hρ hs hω hωhat (Or.inr hdist_y) hxy
  linarith

/-- Concrete one-dimensional counterexample showing that the asymmetric lower bound
$|R_{S,\rho}(x, y)| \ge \kappa_\rho(x, y) - \sqrt{r}e^{-\hat{\omega}^2}\|K_{SS}^{-1} K_{Sy}\|_2$
fails in the $\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ branch when
$\|K_{SS}^{-1} K_{Sy}\|_2$ is not swapped to $\|K_{SS}^{-1} K_{Sx}\|_2$. -/
theorem counterexample_thm_lowerbound_dist_right :
    ∃ (s : Fin 1 → EuclideanSpace ℝ (Fin 1)) (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin 1))
      (ωhat : ℝ),
      0 < ρ ∧ Function.Injective s ∧ 0 < ωhat ∧
      Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y ∧
      |posteriorCov s ρ x y| <
        gaussianCov ρ x y -
          Real.sqrt (Fintype.card (Fin 1)) * Real.exp (-ωhat ^ 2) *
            ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ := by
  refine ⟨fun _ ↦ 0, 1, errataPt1 1, errataPt1 2, Real.sqrt 2,
    by norm_num, Function.injective_of_subsingleton _, by positivity, ?_, ?_⟩
  · rw [errata_pointSetDist_zero]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [hsq]
    norm_num
  · rw [errata_posteriorCov_zero_one, errata_norm_krigingWeights_zero_one, gaussianCov_eq_exp,
      norm_errataPt1_sub]
    have hωhat : -(Real.sqrt 2 ^ 2) = (-2 : ℝ) := by
      rw [Real.sq_sqrt (by norm_num)]
    have hcard : Real.sqrt (Fintype.card (Fin 1) : ℝ) = 1 := by norm_num
    have harg1 : -((1 - 2 : ℝ) ^ 2 / 2) = -(1 / 2 : ℝ) := by norm_num
    have harg2 : -((1 : ℝ) ^ 2 / 2) - 2 ^ 2 / 2 = -(5 / 2 : ℝ) := by norm_num
    have harg3 : -(|(1 : ℝ) - 2| ^ 2 / (2 * 1 ^ 2)) = -(1 / 2 : ℝ) := by norm_num
    have hpos : 0 < Real.exp (-(1 / 2 : ℝ)) - Real.exp (-(5 / 2 : ℝ)) := by
      have hlt : Real.exp (-(5 / 2 : ℝ)) < Real.exp (-(1 / 2 : ℝ)) :=
        Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hsub : Real.sqrt (Fintype.card (Fin 1) : ℝ) * Real.exp (-(Real.sqrt 2 ^ 2)) *
        Real.exp (-(2 ^ 2 / 2 : ℝ)) = Real.exp (-4 : ℝ) := by
      rw [hcard, one_mul, hωhat, ← Real.exp_add]
      congr 1
      norm_num
    rw [harg1, harg2, harg3, abs_of_pos hpos, hsub]
    have hexp : Real.exp (-4 : ℝ) < Real.exp (-(5 / 2 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith

/-- Negation of the universally quantified literal lower-bound claim under the disjunctive
condition $\mathrm{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
$\mathrm{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$. -/
theorem not_thm_lowerbound_literal :
    ¬ ∀ (d r : ℕ) [NeZero r] (s : Fin r → EuclideanSpace ℝ (Fin d))
        (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) (ωhat : ℝ),
        0 < ρ → Function.Injective s → 0 < ωhat →
        (Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s x ∨
          Real.sqrt 2 * ωhat * ρ ≤ pointSetDist s y) →
        gaussianCov ρ x y -
          Real.sqrt (Fintype.card (Fin r)) * Real.exp (-ωhat ^ 2) *
            ‖WithLp.toLp 2 (krigingWeights s ρ y)‖ ≤
          |posteriorCov s ρ x y| := by
  intro hall
  obtain ⟨s, ρ, x, y, ωhat, hρ, hs, hωhat, hdist_y, hlt⟩ :=
    counterexample_thm_lowerbound_dist_right
  have hle := hall 1 1 s ρ x y ωhat hρ hs hωhat (Or.inr hdist_y)
  linarith

end Counterexamples

end Papers.arxiv_2408_07379
