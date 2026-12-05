module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import Papers.arxiv_2407_03327.SpaceBridge

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Uniform $C(Q)$ Summability and Truncation Error Bounds for Mixed Derivatives

Establishes, in Lean with standard axioms, the absolute/uniform convergence of the bivariate
mixed-derivative series $f^{(r,r)}$ in $C(Q)$ (Remark 3.2), the hyperbolic-cross truncation error
estimate in the uniform norm (Lemma 3.1 / `\label{lemma_BoundErrHCC}`), and the standard square
box-truncation error estimate in $C(Q)$ (Remark 3.6 / `\label{Rem2}`):

* `Papers.arxiv_2407_03327.summable_mixedDerivC_term`: unconditional summability in $C(Q)$ for
  $f \in L^\mu_{s,2}(Q)$ with $1 \le s < \infty$ and $\mu > 2r - 1/s + 3/2$.
* `Papers.arxiv_2407_03327.sum_hcDiff_le_of_unitBall`
  (Lemma 3.1 / `\label{lemma_BoundErrHCC}` tail bound):
  uniform tail bound outside $\Gamma_n$ for $\|f\|_{s,\mu} \le 1$.
* `Papers.arxiv_2407_03327.sum_boxDiff_le_of_unitBall`
  (Remark 3.6 / `\label{Rem2}` tail bound):
  uniform tail bound outside $\square_n$ for $\|f\|_{s,\mu} \le 1$.
* `Papers.arxiv_2407_03327.norm_mixedDerivC_sub_truncation_le`:
  general uniform $C(Q)$ truncation-error transfer from finite tail sums.

## Main declarations

* `Papers.arxiv_2407_03327.truncDeltaExp`,
  `Papers.arxiv_2407_03327.truncBetaFactor`,
  `Papers.arxiv_2407_03327.boxTruncationErrorConstC`,
  `Papers.arxiv_2407_03327.hcTruncationErrorConstC`.
* `Papers.arxiv_2407_03327.summable_norm_mixedDerivC_term`,
  `Papers.arxiv_2407_03327.summable_mixedDerivC_term`.
* `Papers.arxiv_2407_03327.sum_boxDiff_le_of_unitBall`,
  `Papers.arxiv_2407_03327.sum_hcDiff_le_of_unitBall`,
  `Papers.arxiv_2407_03327.norm_mixedDerivC_sub_truncation_le`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`), Section 3:
  - Lemma 3.1: `sum_hcDiff_le_of_unitBall`,
    `norm_mixedDerivC_sub_truncation_le`.
  - Remark 3.2 (p. 11): `summable_mixedDerivC_term`.
  - Remark 3.6: `sum_boxDiff_le_of_unitBall`,
    `norm_mixedDerivC_sub_truncation_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal Nat

namespace Papers.arxiv_2407_03327

/-! ### 1. Explicit Uniform Error Constants -/

/-- Excess smoothness exponent $\delta = \mu - 2r - 1/2 + 1/s > 1$ in the uniform $C(Q)$
truncation bounds. -/
def truncDeltaExp (r : ℕ) (s μ : ℝ) : ℝ :=
  μ - 2 * (r : ℝ) - 1 / 2 + 1 / s

/-- Definitional unfolding of `truncDeltaExp`. -/
theorem truncDeltaExp_def (r : ℕ) (s μ : ℝ) :
    truncDeltaExp r s μ = μ - 2 * (r : ℝ) - 1 / 2 + 1 / s := rfl

/-- Under $\mu > 2r - 1/s + 3/2$, we have $1 < \delta$. -/
theorem truncDeltaExp_gt_one {r : ℕ} {s μ : ℝ} (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) :
    1 < truncDeltaExp r s μ := by
  rw [truncDeltaExp_def]; linarith

/-- Conjugate-tail factor $(\beta / (\beta - 1))^{(s - 1)/s}$ for $1 < s$ (and `1` at $s = 1$),
where $\beta = (\mu - 2r + 3/2) s / (s - 1)$. -/
def truncBetaFactor (r : ℕ) (s μ : ℝ) : ℝ :=
  if s = 1 then 1
  else
    let α := μ - 2 * (r : ℝ) + 3 / 2
    let β := α * s / (s - 1)
    (β / (β - 1)) ^ ((s - 1) / s)

/-- Definitional unfolding of `truncBetaFactor`. -/
theorem truncBetaFactor_def (r : ℕ) (s μ : ℝ) :
    truncBetaFactor r s μ =
      if s = 1 then 1
      else
        let α := μ - 2 * (r : ℝ) + 3 / 2
        let β := α * s / (s - 1)
        (β / (β - 1)) ^ ((s - 1) / s) := rfl

private lemma truncBeta_gt_one {r : ℕ} {s μ : ℝ} (hs : 1 < s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) :
    1 < (μ - 2 * (r : ℝ) + 3 / 2) * s / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  have hs0 : s ≠ 0 := by linarith
  rw [one_lt_div hs1]
  have h1s : 1 / s < 1 := (div_lt_one (by linarith)).mpr hs
  have hmul : (1 / s) * s = 1 := one_div_mul_cancel hs0
  have hα : 1 - 1 / s < μ - 2 * (r : ℝ) + 3 / 2 := by linarith
  have hprod := mul_lt_mul_of_pos_right hα (by linarith : 0 < s)
  linarith [show (1 - 1 / s) * s = s - 1 by linarith]

/-- Strict positivity $0 < \mathrm{truncBetaFactor}\; r\; s\; \mu$ for $1 \le s$ and
$\mu > 2r - 1/s + 3/2$. -/
theorem truncBetaFactor_pos {r : ℕ} {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) :
    0 < truncBetaFactor r s μ := by
  rw [truncBetaFactor_def]
  split_ifs with hs1
  · exact zero_lt_one
  · have hgt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
    have hβ := truncBeta_gt_one hgt hμ
    exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- Explicit positive constant $C_{\square}(r, s, \mu)$ in the $C(Q)$ box-truncation bound. -/
def boxTruncationErrorConstC (r : ℕ) (s μ : ℝ) : ℝ :=
  let δ := truncDeltaExp r s μ
  let B := truncBetaFactor r s μ
  8 * (4 : ℝ) ^ r * B ^ 2 * ((2 : ℝ) ^ δ + δ / (δ - 1)) * (2 + δ / (δ - 1))

/-- Definitional unfolding of `boxTruncationErrorConstC`. -/
theorem boxTruncationErrorConstC_def (r : ℕ) (s μ : ℝ) :
    boxTruncationErrorConstC r s μ =
      let δ := truncDeltaExp r s μ
      let B := truncBetaFactor r s μ
      8 * (4 : ℝ) ^ r * B ^ 2 * ((2 : ℝ) ^ δ + δ / (δ - 1)) * (2 + δ / (δ - 1)) := rfl

/-- Strict positivity $0 < C_{\square}(r, s, \mu)$ for $1 \le s$ and $\mu > 2r - 1/s + 3/2$. -/
theorem boxTruncationErrorConstC_pos (r : ℕ) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) :
    0 < boxTruncationErrorConstC r s μ := by
  rw [boxTruncationErrorConstC_def]
  have hδ := truncDeltaExp_gt_one hμ
  have hB := truncBetaFactor_pos hs hμ
  have hdiv : 0 < truncDeltaExp r s μ / (truncDeltaExp r s μ - 1) :=
    div_pos (by linarith) (by linarith)
  have h2pow : 0 < (2 : ℝ) ^ truncDeltaExp r s μ := Real.rpow_pos_of_pos two_pos _
  positivity

/-- Explicit positive constant $C(r, s, \mu)$ in Lemma 3.1 (`hc_truncation_error_C`). -/
def hcTruncationErrorConstC (r : ℕ) (s μ : ℝ) : ℝ :=
  let δ := truncDeltaExp r s μ
  let B := truncBetaFactor r s μ
  4 * boxTruncationErrorConstC r s μ +
    (4 : ℝ) ^ r *
      (28 * (3 : ℝ) ^ ((s - 1) / s) * B * (2 : ℝ) ^ δ * (r : ℝ) ^ 2 +
        56 * B ^ 2 * (2 : ℝ) ^ δ * (δ / (δ - 1)) * (4 * (r : ℝ)) ^ (δ - 1))

/-- Definitional unfolding of `hcTruncationErrorConstC`. -/
theorem hcTruncationErrorConstC_def (r : ℕ) (s μ : ℝ) :
    hcTruncationErrorConstC r s μ =
      let δ := truncDeltaExp r s μ
      let B := truncBetaFactor r s μ
      4 * boxTruncationErrorConstC r s μ +
        (4 : ℝ) ^ r *
          (28 * (3 : ℝ) ^ ((s - 1) / s) * B * (2 : ℝ) ^ δ * (r : ℝ) ^ 2 +
            56 * B ^ 2 * (2 : ℝ) ^ δ * (δ / (δ - 1)) * (4 * (r : ℝ)) ^ (δ - 1)) := rfl

/-- Strict positivity $0 < C(r, s, \mu)$ for $1 \le r$, $1 \le s$, and $\mu > 2r - 1/s + 3/2$. -/
theorem hcTruncationErrorConstC_pos {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) :
    0 < hcTruncationErrorConstC r s μ := by
  rw [hcTruncationErrorConstC_def]
  have hbox := boxTruncationErrorConstC_pos r hs hμ
  have hδ := truncDeltaExp_gt_one hμ
  have hB := truncBetaFactor_pos hs hμ
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdiv : 0 < truncDeltaExp r s μ / (truncDeltaExp r s μ - 1) :=
    div_pos (by linarith) (by linarith)
  have h2pow : 0 < (2 : ℝ) ^ truncDeltaExp r s μ := Real.rpow_pos_of_pos two_pos _
  have h3pow : 0 < (3 : ℝ) ^ ((s - 1) / s) := Real.rpow_pos_of_pos (by norm_num) _
  have h4rpow : 0 < (4 * (r : ℝ)) ^ (truncDeltaExp r s μ - 1) :=
    Real.rpow_pos_of_pos (by positivity) _
  positivity

/-! ### 2. Kernel Pointwise Bounds and Finite-Sum Expansion in $C(Q)$ -/

private lemma sqrt_add_half_le (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt ((k : ℝ) + 1 / 2) ≤ 2 * Real.sqrt (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (k : ℝ))]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, Real.sq_sqrt hk_pos.le]
  linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk]

private lemma muller_weight_le {r l m k j : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) (hj : r ≤ j) :
    Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
        chainFactor2D r l m k j ≤
      4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) := by
  have hk1 : 1 ≤ k := hr.trans hk
  have hj1 : 1 ≤ j := hr.trans hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have h2r_eq : 2 * (r - 1) = 2 * r - 2 := by omega
  have hcf : chainFactor2D r l m k j ≤ (k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2) := by
    rw [chainFactor2D_def]
    exact mul_le_mul (h2r_eq ▸ chainFactor_le_pow hr l k) (h2r_eq ▸ chainFactor_le_pow hr m j)
      (chainFactor_nonneg r m j) (by positivity)
  have hprod_le : Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
      chainFactor2D r l m k j ≤
      (2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (j : ℝ)) *
        ((k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2)) :=
    mul_le_mul (mul_le_mul (sqrt_add_half_le k hk1) (sqrt_add_half_le j hj1)
      (by positivity) (by positivity)) hcf (chainFactor2D_nonneg r l m k j) (by positivity)
  refine hprod_le.trans_eq ?_
  have h2r : 2 ≤ 2 * r := by omega
  have hk_rpow : Real.sqrt (k : ℝ) * (k : ℝ) ^ (2 * r - 2) =
      (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (k : ℝ) (2 * r - 2), ← Real.rpow_add hk_pos,
      Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_ofNat]
    congr 1; ring
  have hj_rpow : Real.sqrt (j : ℝ) * (j : ℝ) ^ (2 * r - 2) =
      (j : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (j : ℝ) (2 * r - 2), ← Real.rpow_add hj_pos,
      Nat.cast_sub h2r, Nat.cast_mul, Nat.cast_ofNat]
    congr 1; ring
  calc (2 * Real.sqrt (k : ℝ)) * (2 * Real.sqrt (j : ℝ)) *
        ((k : ℝ) ^ (2 * r - 2) * (j : ℝ) ^ (2 * r - 2))
      = 4 * (Real.sqrt (k : ℝ) * (k : ℝ) ^ (2 * r - 2)) *
          (Real.sqrt (j : ℝ) * (j : ℝ) ^ (2 * r - 2)) := by ring
    _ = 4 * ((k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) * (j : ℝ) ^ (2 * (r : ℝ) - 3 / 2)) := by
        rw [hk_rpow, hj_rpow]; ring
    _ = 4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2) := by
        rw [Real.mul_rpow hk_pos.le hj_pos.le]

private lemma norm_tensorLegendreDerivC_le {r : ℕ} (hr : 1 ≤ r) (k j : ℕ) :
    ‖tensorLegendreDerivC r k j‖ ≤
      (4 : ℝ) ^ r * ∑ l ∈ Finset.range (k + 1 - r), ∑ m ∈ Finset.range (j + 1 - r),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
            chainFactor2D r l m k j) := by
  have hrhs_nn : 0 ≤ (4 : ℝ) ^ r *
      ∑ l ∈ Finset.range (k + 1 - r), ∑ m ∈ Finset.range (j + 1 - r),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
            chainFactor2D r l m k j) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _)))
  refine (ContinuousMap.norm_le _ hrhs_nn).mpr fun q ↦ ?_
  rw [Real.norm_eq_abs, tensorLegendreDerivC_apply, abs_mul, legendreDerivFun_eq_sum hr k q.1.1,
    legendreDerivFun_eq_sum hr j q.2.1]
  have h1 : |∑ l ∈ Finset.range (k + 1 - r),
      ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
        chainFactor r l k) * (legendreOrthonormalPoly l).eval q.1.1| ≤
      ∑ l ∈ Finset.range (k + 1 - r),
        ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
          chainFactor r l k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [abs_mul]
    have hc_nn : 0 ≤ (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2) * chainFactor r l k :=
      mul_nonneg (by positivity) (chainFactor_nonneg r l k)
    rw [abs_of_nonneg hc_nn]
    refine (mul_le_mul_of_nonneg_left
      (abs_eval_legendreOrthonormalPoly_le l q.1.2) hc_nn).trans_eq ?_
    have hsq : Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) = (l : ℝ) + 1 / 2 :=
      Real.mul_self_sqrt (by positivity)
    calc (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
          chainFactor r l k * Real.sqrt ((l : ℝ) + 1 / 2)
        = (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) *
            (Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)) *
            chainFactor r l k := by ring
      _ = (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) *
            chainFactor r l k := by rw [hsq]
  have h2 : |∑ m ∈ Finset.range (j + 1 - r),
      ((2 : ℝ) ^ r * Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
        chainFactor r m j) * (legendreOrthonormalPoly m).eval q.2.1| ≤
      ∑ m ∈ Finset.range (j + 1 - r),
        ((2 : ℝ) ^ r * Real.sqrt ((j : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          chainFactor r m j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]
    have hc_nn : 0 ≤ (2 : ℝ) ^ r * Real.sqrt ((j : ℝ) + 1 / 2) *
        Real.sqrt ((m : ℝ) + 1 / 2) * chainFactor r m j :=
      mul_nonneg (by positivity) (chainFactor_nonneg r m j)
    rw [abs_of_nonneg hc_nn]
    refine (mul_le_mul_of_nonneg_left
      (abs_eval_legendreOrthonormalPoly_le m q.2.2) hc_nn).trans_eq ?_
    have hsq : Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) = (m : ℝ) + 1 / 2 :=
      Real.mul_self_sqrt (by positivity)
    calc (2 : ℝ) ^ r * Real.sqrt ((j : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          chainFactor r m j * Real.sqrt ((m : ℝ) + 1 / 2)
        = (2 : ℝ) ^ r * Real.sqrt ((j : ℝ) + 1 / 2) *
            (Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2)) *
            chainFactor r m j := by ring
      _ = (2 : ℝ) ^ r * Real.sqrt ((j : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            chainFactor r m j := by rw [hsq]
  refine (mul_le_mul h1 h2 (abs_nonneg _)
    (Finset.sum_nonneg fun (_ : ℕ) _ ↦ mul_nonneg (by positivity)
      (chainFactor_nonneg _ _ _))).trans_eq ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [chainFactor2D_def, show (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r by
    rw [← mul_pow]; norm_num]
  ring

private lemma sum_mul_norm_tensorLegendreDerivC_le {r M : ℕ} (hr : 1 ≤ r)
    (S : Finset (ℕ × ℕ)) (hS : ∀ kj ∈ S, kj.1 + 1 - r ≤ M ∧ kj.2 + 1 - r ≤ M)
    (a : ℕ × ℕ → ℝ) (ha : ∀ kj ∈ S, 0 ≤ a kj) :
    ∑ kj ∈ S, a kj * ‖tensorLegendreDerivC r kj.1 kj.2‖ ≤
      (4 : ℝ) ^ r * ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range M,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          ∑ kj ∈ S.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
            a kj * (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              chainFactor2D r l m kj.1 kj.2) := by
  have hterm : ∀ kj ∈ S,
      a kj * ‖tensorLegendreDerivC r kj.1 kj.2‖ ≤
      (4 : ℝ) ^ r * ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range M,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (a kj * (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
            chainFactor2D r l m kj.1 kj.2)) := by
    intro kj hkj
    obtain ⟨hkM, hjM⟩ := hS kj hkj
    refine (mul_le_mul_of_nonneg_left (norm_tensorLegendreDerivC_le hr kj.1 kj.2)
      (ha kj hkj)).trans ?_
    have hpad1 : ∑ l ∈ Finset.range (kj.1 + 1 - r), ∑ m ∈ Finset.range (kj.2 + 1 - r),
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
            chainFactor2D r l m kj.1 kj.2) ≤
        ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range M,
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              chainFactor2D r l m kj.1 kj.2) := by
      refine (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hjM) fun (_ : ℕ) _ _ ↦ mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkM) fun (_ : ℕ) _ _ ↦
        Finset.sum_nonneg fun (_ : ℕ) _ ↦ mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _))
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpad1 (by positivity)) (ha kj hkj)).trans_eq ?_
    rw [← mul_assoc, mul_comm (a kj), mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not S (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2)]
  have hzero : ∑ kj ∈ S.filter (fun kj ↦ ¬ (l + r ≤ kj.1 ∧ m + r ≤ kj.2)),
      a kj * (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
        chainFactor2D r l m kj.1 kj.2) = 0 := by
    refine Finset.sum_eq_zero fun kj hkj ↦ ?_
    have hnot := not_and_or.mp (Finset.mem_filter.mp hkj).2
    have hcf0 : chainFactor2D r l m kj.1 kj.2 = 0 := by
      rw [chainFactor2D_def]
      rcases hnot with h1 | h2
      · rw [chainFactor_eq_zero_of_lt (by omega : kj.1 < l + r), zero_mul]
      · rw [chainFactor_eq_zero_of_lt (by omega : kj.2 < m + r), mul_zero]
    rw [hcf0, mul_zero, mul_zero]
  rw [hzero, add_zero]

/-! ### 3. Discrete `rpow` Tail Bounds and Smoothness-Weighted Inner Estimates -/

private lemma rpow_le_rpow_of_le_of_nonpos {x y z : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hz : z ≤ 0) :
    y ^ z ≤ x ^ z :=
  Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hz hx (hx.trans_le hxy) hxy

private lemma sum_Icc_rpow_neg_le {β : ℝ} (hβ : 1 < β) {a b : ℕ} (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ (-β) ≤ (β / (β - 1)) * (a : ℝ) ^ (1 - β) := by
  have hsum : Summable fun k : ℕ ↦ if a ≤ k then (k : ℝ) ^ (-β) else 0 :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [exact le_rfl; positivity]) (summable_nat_rpow_neg hβ)
  have heq : ∑ k ∈ Finset.Icc a b, (k : ℝ) ^ (-β) =
      ∑ k ∈ Finset.Icc a b, if a ≤ k then (k : ℝ) ^ (-β) else 0 :=
    Finset.sum_congr rfl fun k hk ↦ (ite_eq_left (Finset.mem_Icc.mp hk).1).symm
  rw [heq]
  exact (hsum.sum_le_tsum (Finset.Icc a b) fun k _ ↦ by split_ifs <;> positivity).trans
    (tsum_rpow_neg_of_le hβ ha)

private lemma sum_Icc_rpow_neg_of_add_le {β : ℝ} (hβ : 1 < β) {r : ℕ} (hr : 1 ≤ r) (m b : ℕ) :
    ∑ j ∈ Finset.Icc (m + r) b, (j : ℝ) ^ (-β) ≤
      (β / (β - 1)) * ((m : ℝ) + 1 / 2) ^ (1 - β) :=
  (sum_Icc_rpow_neg_le hβ (by omega : 1 ≤ m + r)).trans <|
    mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_le_of_nonpos (by positivity)
        (by push_cast; have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith) (by linarith))
      (div_nonneg (by linarith) (by linarith))

private lemma sum_range_add_half_rpow_neg_le {δ : ℝ} (hδ : 1 < δ) (K : ℕ) :
    ∑ l ∈ Finset.range K, ((l : ℝ) + 1 / 2) ^ (-δ) ≤ (2 : ℝ) ^ δ + δ / (δ - 1) :=
  ((summable_add_half_rpow_neg hδ).sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity).trans
    (tsum_add_half_rpow_neg_le hδ)

private lemma sum_tail_add_half_rpow_neg_le {δ : ℝ} (hδ : 1 < δ) (n M : ℕ) (hn : 1 ≤ n) :
    ∑ l ∈ (Finset.range M).filter (fun l ↦ n + 1 ≤ l), ((l : ℝ) + 1 / 2) ^ (-δ) ≤
      (δ / (δ - 1)) * (n : ℝ) ^ (1 - δ) := by
  have hsum : Summable fun l : ℕ ↦ if n + 1 ≤ l then ((l : ℝ) + 1 / 2) ^ (-δ) else 0 :=
    Summable.of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
      (fun l ↦ by split_ifs <;> [exact le_rfl; positivity]) (summable_add_half_rpow_neg hδ)
  have heq : ∑ l ∈ (Finset.range M).filter (fun l ↦ n + 1 ≤ l), ((l : ℝ) + 1 / 2) ^ (-δ) =
      ∑ l ∈ (Finset.range M).filter (fun l ↦ n + 1 ≤ l),
        if n + 1 ≤ l then ((l : ℝ) + 1 / 2) ^ (-δ) else 0 :=
    Finset.sum_congr rfl fun l hl ↦ (ite_eq_left (Finset.mem_filter.mp hl).2).symm
  rw [heq]
  refine (hsum.sum_le_tsum _ fun l _ ↦ by split_ifs <;> positivity).trans ?_
  refine (tsum_add_half_rpow_neg_of_le hδ (by omega : 1 ≤ n + 1)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) (by linarith))
  exact rpow_le_rpow_of_le_of_nonpos (Nat.cast_pos.mpr hn) (by push_cast; linarith) (by linarith)

private lemma sum_filter_add_half_rpow_neg_le {γ : ℝ} (hγ : 1 < γ) (S : Finset ℕ) {c : ℝ}
    (hc : 0 < c) (hS : ∀ l ∈ S, c ≤ (l : ℝ) + 1 / 2) :
    ∑ l ∈ S, ((l : ℝ) + 1 / 2) ^ (-γ) ≤ (2 : ℝ) ^ γ * (γ / (γ - 1)) * c ^ (1 - γ) := by
  let M₀ : ℕ := Nat.ceil c
  have hM₀_pos : 1 ≤ M₀ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (hc : (0 : ℝ) < c))
  have hM₀_ge : c ≤ (M₀ : ℝ) := Nat.le_ceil c
  have hterm : ∀ l ∈ S, ((l : ℝ) + 1 / 2) ^ (-γ) ≤
      (2 : ℝ) ^ γ * (if M₀ ≤ l + 1 then ((l + 1 : ℕ) : ℝ) ^ (-γ) else 0) := by
    intro l hl
    have hcl : M₀ ≤ l + 1 := Nat.ceil_le.mpr (by have := hS l hl; push_cast; linarith)
    rw [ite_eq_left hcl]
    have hle2 : ((l + 1 : ℕ) : ℝ) ≤ 2 * ((l : ℝ) + 1 / 2) := by push_cast; linarith
    have hl1_pos : (0 : ℝ) < ((l + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos l
    have hrpow := rpow_le_rpow_of_le_of_nonpos (z := -γ) hl1_pos hle2 (by linarith)
    have hnn : (0 : ℝ) ≤ (l : ℝ) + 1 / 2 := add_nonneg (Nat.cast_nonneg l) (by norm_num)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hnn,
      show (2 : ℝ) ^ (-γ) = ((2 : ℝ) ^ γ)⁻¹ from Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) γ]
      at hrpow
    have h2pos : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos two_pos γ
    exact (inv_mul_le_iff₀ h2pos).mp hrpow
  have hsum : Summable fun k : ℕ ↦ if M₀ ≤ k then (k : ℝ) ^ (-γ) else 0 :=
    Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> [exact le_rfl; positivity]) (summable_nat_rpow_neg hγ)
  calc ∑ l ∈ S, ((l : ℝ) + 1 / 2) ^ (-γ)
      ≤ ∑ l ∈ S, (2 : ℝ) ^ γ * (if M₀ ≤ l + 1 then ((l + 1 : ℕ) : ℝ) ^ (-γ) else 0) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ γ * ∑ l ∈ S, (if M₀ ≤ l + 1 then ((l + 1 : ℕ) : ℝ) ^ (-γ) else 0) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 : ℝ) ^ γ * ∑ k ∈ S.image (fun l ↦ l + 1),
          (if M₀ ≤ k then (k : ℝ) ^ (-γ) else 0) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
    _ ≤ (2 : ℝ) ^ γ * (∑' k : ℕ, if M₀ ≤ k then (k : ℝ) ^ (-γ) else 0) :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum _ fun k _ ↦ by split_ifs <;> positivity) (by positivity)
    _ ≤ (2 : ℝ) ^ γ * ((γ / (γ - 1)) * (M₀ : ℝ) ^ (1 - γ)) :=
        mul_le_mul_of_nonneg_left (tsum_rpow_neg_of_le hγ hM₀_pos) (by positivity)
    _ ≤ (2 : ℝ) ^ γ * ((γ / (γ - 1)) * c ^ (1 - γ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_le_of_nonpos hc hM₀_ge (by linarith))
            (div_nonneg (by linarith) (by linarith)))
          (by positivity)
    _ = (2 : ℝ) ^ γ * (γ / (γ - 1)) * c ^ (1 - γ) := by ring

private lemma sum_regime3b_rpow_neg_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) {γ : ℝ} (hγ : 1 < γ) :
    ∑ l ∈ Finset.range n,
      ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
        ((l : ℝ) + 1 / 2) ^ (-γ) * ((m : ℝ) + 1 / 2) ^ (-γ) ≤
      7 * (2 : ℝ) ^ γ * (γ / (γ - 1)) * (4 * (r : ℝ)) ^ (γ - 1) *
        (n : ℝ) ^ (1 - γ) * Real.log (n : ℝ) := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hswap :
      ∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
          ((l : ℝ) + 1 / 2) ^ (-γ) * ((m : ℝ) + 1 / 2) ^ (-γ) =
      ∑ m ∈ Finset.range n,
        ((m : ℝ) + 1 / 2) ^ (-γ) *
          ∑ l ∈ (Finset.range n).filter (fun l ↦ r * n ≤ (l + r) * (m + r)),
            ((l : ℝ) + 1 / 2) ^ (-γ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  have hinner : ∀ m ∈ Finset.range n,
      ((m : ℝ) + 1 / 2) ^ (-γ) *
        ∑ l ∈ (Finset.range n).filter (fun l ↦ r * n ≤ (l + r) * (m + r)),
          ((l : ℝ) + 1 / 2) ^ (-γ) ≤
      ((2 : ℝ) ^ γ * (γ / (γ - 1)) * (4 * (r : ℝ)) ^ (γ - 1) * (n : ℝ) ^ (1 - γ)) *
        (1 / ((m : ℝ) + 1 / 2)) := by
    intro m _
    let c : ℝ := (n : ℝ) / (4 * (r : ℝ) * ((m : ℝ) + 1 / 2))
    have hc : 0 < c := by positivity
    have hcond : ∀ l ∈ (Finset.range n).filter (fun l ↦ r * n ≤ (l + r) * (m + r)),
        c ≤ (l : ℝ) + 1 / 2 := by
      intro l hl
      have hprod : (r : ℝ) * (n : ℝ) ≤ ((l : ℝ) + (r : ℝ)) * ((m : ℝ) + (r : ℝ)) := by
        exact_mod_cast (Finset.mem_filter.mp hl).2
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      have hl_le : (l : ℝ) + (r : ℝ) ≤ 2 * (r : ℝ) * ((l : ℝ) + 1 / 2) := by
        have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l; nlinarith
      have hm_le : (m : ℝ) + (r : ℝ) ≤ 2 * (r : ℝ) * ((m : ℝ) + 1 / 2) := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; nlinarith
      have hmul : (r : ℝ) * (n : ℝ) ≤
          (r : ℝ) * (4 * (r : ℝ) * ((m : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2)) := by
        calc (r : ℝ) * (n : ℝ)
            ≤ ((l : ℝ) + (r : ℝ)) * ((m : ℝ) + (r : ℝ)) := hprod
          _ ≤ (2 * (r : ℝ) * ((l : ℝ) + 1 / 2)) * (2 * (r : ℝ) * ((m : ℝ) + 1 / 2)) :=
              mul_le_mul hl_le hm_le (by positivity) (by positivity)
          _ = (r : ℝ) * (4 * (r : ℝ) * ((m : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2)) := by ring
      have hn_le := le_of_mul_le_mul_left hmul hrpos
      dsimp [c]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have htail := sum_filter_add_half_rpow_neg_le hγ _ hc hcond
    refine (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq ?_
    have hc_rpow : c ^ (1 - γ) =
        (n : ℝ) ^ (1 - γ) * (4 * (r : ℝ)) ^ (γ - 1) * ((m : ℝ) + 1 / 2) ^ (γ - 1) := by
      dsimp [c]
      rw [Real.div_rpow hnpos.le (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        div_eq_mul_inv, mul_inv,
        ← Real.rpow_neg (by positivity : 0 ≤ 4 * (r : ℝ)),
        ← Real.rpow_neg (by positivity : 0 ≤ (m : ℝ) + 1 / 2),
        show -(1 - γ) = γ - 1 by ring]
      ring
    have hm_merge : ((m : ℝ) + 1 / 2) ^ (-γ) * ((m : ℝ) + 1 / 2) ^ (γ - 1) =
        1 / ((m : ℝ) + 1 / 2) := by
      rw [← Real.rpow_add (by positivity), show -γ + (γ - 1) = (-1 : ℝ) by ring,
        Real.rpow_neg_one, ← one_div]
    rw [hc_rpow]
    calc ((m : ℝ) + 1 / 2) ^ (-γ) *
          ((2 : ℝ) ^ γ * (γ / (γ - 1)) *
            ((n : ℝ) ^ (1 - γ) * (4 * (r : ℝ)) ^ (γ - 1) * ((m : ℝ) + 1 / 2) ^ (γ - 1)))
        = ((2 : ℝ) ^ γ * (γ / (γ - 1)) * (4 * (r : ℝ)) ^ (γ - 1) * (n : ℝ) ^ (1 - γ)) *
            (((m : ℝ) + 1 / 2) ^ (-γ) * ((m : ℝ) + 1 / 2) ^ (γ - 1)) := by ring
      _ = ((2 : ℝ) ^ γ * (γ / (γ - 1)) * (4 * (r : ℝ)) ^ (γ - 1) * (n : ℝ) ^ (1 - γ)) *
            (1 / ((m : ℝ) + 1 / 2)) := by rw [hm_merge]
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_range_inv_add_half_le_log hn) (by positivity)).trans_eq
    (by ring)

private lemma muller_smoothness_pt_le {r l m k j : ℕ} (hr : 1 ≤ r) (hk : r ≤ k) (hj : r ≤ j)
    (μ : ℝ) :
    barNat (k * j) ^ (-μ) *
      (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
        chainFactor2D r l m k j) ≤
    4 * ((k : ℝ) ^ (-(μ - 2 * (r : ℝ) + 3 / 2)) *
      (j : ℝ) ^ (-(μ - 2 * (r : ℝ) + 3 / 2))) := by
  have hk1 : 1 ≤ k := hr.trans hk
  have hj1 : 1 ≤ j := hr.trans hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hbar : barNat (k * j) = (k : ℝ) * (j : ℝ) := by
    rw [barNat_of_one_le (Nat.mul_pos hk1 hj1), Nat.cast_mul]
  calc barNat (k * j) ^ (-μ) *
        (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
          chainFactor2D r l m k j)
      ≤ ((k : ℝ) * (j : ℝ)) ^ (-μ) *
          (4 * ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2)) := by
        rw [hbar]
        exact mul_le_mul_of_nonneg_left (muller_weight_le hr hk hj) (by positivity)
    _ = 4 * (((k : ℝ) * (j : ℝ)) ^ (-μ) *
          ((k : ℝ) * (j : ℝ)) ^ (2 * (r : ℝ) - 3 / 2)) := by ring
    _ = 4 * ((k : ℝ) * (j : ℝ)) ^ (-(μ - 2 * (r : ℝ) + 3 / 2)) := by
        rw [← Real.rpow_add (mul_pos hk_pos hj_pos)]; congr 2; ring
    _ = 4 * ((k : ℝ) ^ (-(μ - 2 * (r : ℝ) + 3 / 2)) *
          (j : ℝ) ^ (-(μ - 2 * (r : ℝ) + 3 / 2))) := by
        rw [Real.mul_rpow hk_pos.le hj_pos.le]

private lemma rpow_conj_eq {s x : ℝ} (hs : 1 < s) (hx : 0 ≤ x) :
    (x ^ (s / (s - 1))) ^ ((s - 1) / s) = x := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s - 1 ≠ 0 := by linarith
  rw [← Real.rpow_mul hx, show (s / (s - 1)) * ((s - 1) / s) = 1 by field_simp [hs0, hs1],
    Real.rpow_one]

private lemma sum_max_add_half_rpow_le {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {δ : ℝ} (hδ : 1 < δ) :
    ∑ l ∈ Finset.range M,
      ((l : ℝ) + 1 / 2) * ((max (n + 1) (l + r) : ℕ) : ℝ) ^ (-(δ + 1)) ≤
    (2 + δ / (δ - 1)) * (n : ℝ) ^ (1 - δ) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun l ↦ l < n + 1)]
  have hlow : ∑ l ∈ (Finset.range M).filter (fun l ↦ l < n + 1),
      ((l : ℝ) + 1 / 2) * ((max (n + 1) (l + r) : ℕ) : ℝ) ^ (-(δ + 1)) ≤
      2 * (n : ℝ) ^ (1 - δ) := by
    have hterm : ∀ l ∈ (Finset.range M).filter (fun l ↦ l < n + 1),
        ((l : ℝ) + 1 / 2) * ((max (n + 1) (l + r) : ℕ) : ℝ) ^ (-(δ + 1)) ≤
        ((l : ℝ) + 1 / 2) * (n : ℝ) ^ (-(δ + 1)) := fun l _ ↦
      mul_le_mul_of_nonneg_left (rpow_le_rpow_of_le_of_nonpos hnpos
        (by exact_mod_cast (by omega : n ≤ max (n + 1) (l + r))) (by linarith)) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul]
    have hsub : (Finset.range M).filter (fun l ↦ l < n + 1) ⊆ Finset.range (n + 1) :=
      fun l hl ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
    have hsq : ∑ l ∈ Finset.range (n + 1), ((l : ℝ) + 1 / 2) ≤ 2 * (n : ℝ) ^ 2 := by
      rw [sum_range_add_half]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast; linarith [show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)]
      nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)]
    refine (mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans hsq)
      (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos]
    congr 2; push_cast; ring
  have hhigh : ∑ l ∈ (Finset.range M).filter (fun l ↦ ¬ l < n + 1),
      ((l : ℝ) + 1 / 2) * ((max (n + 1) (l + r) : ℕ) : ℝ) ^ (-(δ + 1)) ≤
      (δ / (δ - 1)) * (n : ℝ) ^ (1 - δ) := by
    have hflt : (Finset.range M).filter (fun l ↦ ¬ l < n + 1) =
        (Finset.range M).filter (fun l ↦ n + 1 ≤ l) := by
      ext l; simp only [Finset.mem_filter, not_lt]
    rw [hflt]
    refine (Finset.sum_le_sum fun l _ ↦ ?_).trans (sum_tail_add_half_rpow_neg_le hδ n M (by omega))
    have hle_max : ((l : ℝ) + 1 / 2) ≤ ((max (n + 1) (l + r) : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      have h1 : (l : ℝ) + (r : ℝ) ≤ ((max (n + 1) (l + r) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right (n + 1) (l + r)
      linarith
    calc ((l : ℝ) + 1 / 2) * ((max (n + 1) (l + r) : ℕ) : ℝ) ^ (-(δ + 1))
        ≤ ((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) ^ (-(δ + 1)) :=
          mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_le_of_nonpos (by positivity) hle_max (by linarith)) (by positivity)
      _ = ((l : ℝ) + 1 / 2) ^ (-δ) := by
          conv_lhs => lhs; rw [← Real.rpow_one ((l : ℝ) + 1 / 2)]
          rw [← Real.rpow_add (by positivity)]; congr 1; ring
  linarith

private lemma half_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hn2]

private lemma log_le_two_mul_rpow {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 1 ≤ s) :
    Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) ^ (2 - 1 / s) := by
  have hlog_ge := half_le_log_of_two_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hs0 : s ≠ 0 := by linarith
  have h1s_le : 1 / s ≤ 1 := (div_le_one (by linarith)).mpr hs
  have h1s_nn : 0 ≤ 1 / s := by positivity
  have hmul : Real.log (n : ℝ) =
      Real.log (n : ℝ) ^ (2 - 1 / s) * Real.log (n : ℝ) ^ (1 / s - 1) := by
    conv_lhs => rw [← Real.rpow_one (Real.log (n : ℝ))]
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have hinv : Real.log (n : ℝ) ^ (1 / s - 1) ≤ (2 : ℝ) ^ (1 - 1 / s) := by
    refine (rpow_le_rpow_of_le_of_nonpos (by norm_num) hlog_ge (by linarith)).trans_eq ?_
    rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_sub]
  have h2le : (2 : ℝ) ^ (1 - 1 / s) ≤ 2 := by
    calc (2 : ℝ) ^ (1 - 1 / s) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  conv_lhs => rw [hmul]
  calc Real.log (n : ℝ) ^ (2 - 1 / s) * Real.log (n : ℝ) ^ (1 / s - 1)
      ≤ Real.log (n : ℝ) ^ (2 - 1 / s) * 2 :=
        mul_le_mul_of_nonneg_left (hinv.trans h2le) (by positivity)
    _ = 2 * Real.log (n : ℝ) ^ (2 - 1 / s) := by ring

/-! ### 4. Region Estimates on $T_1, T_2, T_3$ -/

private lemma sum_inner_box_bound {r l m a₀ b₀ M : ℕ} (hr : 1 ≤ r) (ha₀ : 1 ≤ a₀) (hb₀ : 1 ≤ b₀)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) (S : Finset (ℕ × ℕ))
    (hS : ∀ kj ∈ S, r ≤ kj.1 ∧ r ≤ kj.2 ∧ a₀ ≤ kj.1 ∧ kj.1 ≤ M ∧ b₀ ≤ kj.2 ∧ kj.2 ≤ M) :
    ∑ kj ∈ S,
      |fourierLegendreCoeff f kj.1 kj.2| *
        (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
          chainFactor2D r l m kj.1 kj.2) ≤
      4 * (truncBetaFactor r s μ) ^ 2 *
        (a₀ : ℝ) ^ (-(truncDeltaExp r s μ + 1)) * (b₀ : ℝ) ^ (-(truncDeltaExp r s μ + 1)) := by
  let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
  let δ : ℝ := truncDeltaExp r s μ
  have hδ : 1 < δ := truncDeltaExp_gt_one hμ
  have h1s_le : 1 / s ≤ 1 := (div_le_one (by linarith)).mpr hs
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have ha₀_pos : (0 : ℝ) < a₀ := Nat.cast_pos.mpr ha₀
  have hb₀_pos : (0 : ℝ) < b₀ := Nat.cast_pos.mpr hb₀
  rcases eq_or_ne s 1 with rfl | hs1
  · have hB : truncBetaFactor r 1 μ = 1 := by simp [truncBetaFactor_def]
    have hδ1 : δ + 1 = α := by dsimp [δ, truncDeltaExp, α]; ring
    have hneg_α : -α ≤ 0 := by linarith
    rw [hB, one_pow, mul_one, hδ1, mul_assoc]
    refine sum_smoothness_mul_le_of_one hf S _ (by positivity) fun kj hkj ↦ ?_
    obtain ⟨hkr, hjr, hka, _, hjb, _⟩ := hS kj hkj
    exact (muller_smoothness_pt_le hr hkr hjr μ).trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (rpow_le_rpow_of_le_of_nonpos ha₀_pos (Nat.cast_le.mpr hka) hneg_α)
      (rpow_le_rpow_of_le_of_nonpos hb₀_pos (Nat.cast_le.mpr hjb) hneg_α)
      (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 4))
  · have hs_gt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
    have hs_sub : 0 < s - 1 := by linarith
    have hs0 : s ≠ 0 := by linarith
    let β : ℝ := α * s / (s - 1)
    have hβ : 1 < β := truncBeta_gt_one hs_gt hμ
    have hB_eq : truncBetaFactor r s μ = (β / (β - 1)) ^ ((s - 1) / s) := by
      simp [truncBetaFactor_def, hs1, β, α]
    have hhold := sum_smoothness_mul_le_of_gt hs_gt hf S
      (fun kj ↦ Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
        chainFactor2D r l m kj.1 kj.2)
      (fun _ _ ↦ mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _))
    have hq_exp_nn : 0 ≤ s / (s - 1) := div_nonneg (by linarith) hs_sub.le
    have hp_exp_nn : 0 ≤ (s - 1) / s := div_nonneg hs_sub.le (by linarith)
    have hsub_prod : S ⊆ Finset.Icc a₀ M ×ˢ Finset.Icc b₀ M := fun kj hkj ↦ by
      obtain ⟨_, _, hka, hkM, hjb, hjM⟩ := hS kj hkj
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hka, hkM⟩, Finset.mem_Icc.mpr ⟨hjb, hjM⟩⟩
    have hsum_q :
        ∑ kj ∈ S,
          (barNat (kj.1 * kj.2) ^ (-μ) *
            (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              chainFactor2D r l m kj.1 kj.2)) ^ (s / (s - 1)) ≤
        (4 : ℝ) ^ (s / (s - 1)) *
          (((β / (β - 1)) * (a₀ : ℝ) ^ (1 - β)) * ((β / (β - 1)) * (b₀ : ℝ) ^ (1 - β))) := by
      have hterm_q : ∀ kj ∈ S,
          (barNat (kj.1 * kj.2) ^ (-μ) *
            (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              chainFactor2D r l m kj.1 kj.2)) ^ (s / (s - 1)) ≤
          (4 : ℝ) ^ (s / (s - 1)) * ((kj.1 : ℝ) ^ (-β) * (kj.2 : ℝ) ^ (-β)) := by
        intro kj hkj
        obtain ⟨hkr, hjr, _, _, _, _⟩ := hS kj hkj
        refine (Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _)
            (mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _)))
          (muller_smoothness_pt_le hr hkr hjr μ) hq_exp_nn).trans_eq ?_
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; dsimp [β, α]; ring_nf
      refine (Finset.sum_le_sum hterm_q).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_prod
        fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      exact mul_le_mul (sum_Icc_rpow_neg_le hβ ha₀) (sum_Icc_rpow_neg_le hβ hb₀)
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    refine hhold.trans ((Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (mul_nonneg
        (Real.rpow_nonneg (barNat_pos _).le _)
        (mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _))) _)
      hsum_q hp_exp_nn).trans_eq ?_)
    have hexp_ab : (1 - β) * ((s - 1) / s) = -(δ + 1) := by
      dsimp [β, δ, truncDeltaExp, α]; field_simp [hs0, hs_sub.ne']; ring
    rw [Real.mul_rpow (by positivity) (by positivity), rpow_conj_eq hs_gt (by norm_num),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul ha₀_pos.le, ← Real.rpow_mul hb₀_pos.le, hexp_ab, hB_eq]
    ring

private lemma sum_inner_regime3a_bound {r l m n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) (S : Finset (ℕ × ℕ))
    (hS : ∀ kj ∈ S, r ≤ kj.1 ∧ r ≤ kj.2 ∧ kj.1 ≤ n ∧ m + r ≤ kj.2 ∧ kj.2 ≤ n ∧
      r * n ≤ kj.1 * kj.2) :
    ∑ kj ∈ S,
      |fourierLegendreCoeff f kj.1 kj.2| *
        (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
          chainFactor2D r l m kj.1 kj.2) ≤
      4 * (3 : ℝ) ^ ((s - 1) / s) * truncBetaFactor r s μ *
        (2 : ℝ) ^ (truncDeltaExp r s μ + 1) *
        (n : ℝ) ^ (-(truncDeltaExp r s μ + 1)) * Real.log (n : ℝ) ^ ((s - 1) / s) := by
  let α : ℝ := μ - 2 * (r : ℝ) + 3 / 2
  let δ : ℝ := truncDeltaExp r s μ
  have hδ : 1 < δ := truncDeltaExp_gt_one hμ
  have h1s_le : 1 / s ≤ 1 := (div_le_one (by linarith)).mpr hs
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge := half_le_log_of_two_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  rcases eq_or_ne s 1 with rfl | hs1
  · have hB : truncBetaFactor r 1 μ = 1 := by simp [truncBetaFactor_def]
    have hδ1 : δ + 1 = α := by dsimp [δ, truncDeltaExp, α]; ring
    have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ α := Real.one_le_rpow one_le_two hα_pos.le
    simp only [sub_self, zero_div, Real.rpow_zero, hB, mul_one]
    rw [hδ1]
    refine sum_smoothness_mul_le_of_one hf S _ (by positivity) fun kj hkj ↦ ?_
    obtain ⟨hkr, hjr, _, _, _, hprod⟩ := hS kj hkj
    have hkj_ge : (n : ℝ) ≤ (kj.1 : ℝ) * (kj.2 : ℝ) := by
      have : n ≤ kj.1 * kj.2 := by nlinarith
      exact_mod_cast this
    calc barNat (kj.1 * kj.2) ^ (-μ) *
          (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
            chainFactor2D r l m kj.1 kj.2)
        ≤ 4 * ((kj.1 : ℝ) ^ (-α) * (kj.2 : ℝ) ^ (-α)) := muller_smoothness_pt_le hr hkr hjr μ
      _ = 4 * ((kj.1 : ℝ) * (kj.2 : ℝ)) ^ (-α) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      _ ≤ 4 * (n : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_le_of_nonpos hnpos hkj_ge (by linarith)) (by norm_num)
      _ ≤ 4 * (2 : ℝ) ^ α * (n : ℝ) ^ (-α) := by nlinarith [Real.rpow_nonneg hnpos.le (-α)]
  · have hs_gt : 1 < s := lt_of_le_of_ne hs (Ne.symm hs1)
    have hs_sub : 0 < s - 1 := by linarith
    have hs0 : s ≠ 0 := by linarith
    let β : ℝ := α * s / (s - 1)
    have hβ : 1 < β := truncBeta_gt_one hs_gt hμ
    have hB_eq : truncBetaFactor r s μ = (β / (β - 1)) ^ ((s - 1) / s) := by
      simp [truncBetaFactor_def, hs1, β, α]
    have hhold := sum_smoothness_mul_le_of_gt hs_gt hf S
      (fun kj ↦ Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
        chainFactor2D r l m kj.1 kj.2)
      (fun _ _ ↦ mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _))
    have hq_exp_nn : 0 ≤ s / (s - 1) := div_nonneg (by linarith) hs_sub.le
    have hp_exp_nn : 0 ≤ (s - 1) / s := div_nonneg hs_sub.le (by linarith)
    have hsub_bi : S ⊆ (Finset.Icc (m + r) n).biUnion
        (fun j ↦ (Finset.Icc ((r * n) / j) n).image (fun k ↦ (k, j))) := by
      intro kj hkj
      obtain ⟨_, _, hk_n, hjm, hj_n, hprod⟩ := hS kj hkj
      refine Finset.mem_biUnion.mpr ⟨kj.2, Finset.mem_Icc.mpr ⟨hjm, hj_n⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨kj.1, Finset.mem_Icc.mpr ⟨?_, hk_n⟩, rfl⟩
      refine (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < kj.2)).mpr ?_
      cases hk2 : kj.2 with
      | zero => omega
      | succ k => simp only [Nat.add_sub_cancel]; nlinarith
    have hsum_q :
        ∑ kj ∈ S,
          (barNat (kj.1 * kj.2) ^ (-μ) *
            (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              chainFactor2D r l m kj.1 kj.2)) ^ (s / (s - 1)) ≤
        (4 : ℝ) ^ (s / (s - 1)) *
          ((β / (β - 1)) * ((n : ℝ) / 2) ^ (1 - β) * (3 * Real.log (n : ℝ))) := by
      have hterm_q : ∀ kj ∈ S,
          (barNat (kj.1 * kj.2) ^ (-μ) *
            (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              chainFactor2D r l m kj.1 kj.2)) ^ (s / (s - 1)) ≤
          (4 : ℝ) ^ (s / (s - 1)) * ((kj.1 : ℝ) ^ (-β) * (kj.2 : ℝ) ^ (-β)) := by
        intro kj hkj
        obtain ⟨hkr, hjr, _, _, _, _⟩ := hS kj hkj
        refine (Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _)
            (mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _)))
          (muller_smoothness_pt_le hr hkr hjr μ) hq_exp_nn).trans_eq ?_
        rw [Real.mul_rpow (by norm_num) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; dsimp [β, α]; ring_nf
      refine (Finset.sum_le_sum hterm_q).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_bi fun _ _ _ ↦ by positivity).trans ?_
      rw [Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨k₂, _, h2⟩ := Finset.mem_image.mp hx₂
        exact hne (Prod.mk.inj h2).2.symm]
      have hj_bound : ∀ j ∈ Finset.Icc (m + r) n,
          ∑ kj ∈ (Finset.Icc ((r * n) / j) n).image (fun k ↦ (k, j)),
            (kj.1 : ℝ) ^ (-β) * (kj.2 : ℝ) ^ (-β) ≤
          ((β / (β - 1)) * ((n : ℝ) / 2) ^ (1 - β)) * (1 / (j : ℝ)) := by
        intro j hj
        obtain ⟨_, hjn⟩ := Finset.mem_Icc.mp hj
        have hj_pos_nat : 0 < j := by omega
        have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj_pos_nat
        have hdiv_ge : 1 ≤ (r * n) / j := (Nat.le_div_iff_mul_le hj_pos_nat).mpr (by nlinarith)
        rw [Finset.sum_image (fun a _ b _ hab ↦ (Prod.mk.inj hab).1)]
        dsimp only
        rw [← Finset.sum_mul]
        have hdiv_lb : (n : ℝ) / (2 * (j : ℝ)) ≤ (((r * n) / j : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have hlt : r * n < j * ((r * n) / j + 1) := Nat.lt_mul_div_succ (r * n) hj_pos_nat
          have hcast : ((r * n : ℕ) : ℝ) ≤ ((2 * j * ((r * n) / j) : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by nlinarith)
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
          push_cast at hcast; nlinarith [(Nat.cast_nonneg ((r * n) / j) : (0 : ℝ) ≤ _)]
        have hk_le : (β / (β - 1)) * (((r * n) / j : ℕ) : ℝ) ^ (1 - β) ≤
            (β / (β - 1)) * ((n : ℝ) / 2) ^ (1 - β) * (j : ℝ) ^ (β - 1) := by
          have hβ_pos : 0 ≤ β / (β - 1) :=
            div_nonneg (by linarith : (0 : ℝ) ≤ β) (by linarith : (0 : ℝ) ≤ β - 1)
          have hbase_pos : (0 : ℝ) < (n : ℝ) / (2 * (j : ℝ)) := by positivity
          refine (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_le_of_nonpos hbase_pos hdiv_lb (by linarith))
            hβ_pos).trans_eq ?_
          rw [show (n : ℝ) / (2 * (j : ℝ)) = ((n : ℝ) / 2) / (j : ℝ) by ring,
            Real.div_rpow (by positivity) hj_pos.le,
            div_eq_mul_inv (((n : ℝ) / 2) ^ (1 - β)) ((j : ℝ) ^ (1 - β)),
            ← Real.rpow_neg hj_pos.le, show -(1 - β) = β - 1 by ring]; ring
        refine (mul_le_mul_of_nonneg_right
          ((sum_Icc_rpow_neg_le hβ hdiv_ge).trans hk_le) (by positivity)).trans_eq ?_
        have hj_merge : (j : ℝ) ^ (β - 1) * (j : ℝ) ^ (-β) = 1 / (j : ℝ) := by
          rw [← Real.rpow_add hj_pos, show β - 1 + -β = (-1 : ℝ) by ring,
            Real.rpow_neg_one, ← one_div]
        calc (β / (β - 1)) * ((n : ℝ) / 2) ^ (1 - β) * (j : ℝ) ^ (β - 1) * (j : ℝ) ^ (-β)
            = (β / (β - 1)) * ((n : ℝ) / 2) ^ (1 - β) * ((j : ℝ) ^ (β - 1) * (j : ℝ) ^ (-β)) := by
                ring
          _ = (β / (β - 1)) * ((n : ℝ) / 2) ^ (1 - β) * (1 / (j : ℝ)) := by rw [hj_merge]
      refine (Finset.sum_le_sum hj_bound).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (sum_Icc_inv_le_three_mul_log (by omega : 1 ≤ m + r) le_rfl hn) (by positivity)
    refine hhold.trans ((Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (mul_nonneg
        (Real.rpow_nonneg (barNat_pos _).le _)
        (mul_nonneg (by positivity) (chainFactor2D_nonneg _ _ _ _ _))) _)
      hsum_q hp_exp_nn).trans_eq ?_)
    have hexp_n : (1 - β) * ((s - 1) / s) = -(δ + 1) := by
      dsimp [β, δ, truncDeltaExp, α]; field_simp [hs0, hs_sub.ne']; ring
    rw [Real.mul_rpow (by positivity) (by positivity), rpow_conj_eq hs_gt (by norm_num),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2), hexp_n, hB_eq,
      Real.div_rpow hnpos.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]
    ring

private lemma sum_T1_le {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) :
    ∑ kj ∈ Finset.Icc (n + 1) M ×ˢ Finset.Icc r M,
      |fourierLegendreCoeff f kj.1 kj.2| * ‖tensorLegendreDerivC r kj.1 kj.2‖ ≤
      (boxTruncationErrorConstC r s μ / 2) * (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  let δ : ℝ := truncDeltaExp r s μ
  let B : ℝ := truncBetaFactor r s μ
  have hδ : 1 < δ := truncDeltaExp_gt_one hμ
  have hB := truncBetaFactor_pos hs hμ
  have hbase := sum_mul_norm_tensorLegendreDerivC_le (M := M) hr
    (Finset.Icc (n + 1) M ×ˢ Finset.Icc r M)
    (fun kj hkj ↦ by
      obtain ⟨hk, hj⟩ := Finset.mem_product.mp hkj
      have hkM := (Finset.mem_Icc.mp hk).2; have hjM := (Finset.mem_Icc.mp hj).2; omega)
    (fun kj ↦ |fourierLegendreCoeff f kj.1 kj.2|) (fun _ _ ↦ abs_nonneg _)
  have hinner : ∀ l m : ℕ,
      ∑ kj ∈ (Finset.Icc (n + 1) M ×ˢ Finset.Icc r M).filter
          (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
        |fourierLegendreCoeff f kj.1 kj.2| *
          (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
            chainFactor2D r l m kj.1 kj.2) ≤
      4 * B ^ 2 * ((max (n + 1) (l + r) : ℕ) : ℝ) ^ (-(δ + 1)) *
        ((m : ℝ) + 1 / 2) ^ (-(δ + 1)) := by
    intro l m
    refine (sum_inner_box_bound (a₀ := max (n + 1) (l + r)) (b₀ := m + r) (M := M)
      hr (by omega) (by omega) hs hμ hf _ fun kj hkj ↦ ?_).trans ?_
    · obtain ⟨hprod, hlr, hmr⟩ := Finset.mem_filter.mp hkj
      obtain ⟨hk, hj⟩ := Finset.mem_product.mp hprod
      obtain ⟨hkn1, hkM⟩ := Finset.mem_Icc.mp hk; obtain ⟨hjr, hjM⟩ := Finset.mem_Icc.mp hj
      exact ⟨by omega, hjr, Nat.max_le.mpr ⟨hkn1, hlr⟩, hkM, hmr, hjM⟩
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact rpow_le_rpow_of_le_of_nonpos (by positivity)
        (by push_cast; have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith) (by linarith)
  have hm_sum : ∑ m ∈ Finset.range M,
      ((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ^ (-(δ + 1)) ≤ (2 : ℝ) ^ δ + δ / (δ - 1) := by
    have heq : ∀ m : ℕ, ((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ^ (-(δ + 1)) =
        ((m : ℝ) + 1 / 2) ^ (-δ) := fun m ↦ by
      conv_lhs => lhs; rw [← Real.rpow_one ((m : ℝ) + 1 / 2)]
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    simp_rw [heq]; exact sum_range_add_half_rpow_neg_le hδ M
  refine hbase.trans ((mul_le_mul_of_nonneg_left (?_ : _ ≤
    4 * B ^ 2 * ((2 + δ / (δ - 1)) * (n : ℝ) ^ (1 - δ)) * ((2 : ℝ) ^ δ + δ / (δ - 1)))
    (by positivity)).trans_eq ?_)
  · calc ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range M,
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ (Finset.Icc (n + 1) M ×ˢ Finset.Icc r M).filter
                (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
              |fourierLegendreCoeff f kj.1 kj.2| *
                (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                  chainFactor2D r l m kj.1 kj.2)
        ≤ ∑ l ∈ Finset.range M, ∑ m ∈ Finset.range M,
            ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              (4 * B ^ 2 * ((max (n + 1) (l + r) : ℕ) : ℝ) ^ (-(δ + 1)) *
                ((m : ℝ) + 1 / 2) ^ (-(δ + 1))) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (hinner l m) (by positivity)
      _ = 4 * B ^ 2 *
            (∑ l ∈ Finset.range M,
              ((l : ℝ) + 1 / 2) * ((max (n + 1) (l + r) : ℕ) : ℝ) ^ (-(δ + 1))) *
            (∑ m ∈ Finset.range M, ((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ^ (-(δ + 1))) := by
          rw [mul_assoc (4 * B ^ 2), Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 4 * B ^ 2 * ((2 + δ / (δ - 1)) * (n : ℝ) ^ (1 - δ)) *
            ((2 : ℝ) ^ δ + δ / (δ - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (sum_max_add_half_rpow_le hr hn hδ) (by positivity))
            hm_sum (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  · rw [boxTruncationErrorConstC_def, show 1 - δ = -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 by
      dsimp [δ, truncDeltaExp]; ring]
    dsimp [δ, B]; ring

private lemma sum_T2_le {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) :
    ∑ kj ∈ Finset.Icc r n ×ˢ Finset.Icc (n + 1) M,
      |fourierLegendreCoeff f kj.1 kj.2| * ‖tensorLegendreDerivC r kj.1 kj.2‖ ≤
      (boxTruncationErrorConstC r s μ / 2) * (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  let δ : ℝ := truncDeltaExp r s μ
  let B : ℝ := truncBetaFactor r s μ
  have hδ : 1 < δ := truncDeltaExp_gt_one hμ
  have hB := truncBetaFactor_pos hs hμ
  let M' : ℕ := max M n
  have hbase := sum_mul_norm_tensorLegendreDerivC_le (M := M') hr
    (Finset.Icc r n ×ˢ Finset.Icc (n + 1) M)
    (fun kj hkj ↦ by
      obtain ⟨hk, hj⟩ := Finset.mem_product.mp hkj
      have hkM := (Finset.mem_Icc.mp hk).2; have hjM := (Finset.mem_Icc.mp hj).2; omega)
    (fun kj ↦ |fourierLegendreCoeff f kj.1 kj.2|) (fun _ _ ↦ abs_nonneg _)
  have hinner : ∀ l m : ℕ,
      ∑ kj ∈ (Finset.Icc r n ×ˢ Finset.Icc (n + 1) M).filter
          (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
        |fourierLegendreCoeff f kj.1 kj.2| *
          (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
            chainFactor2D r l m kj.1 kj.2) ≤
      4 * B ^ 2 * ((l : ℝ) + 1 / 2) ^ (-(δ + 1)) *
        ((max (n + 1) (m + r) : ℕ) : ℝ) ^ (-(δ + 1)) := by
    intro l m
    refine (sum_inner_box_bound (a₀ := l + r) (b₀ := max (n + 1) (m + r)) (M := M')
      hr (by omega) (by omega) hs hμ hf _ fun kj hkj ↦ ?_).trans ?_
    · obtain ⟨hprod, hlr, hmr⟩ := Finset.mem_filter.mp hkj
      obtain ⟨hk, hj⟩ := Finset.mem_product.mp hprod
      obtain ⟨hkr, hkM⟩ := Finset.mem_Icc.mp hk; obtain ⟨hjn1, hjM⟩ := Finset.mem_Icc.mp hj
      exact ⟨hkr, by omega, hlr, by omega, Nat.max_le.mpr ⟨hjn1, hmr⟩, by omega⟩
    · refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      exact rpow_le_rpow_of_le_of_nonpos (by positivity)
        (by push_cast; have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith) (by linarith)
  have hl_sum : ∑ l ∈ Finset.range M',
      ((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) ^ (-(δ + 1)) ≤ (2 : ℝ) ^ δ + δ / (δ - 1) := by
    have heq : ∀ l : ℕ, ((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) ^ (-(δ + 1)) =
        ((l : ℝ) + 1 / 2) ^ (-δ) := fun l ↦ by
      conv_lhs => lhs; rw [← Real.rpow_one ((l : ℝ) + 1 / 2)]
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    simp_rw [heq]; exact sum_range_add_half_rpow_neg_le hδ M'
  refine hbase.trans ((mul_le_mul_of_nonneg_left (?_ : _ ≤
    4 * B ^ 2 * ((2 : ℝ) ^ δ + δ / (δ - 1)) * ((2 + δ / (δ - 1)) * (n : ℝ) ^ (1 - δ)))
    (by positivity)).trans_eq ?_)
  · calc ∑ l ∈ Finset.range M', ∑ m ∈ Finset.range M',
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ (Finset.Icc r n ×ˢ Finset.Icc (n + 1) M).filter
                (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
              |fourierLegendreCoeff f kj.1 kj.2| *
                (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                  chainFactor2D r l m kj.1 kj.2)
        ≤ ∑ l ∈ Finset.range M', ∑ m ∈ Finset.range M',
            ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              (4 * B ^ 2 * ((l : ℝ) + 1 / 2) ^ (-(δ + 1)) *
                ((max (n + 1) (m + r) : ℕ) : ℝ) ^ (-(δ + 1))) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦
            mul_le_mul_of_nonneg_left (hinner l m) (by positivity)
      _ = 4 * B ^ 2 *
            (∑ l ∈ Finset.range M', ((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) ^ (-(δ + 1))) *
            (∑ m ∈ Finset.range M',
              ((m : ℝ) + 1 / 2) * ((max (n + 1) (m + r) : ℕ) : ℝ) ^ (-(δ + 1))) := by
          rw [mul_assoc (4 * B ^ 2), Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 4 * B ^ 2 * ((2 : ℝ) ^ δ + δ / (δ - 1)) *
            ((2 + δ / (δ - 1)) * (n : ℝ) ^ (1 - δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl_sum (by positivity))
            (sum_max_add_half_rpow_le hr hn hδ)
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  · rw [boxTruncationErrorConstC_def, show 1 - δ = -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 by
      dsimp [δ, truncDeltaExp]; ring]
    dsimp [δ, B]; ring

private lemma sum_T3_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) :
    ∑ kj ∈ boxDomain r n \ hyperbolicCross r n,
      |fourierLegendreCoeff f kj.1 kj.2| * ‖tensorLegendreDerivC r kj.1 kj.2‖ ≤
      (4 : ℝ) ^ r *
        (28 * (3 : ℝ) ^ ((s - 1) / s) * truncBetaFactor r s μ *
          (2 : ℝ) ^ truncDeltaExp r s μ * (r : ℝ) ^ 2 +
          56 * truncBetaFactor r s μ ^ 2 * (2 : ℝ) ^ truncDeltaExp r s μ *
            (truncDeltaExp r s μ / (truncDeltaExp r s μ - 1)) *
            (4 * (r : ℝ)) ^ (truncDeltaExp r s μ - 1)) *
        (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) *
        Real.log (n : ℝ) ^ (2 - 1 / s) := by
  let δ : ℝ := truncDeltaExp r s μ
  let B : ℝ := truncBetaFactor r s μ
  have hδ : 1 < δ := truncDeltaExp_gt_one hμ
  have hB := truncBetaFactor_pos hs hμ
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge := half_le_log_of_two_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  let T3 := boxDomain r n \ hyperbolicCross r n
  have hT3_mem : ∀ kj ∈ T3, r ≤ kj.1 ∧ r ≤ kj.2 ∧ kj.1 ≤ n ∧ kj.2 ≤ n ∧ r * n ≤ kj.1 * kj.2 := by
    intro kj hkj
    obtain ⟨hbox, hnot⟩ := Finset.mem_sdiff.mp hkj
    obtain ⟨hkr, hkn, hjr, hjn⟩ := mem_boxDomain_iff.mp hbox
    refine ⟨hkr, hjr, hkn, hjn, ?_⟩
    by_contra hlt
    have hkn' : kj.1 < n := by
      by_contra hge
      have hk_eq : kj.1 = n := by omega
      rw [hk_eq] at hlt; nlinarith
    have hjn' : kj.2 < n := by
      by_contra hge
      have hj_eq : kj.2 = n := by omega
      rw [hj_eq] at hlt; nlinarith
    exact hnot (mem_hyperbolicCross_iff.mpr ⟨hkr, hkn', hjr, hjn', by omega⟩)
  have hbase := sum_mul_norm_tensorLegendreDerivC_le (M := n) hr T3
    (fun kj hkj ↦ by obtain ⟨_, _, hkn, hjn, _⟩ := hT3_mem kj hkj; omega)
    (fun kj ↦ |fourierLegendreCoeff f kj.1 kj.2|) (fun _ _ ↦ abs_nonneg _)
  have hsplit :
      ∑ l ∈ Finset.range n, ∑ m ∈ Finset.range n,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          ∑ kj ∈ T3.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
            |fourierLegendreCoeff f kj.1 kj.2| *
              (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                chainFactor2D r l m kj.1 kj.2) =
      (∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ T3.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
              |fourierLegendreCoeff f kj.1 kj.2| *
                (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                  chainFactor2D r l m kj.1 kj.2)) +
      (∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ ¬ (l + r) * (m + r) + 1 ≤ r * n),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ T3.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
              |fourierLegendreCoeff f kj.1 kj.2| *
                (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                  chainFactor2D r l m kj.1 kj.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range n)
      (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n) _).symm
  have h3a :
      ∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ (l + r) * (m + r) + 1 ≤ r * n),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ T3.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
              |fourierLegendreCoeff f kj.1 kj.2| *
                (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                  chainFactor2D r l m kj.1 kj.2) ≤
      (28 * (3 : ℝ) ^ ((s - 1) / s) * B * (2 : ℝ) ^ δ * (r : ℝ) ^ 2) *
        (n : ℝ) ^ (1 - δ) * Real.log (n : ℝ) ^ (2 - 1 / s) := by
    have hin3a : ∀ l m : ℕ,
        ∑ kj ∈ T3.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
          |fourierLegendreCoeff f kj.1 kj.2| *
            (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              chainFactor2D r l m kj.1 kj.2) ≤
        4 * (3 : ℝ) ^ ((s - 1) / s) * B * (2 : ℝ) ^ (δ + 1) *
          (n : ℝ) ^ (-(δ + 1)) * Real.log (n : ℝ) ^ ((s - 1) / s) := fun l m ↦
      sum_inner_regime3a_bound hr hn hs hμ hf _ fun kj hkj ↦ by
        obtain ⟨hmem, _, hmr⟩ := Finset.mem_filter.mp hkj
        obtain ⟨hkr, hjr, hkn, hjn, hprod⟩ := hT3_mem kj hmem
        exact ⟨hkr, hjr, hkn, hmr, hjn, hprod⟩
    refine (Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (hin3a l m) (by positivity)).trans ?_
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (sum_hc_weights_le_sq_mul_log hr hn)
      (by positivity)).trans_eq ?_
    have h2d : (2 : ℝ) ^ (δ + 1) = 2 * (2 : ℝ) ^ δ := by
      rw [Real.rpow_add two_pos, Real.rpow_one]; ring
    have hnd : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(δ + 1)) = (n : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos]; congr 1; push_cast; ring
    have hld : Real.log (n : ℝ) * Real.log (n : ℝ) ^ ((s - 1) / s) =
        Real.log (n : ℝ) ^ (2 - 1 / s) := by
      have hs0 : s ≠ 0 := by linarith
      conv_lhs => lhs; rw [← Real.rpow_one (Real.log (n : ℝ))]
      rw [← Real.rpow_add hlog_pos]; congr 1; field_simp [hs0]; ring
    calc ((7 / 2 : ℝ) * (r : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.log (n : ℝ)) *
          (4 * (3 : ℝ) ^ ((s - 1) / s) * B * (2 : ℝ) ^ (δ + 1) *
            (n : ℝ) ^ (-(δ + 1)) * Real.log (n : ℝ) ^ ((s - 1) / s))
        = 14 * (3 : ℝ) ^ ((s - 1) / s) * B * (2 : ℝ) ^ (δ + 1) * (r : ℝ) ^ 2 *
            ((n : ℝ) ^ 2 * (n : ℝ) ^ (-(δ + 1))) *
            (Real.log (n : ℝ) * Real.log (n : ℝ) ^ ((s - 1) / s)) := by ring
      _ = (28 * (3 : ℝ) ^ ((s - 1) / s) * B * (2 : ℝ) ^ δ * (r : ℝ) ^ 2) *
            (n : ℝ) ^ (1 - δ) * Real.log (n : ℝ) ^ (2 - 1 / s) := by rw [h2d, hnd, hld]; ring
  have h3b :
      ∑ l ∈ Finset.range n,
        ∑ m ∈ (Finset.range n).filter (fun m ↦ ¬ (l + r) * (m + r) + 1 ≤ r * n),
          ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ T3.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
              |fourierLegendreCoeff f kj.1 kj.2| *
                (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                  chainFactor2D r l m kj.1 kj.2) ≤
      (56 * B ^ 2 * (2 : ℝ) ^ δ * (δ / (δ - 1)) * (4 * (r : ℝ)) ^ (δ - 1)) *
        (n : ℝ) ^ (1 - δ) * Real.log (n : ℝ) ^ (2 - 1 / s) := by
    have hflt : ∀ l : ℕ,
        (Finset.range n).filter (fun m ↦ ¬ (l + r) * (m + r) + 1 ≤ r * n) =
        (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)) :=
      fun l ↦ Finset.filter_congr fun m _ ↦ Nat.not_le.trans Nat.lt_succ_iff
    simp_rw [hflt]
    have hin3b : ∀ l m : ℕ,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          ∑ kj ∈ T3.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
            |fourierLegendreCoeff f kj.1 kj.2| *
              (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                chainFactor2D r l m kj.1 kj.2) ≤
        (4 * B ^ 2) * (((l : ℝ) + 1 / 2) ^ (-δ) * ((m : ℝ) + 1 / 2) ^ (-δ)) := by
      intro l m
      have hbox_lm := sum_inner_box_bound (l := l) (m := m) (a₀ := l + r) (b₀ := m + r) (M := n)
        hr (by omega) (by omega) hs hμ hf _ fun kj hkj ↦ by
          have hfk : kj ∈ T3 ∧ l + r ≤ kj.1 ∧ m + r ≤ kj.2 := Finset.mem_filter.mp hkj
          obtain ⟨hkr, hjr, hkn, hjn, _⟩ := hT3_mem kj hfk.1
          exact ⟨hkr, hjr, hfk.2.1, hkn, hfk.2.2, hjn⟩
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
      have hl_pow : ((l + r : ℕ) : ℝ) ^ (-(δ + 1)) ≤ ((l : ℝ) + 1 / 2) ^ (-(δ + 1)) :=
        rpow_le_rpow_of_le_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
      have hm_pow : ((m + r : ℕ) : ℝ) ^ (-(δ + 1)) ≤ ((m : ℝ) + 1 / 2) ^ (-(δ + 1)) :=
        rpow_le_rpow_of_le_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
      have hl_m : ((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) ^ (-(δ + 1)) =
          ((l : ℝ) + 1 / 2) ^ (-δ) := by
        conv_lhs => lhs; rw [← Real.rpow_one ((l : ℝ) + 1 / 2)]
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have hm_m : ((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ^ (-(δ + 1)) =
          ((m : ℝ) + 1 / 2) ^ (-δ) := by
        conv_lhs => lhs; rw [← Real.rpow_one ((m : ℝ) + 1 / 2)]
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      calc ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
            ∑ kj ∈ T3.filter (fun kj ↦ l + r ≤ kj.1 ∧ m + r ≤ kj.2),
              |fourierLegendreCoeff f kj.1 kj.2| *
                (Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
                  chainFactor2D r l m kj.1 kj.2)
          ≤ ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              (4 * B ^ 2 * ((l + r : ℕ) : ℝ) ^ (-(δ + 1)) *
                ((m + r : ℕ) : ℝ) ^ (-(δ + 1))) :=
            mul_le_mul_of_nonneg_left hbox_lm (by positivity)
        _ ≤ ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
              (4 * B ^ 2 * ((l : ℝ) + 1 / 2) ^ (-(δ + 1)) *
                ((m : ℝ) + 1 / 2) ^ (-(δ + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hl_pow (by positivity)) hm_pow
                (by positivity) (by positivity)) (by positivity)
        _ = (4 * B ^ 2) *
              (((l : ℝ) + 1 / 2) * ((l : ℝ) + 1 / 2) ^ (-(δ + 1))) *
              (((m : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) ^ (-(δ + 1))) := by ring
        _ = (4 * B ^ 2) * (((l : ℝ) + 1 / 2) ^ (-δ) * ((m : ℝ) + 1 / 2) ^ (-δ)) := by
            rw [hl_m, hm_m]; ring
    have hpull :
        ∑ l ∈ Finset.range n,
          ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
            (4 * B ^ 2) * (((l : ℝ) + 1 / 2) ^ (-δ) * ((m : ℝ) + 1 / 2) ^ (-δ)) =
        (4 * B ^ 2) *
          ∑ l ∈ Finset.range n,
            ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
              ((l : ℝ) + 1 / 2) ^ (-δ) * ((m : ℝ) + 1 / 2) ^ (-δ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]
    refine ((Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ hin3b l m).trans_eq
      hpull).trans ?_
    calc (4 * B ^ 2) *
          ∑ l ∈ Finset.range n,
            ∑ m ∈ (Finset.range n).filter (fun m ↦ r * n ≤ (l + r) * (m + r)),
              ((l : ℝ) + 1 / 2) ^ (-δ) * ((m : ℝ) + 1 / 2) ^ (-δ)
        ≤ (4 * B ^ 2) *
            (7 * (2 : ℝ) ^ δ * (δ / (δ - 1)) * (4 * (r : ℝ)) ^ (δ - 1) *
              (n : ℝ) ^ (1 - δ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_regime3b_rpow_neg_le hr hn hδ) (by positivity)
      _ ≤ (4 * B ^ 2) *
            (7 * (2 : ℝ) ^ δ * (δ / (δ - 1)) * (4 * (r : ℝ)) ^ (δ - 1) *
              (n : ℝ) ^ (1 - δ) * (2 * Real.log (n : ℝ) ^ (2 - 1 / s))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (log_le_two_mul_rpow hn hs) (by positivity)) (by positivity)
      _ = (56 * B ^ 2 * (2 : ℝ) ^ δ * (δ / (δ - 1)) * (4 * (r : ℝ)) ^ (δ - 1)) *
            (n : ℝ) ^ (1 - δ) * Real.log (n : ℝ) ^ (2 - 1 / s) := by ring
  have h4r_nn : (0 : ℝ) ≤ (4 : ℝ) ^ r := by positivity
  refine hbase.trans ((mul_le_mul_of_nonneg_left (hsplit ▸ add_le_add h3a h3b) h4r_nn).trans_eq ?_)
  rw [show 1 - δ = -μ + 2 * (r : ℝ) - 1 / s + 3 / 2 by dsimp [δ, truncDeltaExp]; ring]
  dsimp [δ, B]; ring

/-! ### 5. Uniform $C(Q)$ Summability (Remark 3.2) and Truncation Error Bounds -/

private lemma sum_finset_union_le {α : Type*} [DecidableEq α] (A B : Finset α) (g : α → ℝ)
    (hg : ∀ x ∈ A ∩ B, 0 ≤ g x) :
    ∑ x ∈ A ∪ B, g x ≤ (∑ x ∈ A, g x) + (∑ x ∈ B, g x) := by
  rw [← Finset.sum_union_inter]
  linarith [Finset.sum_nonneg hg]

/-- Finite-box tail bound outside $\square_n$ for $f \in L^\mu_{s,2}$ with $\|f\|_{s,\mu} \le 1$. -/
theorem sum_boxDiff_le_of_unitBall {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) :
    ∑ kj ∈ boxDomain r M \ boxDomain r n,
      ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ ≤
      boxTruncationErrorConstC r s μ * (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
  have hsub : boxDomain r M \ boxDomain r n ⊆
      (Finset.Icc (n + 1) M ×ˢ Finset.Icc r M) ∪ (Finset.Icc r n ×ˢ Finset.Icc (n + 1) M) := by
    intro kj hkj
    obtain ⟨hbox, hnot⟩ := Finset.mem_sdiff.mp hkj
    obtain ⟨hkr, hkM, hjr, hjM⟩ := mem_boxDomain_iff.mp hbox
    rw [mem_boxDomain_iff] at hnot
    rw [Finset.mem_union, Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
      Finset.mem_Icc, Finset.mem_Icc]
    omega
  simp_rw [norm_smul, Real.norm_eq_abs]
  refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_finset_union_le _ _ _ fun _ _ ↦ by positivity)).trans ?_
  linarith [sum_T1_le (M := M) hr hn hs hμ hf, sum_T2_le (M := M) hr hn hs hμ hf]

/-- Finite-box tail bound outside $\Gamma_n$ for $f \in L^\mu_{s,2}$ with $\|f\|_{s,\mu} \le 1$. -/
theorem sum_hcDiff_le_of_unitBall {r n M : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) :
    ∑ kj ∈ boxDomain r M \ hyperbolicCross r n,
      ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ ≤
      hcTruncationErrorConstC r s μ *
        (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) * Real.log (n : ℝ) ^ (2 - 1 / s) := by
  have hsub : boxDomain r M \ hyperbolicCross r n ⊆
      (boxDomain r M \ boxDomain r n) ∪ (boxDomain r n \ hyperbolicCross r n) := by
    intro kj hkj
    obtain ⟨hboxM, hnotHC⟩ := Finset.mem_sdiff.mp hkj
    by_cases hboxn : kj ∈ boxDomain r n
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hboxn, hnotHC⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hboxM, hboxn⟩)
  have hlog_ge := half_le_log_of_two_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have h1s_le : 1 / s ≤ 1 := (div_le_one (by linarith)).mpr hs
  have h1s_nn : 0 ≤ 1 / s := by positivity
  have hlog_pow_ge : 1 ≤ 4 * Real.log (n : ℝ) ^ (2 - 1 / s) := by
    have h1 : (1 / 2 : ℝ) ^ (2 - 1 / s) ≤ Real.log (n : ℝ) ^ (2 - 1 / s) :=
      Real.rpow_le_rpow (by norm_num) hlog_ge (by linarith)
    have h2 : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 - 1 / s) := by
      calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (1 / 2 : ℝ) ^ (2 - 1 / s) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    linarith
  have hbox_part : ∑ kj ∈ boxDomain r M \ boxDomain r n,
      ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ ≤
      4 * boxTruncationErrorConstC r s μ *
        (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) * Real.log (n : ℝ) ^ (2 - 1 / s) := by
    have hbox0 := sum_boxDiff_le_of_unitBall (M := M) hr hn hs hμ hf
    have hboxC := boxTruncationErrorConstC_pos r hs hμ
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    calc ∑ kj ∈ boxDomain r M \ boxDomain r n,
          ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖
        ≤ (boxTruncationErrorConstC r s μ * (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2)) * 1 :=
          by linarith
      _ ≤ (boxTruncationErrorConstC r s μ * (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2)) *
            (4 * Real.log (n : ℝ) ^ (2 - 1 / s)) :=
          mul_le_mul_of_nonneg_left hlog_pow_ge (by positivity)
      _ = 4 * boxTruncationErrorConstC r s μ *
            (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) * Real.log (n : ℝ) ^ (2 - 1 / s) := by
          ring
  have hhc_part := sum_T3_le hr hn hs hμ hf
  simp_rw [norm_smul, Real.norm_eq_abs] at hbox_part ⊢
  refine ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
    (sum_finset_union_le _ _ _ fun _ _ ↦ by positivity)).trans ?_
  rw [hcTruncationErrorConstC_def]
  have hlin : (4 * boxTruncationErrorConstC r s μ +
      (4 : ℝ) ^ r *
        (28 * (3 : ℝ) ^ ((s - 1) / s) * truncBetaFactor r s μ *
          (2 : ℝ) ^ truncDeltaExp r s μ * (r : ℝ) ^ 2 +
          56 * truncBetaFactor r s μ ^ 2 * (2 : ℝ) ^ truncDeltaExp r s μ *
            (truncDeltaExp r s μ / (truncDeltaExp r s μ - 1)) *
            (4 * (r : ℝ)) ^ (truncDeltaExp r s μ - 1))) *
      (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) * Real.log (n : ℝ) ^ (2 - 1 / s) =
    4 * boxTruncationErrorConstC r s μ *
      (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) * Real.log (n : ℝ) ^ (2 - 1 / s) +
    (4 : ℝ) ^ r *
      (28 * (3 : ℝ) ^ ((s - 1) / s) * truncBetaFactor r s μ *
        (2 : ℝ) ^ truncDeltaExp r s μ * (r : ℝ) ^ 2 +
        56 * truncBetaFactor r s μ ^ 2 * (2 : ℝ) ^ truncDeltaExp r s μ *
          (truncDeltaExp r s μ / (truncDeltaExp r s μ - 1)) *
          (4 * (r : ℝ)) ^ (truncDeltaExp r s μ - 1)) *
      (n : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) * Real.log (n : ℝ) ^ (2 - 1 / s) := by ring
  linarith

/-- Absolute summability of the bivariate mixed-derivative series in $C(Q)$ for
$f \in L^\mu_{s,2}(Q)$ with $1 \le s < \infty$ and $\mu > 2r - 1/s + 3/2$. -/
theorem summable_norm_mixedDerivC_term {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : MemSmoothnessSpace s μ f) :
    Summable fun kj : ℕ × ℕ ↦
      ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ := by
  let c₀ : ℝ := smoothnessNorm s μ f + 1
  have hc₀_pos : 0 < c₀ := by linarith [smoothnessNorm_nonneg s μ f]
  let g : L2Square := c₀⁻¹ • f
  have hg_norm : smoothnessNorm s μ g ≤ 1 := by
    rw [smoothnessNorm_smul (by linarith : 0 < s), abs_of_nonneg (by positivity)]
    exact (inv_mul_le_iff₀ hc₀_pos).mpr (by linarith)
  have hg : InSmoothnessUnitBall s μ g := ⟨memSmoothnessSpace_smul s μ c₀⁻¹ hf, hg_norm⟩
  have hnorm_scale : ∀ kj : ℕ × ℕ,
      ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ =
        c₀ * ‖fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ := by
    intro kj
    simp only [g, fourierLegendreCoeff_smul, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hc₀_pos.le)]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc₀_pos.ne', one_mul]
  have hsum_g : Summable fun kj : ℕ × ℕ ↦
      ‖fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ := by
    refine summable_of_sum_le
      (c := (∑ kj ∈ boxDomain r 2,
          ‖fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖) +
        boxTruncationErrorConstC r s μ * (2 : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2))
      (fun _ ↦ norm_nonneg _) (fun F ↦ ?_)
    let M : ℕ := max 2 (F.sup fun kj ↦ max kj.1 kj.2)
    have hFM : ∑ kj ∈ F, ‖fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ ≤
        ∑ kj ∈ boxDomain r M,
          ‖fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not F (fun kj ↦ kj ∈ boxDomain r M)]
      have hzero : ∑ kj ∈ F.filter (fun kj ↦ kj ∉ boxDomain r M),
          ‖fourierLegendreCoeff g kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ = 0 := by
        refine Finset.sum_eq_zero fun kj hkj ↦ ?_
        obtain ⟨hkF, hnot⟩ := Finset.mem_filter.mp hkj
        have hleM : max kj.1 kj.2 ≤ M :=
          (Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hkF).trans (le_max_right 2 _)
        rw [mem_boxDomain_iff] at hnot
        have hlt : kj.1 < r ∨ kj.2 < r := by omega
        rcases hlt with hk | hj
        · simp [tensorLegendreDerivC_eq_zero_of_lt_left hk]
        · simp [tensorLegendreDerivC_eq_zero_of_lt_right kj.1 hj]
      rw [hzero, add_zero]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hkj ↦ (Finset.mem_filter.mp hkj).2) fun _ _ _ ↦ norm_nonneg _
    have hsub2 : boxDomain r 2 ⊆ boxDomain r M := fun kj hkj ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := mem_boxDomain_iff.mp hkj
      exact mem_boxDomain_iff.mpr ⟨h1, h2.trans (le_max_left 2 _), h3, h4.trans (le_max_left 2 _)⟩
    rw [← Finset.sum_sdiff hsub2] at hFM
    linarith [sum_boxDiff_le_of_unitBall (M := M) hr le_rfl hs hμ hg]
  simp_rw [hnorm_scale]; exact hsum_g.mul_left c₀

/-- Remark 3.2: For $1 \le r$, $1 \le s$, $\mu > 2r - 1/s + 3/2$, and $f \in L^\mu_{s,2}(Q)$, the
bivariate mixed-derivative series $f^{(r,r)}$ converges unconditionally (in fact absolutely) in the
uniform Banach space $C(Q)$. -/
theorem summable_mixedDerivC_term {r : ℕ} (hr : 1 ≤ r) {s μ : ℝ} (hs : 1 ≤ s)
    (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : MemSmoothnessSpace s μ f) :
    Summable fun kj : ℕ × ℕ ↦
      fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2 :=
  Summable.of_norm (summable_norm_mixedDerivC_term hr hs hμ hf)

/-- Uniform $C(Q)$ truncation-error transfer from finite-box tail bounds outside $\Omega$. -/
theorem norm_mixedDerivC_sub_truncation_le {r n : ℕ} (hr : 1 ≤ r) {Ω : Finset (ℕ × ℕ)}
    {s μ B : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ) {f : L2Square}
    (hf : MemSmoothnessSpace s μ f)
    (hbound : ∀ M : ℕ, n ≤ M →
      ∑ kj ∈ boxDomain r M \ Ω,
        ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ ≤ B) :
    ‖mixedDerivC r f - truncationMethodC r Ω (coeffSeq f)‖ ≤ B := by
  have hsum := summable_mixedDerivC_term hr hs hμ hf
  have hB_nn : 0 ≤ B := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (hbound n le_rfl)
  refine (ContinuousMap.norm_le _ hB_nn).mpr fun q ↦ ?_
  rw [ContinuousMap.sub_apply, mixedDerivC_def, ← ContinuousMap.tsum_apply hsum q]
  let gq : ℕ × ℕ → ℝ := fun kj ↦
    (fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2) q
  let hq : ℕ × ℕ → ℝ := fun kj ↦ if kj ∈ Ω then gq kj else 0
  have hq_le : ∀ kj : ℕ × ℕ,
      ‖gq kj‖ ≤ ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ :=
    fun kj ↦ ContinuousMap.norm_coe_le_norm
      (fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2) q
  have hq_norm : Summable fun kj : ℕ × ℕ ↦ ‖gq kj‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hq_le
      (summable_norm_mixedDerivC_term hr hs hμ hf)
  have hq_sum : Summable gq := hq_norm.of_norm
  have hfin_sum : Summable hq :=
    summable_of_ne_finset_zero (s := Ω) fun kj hkj ↦ by simp [hq, hkj]
  have htrunc_q : truncationMethodC r Ω (coeffSeq f) q = ∑' kj : ℕ × ℕ, hq kj := by
    rw [tsum_eq_sum (s := Ω) fun kj hkj ↦ by simp [hq, hkj], truncationMethodC_apply]
    refine Finset.sum_congr rfl fun kj hkj ↦ ?_
    simp [hq, gq, hkj, coeffSeq_apply]
  rw [htrunc_q, ← hq_sum.tsum_sub hfin_sum]
  have htail_norm : Summable fun kj : ℕ × ℕ ↦ ‖gq kj - hq kj‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun kj ↦ ?_) hq_norm
    dsimp [hq]; split_ifs <;> simp
  refine (norm_tsum_le_tsum_norm htail_norm).trans
    (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun F ↦ ?_)
  let M : ℕ := max n (F.sup fun kj ↦ max kj.1 kj.2)
  have hfilter : ∑ kj ∈ F, ‖gq kj - hq kj‖ ≤
      ∑ kj ∈ boxDomain r M \ Ω,
        ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun kj ↦ kj ∈ boxDomain r M \ Ω)]
    have hzero : ∑ kj ∈ F.filter (fun kj ↦ kj ∉ boxDomain r M \ Ω), ‖gq kj - hq kj‖ = 0 := by
      refine Finset.sum_eq_zero fun kj hkj ↦ ?_
      obtain ⟨hkF, hnot⟩ := Finset.mem_filter.mp hkj
      by_cases hΩ : kj ∈ Ω
      · simp [hq, hΩ]
      · have hleM : max kj.1 kj.2 ≤ M :=
          (Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hkF).trans (le_max_right n _)
        rw [Finset.mem_sdiff, mem_boxDomain_iff] at hnot
        have hnot_box : ¬ (r ≤ kj.1 ∧ kj.1 ≤ M ∧ r ≤ kj.2 ∧ kj.2 ≤ M) := fun h ↦ hnot ⟨h, hΩ⟩
        have hlt : kj.1 < r ∨ kj.2 < r := by omega
        rcases hlt with hk | hj
        · dsimp [hq, gq]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hΩ)]
          simp [legendreDerivFun_eq_zero_of_lt hk]
        · dsimp [hq, gq]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hΩ)]
          simp [legendreDerivFun_eq_zero_of_lt hj]
    rw [hzero, add_zero]
    have hle_pt : ∀ kj ∈ F.filter (fun kj ↦ kj ∈ boxDomain r M \ Ω),
        ‖gq kj - hq kj‖ ≤
          ‖fourierLegendreCoeff f kj.1 kj.2 • tensorLegendreDerivC r kj.1 kj.2‖ := by
      intro kj hkj
      have hΩ : kj ∉ Ω := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hkj).2).2
      simp only [hq, hΩ, ↓reduceIte, sub_zero]
      exact ContinuousMap.norm_coe_le_norm _ q
    exact (Finset.sum_le_sum hle_pt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hkj ↦ (Finset.mem_filter.mp hkj).2) fun _ _ _ ↦ norm_nonneg _)
  exact hfilter.trans (hbound M (le_max_left n _))

end Papers.arxiv_2407_03327
