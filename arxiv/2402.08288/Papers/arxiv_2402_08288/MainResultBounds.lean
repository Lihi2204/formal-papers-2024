module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Abdalla, Shahar Mendelson,
   "Covariance estimation with direction dependence accuracy", arXiv:2402.08288,
   https://arxiv.org/abs/2402.08288, DOI: https://doi.org/10.1007/s00440-025-01376-7. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08288/README.md.
-/


public import Papers.arxiv_2402_08288.Defs
public import Papers.arxiv_2402_08288.MainResultEst

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Papers.arxiv_2402_08288.Chaining
import Papers.arxiv_2402_08288.CorrelationTerm
import Papers.arxiv_2402_08288.DistanceOracle
import Papers.arxiv_2402_08288.MainResultHelpers
import Papers.arxiv_2402_08288.OperatorNormEstimator
import Papers.arxiv_2402_08288.SmallBall
import Papers.arxiv_2402_08288.Spectral
import Papers.arxiv_2402_08288.VCRelativeDeviation

/-!
# Main Result: Deterministic Error Assembly

Deterministic algebra combining the four sample-split events (`E`, `Eᗮ`, median-of-means on `E`,
and cross-correlation chaining) and the weighted PSD projection for Theorem `thm:main_result`
(`main.tex:212-222`) of `arXiv:2402.08288`.
-/

@[expose] public section

namespace Papers.arxiv_2402_08288

open MeasureTheory ProbabilityTheory Matrix Set
open scoped RealInnerProductSpace BigOperators ENNReal NNReal

/-! ### 4. Deterministic Algebra on the High-Dimensional Good Event -/

private lemma main_weight_upper_bound
    {κ θ κ₄ C_op r m N nEff logInv lam_r tail_half σ_u σ_PE σ_hat mom_val lHat tHat : ℝ}
    (hκ1 : 1 ≤ κ) (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1) (hκ₄_ge1 : 1 ≤ κ₄) (hCop_pos : 0 < C_op)
    (hm_pos : 0 < m) (hN_pos : 0 < N) (hm_ge_N8 : N / 8 ≤ m)
    (hlog1 : 1 ≤ logInv) (hEff_nn : 0 ≤ nEff) (hEff_le : nEff ≤ 20000000000 * logInv)
    (hEff_le_r : nEff ≤ (160000000000000000000 : ℝ) * r)
    (hlam_r_pos : 0 < lam_r) (htail_nn : 0 ≤ tail_half) (hr_lam : r * lam_r ≤ 2 * tail_half)
    (hσ_PE_nn : 0 ≤ σ_PE)
    (hσ_PE_le : σ_PE ≤ σ_u + Real.sqrt (κ₄ * lam_r))
    (hσ_hat_nn : 0 ≤ σ_hat) (hσ_hat_le : σ_hat ≤ (3 / 2 : ℝ) * σ_PE)
    (hmom_le : mom_val ≤ (11 / 10 : ℝ) * σ_PE ^ 2)
    (hlHat_hi : lHat ≤ (1024 * κ₄ / θ ^ 2) * lam_r)
    (htHat_le : tHat ≤ 6 * κ₄ * tail_half) :
    let dCorr := Real.sqrt (lHat * (nEff / m)) + Real.sqrt (tHat / m)
    2 * (1256 * κ ^ 2 * mom_val * Real.sqrt (nEff / m) +
        (158000 * κ ^ 2 * Real.sqrt (2 / θ) * σ_hat + C_op * (2 / θ) * Real.sqrt lHat) * dCorr) ≤
      (1000000000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 *
        (σ_u ^ 2 * Real.sqrt (logInv / N) +
          max σ_u (Real.sqrt lam_r) * Real.sqrt (tail_half / N)) := by
  intro dCorr
  set M_u := max σ_u (Real.sqrt lam_r)
  have hM_nn : 0 ≤ M_u := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  have hσ_PE_M : σ_PE ≤ 2 * Real.sqrt κ₄ * M_u := by
    have h1 : σ_u ≤ Real.sqrt κ₄ * M_u := by
      calc σ_u ≤ 1 * M_u := by rw [one_mul]; exact le_max_left _ _
        _ ≤ Real.sqrt κ₄ * M_u := by
            gcongr; rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have h2 : Real.sqrt (κ₄ * lam_r) ≤ Real.sqrt κ₄ * M_u := by
      rw [Real.sqrt_mul (by linarith)]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)
    linarith
  have hvar_PE_le : σ_PE ^ 2 ≤ 2 * σ_u ^ 2 + 2 * κ₄ * lam_r := by
    have hsq : σ_PE ^ 2 ≤ (σ_u + Real.sqrt (κ₄ * lam_r)) ^ 2 :=
      pow_le_pow_left₀ hσ_PE_nn hσ_PE_le 2
    have h2ab : (σ_u + Real.sqrt (κ₄ * lam_r)) ^ 2 ≤
        2 * σ_u ^ 2 + 2 * Real.sqrt (κ₄ * lam_r) ^ 2 := by
      have hsub := sq_nonneg (σ_u - Real.sqrt (κ₄ * lam_r))
      linarith [show (σ_u + Real.sqrt (κ₄ * lam_r)) ^ 2 + (σ_u - Real.sqrt (κ₄ * lam_r)) ^ 2 =
          2 * σ_u ^ 2 + 2 * Real.sqrt (κ₄ * lam_r) ^ 2 by ring]
    rw [Real.sq_sqrt (by positivity)] at h2ab
    linarith
  have hmN_one : (8 : ℝ)⁻¹ ≤ m / N := by
    rw [← one_div, div_le_div_iff₀ (by norm_num) hN_pos]; linarith
  have hsqrt_rat : Real.sqrt (nEff / m) ≤ (400000 : ℝ) * Real.sqrt (logInv / N) := by
    have h1 : nEff / m ≤ (400000 : ℝ) ^ 2 * (logInv / N) := by
      rw [div_le_iff₀ hm_pos]
      have h3 : logInv / 8 ≤ (logInv / N) * m := by
        rw [div_eq_mul_inv logInv 8, div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hmN_one (by linarith)
      have h4 : (400000 : ℝ) ^ 2 * (logInv / 8) ≤ (400000 : ℝ) ^ 2 * ((logInv / N) * m) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    calc Real.sqrt (nEff / m) ≤ Real.sqrt ((400000 : ℝ) ^ 2 * (logInv / N)) := Real.sqrt_le_sqrt h1
      _ = (400000 : ℝ) * Real.sqrt (logInv / N) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hsqrt_lHat : Real.sqrt lHat ≤ (32 * Real.sqrt κ₄ / θ) * M_u := by
    calc Real.sqrt lHat ≤ Real.sqrt ((1024 * κ₄ / θ ^ 2) * lam_r) := Real.sqrt_le_sqrt hlHat_hi
      _ = Real.sqrt ((32 * Real.sqrt κ₄ / θ) ^ 2 * lam_r) := by
          congr 1; rw [div_pow, mul_pow, Real.sq_sqrt (by linarith)]; ring
      _ = (32 * Real.sqrt κ₄ / θ) * Real.sqrt lam_r := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ ≤ (32 * Real.sqrt κ₄ / θ) * M_u := by gcongr; exact le_max_right _ _
  have hmN_tail : tail_half / 8 ≤ (tail_half / N) * m := by
    rw [div_eq_mul_inv tail_half 8, div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hmN_one htail_nn
  have hθsq_le1 : θ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hθ_pos.le hθ_le1 2
  have hκ₄_le_div : κ₄ ≤ κ₄ / θ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hθ_pos)]
    simpa [mul_one] using mul_le_mul_of_nonneg_left hθsq_le1 (by linarith : (0 : ℝ) ≤ κ₄)
  have hdCorr_le :
      dCorr ≤ (3000000000000 : ℝ) * (Real.sqrt κ₄ / θ) * Real.sqrt (tail_half / N) := by
    have h1 : lHat * (nEff / m) ≤
        ((2000000000000 : ℝ) * (Real.sqrt κ₄ / θ)) ^ 2 * (tail_half / N) := by
      have hnum : lHat * nEff ≤ (1024 * κ₄ / θ ^ 2) * (320000000000000000000 : ℝ) * tail_half := by
        calc lHat * nEff
            ≤ ((1024 * κ₄ / θ ^ 2) * lam_r) * ((160000000000000000000 : ℝ) * r) :=
              mul_le_mul hlHat_hi hEff_le_r hEff_nn (by positivity)
          _ = (1024 * κ₄ / θ ^ 2) * (160000000000000000000 : ℝ) * (r * lam_r) := by ring
          _ ≤ (1024 * κ₄ / θ ^ 2) * (160000000000000000000 : ℝ) * (2 * tail_half) := by gcongr
          _ = (1024 * κ₄ / θ ^ 2) * (320000000000000000000 : ℝ) * tail_half := by ring
      have hdiv : lHat * (nEff / m) ≤
          8 * (1024 * κ₄ / θ ^ 2) * (320000000000000000000 : ℝ) * (tail_half / N) := by
        rw [← mul_div_assoc, div_le_iff₀ hm_pos]
        have hc_nn : 0 ≤ 8 * (1024 * κ₄ / θ ^ 2) * (320000000000000000000 : ℝ) := by positivity
        have hstep := mul_le_mul_of_nonneg_left hmN_tail hc_nn
        have heq : 8 * (1024 * κ₄ / θ ^ 2) * (320000000000000000000 : ℝ) * (tail_half / 8) =
            (1024 * κ₄ / θ ^ 2) * (320000000000000000000 : ℝ) * tail_half := by ring
        linarith
      refine hdiv.trans ?_
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith)]
      have hnn : 0 ≤ (κ₄ / θ ^ 2) * (tail_half / N) := by positivity
      have heq1 : 8 * (1024 * κ₄ / θ ^ 2) * (320000000000000000000 : ℝ) * (tail_half / N) =
          (2621440000000000000000000 : ℝ) * ((κ₄ / θ ^ 2) * (tail_half / N)) := by ring
      have heq2 : (2000000000000 : ℝ) ^ 2 * (κ₄ / θ ^ 2) * (tail_half / N) =
          (4000000000000000000000000 : ℝ) * ((κ₄ / θ ^ 2) * (tail_half / N)) := by ring
      linarith
    have h2 : tHat / m ≤ ((1000000000000 : ℝ) * (Real.sqrt κ₄ / θ)) ^ 2 * (tail_half / N) := by
      have hdiv : tHat / m ≤ 48 * κ₄ * (tail_half / N) := by
        rw [div_le_iff₀ hm_pos]
        have hstep := mul_le_mul_of_nonneg_left hmN_tail (show (0 : ℝ) ≤ 48 * κ₄ by positivity)
        have heq : 48 * κ₄ * (tail_half / 8) = 6 * κ₄ * tail_half := by ring
        linarith
      refine hdiv.trans ?_
      rw [mul_pow, div_pow, Real.sq_sqrt (by linarith)]
      have h48 : 48 * κ₄ ≤ (1000000000000 : ℝ) ^ 2 * (κ₄ / θ ^ 2) := by
        have hκ₄_nn : 0 ≤ κ₄ / θ ^ 2 := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right h48 (by positivity)
    have hs1 : Real.sqrt (lHat * (nEff / m)) ≤
        (2000000000000 : ℝ) * (Real.sqrt κ₄ / θ) * Real.sqrt (tail_half / N) := by
      calc _ ≤ Real.sqrt (((2000000000000 : ℝ) * (Real.sqrt κ₄ / θ)) ^ 2 * (tail_half / N)) :=
            Real.sqrt_le_sqrt h1
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt (tHat / m) ≤
        (1000000000000 : ℝ) * (Real.sqrt κ₄ / θ) * Real.sqrt (tail_half / N) := by
      calc _ ≤ Real.sqrt (((1000000000000 : ℝ) * (Real.sqrt κ₄ / θ)) ^ 2 * (tail_half / N)) :=
            Real.sqrt_le_sqrt h2
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    dsimp only [dCorr]; linarith
  have hmom_le' : mom_val ≤ (11 / 5 : ℝ) * σ_u ^ 2 + (11 / 5 : ℝ) * κ₄ * lam_r := by linarith
  have hlam_sqrt : lam_r * Real.sqrt (nEff / m) ≤
      (60000000000 : ℝ) * M_u * Real.sqrt (tail_half / N) := by
    have hprod : lam_r * (nEff / m) ≤ (60000000000 : ℝ) ^ 2 * (tail_half / N) := by
      have hnum : lam_r * nEff ≤ (320000000000000000000 : ℝ) * tail_half := by
        calc lam_r * nEff ≤ lam_r * ((160000000000000000000 : ℝ) * r) :=
              mul_le_mul_of_nonneg_left hEff_le_r hlam_r_pos.le
          _ = (160000000000000000000 : ℝ) * (r * lam_r) := by ring
          _ ≤ (160000000000000000000 : ℝ) * (2 * tail_half) := by gcongr
          _ = (320000000000000000000 : ℝ) * tail_half := by ring
      rw [← mul_div_assoc, div_le_iff₀ hm_pos]
      have hstep :=
        mul_le_mul_of_nonneg_left hmN_tail (by norm_num : (0 : ℝ) ≤ (60000000000 : ℝ) ^ 2)
      linarith
    calc lam_r * Real.sqrt (nEff / m)
        = Real.sqrt lam_r * Real.sqrt (lam_r * (nEff / m)) := by
          rw [← Real.sqrt_mul hlam_r_pos.le,
            show lam_r * (lam_r * (nEff / m)) = lam_r ^ 2 * (nEff / m) by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlam_r_pos.le]
      _ ≤ M_u * Real.sqrt ((60000000000 : ℝ) ^ 2 * (tail_half / N)) :=
          mul_le_mul (le_max_right _ _) (Real.sqrt_le_sqrt hprod) (Real.sqrt_nonneg _) hM_nn
      _ = (60000000000 : ℝ) * M_u * Real.sqrt (tail_half / N) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)]; ring
  have hσHat_le' : σ_hat ≤ 3 * Real.sqrt κ₄ * M_u := by linarith
  have hsqrt_2θ : Real.sqrt (2 / θ) ≤ 2 / θ := by
    rw [Real.sqrt_le_left (by positivity), div_pow,
      div_le_div_iff₀ hθ_pos (sq_pos_of_pos hθ_pos)]
    calc 2 * θ ^ 2 ≤ 2 * θ :=
          mul_le_mul_of_nonneg_left (by simpa [sq] using mul_le_mul_of_nonneg_left hθ_le1 hθ_pos.le)
            (by norm_num)
      _ ≤ 2 ^ 2 * θ := mul_le_mul_of_nonneg_right (by norm_num) hθ_pos.le
  have hκ4_ge1 : (1 : ℝ) ≤ κ ^ 4 := one_le_pow₀ hκ1
  have hκ2_le4 : κ ^ 2 ≤ κ ^ 4 := pow_le_pow_right₀ hκ1 (by norm_num)
  have hκ₄_div_ge1 : (1 : ℝ) ≤ κ₄ / θ ^ 2 := hκ₄_ge1.trans hκ₄_le_div
  have hsq_ge_lin : κ₄ / θ ^ 2 ≤ (κ₄ / θ ^ 2) ^ 2 := by
    simpa [sq] using mul_le_mul_of_nonneg_right hκ₄_div_ge1 (by positivity : 0 ≤ κ₄ / θ ^ 2)
  have hsq_ge_κ₄ : κ₄ ≤ (κ₄ / θ ^ 2) ^ 2 := hκ₄_le_div.trans hsq_ge_lin
  have hsq_ge_cube : κ₄ / θ ^ 3 ≤ (κ₄ / θ ^ 2) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hθ_pos 3) (pow_pos (sq_pos_of_pos hθ_pos) 2)]
    have hθ3 : 0 ≤ θ ^ 3 := pow_nonneg hθ_pos.le 3
    have h3 : θ ^ 4 ≤ θ ^ 3 := by
      rw [show θ ^ 4 = θ * θ ^ 3 by ring]
      simpa [one_mul] using mul_le_mul_of_nonneg_right hθ_le1 hθ3
    have h4 : θ ^ 3 ≤ κ₄ * θ ^ 3 := by
      simpa [one_mul] using mul_le_mul_of_nonneg_right hκ₄_ge1 hθ3
    calc κ₄ * (θ ^ 2) ^ 2 = κ₄ * θ ^ 4 := by ring
      _ ≤ κ₄ * (κ₄ * θ ^ 3) := mul_le_mul_of_nonneg_left (h3.trans h4) (by linarith)
      _ = κ₄ ^ 2 * θ ^ 3 := by ring
  have hC1_ge1 : (1 : ℝ) ≤ C_op + 1 := by linarith
  have hsq_ge1 : (1 : ℝ) ≤ (κ₄ / θ ^ 2) ^ 2 := hκ₄_div_ge1.trans hsq_ge_lin
  have hC1_sq_ge1 : (1 : ℝ) ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 := by
    simpa [one_mul] using mul_le_mul hC1_ge1 hsq_ge1 zero_le_one (by linarith)
  set T_var := σ_u ^ 2 * Real.sqrt (logInv / N)
  set T_tail := M_u * Real.sqrt (tail_half / N)
  have hT_var_nn : 0 ≤ T_var := mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hT_tail_nn : 0 ≤ T_tail := mul_nonneg hM_nn (Real.sqrt_nonneg _)
  have hpart1 : 2 * (1256 * κ ^ 2 * mom_val * Real.sqrt (nEff / m)) ≤
      (100000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 * (T_var + T_tail) := by
    have h1a : 2 * (1256 * κ ^ 2 * ((11 / 5 : ℝ) * σ_u ^ 2) * Real.sqrt (nEff / m)) ≤
        (100000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 * T_var := by
      have hstep : 2 * (1256 * κ ^ 2 * ((11 / 5 : ℝ) * σ_u ^ 2) * Real.sqrt (nEff / m)) ≤
          2 * (1256 * κ ^ 2 * ((11 / 5 : ℝ) * σ_u ^ 2) *
            ((400000 : ℝ) * Real.sqrt (logInv / N))) := by gcongr
      have hcoef : (2210560000 : ℝ) * κ ^ 2 ≤
          (100000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by
        have hkk : κ ^ 2 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by
          simpa [one_mul] using mul_le_mul hC1_sq_ge1 hκ2_le4 (sq_nonneg κ) (by positivity)
        have hnn : 0 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by positivity
        linarith
      calc _ ≤ (2210560000 : ℝ) * κ ^ 2 * T_var := by linarith [hstep]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hT_var_nn
    have h1b : 2 * (1256 * κ ^ 2 * ((11 / 5 : ℝ) * κ₄ * lam_r) * Real.sqrt (nEff / m)) ≤
        (100000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 * T_tail := by
      have hstep : 2 * (1256 * κ ^ 2 * ((11 / 5 : ℝ) * κ₄ * lam_r) * Real.sqrt (nEff / m)) =
          (5526.4 : ℝ) * κ ^ 2 * κ₄ * (lam_r * Real.sqrt (nEff / m)) := by ring
      rw [hstep]
      have hcoef : (5526.4 : ℝ) * (60000000000 : ℝ) * κ ^ 2 * κ₄ ≤
          (100000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by
        have hkk : κ ^ 2 * κ₄ ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by
          have h1 : κ ^ 2 * κ₄ ≤ (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 :=
            (mul_le_mul hκ2_le4 hsq_ge_κ₄ (by linarith) (by positivity)).trans_eq (mul_comm _ _)
          have h2 : (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 ≤ (C_op + 1) * ((κ₄ / θ ^ 2) ^ 2 * κ ^ 4) := by
            simpa [one_mul] using mul_le_mul_of_nonneg_right hC1_ge1 (by positivity)
          linarith
        have hnn : 0 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by positivity
        linarith
      calc (5526.4 : ℝ) * κ ^ 2 * κ₄ * (lam_r * Real.sqrt (nEff / m))
          ≤ (5526.4 : ℝ) * κ ^ 2 * κ₄ * ((60000000000 : ℝ) * T_tail) :=
            mul_le_mul_of_nonneg_left (by simpa [T_tail, mul_assoc] using hlam_sqrt) (by positivity)
        _ = (5526.4 : ℝ) * (60000000000 : ℝ) * κ ^ 2 * κ₄ * T_tail := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hT_tail_nn
    have hsplit : 2 * (1256 * κ ^ 2 * mom_val * Real.sqrt (nEff / m)) ≤
        2 * (1256 * κ ^ 2 * ((11 / 5 : ℝ) * σ_u ^ 2 + (11 / 5 : ℝ) * κ₄ * lam_r) *
          Real.sqrt (nEff / m)) := by gcongr
    linarith
  have hpart2 : 2 * (158000 * κ ^ 2 * Real.sqrt (2 / θ) * σ_hat * dCorr) ≤
      (10000000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 * T_tail := by
    have hstep1 : 158000 * κ ^ 2 * Real.sqrt (2 / θ) * σ_hat ≤
        158000 * κ ^ 2 * (2 / θ) * (3 * Real.sqrt κ₄ * M_u) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_2θ (by positivity)) hσHat_le'
        hσ_hat_nn (by positivity)
    have hstep2 := mul_le_mul hstep1 hdCorr_le (by positivity) (by positivity)
    have hsimp : 2 * (158000 * κ ^ 2 * (2 / θ) * (3 * Real.sqrt κ₄ * M_u) *
          ((3000000000000 : ℝ) * (Real.sqrt κ₄ / θ) * Real.sqrt (tail_half / N))) =
        (5688000000000000000 : ℝ) * κ ^ 2 * (κ₄ / θ ^ 2) * T_tail := by
      have hsq : Real.sqrt κ₄ * Real.sqrt κ₄ = κ₄ := Real.mul_self_sqrt (by linarith)
      calc _ = (5688000000000000000 : ℝ) * κ ^ 2 *
            ((Real.sqrt κ₄ * Real.sqrt κ₄) / θ ^ 2) * T_tail := by dsimp only [T_tail]; ring
        _ = _ := by rw [hsq]
    have hcoef : (5688000000000000000 : ℝ) * κ ^ 2 * (κ₄ / θ ^ 2) ≤
        (10000000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by
      have hkk : κ ^ 2 * (κ₄ / θ ^ 2) ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by
        have h1 : κ ^ 2 * (κ₄ / θ ^ 2) ≤ (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 :=
          (mul_le_mul hκ2_le4 hsq_ge_lin (by positivity) (by positivity)).trans_eq (mul_comm _ _)
        have h2 : (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 ≤ (C_op + 1) * ((κ₄ / θ ^ 2) ^ 2 * κ ^ 4) := by
          simpa [one_mul] using mul_le_mul_of_nonneg_right hC1_ge1 (by positivity)
        linarith
      have hnn : 0 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by positivity
      linarith
    calc 2 * (158000 * κ ^ 2 * Real.sqrt (2 / θ) * σ_hat * dCorr)
        ≤ (5688000000000000000 : ℝ) * κ ^ 2 * (κ₄ / θ ^ 2) * T_tail := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hT_tail_nn
  have hpart3 : 2 * (C_op * (2 / θ) * Real.sqrt lHat * dCorr) ≤
      (10000000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 * T_tail := by
    have hstep1 : C_op * (2 / θ) * Real.sqrt lHat ≤
        C_op * (2 / θ) * ((32 * Real.sqrt κ₄ / θ) * M_u) :=
      mul_le_mul_of_nonneg_left hsqrt_lHat (by positivity)
    have hstep2 := mul_le_mul hstep1 hdCorr_le (by positivity) (by positivity)
    have hsimp : 2 * (C_op * (2 / θ) * ((32 * Real.sqrt κ₄ / θ) * M_u) *
          ((3000000000000 : ℝ) * (Real.sqrt κ₄ / θ) * Real.sqrt (tail_half / N))) =
        (384000000000000 : ℝ) * C_op * (κ₄ / θ ^ 3) * T_tail := by
      have hsq : Real.sqrt κ₄ * Real.sqrt κ₄ = κ₄ := Real.mul_self_sqrt (by linarith)
      calc _ = (384000000000000 : ℝ) * C_op *
            ((Real.sqrt κ₄ * Real.sqrt κ₄) / θ ^ 3) * T_tail := by dsimp only [T_tail]; ring
        _ = _ := by rw [hsq]
    have hcoef : (384000000000000 : ℝ) * C_op * (κ₄ / θ ^ 3) ≤
        (10000000000000000000 : ℝ) * (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by
      have h1 : C_op * (κ₄ / θ ^ 3) ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 :=
        mul_le_mul (by linarith) hsq_ge_cube (by positivity) (by linarith)
      have h2 : (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hκ4_ge1 (by positivity)
      have hnn : 0 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by positivity
      linarith
    calc 2 * (C_op * (2 / θ) * Real.sqrt lHat * dCorr)
        ≤ (384000000000000 : ℝ) * C_op * (κ₄ / θ ^ 3) * T_tail := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hT_tail_nn
  have hC_nn : 0 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 := by positivity
  have hTt_le : T_tail ≤ T_var + T_tail := by linarith
  have hC_Tt : 0 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 * T_tail := mul_nonneg hC_nn hT_tail_nn
  have hC_Tv : 0 ≤ (C_op + 1) * (κ₄ / θ ^ 2) ^ 2 * κ ^ 4 * T_var := mul_nonneg hC_nn hT_var_nn
  linarith

private lemma main_feasibility_bound {d m : ℕ} (hd : 0 < d) (hm_pos : 0 < m)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {κ δ : ℝ} (hκ1 : 1 ≤ κ)
    (hμ2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0)
    (E : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hnm : (24576 * mainEffN δ) * (m / (24576 * mainEffN δ)) ≤ m)
    {x₁ x₂ x₃ : Fin m → EuclideanSpace ℝ (Fin d)}
    (h1_op : opNorm (projCovEstEPerp E κ x₁ (δ / 8) -
        (orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ)) ≤
      covOpNormConst κ *
        opNorm (orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ) *
        Real.sqrt ((Real.log (8 / δ) +
          effectiveRank (orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ)) / (m : ℝ)))
    (h2 : ∀ v ∈ E,
      have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
      |momVarianceEst hnm x₂ v - marginalVar μ v| ≤
        (628 * κ ^ 2) * marginalVar μ v * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)))
    (h2_tenth : ∀ v ∈ E,
      have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
      |momVarianceEst hnm x₂ v - marginalVar μ v| ≤ (1 / 10 : ℝ) * marginalVar μ v)
    (hσ_sand : ∀ v ∈ E,
      have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
      (1 / 2 : ℝ) * marginalStd μ v ≤
        ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂)) v ∧
      ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂)) v ≤
        (3 / 2 : ℝ) * marginalStd μ v)
    (h3 : ∀ v ∈ unitSphere d,
      have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
      |correlationEst E (ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂))) (mainEffN δ) x₃ v -
          ⟪E.starProjection v, (TauCeti.covMatrix μ).toEuclideanLin (Eᗮ.starProjection v)⟫| ≤
        39500 * κ ^ 2 * marginalStd μ (E.starProjection v) *
          (Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) +
            Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / (m : ℝ))))
    (hop_le_lHat : opNorm (orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ) ≤
      (2 / oracleTheta κ) * max 0 (opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i))))
    (htr_le_tHat : (orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ).trace ≤
      2 * max 0 (traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)))) :
    ∀ v ∈ unitSphere d,
      |quadForm (TauCeti.covMatrix μ) v - mainDirEst κ δ E hnm x₁ x₂ x₃ v| ≤
        mainDirWeight κ δ E hnm x₁ x₂ v := by
  intro v hv
  have : NeZero (24576 * mainEffN δ) := ⟨by have := one_le_mainEffN δ; omega⟩
  set Smat := TauCeti.covMatrix μ
  set Sperp := orthProjMatrix Eᗮ * Smat * orthProjMatrix Eᗮ
  have hS_psd : Smat.PosSemidef := TauCeti.posSemidef_covMatrix μ hμ2
  have hSperp_eq : projectedCovMatrix μ Eᗮ = Sperp := projectedCovMatrix_def μ Eᗮ
  have hSp_psd : Sperp.PosSemidef := by
    rw [← hSperp_eq]; exact projectedCovMatrix_posSemidef μ hμ2 Eᗮ
  have hmaxκ : max κ 1 = κ := max_eq_left hκ1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set θ := oracleTheta κ
  have hθ_pos : 0 < θ := oracleTheta_pos hκ_pos
  have hθ_le1 : θ ≤ 1 := (oracleTheta_lt_one hκ1).le
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  set x₁p : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ Eᗮ.starProjection (x₁ i)
  set tHat := max 0 (traceMoMEst (Real.log (4 / δ)) x₁p)
  set lHat := max 0 (opNormTrimmedProxy κ x₁p)
  set dCorr := Real.sqrt (lHat * ((mainEffN δ : ℝ) / (m : ℝ))) + Real.sqrt (tHat / (m : ℝ))
  set σHat := ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂))
  rw [quadForm_decomp hS_psd.isHermitian E v, mainDirEst_def, mainDirWeight_def]
  dsimp only
  rw [hmaxκ]
  have hP_E_mem : E.starProjection v ∈ E := E.starProjection_apply_mem v
  have hq_E : quadForm Smat (E.starProjection v) = marginalVar μ (E.starProjection v) :=
    (marginalVar_eq_quadForm_covMatrix hμ2 hmean _).symm
  have hq_Ep : quadForm Smat (Eᗮ.starProjection v) = quadForm Sperp (Eᗮ.starProjection v) := by
    have hmul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)),
        (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := fun A B w ↦ by
      simp only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]; rfl
    rw [quadForm_def, quadForm_def, hmul, hmul, orthProjMatrix_toEuclideanLin,
      orthProjMatrix_toEuclideanLin,
      Submodule.starProjection_mem_subspace_eq_self
        ⟨Eᗮ.starProjection v, Eᗮ.starProjection_apply_mem v⟩]
    have hsym : ⟪Eᗮ.starProjection v,
          Eᗮ.starProjection (Smat.toEuclideanLin (Eᗮ.starProjection v))⟫ =
        ⟪Eᗮ.starProjection (Eᗮ.starProjection v),
          Smat.toEuclideanLin (Eᗮ.starProjection v)⟫ :=
      (Eᗮ.starProjection_isSymmetric (Eᗮ.starProjection v)
        (Smat.toEuclideanLin (Eᗮ.starProjection v))).symm
    rw [hsym,
      Submodule.starProjection_mem_subspace_eq_self
        ⟨Eᗮ.starProjection v, Eᗮ.starProjection_apply_mem v⟩]
  have hdiff_split :
      quadForm Smat (E.starProjection v) + quadForm Smat (Eᗮ.starProjection v) +
        2 * ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫ -
        (momVarianceEst hnm x₂ (E.starProjection v) +
          quadForm (projCovEstEPerp E κ x₁ (δ / 8)) (Eᗮ.starProjection v) +
          2 * correlationEst E σHat (mainEffN δ) x₃ v) =
      -(momVarianceEst hnm x₂ (E.starProjection v) - marginalVar μ (E.starProjection v)) -
        (quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v)) -
        2 * (correlationEst E σHat (mainEffN δ) x₃ v -
          ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫) := by
    have hq_sub : quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v) =
        quadForm (projCovEstEPerp E κ x₁ (δ / 8)) (Eᗮ.starProjection v) -
          quadForm Sperp (Eᗮ.starProjection v) := by
      rw [quadForm_def, quadForm_def, quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]
    rw [hq_E, hq_Ep, hq_sub]; ring
  rw [hdiff_split]
  have htri :
      |-(momVarianceEst hnm x₂ (E.starProjection v) - marginalVar μ (E.starProjection v)) -
        quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v) -
        2 * (correlationEst E σHat (mainEffN δ) x₃ v -
          ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫)| ≤
      |momVarianceEst hnm x₂ (E.starProjection v) - marginalVar μ (E.starProjection v)| +
        |quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v)| +
        2 * |correlationEst E σHat (mainEffN δ) x₃ v -
          ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫| := by
    calc _ ≤ |-(momVarianceEst hnm x₂ (E.starProjection v) - marginalVar μ (E.starProjection v)) -
            quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v)| +
          |2 * (correlationEst E σHat (mainEffN δ) x₃ v -
            ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫)| := abs_sub _ _
      _ ≤ (|-(momVarianceEst hnm x₂ (E.starProjection v) - marginalVar μ (E.starProjection v))| +
            |quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v)|) +
          2 * |correlationEst E σHat (mainEffN δ) x₃ v -
            ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact add_le_add (abs_sub _ _) le_rfl
      _ = _ := by rw [abs_neg]
  have ht1 : |momVarianceEst hnm x₂ (E.starProjection v) - marginalVar μ (E.starProjection v)| ≤
      1256 * κ ^ 2 * momVarianceEst hnm x₂ (E.starProjection v) *
        Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) := by
    have hmv_le : marginalVar μ (E.starProjection v) ≤
        2 * momVarianceEst hnm x₂ (E.starProjection v) := by
      have := (abs_le.mp (h2_tenth (E.starProjection v) hP_E_mem)).1
      linarith [marginalVar_nonneg μ (E.starProjection v)]
    calc |momVarianceEst hnm x₂ (E.starProjection v) - marginalVar μ (E.starProjection v)|
        ≤ (628 * κ ^ 2) * marginalVar μ (E.starProjection v) *
            Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) := h2 _ hP_E_mem
      _ ≤ (628 * κ ^ 2) * (2 * momVarianceEst hnm x₂ (E.starProjection v)) *
            Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) := by gcongr
      _ = 1256 * κ ^ 2 * momVarianceEst hnm x₂ (E.starProjection v) *
            Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) := by ring
  have hdCorr_ge : Real.sqrt (opNorm Sperp) * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) +
        Real.sqrt (Sperp.trace / (m : ℝ)) ≤ Real.sqrt (2 / θ) * dCorr := by
    have h2θ_ge2 : (2 : ℝ) ≤ 2 / θ := by
      rw [le_div_iff₀ hθ_pos]; linarith
    have h1a : Real.sqrt (opNorm Sperp) * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) ≤
        Real.sqrt (2 / θ) * Real.sqrt (lHat * ((mainEffN δ : ℝ) / (m : ℝ))) := by
      rw [← Real.sqrt_mul (opNorm_nonneg _), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc opNorm Sperp * ((mainEffN δ : ℝ) / (m : ℝ))
          ≤ ((2 / θ) * lHat) * ((mainEffN δ : ℝ) / (m : ℝ)) := by gcongr
        _ = (2 / θ) * (lHat * ((mainEffN δ : ℝ) / (m : ℝ))) := by ring
    have h1b : Real.sqrt (Sperp.trace / (m : ℝ)) ≤
        Real.sqrt (2 / θ) * Real.sqrt (tHat / (m : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      calc Sperp.trace / (m : ℝ) ≤ (2 * tHat) / (m : ℝ) := by gcongr
        _ ≤ ((2 / θ) * tHat) / (m : ℝ) := by gcongr
        _ = (2 / θ) * (tHat / (m : ℝ)) := by ring
    dsimp only [dCorr]; linarith
  have ht2 : |quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v)| ≤
      covOpNormConst κ * (2 / θ) * Real.sqrt lHat * dCorr := by
    have hnorm_v : ‖Eᗮ.starProjection v‖ ≤ 1 :=
      (Eᗮ.norm_starProjection_apply_le v).trans (mem_unitSphere_iff.mp hv).le
    have hq_op : |quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v)| ≤
        opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) := by
      rw [quadForm_def]
      have h := abs_inner_toEuclideanLin_le_opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp)
        (Eᗮ.starProjection v) (Eᗮ.starProjection v)
      calc |⟪Eᗮ.starProjection v, _⟫|
          ≤ opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) *
              ‖Eᗮ.starProjection v‖ * ‖Eᗮ.starProjection v‖ := h
        _ ≤ opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hnorm_v (opNorm_nonneg _)) hnorm_v
              (norm_nonneg _) (mul_nonneg (opNorm_nonneg _) zero_le_one)
        _ = opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) := by ring
    have hrate : opNorm Sperp * Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ)) ≤
        (2 / θ) * Real.sqrt lHat * dCorr := by
      rcases eq_or_lt_of_le (opNorm_nonneg Sperp) with hop0 | hop_p
      · rw [← hop0, zero_mul]; positivity
      · have heff := opNorm_mul_effectiveRank_eq_trace hd hSp_psd hop_p
        have hlog8_le_eff : Real.log (8 / δ) ≤ (mainEffN δ : ℝ) := by
          rw [mainEffN_def]; push_cast
          have hc : Real.log (8 / δ) ≤ max (1 : ℝ) (Nat.ceil (Real.log (8 / δ)) : ℝ) :=
            (Nat.le_ceil _).trans (le_max_right _ _)
          have : (0 : ℝ) ≤ max (1 : ℝ) (Nat.ceil (Real.log (8 / δ)) : ℝ) := by positivity
          linarith
        have hsq_eq : opNorm Sperp *
              Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ)) ≤
            Real.sqrt (opNorm Sperp) *
              (Real.sqrt (opNorm Sperp) * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) +
                Real.sqrt (Sperp.trace / (m : ℝ))) := by
          have h1' : opNorm Sperp *
                Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ)) =
              Real.sqrt (opNorm Sperp) *
                Real.sqrt (opNorm Sperp * (Real.log (8 / δ) / (m : ℝ)) +
                  Sperp.trace / (m : ℝ)) := by
            rw [← Real.sqrt_mul hop_p.le,
              show opNorm Sperp * (opNorm Sperp * (Real.log (8 / δ) / (m : ℝ)) +
                  Sperp.trace / (m : ℝ)) =
                opNorm Sperp ^ 2 * ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ)) by
                field_simp [hm_rpos.ne']; rw [← heff]; ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hop_p.le]
          rw [h1']
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          refine (Real.sqrt_le_sqrt (add_le_add
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog8_le_eff hm_rpos.le)
              hop_p.le) le_rfl)).trans ?_
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have hSp_tr_nn : 0 ≤ Sperp.trace := by
            rw [← hSperp_eq]; exact projectedCovMatrix_trace_nonneg μ hμ2 Eᗮ
          rw [add_sq, mul_pow, Real.sq_sqrt hop_p.le, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (div_nonneg hSp_tr_nn hm_rpos.le)]
          linarith [show 0 ≤ 2 * (Real.sqrt (opNorm Sperp) *
            Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ))) * Real.sqrt (Sperp.trace / (m : ℝ)) by
            positivity]
        have hsqrt_op : Real.sqrt (opNorm Sperp) ≤ Real.sqrt (2 / θ) * Real.sqrt lHat := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hop_le_lHat
        calc opNorm Sperp * Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ))
            ≤ Real.sqrt (opNorm Sperp) *
                (Real.sqrt (opNorm Sperp) * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) +
                  Real.sqrt (Sperp.trace / (m : ℝ))) := hsq_eq
          _ ≤ (Real.sqrt (2 / θ) * Real.sqrt lHat) * (Real.sqrt (2 / θ) * dCorr) :=
              mul_le_mul hsqrt_op hdCorr_ge (by positivity) (by positivity)
          _ = (Real.sqrt (2 / θ) ^ 2) * Real.sqrt lHat * dCorr := by ring
          _ = (2 / θ) * Real.sqrt lHat * dCorr := by rw [Real.sq_sqrt (by positivity)]
    calc |quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v)|
        ≤ opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) := hq_op
      _ ≤ covOpNormConst κ * opNorm Sperp *
            Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ)) := h1_op
      _ = covOpNormConst κ * (opNorm Sperp *
            Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / (m : ℝ))) := by ring
      _ ≤ covOpNormConst κ * ((2 / θ) * Real.sqrt lHat * dCorr) :=
          mul_le_mul_of_nonneg_left hrate (covOpNormConst_pos κ).le
      _ = covOpNormConst κ * (2 / θ) * Real.sqrt lHat * dCorr := by ring
  have ht3 : 2 * |correlationEst E σHat (mainEffN δ) x₃ v -
        ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫| ≤
      158000 * κ ^ 2 * Real.sqrt (2 / θ) * σHat (E.starProjection v) * dCorr := by
    have hσ_le : marginalStd μ (E.starProjection v) ≤ 2 * σHat (E.starProjection v) := by
      linarith [(hσ_sand (E.starProjection v) hP_E_mem).1]
    have hσHat_v_nn : 0 ≤ σHat (E.starProjection v) := by
      dsimp only [σHat]; rw [ratQuadStd_def]; exact Real.sqrt_nonneg _
    have h3v := h3 v hv
    rw [hSperp_eq] at h3v
    calc 2 * |correlationEst E σHat (mainEffN δ) x₃ v -
            ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫|
        ≤ 2 * (39500 * κ ^ 2 * marginalStd μ (E.starProjection v) *
            (Real.sqrt (opNorm Sperp) * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) +
              Real.sqrt (Sperp.trace / (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left h3v (by norm_num)
      _ ≤ 2 * (39500 * κ ^ 2 * (2 * σHat (E.starProjection v)) *
            (Real.sqrt (2 / θ) * dCorr)) := by
          have h1' : 0 ≤ 39500 * κ ^ 2 := by positivity
          have h2' : 39500 * κ ^ 2 * marginalStd μ (E.starProjection v) ≤
              39500 * κ ^ 2 * (2 * σHat (E.starProjection v)) :=
            mul_le_mul_of_nonneg_left hσ_le h1'
          have h3' : 0 ≤ 39500 * κ ^ 2 * (2 * σHat (E.starProjection v)) :=
            mul_nonneg h1' (mul_nonneg (by norm_num) hσHat_v_nn)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul h2' hdCorr_ge (by positivity) h3') (by norm_num)
      _ = 158000 * κ ^ 2 * Real.sqrt (2 / θ) * σHat (E.starProjection v) * dCorr := by ring
  calc |-(momVarianceEst hnm x₂ (E.starProjection v) - marginalVar μ (E.starProjection v)) -
          quadForm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) (Eᗮ.starProjection v) -
          2 * (correlationEst E σHat (mainEffN δ) x₃ v -
            ⟪E.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫)|
      ≤ _ := htri
    _ ≤ 1256 * κ ^ 2 * momVarianceEst hnm x₂ (E.starProjection v) *
          Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) +
        (158000 * κ ^ 2 * Real.sqrt (2 / θ) * σHat (E.starProjection v) +
          covOpNormConst κ * (2 / θ) * Real.sqrt lHat) * dCorr := by linarith

lemma main_deterministic_bound {d N : ℕ} (hd : 0 < d)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {κ δ : ℝ}
    (hL4 : SatisfiesL4L2Equiv μ κ) (hpos : (TauCeti.covMatrix μ).PosDef)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ Real.exp (-1))
    (hr_lt : mainSubspaceDim δ < d)
    (hN_ge : mainSampleConst κ *
      max (tailEigenSum (TauCeti.covMatrix μ) (mainSubspaceDim δ) /
            orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ))
          (Real.log (1 / δ)) ≤ (N : ℝ))
    {x₀ x₁ x₂ x₃ : Fin (N / 4) → EuclideanSpace ℝ (Fin d)}
    (h0 : ∀ u ∈ subspaceUnitSphere (subspaceEstimator (oracleTheta κ) (mainSubspaceDim δ) x₀)ᗮ,
      marginalVar μ u ≤ subspaceKappa4 κ *
        orderedEigenvalue (TauCeti.covMatrix μ) (mainSubspaceDim δ))
    (h1 : let E := subspaceEstimator (oracleTheta κ) (mainSubspaceDim δ) x₀
          let Sperp := orthProjMatrix Eᗮ * TauCeti.covMatrix μ * orthProjMatrix Eᗮ
          opNorm (projCovEstEPerp E κ x₁ (δ / 8) - Sperp) ≤
            covOpNormConst κ * opNorm Sperp *
              Real.sqrt ((Real.log (8 / δ) + effectiveRank Sperp) / ((N / 4 : ℕ) : ℝ)) ∧
          Sperp.trace / 2 ≤ traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)) ∧
          traceMoMEst (Real.log (4 / δ)) (fun i ↦ Eᗮ.starProjection (x₁ i)) ≤ 2 * Sperp.trace ∧
          (oracleTheta κ / 2) * opNorm Sperp ≤
            opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i)) ∧
          opNormTrimmedProxy κ (fun i ↦ Eᗮ.starProjection (x₁ i)) ≤
            (16 / oracleTheta κ ^ 2) *
              max (opNorm Sperp) (32 * Sperp.trace / ((N / 4 : ℕ) : ℝ)))
    (h2 : let E := subspaceEstimator (oracleTheta κ) (mainSubspaceDim δ) x₀
          let nb := 24576 * mainEffN δ
          have : NeZero nb := ⟨by have := one_le_mainEffN δ; omega⟩
          ∀ u ∈ E,
            |momVarianceEst (Nat.mul_div_le (N / 4) nb) x₂ u - marginalVar μ u| ≤
              (628 * κ ^ 2) * marginalVar μ u *
                Real.sqrt ((mainEffN δ : ℝ) / ((N / 4 : ℕ) : ℝ)))
    (h3 : let E := subspaceEstimator (oracleTheta κ) (mainSubspaceDim δ) x₀
          let nb := 24576 * mainEffN δ
          have : NeZero nb := ⟨by have := one_le_mainEffN δ; omega⟩
          let σHat := ratQuadStd (ratMatrixEnum d (proxyIdx (Nat.mul_div_le (N / 4) nb) E x₂))
          ∀ u ∈ unitSphere d,
            |correlationEst E σHat (mainEffN δ) x₃ u -
                ⟪E.starProjection u, (TauCeti.covMatrix μ).toEuclideanLin (Eᗮ.starProjection u)⟫| ≤
              39500 * κ ^ 2 * marginalStd μ (E.starProjection u) *
                (Real.sqrt (opNorm (projectedCovMatrix μ Eᗮ)) *
                    Real.sqrt ((mainEffN δ : ℝ) / ((N / 4 : ℕ) : ℝ)) +
                  Real.sqrt ((projectedCovMatrix μ Eᗮ).trace / ((N / 4 : ℕ) : ℝ)))) :
    let m := N / 4
    let r := mainSubspaceDim δ
    let nb := 24576 * mainEffN δ
    let E := subspaceEstimator (oracleTheta κ) r x₀
    let hnm : nb * (m / nb) ≤ m := Nat.mul_div_le m nb
    ∀ u ∈ unitSphere d,
      |quadForm (weightedPsdProject (mainDirEst κ δ E hnm x₁ x₂ x₃)
          (mainDirWeight κ δ E hnm x₁ x₂) - TauCeti.covMatrix μ) u| ≤
        mainUpperConst κ *
          (marginalVar μ u * Real.sqrt (Real.log (1 / δ) / (N : ℝ)) +
            max (marginalStd μ u) (Real.sqrt (orderedEigenvalue (TauCeti.covMatrix μ) r)) *
              Real.sqrt (tailEigenSum (TauCeti.covMatrix μ) ((r + 1) / 2) / (N : ℝ))) := by
  intro m r nb E hnm u hu
  have : IsProbabilityMeasure μ := hL4.1
  have : NeZero nb := ⟨by have := one_le_mainEffN δ; omega⟩
  set Smat := TauCeti.covMatrix μ
  have hS_psd : Smat.PosSemidef := hpos.posSemidef
  have hμ2 := hL4.memLp_two
  have hmean := hL4.2.2.1
  have hκ1 : 1 ≤ κ := by
    have hv_ne : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ≠ 0 := by
      intro h; have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp ⟨0, hd⟩) h
      simp at hc
    have hvp : 0 < marginalVar μ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) := by
      rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean]
      exact quadForm_pos_of_posDef hpos hv_ne
    exact one_le_of_satisfiesL4L2Equiv hL4 hvp
  have hmaxκ : max κ 1 = κ := max_eq_left hκ1
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  set θ := oracleTheta κ
  have hθ_pos : 0 < θ := oracleTheta_pos hκ_pos
  have hθ_le1 : θ ≤ 1 := (oracleTheta_lt_one hκ1).le
  set κ₄ := subspaceKappa4 κ
  have hκ₄_ge1 : 1 ≤ κ₄ := one_le_subspaceKappa4 hκ1
  obtain ⟨hlog1, hlog8, hEff_le, _, _, hlog_le_r, hEff_le_r⟩ :=
    log_bounds_of_le_exp_neg_one hδ0 hδ1
  have hB_ge8 : 8 ≤ mainSampleConst κ *
      max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) := by
    rw [mainSampleConst_def, hmaxκ]
    have h1 : 1 ≤ κ ^ 8 := one_le_pow₀ hκ1
    have h2 : 1 ≤ max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) :=
      hlog1.trans (le_max_right _ _)
    have hprod : 1 ≤ κ ^ 8 *
        max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ)) := by
      simpa [one_mul] using mul_le_mul h1 h2 zero_le_one (by positivity)
    calc (8 : ℝ) ≤ 4 * (1000000000000000000000 : ℝ) * 1 := by norm_num
      _ ≤ 4 * (1000000000000000000000 : ℝ) *
          (κ ^ 8 * max (tailEigenSum Smat r / orderedEigenvalue Smat r) (Real.log (1 / δ))) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = _ := by ring
  obtain ⟨hm_pos, hm_ge_B, hm_le_N4, hm_ge_N8⟩ := block_size_bounds hB_ge8 hN_ge
  have hm_rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hN_rpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) (hB_ge8.trans hN_ge)
  have hr1 : 1 ≤ r := one_le_mainSubspaceDim δ
  have hrd : r ≤ d := hr_lt.le
  set lam_r := orderedEigenvalue Smat r
  have hlam_r_pos : 0 < lam_r := by
    have hHerm := hS_psd.isHermitian
    let j : Fin (Fintype.card (Fin d)) := ⟨r - 1, by simp [Fintype.card_fin]; omega⟩
    let i : Fin d := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))) j
    have heq : lam_r = hHerm.eigenvalues i := by
      simp only [lam_r, orderedEigenvalue_of_mem hHerm hr1 hrd, i, j,
        Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply]
    rw [heq]; exact hpos.eigenvalues_pos i
  set tail_half := tailEigenSum Smat ((r + 1) / 2)
  have htail_nn : 0 ≤ tail_half := tailEigenSum_nonneg hS_psd _
  set Sperp := orthProjMatrix Eᗮ * Smat * orthProjMatrix Eᗮ
  have hSperp_eq : projectedCovMatrix μ Eᗮ = Sperp := projectedCovMatrix_def μ Eᗮ
  have hSp_psd : Sperp.PosSemidef := by
    rw [← hSperp_eq]; exact projectedCovMatrix_posSemidef μ hμ2 Eᗮ
  have hSp_tr_nn : 0 ≤ Sperp.trace := by
    rw [← hSperp_eq]; exact projectedCovMatrix_trace_nonneg μ hμ2 Eᗮ
  have hop_perp_le : opNorm Sperp ≤ κ₄ * lam_r := by
    refine opNorm_le_of_forall_quadForm hSp_psd.isHermitian (by positivity) fun v hv ↦ ?_
    rw [abs_of_nonneg (quadForm_nonneg_of_posSemidef hSp_psd v)]
    have hq_eq : quadForm Sperp v = marginalVar μ (Eᗮ.starProjection v) := by
      have hmul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)),
          (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := fun A B w ↦ by
        simp only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]; rfl
      rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean, quadForm_def, quadForm_def,
        hmul, hmul, orthProjMatrix_toEuclideanLin, orthProjMatrix_toEuclideanLin]
      have hsym : ⟪v, Eᗮ.starProjection (Smat.toEuclideanLin (Eᗮ.starProjection v))⟫ =
          ⟪Eᗮ.starProjection v, Smat.toEuclideanLin (Eᗮ.starProjection v)⟫ :=
        (Eᗮ.starProjection_isSymmetric v (Smat.toEuclideanLin (Eᗮ.starProjection v))).symm
      exact hsym
    rw [hq_eq]
    set w := Eᗮ.starProjection v
    by_cases hw : w = 0
    · rw [hw, marginalVar_def]
      simp only [inner_zero_right, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      positivity
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_le1 : ‖w‖ ≤ 1 := (Eᗮ.norm_starProjection_apply_le v).trans (mem_unitSphere_iff.mp hv).le
    set w' := ‖w‖⁻¹ • w
    have hw'_sph : w' ∈ subspaceUnitSphere Eᗮ := mem_subspaceUnitSphere_iff.mpr
      ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne'],
       Eᗮ.smul_mem _ (Eᗮ.starProjection_apply_mem v)⟩
    have hmv : marginalVar μ w = ‖w‖ ^ 2 * marginalVar μ w' := by
      conv_lhs => rw [show w = ‖w‖ • w' by simp [w', smul_smul, mul_inv_cancel₀ hwn.ne']]
      simp only [marginalVar_def, inner_smul_right, mul_pow, integral_const_mul]
    rw [hmv]
    have hwn_sq : ‖w‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg w) hw_le1 2
    calc ‖w‖ ^ 2 * marginalVar μ w' ≤ 1 * (κ₄ * lam_r) :=
          mul_le_mul hwn_sq (h0 w' hw'_sph) (marginalVar_nonneg _ _) zero_le_one
      _ = κ₄ * lam_r := one_mul _
  have hr_lam : (r : ℝ) * lam_r ≤ 2 * tail_half :=
    mul_orderedEigenvalue_le_two_mul_tailEigenSum hS_psd hr1 hrd
  have htr_perp_le_tail : Sperp.trace ≤ 3 * κ₄ * tail_half := by
    have h1 : Sperp.trace ≤ (r : ℝ) * opNorm Sperp + tailEigenSum Smat (r + 1) :=
      trace_proj_cov_le hS_psd E r
    have h2 : (r : ℝ) * opNorm Sperp ≤ 2 * κ₄ * tail_half := by
      calc (r : ℝ) * opNorm Sperp ≤ (r : ℝ) * (κ₄ * lam_r) :=
            mul_le_mul_of_nonneg_left hop_perp_le (Nat.cast_nonneg r)
        _ = κ₄ * ((r : ℝ) * lam_r) := by ring
        _ ≤ κ₄ * (2 * tail_half) := mul_le_mul_of_nonneg_left hr_lam (by linarith only [hκ₄_ge1])
        _ = 2 * κ₄ * tail_half := by ring
    have h3 : tailEigenSum Smat (r + 1) ≤ κ₄ * tail_half :=
      (tailEigenSum_antitone hS_psd (j := (r + 1) / 2) (k := r + 1) (by omega)).trans
        (by simpa [one_mul] using mul_le_mul_of_nonneg_right hκ₄_ge1 htail_nn)
    linarith only [h1, h2, h3]
  have hm_ge_tail_ratio : tailEigenSum Smat r / lam_r ≤ (m : ℝ) := by
    have h1 : 1 * max (tailEigenSum Smat r / lam_r) (Real.log (1 / δ)) ≤
        (mainSampleConst κ / 8) * max (tailEigenSum Smat r / lam_r) (Real.log (1 / δ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (le_trans (zero_le_one.trans hlog1) (le_max_right _ _))
      rw [mainSampleConst_def, hmaxκ]
      have hκ8 : (1 : ℝ) ≤ κ ^ 8 := one_le_pow₀ hκ1
      have hmul : (1 : ℝ) ≤ 500000000000000000000 * κ ^ 8 := by linarith only [hκ8]
      exact hmul.trans_eq (by ring)
    have h2 : (mainSampleConst κ / 8) * max (tailEigenSum Smat r / lam_r) (Real.log (1 / δ)) ≤
        (m : ℝ) := by simpa [div_mul_eq_mul_div] using hm_ge_B
    exact (le_max_left _ _).trans ((one_mul _).symm.trans_le (h1.trans h2))
  have hm_ge_log : (100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ) ≤ (m : ℝ) := by
    have h1 : (100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ) ≤
        (mainSampleConst κ / 8) * Real.log (1 / δ) := by
      rw [mainSampleConst_def, hmaxκ]
      have hnn : (0 : ℝ) ≤ κ ^ 8 * Real.log (1 / δ) := by positivity
      calc (100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ)
          = (100000000000000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ)) := by ring
        _ ≤ (500000000000000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) hnn
        _ = _ := by ring
    have h2 : (mainSampleConst κ / 8) * Real.log (1 / δ) ≤
        (mainSampleConst κ / 8) * max (tailEigenSum Smat r / lam_r) (Real.log (1 / δ)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _)
        (div_nonneg (mainSampleConst_pos κ).le (by norm_num))
    exact (h1.trans h2).trans (by simpa [div_mul_eq_mul_div] using hm_ge_B)
  have htr_perp_div_m : Sperp.trace / (m : ℝ) ≤ 2 * κ₄ * lam_r := by
    have h1 : Sperp.trace ≤ (r : ℝ) * opNorm Sperp + tailEigenSum Smat (r + 1) :=
      trace_proj_cov_le hS_psd E r
    have hr_le_m : (r : ℝ) ≤ (m : ℝ) := by
      have hr_le_log : (r : ℝ) ≤ Real.log (1 / δ) := by
        dsimp only [r]
        rw [mainSubspaceDim_def]
        rcases le_total 1 (Nat.floor (mainKappaE * Real.log (1 / δ))) with hle | hge
        · rw [max_eq_right hle]
          refine (Nat.floor_le (by rw [mainKappaE_def]; positivity)).trans ?_
          rw [mainKappaE_def]
          exact (mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 4000000000 ≤ 1)
            (zero_le_one.trans hlog1)).trans_eq (one_mul _)
        · rw [max_eq_left hge]; push_cast; exact hlog1
      have hκ8 : (1 : ℝ) ≤ κ ^ 8 := one_le_pow₀ hκ1
      have hlog_le_m : Real.log (1 / δ) ≤ (m : ℝ) :=
        calc Real.log (1 / δ) = 1 * 1 * Real.log (1 / δ) := by ring
          _ ≤ (100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ) := by gcongr; norm_num
          _ ≤ (m : ℝ) := hm_ge_log
      exact hr_le_log.trans hlog_le_m
    have htail_r1_le : tailEigenSum Smat (r + 1) ≤ (m : ℝ) * lam_r := by
      have h1' := tailEigenSum_antitone hS_psd (j := r) (k := r + 1) (by omega)
      have h2' := (div_le_iff₀ hlam_r_pos).mp hm_ge_tail_ratio
      linarith only [h1', h2']
    have hnum : Sperp.trace ≤ (2 * κ₄ * lam_r) * (m : ℝ) := by
      have hrm : (r : ℝ) * opNorm Sperp ≤ (m : ℝ) * (κ₄ * lam_r) :=
        mul_le_mul hr_le_m hop_perp_le (opNorm_nonneg _) hm_rpos.le
      have hml : (m : ℝ) * lam_r ≤ (m : ℝ) * (κ₄ * lam_r) :=
        mul_le_mul_of_nonneg_left
          (by simpa [one_mul] using mul_le_mul_of_nonneg_right hκ₄_ge1 hlam_r_pos.le) hm_rpos.le
      linarith only [h1, htail_r1_le, hrm, hml]
    exact (div_le_iff₀ hm_rpos).mpr hnum
  have hrel_le_tenth : 628 * κ ^ 2 * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) ≤ 1 / 10 := by
    have hsq : (628 * κ ^ 2 * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ))) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ hm_rpos]
      have hκ4 : κ ^ 4 ≤ κ ^ 8 := pow_le_pow_right₀ hκ1 (by norm_num)
      have h1 : (628 : ℝ) ^ 2 * (κ ^ 2) ^ 2 * (mainEffN δ : ℝ) ≤
          (1 / 100 : ℝ) * ((100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ)) := by
        calc (628 : ℝ) ^ 2 * (κ ^ 2) ^ 2 * (mainEffN δ : ℝ)
            ≤ (628 : ℝ) ^ 2 * κ ^ 8 * (20000000000 * Real.log (1 / δ)) := by
              have h2 : (κ ^ 2) ^ 2 ≤ κ ^ 8 := by
                linarith only [hκ4, show (κ ^ 2) ^ 2 = κ ^ 4 by ring]
              exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) hEff_le
                (Nat.cast_nonneg _) (by positivity)
          _ = (7887680000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ)) := by ring
          _ ≤ (1000000000000000000 : ℝ) * (κ ^ 8 * Real.log (1 / δ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (1 / 100 : ℝ) * ((100000000000000000000 : ℝ) * κ ^ 8 * Real.log (1 / δ)) := by ring
      have h3 : (1 / 10 : ℝ) ^ 2 * (m : ℝ) = (1 / 100 : ℝ) * (m : ℝ) := by ring
      exact h1.trans ((mul_le_mul_of_nonneg_left hm_ge_log (by norm_num)).trans_eq h3.symm)
    exact le_of_sq_le_sq hsq (by norm_num)
  have h2_tenth : ∀ v ∈ E,
      |momVarianceEst hnm x₂ v - marginalVar μ v| ≤ (1 / 10 : ℝ) * marginalVar μ v := fun v hv ↦ by
    have h := h2 v hv
    have h1 : (628 * κ ^ 2) * marginalVar μ v * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ)) =
        (628 * κ ^ 2 * Real.sqrt ((mainEffN δ : ℝ) / (m : ℝ))) * marginalVar μ v := by ring
    rw [h1] at h
    exact h.trans (mul_le_mul_of_nonneg_right hrel_le_tenth (marginalVar_nonneg _ _))
  have hσ_sand := ratQuadStd_sandwich_of_good hnm hμ2 hmean hpos E h2_tenth
  set x₁p : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ Eᗮ.starProjection (x₁ i)
  set tHat := max 0 (traceMoMEst (Real.log (4 / δ)) x₁p)
  set lHat := max 0 (opNormTrimmedProxy κ x₁p)
  set dCorr := Real.sqrt (lHat * ((mainEffN δ : ℝ) / (m : ℝ))) + Real.sqrt (tHat / (m : ℝ))
  set σHat := ratQuadStd (ratMatrixEnum d (proxyIdx hnm E x₂))
  have htHat_lo : Sperp.trace / 2 ≤ tHat := h1.2.1.trans (le_max_right _ _)
  have htHat_hi : tHat ≤ 2 * Sperp.trace := max_le (by linarith only [hSp_tr_nn]) h1.2.2.1
  have hlHat_lo : (θ / 2) * opNorm Sperp ≤ lHat := h1.2.2.2.1.trans (le_max_right _ _)
  have hlHat_hi : lHat ≤ (1024 * κ₄ / θ ^ 2) * lam_r := by
    have hmax_le : max (opNorm Sperp) (32 * Sperp.trace / (m : ℝ)) ≤ 64 * κ₄ * lam_r :=
      max_le (by linarith only [hop_perp_le, show 0 ≤ κ₄ * lam_r by positivity])
        (by
          rw [mul_div_assoc]
          exact (mul_le_mul_of_nonneg_left htr_perp_div_m (by norm_num)).trans_eq (by ring))
    refine max_le (by positivity) (h1.2.2.2.2.trans ?_)
    calc (16 / θ ^ 2) * max (opNorm Sperp) (32 * Sperp.trace / (m : ℝ))
        ≤ (16 / θ ^ 2) * (64 * κ₄ * lam_r) :=
          mul_le_mul_of_nonneg_left hmax_le (by positivity)
      _ = (1024 * κ₄ / θ ^ 2) * lam_r := by ring
  have hop_le_lHat : opNorm Sperp ≤ (2 / θ) * lHat := by
    have h1' := mul_le_mul_of_nonneg_left hlHat_lo (show 0 ≤ 2 / θ by positivity)
    have h2' : (2 / θ) * ((θ / 2) * opNorm Sperp) = opNorm Sperp := by
      field_simp [hθ_pos.ne']
    exact h2'.symm.trans_le h1'
  have htr_le_tHat : Sperp.trace ≤ 2 * tHat :=
    ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp htHat_lo).trans_eq (mul_comm _ _)
  have hfeas : ∀ v ∈ unitSphere d,
      |quadForm Smat v - mainDirEst κ δ E hnm x₁ x₂ x₃ v| ≤
        mainDirWeight κ δ E hnm x₁ x₂ v :=
    main_feasibility_bound hd hm_pos hκ1 hμ2 hmean E hnm h1.1 h2 h2_tenth hσ_sand h3
      hop_le_lHat htr_le_tHat
  have hproj_bd := abs_quadForm_weightedPsdProject_sub_le hS_psd hfeas hu
  -- Now bound `2 * mainDirWeight` by `mainUpperConst κ * (...)`.
  refine hproj_bd.trans ?_
  rw [mainDirWeight_def, mainUpperConst_def]
  dsimp only
  rw [hmaxκ]
  have hPE_mem : E.starProjection u ∈ E := E.starProjection_apply_mem u
  have hσ_Ep_le : marginalStd μ (Eᗮ.starProjection u) ≤ Real.sqrt (κ₄ * lam_r) := by
    rw [marginalStd_def]
    refine Real.sqrt_le_sqrt ?_
    rw [marginalVar_eq_quadForm_covMatrix hμ2 hmean]
    have hq_eq : quadForm Smat (Eᗮ.starProjection u) = quadForm Sperp (Eᗮ.starProjection u) := by
      have hmul : ∀ (A B : Matrix (Fin d) (Fin d) ℝ) (w : EuclideanSpace ℝ (Fin d)),
          (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := fun A B w ↦ by
        simp only [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, map_mul]; rfl
      rw [quadForm_def, quadForm_def, hmul, hmul, orthProjMatrix_toEuclideanLin,
        orthProjMatrix_toEuclideanLin,
        Submodule.starProjection_mem_subspace_eq_self
          ⟨Eᗮ.starProjection u, Eᗮ.starProjection_apply_mem u⟩]
      have hsym : ⟪Eᗮ.starProjection u,
            Eᗮ.starProjection (Smat.toEuclideanLin (Eᗮ.starProjection u))⟫ =
          ⟪Eᗮ.starProjection (Eᗮ.starProjection u),
            Smat.toEuclideanLin (Eᗮ.starProjection u)⟫ :=
        (Eᗮ.starProjection_isSymmetric (Eᗮ.starProjection u)
          (Smat.toEuclideanLin (Eᗮ.starProjection u))).symm
      rw [hsym,
        Submodule.starProjection_mem_subspace_eq_self
          ⟨Eᗮ.starProjection u, Eᗮ.starProjection_apply_mem u⟩]
    rw [hq_eq, quadForm_def]
    have h1' := abs_inner_toEuclideanLin_le_opNorm Sperp (Eᗮ.starProjection u) (Eᗮ.starProjection u)
    have hnorm : ‖Eᗮ.starProjection u‖ ≤ 1 :=
      (Eᗮ.norm_starProjection_apply_le u).trans (mem_unitSphere_iff.mp hu).le
    calc ⟪Eᗮ.starProjection u, Sperp.toEuclideanLin (Eᗮ.starProjection u)⟫
        ≤ |⟪Eᗮ.starProjection u, Sperp.toEuclideanLin (Eᗮ.starProjection u)⟫| := le_abs_self _
      _ ≤ opNorm Sperp * ‖Eᗮ.starProjection u‖ * ‖Eᗮ.starProjection u‖ := h1'
      _ ≤ opNorm Sperp * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnorm (opNorm_nonneg _)) hnorm (norm_nonneg _)
            (mul_nonneg (opNorm_nonneg _) zero_le_one)
      _ = opNorm Sperp := by ring
      _ ≤ κ₄ * lam_r := hop_perp_le
  have hσ_PE_le : marginalStd μ (E.starProjection u) ≤
      marginalStd μ u + Real.sqrt (κ₄ * lam_r) := by
    have hsub : E.starProjection u = u + -(Eᗮ.starProjection u) := by
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := E) u
      exact eq_sub_of_add_eq h
    have hneg : marginalStd μ (-(Eᗮ.starProjection u)) = marginalStd μ (Eᗮ.starProjection u) := by
      simp only [marginalStd_def, marginalVar_def, inner_neg_right, neg_sq]
    have htri := marginalStd_add_le hμ2 hmean u (-(Eᗮ.starProjection u))
    rw [← hsub, hneg] at htri
    linarith only [htri, hσ_Ep_le]
  have hmom_le : momVarianceEst hnm x₂ (E.starProjection u) ≤
      (11 / 10 : ℝ) * marginalStd μ (E.starProjection u) ^ 2 := by
    have h1 := (abs_le.mp (h2_tenth (E.starProjection u) hPE_mem)).2
    rw [marginalStd_sq]
    exact (sub_le_iff_le_add.mp h1).trans_eq (by ring)
  have hσ_hat_nn : 0 ≤ σHat (E.starProjection u) := by
    dsimp only [σHat]; rw [ratQuadStd_def]; exact Real.sqrt_nonneg _
  have hσ_hat_le : σHat (E.starProjection u) ≤ (3 / 2 : ℝ) * marginalStd μ (E.starProjection u) :=
    (hσ_sand (E.starProjection u) hPE_mem).2
  have htHat_le : tHat ≤ 6 * κ₄ * tail_half := by linarith only [htHat_hi, htr_perp_le_tail]
  have hres := main_weight_upper_bound
    hκ1 hθ_pos hθ_le1 hκ₄_ge1 (covOpNormConst_pos κ)
    hm_rpos hN_rpos hm_ge_N8
    hlog1 (Nat.cast_nonneg (mainEffN δ)) hEff_le hEff_le_r
    hlam_r_pos htail_nn hr_lam
    (marginalStd_nonneg μ (E.starProjection u)) hσ_PE_le
    hσ_hat_nn hσ_hat_le hmom_le
    hlHat_hi htHat_le
  simpa only [marginalStd_sq] using hres

end Papers.arxiv_2402_08288
