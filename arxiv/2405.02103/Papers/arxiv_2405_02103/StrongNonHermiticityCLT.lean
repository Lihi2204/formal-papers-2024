module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark J. Crumpton, Tim R. Würfel, "Spectral
   density of complex eigenvalues and associated mean eigenvector self-overlaps at the edge of
   elliptic Ginibre ensembles", arXiv:2405.02103 (v2), https://arxiv.org/abs/2405.02103.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2405_02103.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import Papers.arxiv_2405_02103.ComplexMehler

/-!
# Strong Non-Hermiticity (SNH) Central Limit Theorem and Chernoff Tail Bound

This module proves the probabilistic core underlying the Strong Non-Hermiticity (SNH) edge scaling
limits of Crumpton & Würfel (`arXiv:2405.02103v2`) for fixed ellipticity parameter `τ ∈ [0, 1)`:

- `tendsto_pi_mul_one_sub_sq_mul_rhoEGinUE_snh`: the master SNH CLT giving the limiting value of
  `π (1 - τ²) ρ_{m N}^{(eGinUE,c)}(z_N)` whenever `(N - m N) / √N → u`, proved via Lévy's
  continuity theorem applied to the exact complex Mehler characteristic function and Portmanteau
  convergence to `gaussianReal (2 η / √(1 - τ²)) 1`;
- `exists_snh_chernoff_tail_bound`: a uniform exponential lower-tail Chernoff bound
  `π (1 - τ²) ρ_m^{(eGinUE,c)}(z_N) ≤ C exp(-(N - m) / √N)` for dominated convergence in the
  overlap edge limits.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_02103

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators NNReal ENNReal

/-! ### Section 1: Second-Order Rational-Exponential Bound and Edge Coordinate Algebra -/

/-- Exact second-order bound for `exp ξ / (1 + c exp ξ) - (1 + c)⁻¹` when `|c| < 1`,
`‖ξ‖ ≤ 1`, and `‖exp ξ‖ ≤ 1`. Serves both imaginary `ξ = i u` (CLT) and real `ξ = -r`
(Chernoff bound). -/
private lemma norm_exp_div_one_add_sub_quadratic_le {c : ℝ} (hc : |c| < 1) {ξ : ℂ}
    (hξ : ‖ξ‖ ≤ 1) (hexp : ‖Complex.exp ξ‖ ≤ 1) :
    ‖Complex.exp ξ / (1 + (c : ℂ) * Complex.exp ξ) - ((1 + c : ℝ) : ℂ)⁻¹ -
        ξ / ((1 + c : ℝ) : ℂ) ^ 2 -
        (((1 - c) / (2 * (1 + c) ^ 3) : ℝ) : ℂ) * ξ ^ 2‖ ≤
      (1 / (1 + c) ^ 2 + 3 * |c| / (1 + c) ^ 3 +
        8 * c ^ 2 / ((1 + c) ^ 3 * (1 - |c|))) * ‖ξ‖ ^ 3 := by
  set w : ℂ := Complex.exp ξ
  set δ : ℂ := w - 1
  have h1c : 0 < 1 + c := by linarith [(abs_lt.mp hc).1]
  have h1absc : 0 < 1 - |c| := sub_pos.mpr hc
  have hA : (1 : ℂ) + (c : ℂ) ≠ 0 := by exact_mod_cast h1c.ne'
  have hB_norm : 1 - |c| ≤ ‖1 + (c : ℂ) * w‖ := by
    have hcw : ‖(c : ℂ) * w‖ ≤ |c| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg c) hexp
    have htri := norm_sub_norm_le (1 : ℂ) (-((c : ℂ) * w))
    rw [sub_neg_eq_add, norm_one, norm_neg] at htri
    linarith
  have hB : 1 + (c : ℂ) * w ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hB_norm; linarith
  have hδ1 : ‖δ‖ ≤ 2 * ‖ξ‖ := by
    have hb := Complex.exp_bound hξ (n := 1) (by decide)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.succ_eq_add_one, Nat.factorial_one, mul_one, inv_one] at hb
    norm_num at hb; linarith
  have hδ2 : ‖δ - ξ‖ ≤ ‖ξ‖ ^ 2 := by
    have hb := Complex.exp_bound hξ (n := 2) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.succ_eq_add_one, Nat.factorial_two] at hb
    rw [show w - (1 + ξ) = δ - ξ by dsimp [δ]; ring] at hb
    nlinarith [sq_nonneg ‖ξ‖]
  have hδ3 : ‖δ - ξ - ξ ^ 2 / 2‖ ≤ ‖ξ‖ ^ 3 := by
    have hb := Complex.exp_bound hξ (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, Nat.succ_eq_add_one] at hb
    rw [show w - (1 + ξ + ξ ^ 2 / 2) = δ - ξ - ξ ^ 2 / 2 by dsimp [δ]; ring,
      show Nat.factorial 3 = 6 by decide] at hb
    norm_num at hb
    nlinarith [pow_nonneg (norm_nonneg ξ) 3]
  have hsq_diff : ‖δ ^ 2 - ξ ^ 2‖ ≤ 3 * ‖ξ‖ ^ 3 := by
    rw [show δ ^ 2 - ξ ^ 2 = (δ - ξ) * (δ + ξ) by ring, norm_mul]
    have hadd : ‖δ + ξ‖ ≤ 3 * ‖ξ‖ := le_trans (norm_add_le δ ξ) (by linarith)
    calc ‖δ - ξ‖ * ‖δ + ξ‖ ≤ ‖ξ‖ ^ 2 * (3 * ‖ξ‖) :=
          mul_le_mul hδ2 hadd (norm_nonneg _) (sq_nonneg _)
      _ = 3 * ‖ξ‖ ^ 3 := by ring
  have halg :
      w / (1 + (c : ℂ) * w) - ((1 + c : ℝ) : ℂ)⁻¹ - ξ / ((1 + c : ℝ) : ℂ) ^ 2 -
          (((1 - c) / (2 * (1 + c) ^ 3) : ℝ) : ℂ) * ξ ^ 2 =
        (δ - ξ - ξ ^ 2 / 2) / ((1 + c : ℝ) : ℂ) ^ 2 -
          (c : ℂ) * (δ ^ 2 - ξ ^ 2) / ((1 + c : ℝ) : ℂ) ^ 3 +
          (c : ℂ) ^ 2 * δ ^ 3 / (((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w)) := by
    have hw : w = 1 + δ := by dsimp [δ]; ring
    have hAB : ((1 + c : ℝ) : ℂ) * (1 + (c : ℂ) * w) ≠ 0 := by
      rw [Complex.ofReal_add, Complex.ofReal_one]; exact mul_ne_zero hA hB
    have hA' : ((1 + c : ℝ) : ℂ) ≠ 0 := by rw [Complex.ofReal_add, Complex.ofReal_one]; exact hA
    have h1 : w / (1 + (c : ℂ) * w) - ((1 + c : ℝ) : ℂ)⁻¹ =
        δ / (((1 + c : ℝ) : ℂ) * (1 + (c : ℂ) * w)) := by
      rw [eq_div_iff hAB, sub_mul, inv_mul_cancel_left₀ hA',
        mul_comm ((1 + c : ℝ) : ℂ), ← mul_assoc, div_mul_cancel₀ _ hB, hw]
      push_cast; ring
    have h2 : δ / (((1 + c : ℝ) : ℂ) * (1 + (c : ℂ) * w)) =
        δ / ((1 + c : ℝ) : ℂ) ^ 2 - (c : ℂ) * δ ^ 2 / ((1 + c : ℝ) : ℂ) ^ 3 +
          (c : ℂ) ^ 2 * δ ^ 3 / (((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w)) := by
      have hden : ((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hA') hB
      apply mul_right_cancel₀ hden
      have hLHS :
          δ / (((1 + c : ℝ) : ℂ) * (1 + (c : ℂ) * w)) *
              (((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w)) =
            δ * ((1 + c : ℝ) : ℂ) ^ 2 := by
        rw [show ((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w) =
            ((1 + c : ℝ) : ℂ) ^ 2 * (((1 + c : ℝ) : ℂ) * (1 + (c : ℂ) * w)) by ring,
          ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hAB]
      have hR1 :
          δ / ((1 + c : ℝ) : ℂ) ^ 2 * (((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w)) =
            δ * ((1 + c : ℝ) : ℂ) * (1 + (c : ℂ) * w) := by
        rw [show ((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w) =
            ((1 + c : ℝ) : ℂ) ^ 2 * (((1 + c : ℝ) : ℂ) * (1 + (c : ℂ) * w)) by ring,
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hA'), mul_assoc]
      have hR2 :
          (c : ℂ) * δ ^ 2 / ((1 + c : ℝ) : ℂ) ^ 3 *
              (((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w)) =
            (c : ℂ) * δ ^ 2 * (1 + (c : ℂ) * w) := by
        rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hA')]
      rw [add_mul, sub_mul, hLHS, hR1, hR2, div_mul_cancel₀ _ hden, hw]
      push_cast; ring
    have h3 :
        δ / ((1 + c : ℝ) : ℂ) ^ 2 - (c : ℂ) * δ ^ 2 / ((1 + c : ℝ) : ℂ) ^ 3 -
            ξ / ((1 + c : ℝ) : ℂ) ^ 2 - (((1 - c) / (2 * (1 + c) ^ 3) : ℝ) : ℂ) * ξ ^ 2 =
          (δ - ξ - ξ ^ 2 / 2) / ((1 + c : ℝ) : ℂ) ^ 2 -
            (c : ℂ) * (δ ^ 2 - ξ ^ 2) / ((1 + c : ℝ) : ℂ) ^ 3 := by
      push_cast; field_simp [hA]; ring
    rw [h1, h2]
    linear_combination h3
  rw [halg]
  have hnorm_A : ‖((1 + c : ℝ) : ℂ)‖ = 1 + c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1c]
  have ht1 : ‖(δ - ξ - ξ ^ 2 / 2) / ((1 + c : ℝ) : ℂ) ^ 2‖ ≤ ‖ξ‖ ^ 3 / (1 + c) ^ 2 := by
    rw [norm_div, norm_pow, hnorm_A]
    exact div_le_div_of_nonneg_right hδ3 (sq_nonneg _)
  have ht2 : ‖(c : ℂ) * (δ ^ 2 - ξ ^ 2) / ((1 + c : ℝ) : ℂ) ^ 3‖ ≤
      3 * |c| * ‖ξ‖ ^ 3 / (1 + c) ^ 3 := by
    rw [norm_div, norm_mul, norm_pow, hnorm_A, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right
      (by nlinarith [abs_nonneg c, hsq_diff]) (pow_nonneg h1c.le 3)
  have ht3 : ‖(c : ℂ) ^ 2 * δ ^ 3 / (((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w))‖ ≤
      8 * c ^ 2 * ‖ξ‖ ^ 3 / ((1 + c) ^ 3 * (1 - |c|)) := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, hnorm_A,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hδ3' : ‖δ‖ ^ 3 ≤ 8 * ‖ξ‖ ^ 3 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hδ1 3; linarith
    have hnum : c ^ 2 * ‖δ‖ ^ 3 ≤ 8 * c ^ 2 * ‖ξ‖ ^ 3 := by nlinarith [sq_nonneg c]
    have hden : (1 + c) ^ 3 * (1 - |c|) ≤ (1 + c) ^ 3 * ‖1 + (c : ℂ) * w‖ :=
      mul_le_mul_of_nonneg_left hB_norm (pow_nonneg h1c.le 3)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have htri1 := norm_add_le
    ((δ - ξ - ξ ^ 2 / 2) / ((1 + c : ℝ) : ℂ) ^ 2 -
      (c : ℂ) * (δ ^ 2 - ξ ^ 2) / ((1 + c : ℝ) : ℂ) ^ 3)
    ((c : ℂ) ^ 2 * δ ^ 3 / (((1 + c : ℝ) : ℂ) ^ 3 * (1 + (c : ℂ) * w)))
  have htri2 := norm_sub_le ((δ - ξ - ξ ^ 2 / 2) / ((1 + c : ℝ) : ℂ) ^ 2)
    ((c : ℂ) * (δ ^ 2 - ξ ^ 2) / ((1 + c : ℝ) : ℂ) ^ 3)
  have hsum :
      ‖ξ‖ ^ 3 / (1 + c) ^ 2 + 3 * |c| * ‖ξ‖ ^ 3 / (1 + c) ^ 3 +
        8 * c ^ 2 * ‖ξ‖ ^ 3 / ((1 + c) ^ 3 * (1 - |c|)) =
      (1 / (1 + c) ^ 2 + 3 * |c| / (1 + c) ^ 3 +
        8 * c ^ 2 / ((1 + c) ^ 3 * (1 - |c|))) * ‖ξ‖ ^ 3 := by ring
  linarith only [ht1, ht2, ht3, htri1, htri2, hsum]

/-- Exact trigonometric identity `(1-τ)/(1+τ) cos²θ + (1+τ)/(1-τ) sin²θ = D(τ,θ)²/(1-τ²)`. -/
private lemma snh_trig_variance_eq {τ : ℝ} (hτ : |τ| < 1) (θ : ℝ) :
    (1 - τ) / (1 + τ) * Real.cos θ ^ 2 + (1 + τ) / (1 - τ) * Real.sin θ ^ 2 =
      snhNormFactor τ θ ^ 2 / (1 - τ ^ 2) := by
  have h1p : 1 + τ ≠ 0 := by linarith [(abs_lt.mp hτ).1]
  have h1m : 1 - τ ≠ 0 := by linarith [(abs_lt.mp hτ).2]
  have h1sq : 1 - τ ^ 2 ≠ 0 := by
    rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring]; exact mul_ne_zero h1m h1p
  rw [snhNormFactor_sq, snhNormFactor_sq_eq]
  field_simp [h1p, h1m, h1sq]; ring

/-- Exact linear-coefficient identity at `z_N = snhEdgePoint N τ θ η`. -/
private lemma snhEdge_linear_coeff_eq {τ : ℝ} (hτ : |τ| < 1) (θ η : ℝ) (N : ℕ) :
    (snhEdgePoint N τ θ η).re ^ 2 / (1 + τ) ^ 2 +
        (snhEdgePoint N τ θ η).im ^ 2 / (1 - τ) ^ 2 - (N : ℝ) =
      2 * Real.sqrt (N : ℝ) * (η * snhNormFactor τ θ / (1 - τ ^ 2)) +
        ((η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) ^ 2 / (1 + τ) ^ 2 +
          (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ) ^ 2 / (1 - τ) ^ 2) := by
  have h1p : 1 + τ ≠ 0 := by linarith [(abs_lt.mp hτ).1]
  have h1m : 1 - τ ≠ 0 := by linarith [(abs_lt.mp hτ).2]
  have h1sq : 1 - τ ^ 2 ≠ 0 := by
    rw [show 1 - τ ^ 2 = (1 - τ) * (1 + τ) by ring]; exact mul_ne_zero h1m h1p
  have hD : snhNormFactor τ θ ≠ 0 := (snhNormFactor_pos hτ θ).ne'
  rw [snhEdgePoint_re, snhEdgePoint_im]
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  have hexp :
      (Real.sqrt (N : ℝ) * ((1 + τ) * Real.cos θ) +
          η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) ^ 2 / (1 + τ) ^ 2 +
        (Real.sqrt (N : ℝ) * ((1 - τ) * Real.sin θ) +
          η * (1 + τ) * Real.sin θ / snhNormFactor τ θ) ^ 2 / (1 - τ) ^ 2 - (N : ℝ) =
      (Real.sqrt (N : ℝ) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) - (N : ℝ)) +
        2 * Real.sqrt (N : ℝ) * η / snhNormFactor τ θ *
          ((1 - τ) / (1 + τ) * Real.cos θ ^ 2 + (1 + τ) / (1 - τ) * Real.sin θ ^ 2) +
        ((η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) ^ 2 / (1 + τ) ^ 2 +
          (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ) ^ 2 / (1 - τ) ^ 2) := by
    field_simp [h1p, h1m, hD]; ring
  rw [hexp, Real.cos_sq_add_sin_sq θ, mul_one, hsqN, sub_self, zero_add,
    snh_trig_variance_eq hτ θ]
  field_simp [h1sq, hD]

/-- Exact quadratic-coefficient decomposition at `z_N = snhEdgePoint N τ θ η`. -/
private lemma snhEdge_quad_coeff_eq {τ : ℝ} (hτ : |τ| < 1) (θ η : ℝ) (N : ℕ) :
    (1 - τ) / (1 + τ) ^ 3 * (snhEdgePoint N τ θ η).re ^ 2 +
        (1 + τ) / (1 - τ) ^ 3 * (snhEdgePoint N τ θ η).im ^ 2 =
      (N : ℝ) * (snhNormFactor τ θ ^ 2 / (1 - τ ^ 2)) +
        2 * Real.sqrt (N : ℝ) *
          ((1 - τ) / (1 + τ) ^ 2 * Real.cos θ *
              (η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) +
            (1 + τ) / (1 - τ) ^ 2 * Real.sin θ *
              (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ)) +
        ((1 - τ) / (1 + τ) ^ 3 * (η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) ^ 2 +
          (1 + τ) / (1 - τ) ^ 3 * (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ) ^ 2) := by
  have h1p : 1 + τ ≠ 0 := by linarith [(abs_lt.mp hτ).1]
  have h1m : 1 - τ ≠ 0 := by linarith [(abs_lt.mp hτ).2]
  have hD : snhNormFactor τ θ ≠ 0 := (snhNormFactor_pos hτ θ).ne'
  rw [snhEdgePoint_re, snhEdgePoint_im, ← snh_trig_variance_eq hτ θ]
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  field_simp [h1p, h1m, hD]
  ring_nf
  rw [hsqN]
  ring

/-- Linear-in-`N` upper bound on `z_N.re ^ 2` and `z_N.im ^ 2` for `N ≥ 1`. -/
private lemma snhEdge_coord_sq_le (τ θ η : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      (snhEdgePoint N τ θ η).re ^ 2 ≤ K * (N : ℝ) ∧
      (snhEdgePoint N τ θ η).im ^ 2 ≤ K * (N : ℝ) := by
  set wx : ℝ := η * (1 - τ) * Real.cos θ / snhNormFactor τ θ
  set wy : ℝ := η * (1 + τ) * Real.sin θ / snhNormFactor τ θ
  set K : ℝ := 2 * (((1 + τ) * Real.cos θ) ^ 2 + wx ^ 2 + ((1 - τ) * Real.sin θ) ^ 2 + wy ^ 2)
  refine ⟨K, by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
  rw [snhEdgePoint_re, snhEdgePoint_im]
  constructor
  · have h1 : (Real.sqrt (N : ℝ) * ((1 + τ) * Real.cos θ) + wx) ^ 2 ≤
        2 * (Real.sqrt (N : ℝ) * ((1 + τ) * Real.cos θ)) ^ 2 + 2 * wx ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (N : ℝ) * ((1 + τ) * Real.cos θ) - wx)]
    rw [mul_pow, hsqN] at h1
    nlinarith [sq_nonneg wx, sq_nonneg ((1 - τ) * Real.sin θ), sq_nonneg wy]
  · have h1 : (Real.sqrt (N : ℝ) * ((1 - τ) * Real.sin θ) + wy) ^ 2 ≤
        2 * (Real.sqrt (N : ℝ) * ((1 - τ) * Real.sin θ)) ^ 2 + 2 * wy ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt (N : ℝ) * ((1 - τ) * Real.sin θ) - wy)]
    rw [mul_pow, hsqN] at h1
    nlinarith [sq_nonneg wy, sq_nonneg ((1 + τ) * Real.cos θ), sq_nonneg wx]

/-! ### Section 2: Gaussian CDF, Discrete SNH Measures, and CLT -/

/-- The CDF of `gaussianReal μ 1` on `(-∞, a)` expressed via `erfc`:
`(gaussianReal μ 1 (Set.Iio a)).toReal = (1 / 2) * erfc ((μ - a) / √2)`. -/
private lemma gaussianReal_Iio_toReal (μ a : ℝ) :
    (ProbabilityTheory.gaussianReal μ 1 (Set.Iio a)).toReal =
      (1 / 2 : ℝ) * TauCeti.Real.erfc ((μ - a) / Real.sqrt 2) := by
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral μ one_ne_zero (Set.Iio a)]
  have hint_nn : 0 ≤ ∫ x in Set.Iio a, ProbabilityTheory.gaussianPDFReal μ 1 x :=
    MeasureTheory.setIntegral_nonneg measurableSet_Iio fun x _ =>
      ProbabilityTheory.gaussianPDFReal_nonneg μ 1 x
  rw [ENNReal.toReal_ofReal hint_nn]
  simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one,
    MeasureTheory.integral_const_mul]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsub :
      ∫ x in Set.Iio a, Real.exp (-(x - μ) ^ 2 / 2) =
        ∫ y in Set.Ioi (μ - a), Real.exp (-y ^ 2 / 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Iio,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_sub_left_eq_self
        (fun x : ℝ => (Set.Iio a).indicator (fun x => Real.exp (-(x - μ) ^ 2 / 2)) x)
        (μ := volume) μ]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : μ - a < y
    · have hlt : μ - y ∈ Set.Iio a := by change μ - y < a; linarith
      have hy' : y ∈ Set.Ioi (μ - a) := hy
      simp only [Set.indicator_of_mem hlt, Set.indicator_of_mem hy']
      congr 2; ring
    · have hlt : μ - y ∉ Set.Iio a := by change ¬ (μ - y < a); linarith
      have hy' : y ∉ Set.Ioi (μ - a) := hy
      simp [Set.indicator_of_notMem hlt, Set.indicator_of_notMem hy']
  have hscale :
      ∫ y in Set.Ioi (μ - a), Real.exp (-y ^ 2 / 2) =
        Real.sqrt 2 * ∫ s in Set.Ioi ((μ - a) / Real.sqrt 2), Real.exp (-s ^ 2) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi]
    have hcomp := MeasureTheory.Measure.integral_comp_mul_left
      (fun y : ℝ => (Set.Ioi (μ - a)).indicator (fun y => Real.exp (-y ^ 2 / 2)) y)
      (Real.sqrt 2)
    simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hs2)] at hcomp
    have heq :
        (fun s : ℝ =>
          (Set.Ioi (μ - a)).indicator (fun y => Real.exp (-y ^ 2 / 2)) (Real.sqrt 2 * s)) =
        fun s : ℝ =>
          (Set.Ioi ((μ - a) / Real.sqrt 2)).indicator (fun s => Real.exp (-s ^ 2)) s := by
      ext s
      by_cases hs : (μ - a) / Real.sqrt 2 < s
      · have hmul : Real.sqrt 2 * s ∈ Set.Ioi (μ - a) := by
          change μ - a < Real.sqrt 2 * s; rwa [div_lt_iff₀ hs2, mul_comm] at hs
        have hs' : s ∈ Set.Ioi ((μ - a) / Real.sqrt 2) := hs
        simp only [Set.indicator_of_mem hmul, Set.indicator_of_mem hs']
        congr 1; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
      · have hmul : Real.sqrt 2 * s ∉ Set.Ioi (μ - a) := by
          change ¬ (μ - a < Real.sqrt 2 * s); rwa [div_lt_iff₀ hs2, mul_comm] at hs
        have hs' : s ∉ Set.Ioi ((μ - a) / Real.sqrt 2) := hs
        simp [Set.indicator_of_notMem hmul, Set.indicator_of_notMem hs']
    rw [heq] at hcomp
    calc
      ∫ y, (Set.Ioi (μ - a)).indicator (fun y => Real.exp (-y ^ 2 / 2)) y
          = Real.sqrt 2 * ((Real.sqrt 2)⁻¹ *
              ∫ y, (Set.Ioi (μ - a)).indicator (fun y => Real.exp (-y ^ 2 / 2)) y) := by
            field_simp [hs2.ne']
      _ = Real.sqrt 2 *
            ∫ s, (Set.Ioi ((μ - a) / Real.sqrt 2)).indicator (fun s => Real.exp (-s ^ 2)) s := by
            rw [← hcomp]
  rw [hsub, hscale, TauCeti.Real.integral_Ioi_exp_neg_sq, Real.sqrt_mul zero_le_two]
  field_simp [hs2.ne', hspi.ne']

/-- Standard deviation scale `σ_N = √(max N 1) * D(τ, θ) / √(1 - τ²)` for the SNH CLT. -/
private def snhScale (τ θ : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt ((max N 1 : ℕ) : ℝ) * snhNormFactor τ θ / Real.sqrt (1 - τ ^ 2)

private lemma snhScale_pos {τ : ℝ} (hτ : |τ| < 1) (θ : ℝ) (N : ℕ) : 0 < snhScale τ θ N := by
  dsimp [snhScale]
  have h1 : 0 < 1 - τ ^ 2 := by nlinarith [sq_abs τ, abs_nonneg τ]
  have hD : 0 < snhNormFactor τ θ := snhNormFactor_pos hτ θ
  have hm : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  positivity

private lemma snhScale_of_pos (τ θ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    snhScale τ θ N = Real.sqrt (N : ℝ) * snhNormFactor τ θ / Real.sqrt (1 - τ ^ 2) := by
  dsimp [snhScale]; rw [Nat.max_eq_left hN]

/-- Rescaled discrete measure on `ℝ` associated with `snhProbMass τ (snhEdgePoint N τ θ η)`. -/
private def snhMeasure (τ θ η : ℝ) (N : ℕ) : Measure ℝ :=
  Measure.sum fun k : ℕ =>
    ENNReal.ofReal (snhProbMass τ (snhEdgePoint N τ θ η) k) •
      Measure.dirac (((k : ℝ) - (N : ℝ)) / snhScale τ θ N)

private lemma isProbabilityMeasure_snhMeasure {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (θ η : ℝ) (N : ℕ) :
    IsProbabilityMeasure (snhMeasure τ θ η N) := by
  constructor
  rw [snhMeasure, Measure.sum_apply_of_countable]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  have hsum := hasSum_snhProbMass_one hτ0 hτ1 (snhEdgePoint N τ θ η)
  rw [← ENNReal.ofReal_tsum_of_nonneg (snhProbMass_nonneg hτ0 hτ1 _) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

/-- The `ProbabilityMeasure ℝ` packaging `snhMeasure τ θ η N`. -/
private def snhProbMeasure {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (θ η : ℝ) (N : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨snhMeasure τ θ η N, isProbabilityMeasure_snhMeasure hτ0 hτ1 θ η N⟩

/-- Exact formula for `charFun (snhMeasure τ θ η N) t` via `hasSum_snhProbMass_charFun`. -/
private lemma charFun_snhMeasure_eq {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (θ η : ℝ) (N : ℕ) (t : ℝ) :
    charFun (snhMeasure τ θ η N) t =
      (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
        ((1 - Complex.exp (2 * Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ)) * (τ : ℂ) ^ 2) ^
          (-(1 / 2 : ℂ))) *
        Complex.exp
          ((Complex.exp (Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ)) /
              (1 + Complex.exp (Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ)) * (τ : ℂ)) -
            ((1 + τ : ℝ) : ℂ)⁻¹) * (((snhEdgePoint N τ θ η).re ^ 2 : ℝ) : ℂ) +
           (Complex.exp (Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ)) /
              (1 - Complex.exp (Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ)) * (τ : ℂ)) -
            ((1 - τ : ℝ) : ℂ)⁻¹) * (((snhEdgePoint N τ θ η).im ^ 2 : ℝ) : ℂ) -
           Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ) * (N : ℂ)) := by
  have : IsProbabilityMeasure (snhMeasure τ θ η N) :=
    isProbabilityMeasure_snhMeasure hτ0 hτ1 θ η N
  rw [MeasureTheory.charFun_apply_real]
  have hcont : Continuous (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  have hint : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (snhMeasure τ θ η N) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => ?_)
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = (((t * x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [snhMeasure, MeasureTheory.integral_sum_measure hint]
  have hterm : ∀ k : ℕ,
      ∫ x, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
        ∂(ENNReal.ofReal (snhProbMass τ (snhEdgePoint N τ θ η) k) •
          Measure.dirac (((k : ℝ) - (N : ℝ)) / snhScale τ θ N)) =
      Complex.exp (-(Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ) * (N : ℂ))) *
        (Complex.exp (Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ) * (k : ℂ)) *
          (snhProbMass τ (snhEdgePoint N τ θ η) k : ℂ)) := by
    intro k
    rw [MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (snhProbMass_nonneg hτ0 hτ1 _ _),
      MeasureTheory.integral_dirac' _ _ hcont.stronglyMeasurable, Complex.real_smul]
    rw [show Complex.exp ((t : ℂ) * ((((k : ℝ) - (N : ℝ)) / snhScale τ θ N : ℝ) : ℂ) *
        Complex.I) =
        Complex.exp (-(Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ) * (N : ℂ))) *
          Complex.exp (Complex.I * ((t / snhScale τ θ N : ℝ) : ℂ) * (k : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  simp_rw [hterm, tsum_mul_left]
  rw [(hasSum_snhProbMass_charFun hτ0 hτ1 (snhEdgePoint N τ θ η) (t / snhScale τ θ N)).tsum_eq]
  set uC : ℂ := ((t / snhScale τ θ N : ℝ) : ℂ)
  set E : ℂ :=
    (Complex.exp (Complex.I * uC) / (1 + Complex.exp (Complex.I * uC) * (τ : ℂ)) -
      ((1 + τ : ℝ) : ℂ)⁻¹) * (((snhEdgePoint N τ θ η).re ^ 2 : ℝ) : ℂ) +
    (Complex.exp (Complex.I * uC) / (1 - Complex.exp (Complex.I * uC) * (τ : ℂ)) -
      ((1 - τ : ℝ) : ℂ)⁻¹) * (((snhEdgePoint N τ θ η).im ^ 2 : ℝ) : ℂ)
  calc
    Complex.exp (-(Complex.I * uC * (N : ℂ))) *
        ((((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          ((1 - Complex.exp (2 * Complex.I * uC) * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) *
          Complex.exp E)
        = (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
            ((1 - Complex.exp (2 * Complex.I * uC) * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) *
            (Complex.exp E * Complex.exp (-(Complex.I * uC * (N : ℂ)))) := by ring
    _ = (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
          ((1 - Complex.exp (2 * Complex.I * uC) * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) *
          Complex.exp (E - Complex.I * uC * (N : ℂ)) := by
        rw [← Complex.exp_add, ← sub_eq_add_neg]

/-- Pointwise convergence of the characteristic functions of `snhMeasure τ θ η N` to
`charFun (gaussianReal (2 * η / √(1 - τ²)) 1) t`. -/
private lemma tendsto_charFun_snhMeasure {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (θ η t : ℝ) :
    Tendsto (fun N : ℕ => charFun (snhMeasure τ θ η N) t) atTop
      (𝓝 (charFun (ProbabilityTheory.gaussianReal (2 * η / Real.sqrt (1 - τ ^ 2)) 1) t)) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hs1 : 0 < Real.sqrt (1 - τ ^ 2) := Real.sqrt_pos.mpr h1sq
  have hD : 0 < snhNormFactor τ θ := snhNormFactor_pos hτ θ
  set μ : ℝ := 2 * η / Real.sqrt (1 - τ ^ 2)
  set u : ℕ → ℝ := fun N => t / snhScale τ θ N
  have hinv_sqrtN : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv_N : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hu_eq : ∀ᶠ N : ℕ in atTop,
      u N = (t * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ) * (Real.sqrt (N : ℝ))⁻¹ := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    dsimp [u]; rw [snhScale_of_pos τ θ hN]; field_simp [hs1.ne', hD.ne']
  have hu_zero : Tendsto u atTop (𝓝 0) := by
    have h0 : Tendsto
        (fun N : ℕ => (t * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ) * (Real.sqrt (N : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa using hinv_sqrtN.const_mul (t * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ)
    exact h0.congr' (hu_eq.mono fun _ h => h.symm)
  have hpref :
      Tendsto (fun N : ℕ =>
          (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) *
            ((1 - Complex.exp (2 * Complex.I * (u N : ℂ)) * (τ : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))))
        atTop (𝓝 1) := by
    have hbase :
        Tendsto (fun N : ℕ => 1 - Complex.exp (2 * Complex.I * (u N : ℂ)) * (τ : ℂ) ^ 2)
          atTop (𝓝 ((1 - τ ^ 2 : ℝ) : ℂ)) := by
      have huC : Tendsto (fun N : ℕ => 2 * Complex.I * (u N : ℂ)) atTop (𝓝 (0 : ℂ)) := by
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hu_zero).const_mul
          (2 * Complex.I)
      have hexp : Tendsto (fun N : ℕ => Complex.exp (2 * Complex.I * (u N : ℂ))) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp huC
      simpa [Complex.ofReal_sub, Complex.ofReal_pow] using
        tendsto_const_nhds.sub (hexp.mul_const ((τ : ℂ) ^ 2))
    have hpow := (continuousAt_cpow_const (b := -(1 / 2 : ℂ))
      (Complex.ofReal_mem_slitPlane.mpr h1sq)).tendsto.comp hbase
    have hmul := hpow.const_mul (((1 - τ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ))
    rwa [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr h1sq.ne'), add_neg_cancel,
      Complex.cpow_zero] at hmul
  set A : ℕ → ℂ := fun N =>
    (Complex.exp (Complex.I * (u N : ℂ)) /
        (1 + Complex.exp (Complex.I * (u N : ℂ)) * (τ : ℂ)) -
      ((1 + τ : ℝ) : ℂ)⁻¹) * (((snhEdgePoint N τ θ η).re ^ 2 : ℝ) : ℂ) +
    (Complex.exp (Complex.I * (u N : ℂ)) /
        (1 - Complex.exp (Complex.I * (u N : ℂ)) * (τ : ℂ)) -
      ((1 - τ : ℝ) : ℂ)⁻¹) * (((snhEdgePoint N τ θ η).im ^ 2 : ℝ) : ℂ) -
    Complex.I * (u N : ℂ) * (N : ℂ)
  set L : ℕ → ℝ := fun N =>
    (snhEdgePoint N τ θ η).re ^ 2 / (1 + τ) ^ 2 +
      (snhEdgePoint N τ θ η).im ^ 2 / (1 - τ) ^ 2 - (N : ℝ)
  set Q : ℕ → ℝ := fun N =>
    (1 - τ) / (1 + τ) ^ 3 * (snhEdgePoint N τ θ η).re ^ 2 +
      (1 + τ) / (1 - τ) ^ 3 * (snhEdgePoint N τ θ η).im ^ 2
  have hlin : Tendsto (fun N : ℕ => u N * L N) atTop (𝓝 (t * μ)) := by
    set C1 : ℝ :=
      (η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) ^ 2 / (1 + τ) ^ 2 +
        (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ) ^ 2 / (1 - τ) ^ 2
    have hlim : Tendsto
        (fun N : ℕ => t * μ +
          (t * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ * C1) * (Real.sqrt (N : ℝ))⁻¹)
        atTop (𝓝 (t * μ)) := by
      simpa using tendsto_const_nhds.add
        (hinv_sqrtN.const_mul (t * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ * C1))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hu_eq] with N hN huN
    dsimp [L]; rw [snhEdge_linear_coeff_eq hτ θ η N, huN]
    have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN))).ne'
    have hsq1 : Real.sqrt (1 - τ ^ 2) ^ 2 = 1 - τ ^ 2 := Real.sq_sqrt h1sq.le
    dsimp [μ, C1]
    field_simp [hsqN_ne, hs1.ne', hD.ne', h1sq.ne']
    rw [hsq1]
  have hquad : Tendsto (fun N : ℕ => -(1 / 2 : ℝ) * (u N) ^ 2 * Q N)
      atTop (𝓝 (-(t ^ 2 / 2))) := by
    set C2 : ℝ :=
      (1 - τ) / (1 + τ) ^ 2 * Real.cos θ * (η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) +
        (1 + τ) / (1 - τ) ^ 2 * Real.sin θ * (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ)
    set C3 : ℝ :=
      (1 - τ) / (1 + τ) ^ 3 * (η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) ^ 2 +
        (1 + τ) / (1 - τ) ^ 3 * (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ) ^ 2
    set α : ℝ := -(1 / 2 : ℝ) * (t * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ) ^ 2
    have hlim : Tendsto
        (fun N : ℕ => -(t ^ 2 / 2) +
          (α * (2 * C2)) * (Real.sqrt (N : ℝ))⁻¹ + (α * C3) * ((N : ℝ))⁻¹)
        atTop (𝓝 (-(t ^ 2 / 2))) := by
      simpa using (tendsto_const_nhds.add (hinv_sqrtN.const_mul (α * (2 * C2)))).add
        (hinv_N.const_mul (α * C3))
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hu_eq] with N hN huN
    dsimp [Q]; rw [snhEdge_quad_coeff_eq hτ θ η N, huN]
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hsqN_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hsq1 : Real.sqrt (1 - τ ^ 2) ^ 2 = 1 - τ ^ 2 := Real.sq_sqrt h1sq.le
    dsimp [α, C2, C3]
    field_simp [hN_pos.ne', hsqN_ne, hs1.ne', hD.ne', h1sq.ne']
    ring_nf
    rw [hsqN, hsq1]
    ring
  have hmain : Tendsto
      (fun N : ℕ => Complex.I * ((u N * L N : ℝ) : ℂ) +
        ((-(1 / 2 : ℝ) * (u N) ^ 2 * Q N : ℝ) : ℂ))
      atTop (𝓝 ((t : ℂ) * (μ : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2)) := by
    have h1 : Tendsto (fun N : ℕ => Complex.I * ((u N * L N : ℝ) : ℂ)) atTop
        (𝓝 (Complex.I * ((t * μ : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hlin).const_mul Complex.I
    have h2 : Tendsto (fun N : ℕ => ((-(1 / 2 : ℝ) * (u N) ^ 2 * Q N : ℝ) : ℂ)) atTop
        (𝓝 ((-(t ^ 2 / 2) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hquad
    have hsum := h1.add h2
    rwa [show Complex.I * ((t * μ : ℝ) : ℂ) + ((-(t ^ 2 / 2) : ℝ) : ℂ) =
        (t : ℂ) * (μ : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2 by push_cast; ring] at hsum
  have hrem : Tendsto
      (fun N : ℕ => A N - (Complex.I * ((u N * L N : ℝ) : ℂ) +
        ((-(1 / 2 : ℝ) * (u N) ^ 2 * Q N : ℝ) : ℂ)))
      atTop (𝓝 0) := by
    obtain ⟨K, hK0, hK⟩ := snhEdge_coord_sq_le τ θ η
    set Mp : ℝ := 1 / (1 + τ) ^ 2 + 3 * |τ| / (1 + τ) ^ 3 +
      8 * τ ^ 2 / ((1 + τ) ^ 3 * (1 - |τ|))
    set Mm : ℝ := 1 / (1 + (-τ)) ^ 2 + 3 * |-τ| / (1 + (-τ)) ^ 3 +
      8 * (-τ) ^ 2 / ((1 + (-τ)) ^ 3 * (1 - |-τ|))
    set Bconst : ℝ := (Mp + Mm) * K * |t * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ| ^ 3
    refine squeeze_zero_norm' ?_ (by simpa using hinv_sqrtN.const_mul Bconst)
    have hu_small : ∀ᶠ N : ℕ in atTop, |u N| ≤ 1 := by
      filter_upwards [hu_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with N hN
      simpa [Real.dist_eq] using hN.le
    filter_upwards [Filter.eventually_ge_atTop 1, hu_eq, hu_small] with N hN huN hu1
    set ξ : ℂ := Complex.I * (u N : ℂ)
    have hξ_norm : ‖ξ‖ = |u N| := by
      dsimp [ξ]; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hexp_norm : ‖Complex.exp ξ‖ ≤ 1 := by
      rw [show ξ = (u N : ℂ) * Complex.I by dsimp [ξ]; ring, Complex.norm_exp_ofReal_mul_I]
    have hτ_neg : |-τ| < 1 := by rwa [abs_neg]
    have hb_plus := norm_exp_div_one_add_sub_quadratic_le hτ (by rwa [hξ_norm]) hexp_norm
    have hb_minus := norm_exp_div_one_add_sub_quadratic_le hτ_neg (by rwa [hξ_norm]) hexp_norm
    have hdiff_eq :
        A N - (Complex.I * ((u N * L N : ℝ) : ℂ) +
            ((-(1 / 2 : ℝ) * (u N) ^ 2 * Q N : ℝ) : ℂ)) =
          (Complex.exp ξ / (1 + (τ : ℂ) * Complex.exp ξ) - ((1 + τ : ℝ) : ℂ)⁻¹ -
              ξ / ((1 + τ : ℝ) : ℂ) ^ 2 -
              (((1 - τ) / (2 * (1 + τ) ^ 3) : ℝ) : ℂ) * ξ ^ 2) *
            (((snhEdgePoint N τ θ η).re ^ 2 : ℝ) : ℂ) +
          (Complex.exp ξ / (1 + ((-τ : ℝ) : ℂ) * Complex.exp ξ) - ((1 + (-τ) : ℝ) : ℂ)⁻¹ -
              ξ / ((1 + (-τ) : ℝ) : ℂ) ^ 2 -
              (((1 - (-τ)) / (2 * (1 + (-τ)) ^ 3) : ℝ) : ℂ) * ξ ^ 2) *
            (((snhEdgePoint N τ θ η).im ^ 2 : ℝ) : ℂ) := by
      have h1p : (1 : ℂ) + (τ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 1 + τ by linarith).ne'
      have h1m : (1 : ℂ) - (τ : ℂ) ≠ 0 := by exact_mod_cast (show 0 < 1 - τ by linarith).ne'
      dsimp [A, L, Q, ξ]
      push_cast
      have hI2 : (Complex.I * (u N : ℂ)) ^ 2 = -((u N : ℂ) ^ 2) := by
        rw [mul_pow, Complex.I_sq]; ring
      rw [hI2]
      have hsub1 : (1 : ℂ) + -(τ : ℂ) = 1 - (τ : ℂ) := by ring
      have hsub2 : (1 : ℂ) - -(τ : ℂ) = 1 + (τ : ℂ) := by ring
      have hmul1 : (1 : ℂ) + Complex.exp (Complex.I * (u N : ℂ)) * (τ : ℂ) =
          1 + (τ : ℂ) * Complex.exp (Complex.I * (u N : ℂ)) := by ring
      have hmul2 : (1 : ℂ) - Complex.exp (Complex.I * (u N : ℂ)) * (τ : ℂ) =
          1 + -(τ : ℂ) * Complex.exp (Complex.I * (u N : ℂ)) := by ring
      rw [hsub1, hsub2, hmul1, hmul2]
      field_simp [h1p, h1m]
      ring
    rw [hdiff_eq]
    have hKbd := hK N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    have hMp0 : 0 ≤ Mp := by
      have : 0 < 1 + τ := by linarith [(abs_lt.mp hτ).1]
      have : 0 < 1 - |τ| := sub_pos.mpr hτ
      positivity
    have hMm0 : 0 ≤ Mm := by
      have : 0 < 1 + (-τ) := by linarith [(abs_lt.mp hτ).2]
      have : 0 < 1 - |-τ| := sub_pos.mpr hτ_neg
      positivity
    have hu3 : |u N| ^ 3 * (N : ℝ) =
        |t * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ| ^ 3 * (Real.sqrt (N : ℝ))⁻¹ := by
      rw [huN, abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hN_pos), mul_pow, inv_pow,
        show Real.sqrt (N : ℝ) ^ 3 = (N : ℝ) * Real.sqrt (N : ℝ) by rw [pow_succ', hsqN]; ring]
      field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']
    rw [hξ_norm] at hb_plus hb_minus
    calc
      ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ = ‖Complex.exp ξ / (1 + (τ : ℂ) * Complex.exp ξ) - ((1 + τ : ℝ) : ℂ)⁻¹ -
            ξ / ((1 + τ : ℝ) : ℂ) ^ 2 -
            (((1 - τ) / (2 * (1 + τ) ^ 3) : ℝ) : ℂ) * ξ ^ 2‖ *
            (snhEdgePoint N τ θ η).re ^ 2 +
          ‖Complex.exp ξ / (1 + ((-τ : ℝ) : ℂ) * Complex.exp ξ) - ((1 + (-τ) : ℝ) : ℂ)⁻¹ -
            ξ / ((1 + (-τ) : ℝ) : ℂ) ^ 2 -
            (((1 - (-τ)) / (2 * (1 + (-τ)) ^ 3) : ℝ) : ℂ) * ξ ^ 2‖ *
            (snhEdgePoint N τ θ η).im ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      _ ≤ (Mp * |u N| ^ 3) * (K * (N : ℝ)) + (Mm * |u N| ^ 3) * (K * (N : ℝ)) :=
        add_le_add (mul_le_mul hb_plus hKbd.1 (sq_nonneg _) (by positivity))
          (mul_le_mul hb_minus hKbd.2 (sq_nonneg _) (by positivity))
      _ = (Mp + Mm) * K * (|u N| ^ 3 * (N : ℝ)) := by ring
      _ = Bconst * (Real.sqrt (N : ℝ))⁻¹ := by rw [hu3]; ring
  have hA : Tendsto A atTop (𝓝 ((t : ℂ) * (μ : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2)) := by
    simpa only [add_zero, add_sub_cancel] using hmain.add hrem
  have hchar :
      Tendsto (fun N : ℕ => charFun (snhMeasure τ θ η N) t) atTop
        (𝓝 (1 * Complex.exp ((t : ℂ) * (μ : ℂ) * Complex.I - (t : ℂ) ^ 2 / 2))) :=
    (hpref.mul ((Complex.continuous_exp.tendsto _).comp hA)).congr fun N =>
      (charFun_snhMeasure_eq hτ0 hτ1 θ η N t).symm
  rw [ProbabilityTheory.charFun_gaussianReal]
  simpa [μ] using hchar

/-- Weak convergence `snhProbMeasure hτ0 hτ1 θ η N → gaussianReal (2 η / √(1 - τ²)) 1`,
evaluated on any open left ray `Set.Iio a`. -/
private lemma tendsto_snhMeasure_Iio {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (θ η a : ℝ) :
    Tendsto (fun N : ℕ => (snhMeasure τ θ η N (Set.Iio a)).toReal) atTop
      (𝓝 ((1 / 2 : ℝ) * TauCeti.Real.erfc
        ((2 * η / Real.sqrt (1 - τ ^ 2) - a) / Real.sqrt 2))) := by
  set μ : ℝ := 2 * η / Real.sqrt (1 - τ ^ 2)
  set μ₀ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal μ 1, inferInstance⟩
  have hweak : Tendsto (snhProbMeasure hτ0 hτ1 θ η) atTop (𝓝 μ₀) := by
    refine MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simpa [snhProbMeasure, μ₀, μ] using tendsto_charFun_snhMeasure hτ0 hτ1 θ η t
  have hfront : μ₀ (frontier (Set.Iio a)) = 0 := by
    apply Subtype.ext
    change (ProbabilityTheory.gaussianReal μ 1 (frontier (Set.Iio a))).toReal = 0
    rw [frontier_Iio, ProbabilityTheory.gaussianReal_apply_eq_integral μ one_ne_zero {a}]
    simp
  have hport :=
    MeasureTheory.ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hweak hfront
  have hreal :
      Tendsto (fun N : ℕ => ((snhProbMeasure hτ0 hτ1 θ η N (Set.Iio a) : ℝ≥0) : ℝ))
        atTop (𝓝 ((μ₀ (Set.Iio a) : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hport
  have hlhs : ∀ N : ℕ,
      ((snhProbMeasure hτ0 hτ1 θ η N (Set.Iio a) : ℝ≥0) : ℝ) =
        (snhMeasure τ θ η N (Set.Iio a)).toReal := fun _ => rfl
  have hrhs : ((μ₀ (Set.Iio a) : ℝ≥0) : ℝ) =
      (1 / 2 : ℝ) * TauCeti.Real.erfc ((μ - a) / Real.sqrt 2) := by
    change (ProbabilityTheory.gaussianReal μ 1 (Set.Iio a)).toReal = _
    exact gaussianReal_Iio_toReal μ a
  simpa only [hlhs, hrhs] using hreal

/-- Exact evaluation of `snhMeasure τ θ η N` on `Iio (((m : ℝ) - N) / snhScale τ θ N)`. -/
private lemma snhMeasure_Iio_eq_rhoEGinUE {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (θ η : ℝ) (N m : ℕ) :
    (snhMeasure τ θ η N (Set.Iio (((m : ℝ) - (N : ℝ)) / snhScale τ θ N))).toReal =
      Real.pi * (1 - τ ^ 2) * rhoEGinUE m τ (snhEdgePoint N τ θ η) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have hσ : 0 < snhScale τ θ N := snhScale_pos hτ θ N
  rw [snhMeasure, Measure.sum_apply_of_countable]
  have hterm : ∀ k : ℕ,
      (ENNReal.ofReal (snhProbMass τ (snhEdgePoint N τ θ η) k) •
          Measure.dirac (((k : ℝ) - (N : ℝ)) / snhScale τ θ N))
        (Set.Iio (((m : ℝ) - (N : ℝ)) / snhScale τ θ N)) =
      if k ∈ Finset.range m then ENNReal.ofReal (snhProbMass τ (snhEdgePoint N τ θ η) k)
      else 0 := by
    intro k
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iio]
    have hiff : ((k : ℝ) - (N : ℝ)) / snhScale τ θ N < ((m : ℝ) - (N : ℝ)) / snhScale τ θ N ↔
        k ∈ Finset.range m := by
      rw [div_lt_div_iff_of_pos_right hσ, sub_lt_sub_iff_right, Nat.cast_lt, Finset.mem_range]
    by_cases hk : k ∈ Finset.range m
    · have hmem : ((k : ℝ) - (N : ℝ)) / snhScale τ θ N ∈
          Set.Iio (((m : ℝ) - (N : ℝ)) / snhScale τ θ N) := hiff.mpr hk
      simp [Set.indicator_of_mem hmem, hk]
    · have hmem : ((k : ℝ) - (N : ℝ)) / snhScale τ θ N ∉
          Set.Iio (((m : ℝ) - (N : ℝ)) / snhScale τ θ N) := fun h => hk (hiff.mp h)
      simp [Set.indicator_of_notMem hmem, hk]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range m) (fun k hk => by simp [hk])]
  have hsum_eq :
      ∑ k ∈ Finset.range m,
          (if k ∈ Finset.range m then ENNReal.ofReal (snhProbMass τ (snhEdgePoint N τ θ η) k)
          else 0) =
        ∑ k ∈ Finset.range m, ENNReal.ofReal (snhProbMass τ (snhEdgePoint N τ θ η) k) :=
    Finset.sum_congr rfl fun k hk => by simp [hk]
  rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => snhProbMass_nonneg hτ0 hτ1 _ k),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ => snhProbMass_nonneg hτ0 hτ1 _ k),
    sum_range_snhProbMass]

/-- **Master SNH CLT lemma**: for any index sequence `m : ℕ → ℕ` with `(N - m N) / √N → u`,
`π (1 - τ²) ρ_{m N}^{(eGinUE,c)}(z_N) →`
`(1 / 2) erfc(√(2 / (1 - τ²)) η + u √(1 - τ²) / (√2 D))`. -/
theorem tendsto_pi_mul_one_sub_sq_mul_rhoEGinUE_snh {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (θ η : ℝ) {m : ℕ → ℕ} {u : ℝ}
    (hm : Tendsto (fun N : ℕ => ((N : ℝ) - (m N : ℝ)) / Real.sqrt (N : ℝ)) atTop (𝓝 u)) :
    Tendsto (fun N : ℕ => Real.pi * (1 - τ ^ 2) * rhoEGinUE (m N) τ (snhEdgePoint N τ θ η))
      atTop (𝓝 ((1 / 2 : ℝ) * TauCeti.Real.erfc
        (Real.sqrt (2 / (1 - τ ^ 2)) * η +
          u * Real.sqrt (1 - τ ^ 2) / (Real.sqrt 2 * snhNormFactor τ θ)))) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  have hs1 : 0 < Real.sqrt (1 - τ ^ 2) := Real.sqrt_pos.mpr h1sq
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hD : 0 < snhNormFactor τ θ := snhNormFactor_pos hτ θ
  set μ : ℝ := 2 * η / Real.sqrt (1 - τ ^ 2)
  set a : ℝ := -(u * Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ)
  set aN : ℕ → ℝ := fun N => ((m N : ℝ) - (N : ℝ)) / snhScale τ θ N
  set F : ℝ → ℝ := fun x => (1 / 2 : ℝ) * TauCeti.Real.erfc ((μ - x) / Real.sqrt 2)
  have hFa : F a = (1 / 2 : ℝ) * TauCeti.Real.erfc
      (Real.sqrt (2 / (1 - τ ^ 2)) * η +
        u * Real.sqrt (1 - τ ^ 2) / (Real.sqrt 2 * snhNormFactor τ θ)) := by
    dsimp [F, μ, a]; congr 2; rw [Real.sqrt_div zero_le_two]
    field_simp [hs1.ne', hs2.ne', hD.ne']; rw [Real.sq_sqrt zero_le_two]; ring
  rw [← hFa]
  have haN : Tendsto aN atTop (𝓝 a) := by
    have hlim : Tendsto
        (fun N : ℕ => -(((N : ℝ) - (m N : ℝ)) / Real.sqrt (N : ℝ)) *
          (Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ)) atTop (𝓝 a) := by
      have h := (hm.neg).mul_const (Real.sqrt (1 - τ ^ 2) / snhNormFactor τ θ)
      rwa [neg_mul, ← mul_div_assoc] at h
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    dsimp [aN]; rw [snhScale_of_pos τ θ hN]
    have hsqN : Real.sqrt (N : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN))).ne'
    field_simp [hsqN, hs1.ne', hD.ne']; ring
  have hF_cont : Continuous F :=
    continuous_const.mul
      (TauCeti.Real.continuous_erfc.comp ((continuous_const.sub continuous_id).div_const _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := a))
    (ε / 2) (half_pos hε)
  have hF_lo : F a - ε / 2 < F (a - δ / 2) := by
    have := hδ (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδpos)]
      linarith)
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
  have hF_hi : F (a + δ / 2) < F a + ε / 2 := by
    have := hδ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδpos)]; linarith)
    rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).2]
  have hlo_ev : ∀ᶠ N : ℕ in atTop,
      F a - ε < (snhMeasure τ θ η N (Set.Iio (a - δ / 2))).toReal :=
    (tendsto_snhMeasure_Iio hτ0 hτ1 θ η (a - δ / 2)).eventually
      (Ioi_mem_nhds (by dsimp only [F, μ] at hF_lo ⊢; linarith))
  have hhi_ev : ∀ᶠ N : ℕ in atTop,
      (snhMeasure τ θ η N (Set.Iio (a + δ / 2))).toReal < F a + ε :=
    (tendsto_snhMeasure_Iio hτ0 hτ1 θ η (a + δ / 2)).eventually
      (Iio_mem_nhds (by dsimp only [F, μ] at hF_hi ⊢; linarith))
  have haN_ev : ∀ᶠ N : ℕ in atTop, a - δ / 2 ≤ aN N ∧ aN N ≤ a + δ / 2 := by
    filter_upwards [haN.eventually (Metric.ball_mem_nhds a (half_pos hδpos))] with N hN
    rw [Real.dist_eq] at hN
    exact ⟨by linarith [(abs_lt.mp hN).1], by linarith [(abs_lt.mp hN).2]⟩
  exact Filter.eventually_atTop.mp (by
    filter_upwards [hlo_ev, hhi_ev, haN_ev] with N hlo hhi ⟨h1, h2⟩
    have : IsProbabilityMeasure (snhMeasure τ θ η N) :=
      isProbabilityMeasure_snhMeasure hτ0 hτ1 θ η N
    rw [← snhMeasure_Iio_eq_rhoEGinUE hτ0 hτ1 θ η N (m N)]
    have hmono1 : (snhMeasure τ θ η N (Set.Iio (a - δ / 2))).toReal ≤
        (snhMeasure τ θ η N (Set.Iio (aN N))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio h1))
    have hmono2 : (snhMeasure τ θ η N (Set.Iio (aN N))).toReal ≤
        (snhMeasure τ θ η N (Set.Iio (a + δ / 2))).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.Iio_subset_Iio h2))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩)

/-! ### Section 3: Uniform Exponential Tail Bound via Chernoff -/

/-- Uniform Chernoff exponential lower-tail bound for SNH: there exists `C > 0` such that for
all `N ≥ 1` and all `m : ℕ`,
`π (1 - τ²) ρ_m^{(eGinUE,c)}(z_N) ≤ C * exp(-(N - m) / √N)`. -/
theorem exists_snh_chernoff_tail_bound {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (θ η : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ m : ℕ,
      Real.pi * (1 - τ ^ 2) * rhoEGinUE m τ (snhEdgePoint N τ θ η) ≤
        C * Real.exp (-(((N : ℝ) - (m : ℝ)) / Real.sqrt (N : ℝ))) := by
  have hτ : |τ| < 1 := abs_lt.mpr ⟨by linarith, hτ1⟩
  have hτ_neg : |-τ| < 1 := by rwa [abs_neg]
  have h1sq : 0 < 1 - τ ^ 2 := by nlinarith
  obtain ⟨K, hK0, hK⟩ := snhEdge_coord_sq_le τ θ η
  set C1 : ℝ :=
    (η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) ^ 2 / (1 + τ) ^ 2 +
      (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ) ^ 2 / (1 - τ) ^ 2
  set C2 : ℝ :=
    (1 - τ) / (1 + τ) ^ 2 * Real.cos θ * (η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) +
      (1 + τ) / (1 - τ) ^ 2 * Real.sin θ * (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ)
  set C3 : ℝ :=
    (1 - τ) / (1 + τ) ^ 3 * (η * (1 - τ) * Real.cos θ / snhNormFactor τ θ) ^ 2 +
      (1 + τ) / (1 - τ) ^ 3 * (η * (1 + τ) * Real.sin θ / snhNormFactor τ θ) ^ 2
  set Mp : ℝ := 1 / (1 + τ) ^ 2 + 3 * |τ| / (1 + τ) ^ 3 +
    8 * τ ^ 2 / ((1 + τ) ^ 3 * (1 - |τ|))
  set Mm : ℝ := 1 / (1 + (-τ)) ^ 2 + 3 * |-τ| / (1 + (-τ)) ^ 3 +
    8 * (-τ) ^ 2 / ((1 + (-τ)) ^ 3 * (1 - |-τ|))
  set M : ℝ :=
    |-(2 * (η * snhNormFactor τ θ / (1 - τ ^ 2)))| + |C1| +
      snhNormFactor τ θ ^ 2 / (2 * (1 - τ ^ 2)) + |C2| + |C3| / 2 + (Mp + Mm) * K
  refine ⟨Real.exp M, Real.exp_pos M, fun N hN m => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hsqN_ge : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hsqN_pos : 0 < Real.sqrt (N : ℝ) := lt_of_lt_of_le zero_lt_one hsqN_ge
  have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  set r : ℝ := (Real.sqrt (N : ℝ))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hsqN_pos
  have hr_le : r ≤ 1 := inv_le_one_of_one_le₀ hsqN_ge
  have hch := sum_range_snhProbMass_le_chernoff hτ0 hτ1 (snhEdgePoint N τ θ η) hr_pos m
  rw [sum_range_snhProbMass] at hch
  have hsqrt_le : Real.sqrt ((1 - τ ^ 2) / (1 - Real.exp (-(2 * r)) * τ ^ 2)) ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hexp_le : Real.exp (-(2 * r)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hden_ge : 1 - τ ^ 2 ≤ 1 - Real.exp (-(2 * r)) * τ ^ 2 := by nlinarith [sq_nonneg τ]
    exact (div_le_one (lt_of_lt_of_le h1sq hden_ge)).mpr hden_ge
  set B : ℝ :=
    (Real.exp (-r) / (1 + Real.exp (-r) * τ) - (1 + τ)⁻¹) * (snhEdgePoint N τ θ η).re ^ 2 +
      (Real.exp (-r) / (1 - Real.exp (-r) * τ) - (1 - τ)⁻¹) * (snhEdgePoint N τ θ η).im ^ 2
  have hB_bound : Real.sqrt (N : ℝ) + B ≤ M := by
    set ξ : ℂ := ((-r : ℝ) : ℂ)
    have hξ_norm : ‖ξ‖ = r := by
      dsimp [ξ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos]
    have hexp_norm : ‖Complex.exp ξ‖ ≤ 1 := by
      dsimp [ξ]; rw [← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hb_plus := norm_exp_div_one_add_sub_quadratic_le hτ (by rwa [hξ_norm]) hexp_norm
    have hb_minus := norm_exp_div_one_add_sub_quadratic_le hτ_neg (by rwa [hξ_norm]) hexp_norm
    rw [hξ_norm] at hb_plus hb_minus
    have hreal_p :
        |Real.exp (-r) / (1 + Real.exp (-r) * τ) - (1 + τ)⁻¹ + r / (1 + τ) ^ 2 -
          (1 - τ) / (2 * (1 + τ) ^ 3) * r ^ 2| ≤ Mp * r ^ 3 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, show
          ((Real.exp (-r) / (1 + Real.exp (-r) * τ) - (1 + τ)⁻¹ + r / (1 + τ) ^ 2 -
              (1 - τ) / (2 * (1 + τ) ^ 3) * r ^ 2 : ℝ) : ℂ) =
            Complex.exp ξ / (1 + (τ : ℂ) * Complex.exp ξ) - ((1 + τ : ℝ) : ℂ)⁻¹ -
              ξ / ((1 + τ : ℝ) : ℂ) ^ 2 -
              (((1 - τ) / (2 * (1 + τ) ^ 3) : ℝ) : ℂ) * ξ ^ 2 by
        dsimp [ξ]; rw [← Complex.ofReal_exp]; push_cast; ring]
      exact hb_plus
    have hreal_m :
        |Real.exp (-r) / (1 - Real.exp (-r) * τ) - (1 - τ)⁻¹ + r / (1 - τ) ^ 2 -
          (1 + τ) / (2 * (1 - τ) ^ 3) * r ^ 2| ≤ Mm * r ^ 3 := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, show
          ((Real.exp (-r) / (1 - Real.exp (-r) * τ) - (1 - τ)⁻¹ + r / (1 - τ) ^ 2 -
              (1 + τ) / (2 * (1 - τ) ^ 3) * r ^ 2 : ℝ) : ℂ) =
            Complex.exp ξ / (1 + ((-τ : ℝ) : ℂ) * Complex.exp ξ) - ((1 + (-τ) : ℝ) : ℂ)⁻¹ -
              ξ / ((1 + (-τ) : ℝ) : ℂ) ^ 2 -
              (((1 - (-τ)) / (2 * (1 + (-τ)) ^ 3) : ℝ) : ℂ) * ξ ^ 2 by
        dsimp [ξ]; rw [← Complex.ofReal_exp]; push_cast; ring]
      exact hb_minus
    set L : ℝ :=
      (snhEdgePoint N τ θ η).re ^ 2 / (1 + τ) ^ 2 +
        (snhEdgePoint N τ θ η).im ^ 2 / (1 - τ) ^ 2 - (N : ℝ)
    set Q : ℝ :=
      (1 - τ) / (1 + τ) ^ 3 * (snhEdgePoint N τ θ η).re ^ 2 +
        (1 + τ) / (1 - τ) ^ 3 * (snhEdgePoint N τ θ η).im ^ 2
    have hsqrt_eq : Real.sqrt (N : ℝ) = r * (N : ℝ) := by
      dsimp [r]; rw [inv_mul_eq_div, eq_div_iff hsqN_pos.ne', ← sq, hsqN]
    have hB_le :
        Real.sqrt (N : ℝ) + B ≤
          -r * L + (1 / 2 : ℝ) * r ^ 2 * Q +
            Mp * r ^ 3 * (snhEdgePoint N τ θ η).re ^ 2 +
            Mm * r ^ 3 * (snhEdgePoint N τ θ η).im ^ 2 := by
      have hp' := mul_le_mul_of_nonneg_right (abs_le.mp hreal_p).2
        (sq_nonneg (snhEdgePoint N τ θ η).re)
      have hm' := mul_le_mul_of_nonneg_right (abs_le.mp hreal_m).2
        (sq_nonneg (snhEdgePoint N τ θ η).im)
      have hring :
          (Real.sqrt (N : ℝ) + B) - (-r * L + (1 / 2 : ℝ) * r ^ 2 * Q) =
            (Real.exp (-r) / (1 + Real.exp (-r) * τ) - (1 + τ)⁻¹ + r / (1 + τ) ^ 2 -
              (1 - τ) / (2 * (1 + τ) ^ 3) * r ^ 2) * (snhEdgePoint N τ θ η).re ^ 2 +
            (Real.exp (-r) / (1 - Real.exp (-r) * τ) - (1 - τ)⁻¹ + r / (1 - τ) ^ 2 -
              (1 + τ) / (2 * (1 - τ) ^ 3) * r ^ 2) * (snhEdgePoint N τ θ η).im ^ 2 := by
        have h1p : 1 + τ ≠ 0 := by linarith [(abs_lt.mp hτ).1]
        have h1m : 1 - τ ≠ 0 := by linarith [(abs_lt.mp hτ).2]
        dsimp [B, L, Q]; rw [hsqrt_eq]; field_simp [h1p, h1m]; ring
      linarith only [hp', hm', hring]
    have hL_term : -r * L =
        -(2 * (η * snhNormFactor τ θ / (1 - τ ^ 2))) - r * C1 := by
      dsimp [L]; rw [snhEdge_linear_coeff_eq hτ θ η N]; dsimp [r, C1]
      field_simp [hsqN_pos.ne']; ring
    have hQ_term : (1 / 2 : ℝ) * r ^ 2 * Q =
        snhNormFactor τ θ ^ 2 / (2 * (1 - τ ^ 2)) + r * C2 + (1 / 2 : ℝ) * r ^ 2 * C3 := by
      dsimp [Q]; rw [snhEdge_quad_coeff_eq hτ θ η N]; dsimp [r, C2, C3]
      rw [inv_pow, hsqN]
      field_simp [hN_pos.ne', hsqN_pos.ne', h1sq.ne']
      ring_nf; rw [hsqN]; ring
    have hKbd := hK N hN
    have hMp0 : 0 ≤ Mp := by
      have : 0 < 1 + τ := by linarith [(abs_lt.mp hτ).1]
      have : 0 < 1 - |τ| := sub_pos.mpr hτ
      positivity
    have hMm0 : 0 ≤ Mm := by
      have : 0 < 1 + (-τ) := by linarith [(abs_lt.mp hτ).2]
      have : 0 < 1 - |-τ| := sub_pos.mpr hτ_neg
      positivity
    have hr3N : r ^ 3 * (N : ℝ) ≤ 1 := by
      dsimp [r]; rw [inv_pow,
        show Real.sqrt (N : ℝ) ^ 3 = (N : ℝ) * Real.sqrt (N : ℝ) by rw [pow_succ', hsqN]; ring]
      calc ((N : ℝ) * Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
            field_simp [hN_pos.ne', hsqN_pos.ne']
        _ ≤ 1 := hr_le
    have herr_le :
        Mp * r ^ 3 * (snhEdgePoint N τ θ η).re ^ 2 +
          Mm * r ^ 3 * (snhEdgePoint N τ θ η).im ^ 2 ≤ (Mp + Mm) * K := by
      calc _ ≤ Mp * r ^ 3 * (K * (N : ℝ)) + Mm * r ^ 3 * (K * (N : ℝ)) :=
            add_le_add (mul_le_mul_of_nonneg_left hKbd.1 (by positivity))
              (mul_le_mul_of_nonneg_left hKbd.2 (by positivity))
        _ = (Mp + Mm) * K * (r ^ 3 * (N : ℝ)) := by ring
        _ ≤ (Mp + Mm) * K * 1 := mul_le_mul_of_nonneg_left hr3N (by positivity)
        _ = (Mp + Mm) * K := mul_one _
    have hrC1 : -r * C1 ≤ |C1| := by
      have : -r * C1 ≤ r * |C1| := by nlinarith only [neg_le_abs C1, hr_pos]
      nlinarith only [this, hr_le, abs_nonneg C1]
    have hrC2 : r * C2 ≤ |C2| := by
      have : r * C2 ≤ r * |C2| := mul_le_mul_of_nonneg_left (le_abs_self C2) hr_pos.le
      nlinarith only [this, hr_le, abs_nonneg C2]
    have hrC3 : (1 / 2 : ℝ) * r ^ 2 * C3 ≤ |C3| / 2 := by
      have hr2 : r ^ 2 ≤ 1 := by nlinarith only [hr_pos, hr_le]
      have : r ^ 2 * C3 ≤ r ^ 2 * |C3| := mul_le_mul_of_nonneg_left (le_abs_self C3) (sq_nonneg r)
      nlinarith only [this, hr2, abs_nonneg C3]
    have hlead := le_abs_self (-(2 * (η * snhNormFactor τ θ / (1 - τ ^ 2))))
    dsimp only [M]
    linarith only [hB_le, hL_term, hQ_term, herr_le, hrC1, hrC2, hrC3, hlead]
  have hrm : r * (m : ℝ) + B =
      -(((N : ℝ) - (m : ℝ)) / Real.sqrt (N : ℝ)) + (Real.sqrt (N : ℝ) + B) := by
    have hsq_eq : Real.sqrt (N : ℝ) = (N : ℝ) / Real.sqrt (N : ℝ) := by
      rw [eq_div_iff hsqN_pos.ne', ← sq, hsqN]
    dsimp [r]; rw [hsq_eq]; field_simp [hsqN_pos.ne']; ring_nf; rw [hsqN]; ring
  calc
    Real.pi * (1 - τ ^ 2) * rhoEGinUE m τ (snhEdgePoint N τ θ η)
        ≤ Real.exp (r * (m : ℝ)) *
            Real.sqrt ((1 - τ ^ 2) / (1 - Real.exp (-(2 * r)) * τ ^ 2)) *
            Real.exp B := hch
    _ ≤ Real.exp (r * (m : ℝ)) * 1 * Real.exp B := by gcongr
    _ = Real.exp (r * (m : ℝ) + B) := by rw [mul_one, ← Real.exp_add]
    _ = Real.exp (Real.sqrt (N : ℝ) + B) *
          Real.exp (-(((N : ℝ) - (m : ℝ)) / Real.sqrt (N : ℝ))) := by
        rw [hrm, Real.exp_add, mul_comm]
    _ ≤ Real.exp M * Real.exp (-(((N : ℝ) - (m : ℝ)) / Real.sqrt (N : ℝ))) := by gcongr

end Papers.arxiv_2405_02103
