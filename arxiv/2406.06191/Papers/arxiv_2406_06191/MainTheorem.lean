module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.Auxiliary

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.NumberTheory.Height.NumberField

/-!
# Power Parameterization and Single-Solution Matveev Bounds

This module formalizes the first half of Section 3 of Hilgart and Ziegler (`arXiv:2406.06191v1`):
the power parameterization of simultaneous Pell solutions, asymptotic
deviations, the three-logarithm linear form, a counterexample to the literal `0.52` bound in
Section 3, and the single-solution Matveev upper bound bounding `m` in terms of `b` and `n₁`.

## Main declarations

- `Papers.arxiv_2406_06191.cOne`, `Papers.arxiv_2406_06191.pell_diff_bounds_of_power_eq`,
  `Papers.arxiv_2406_06191.simultaneousSol_power_params`:
  parameterization of a positive simultaneous Pell solution, asymptotic
  bounds, and three-logarithm linear form.
- `Papers.arxiv_2406_06191.exists_not_line301_point52_bound`,
  `Papers.arxiv_2406_06191.log_one_add_inv_div_lt_039`,
  `Papers.arxiv_2406_06191.sqrt_mem_adjoin_pellOneUnit`,
  `Papers.arxiv_2406_06191.absLogHeight₁_sqrt`,
  `Papers.arxiv_2406_06191.matveevCoeffConst`,
  `Papers.arxiv_2406_06191.single_solution_matveev_bound`,
  `Papers.arxiv_2406_06191.single_solution_m_bound_of_n1`:
  counterexample to the literal `0.52` bound in Section 3, verification of `< 0.39` for all
  `b ≥ 2`, and Matveev's lower bound on the three-logarithm linear form.
-/

@[expose] public section

open Real IntermediateField

namespace Papers.arxiv_2406_06191

/-! ### Section 3: Power Equations, `c₁`, and Three-Logarithm Linear Form -/

/-- Auxiliary asymptotic constant `c₁ = 1 + 1/(4 b) + 1/(2 b ε)` from Eq. `eq:epsdelta_bounds`. -/
noncomputable def cOne (b : ℕ) (ε : ℝ) : ℝ :=
  1 + 1 / (4 * (b : ℝ)) + 1 / (2 * (b : ℝ) * ε)

/-- Definitional formula for `cOne`. -/
lemma cOne_def (b : ℕ) (ε : ℝ) :
    cOne b ε = 1 + 1 / (4 * (b : ℝ)) + 1 / (2 * (b : ℝ) * ε) :=
  rfl

/-- Lower bound `1 < cOne b ε` for `b ≥ 1` and `ε > 0`. -/
lemma one_lt_cOne {b : ℕ} (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) : 1 < cOne b ε := by
  rw [cOne_def]
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hrem : 0 < 1 / (4 * (b : ℝ)) + 1 / (2 * (b : ℝ) * ε) := by positivity
  linarith

/-- Upper bound `cOne b ε < 2` for `b ≥ 2` and `ε > 1`. -/
lemma cOne_lt_two {b : ℕ} (hb : 2 ≤ b) {ε : ℝ} (hε : 1 < ε) : cOne b ε < 2 := by
  rw [cOne_def]
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : 1 / (4 * (b : ℝ)) ≤ 1 / 8 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h2 : 1 / (2 * (b : ℝ) * ε) < 1 / 4 :=
    one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
  linarith

private lemma neg_zpow_natCast_eq_inv {r : ℝ} (m : ℕ) : r ^ (-(m : ℤ)) = (r ^ m)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma zpow_neg_two_mul_eq_inv_sq_pow {r : ℝ} (m : ℕ) :
    r ^ (-2 * (m : ℤ)) = (r ^ m)⁻¹ ^ 2 := by
  rw [neg_mul, zpow_neg, show (2 * (m : ℤ) : ℤ) = ((m * 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_mul, inv_pow]

/-- Core algebraic derivation of `\label{eq:epsdelta}` and `\label{eq:linearformbyeps}` from a
power identity `(δ^m + δ^{-m}) / 2 = (ε^n - ε^{-n}) / (2 √b)` with `1 < ε`, `2 √b < δ`, and
`m, n ≥ 1`. -/
theorem pell_diff_bounds_of_power_eq {b m n : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {δ ε : ℝ} (hδ : 2 * Real.sqrt b < δ) (hε : 1 < ε)
    (heq : (δ ^ m + δ ^ (-(m : ℤ))) / 2 = (ε ^ n - ε ^ (-(n : ℤ))) / (2 * Real.sqrt b)) :
    ε ^ n / Real.sqrt b - δ ^ m = ε ^ (-(n : ℤ)) / Real.sqrt b + δ ^ (-(m : ℤ)) ∧
      δ ^ m < ε ^ n / Real.sqrt b ∧
      ε ^ n / Real.sqrt b < cOne b ε * δ ^ m ∧
      (ε ^ n / Real.sqrt b) * (δ ^ m)⁻¹ - 1 < (1 + 1 / (b : ℝ)) * δ ^ (-2 * (m : ℤ)) ∧
      0 < -(m : ℝ) * Real.log δ + (n : ℝ) * Real.log ε - Real.log (Real.sqrt b) ∧
      -(m : ℝ) * Real.log δ + (n : ℝ) * Real.log ε - Real.log (Real.sqrt b) <
        (1 + 1 / (b : ℝ)) * δ ^ (-2 * (m : ℤ)) ∧
      -(m : ℝ) * Real.log δ + (n : ℝ) * Real.log ε - Real.log (Real.sqrt b) <
        (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n : ℤ)) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbR
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ
  have hε_pos : 0 < ε := zero_lt_one.trans hε
  have hδ1 : 1 < δ := by
    have hs1 : (1 : ℝ) < Real.sqrt b := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  have hδm_pos : 0 < δ ^ m := pow_pos hδ_pos m
  have hεn_pos : 0 < ε ^ n := pow_pos hε_pos n
  have hδm_ge : δ ≤ δ ^ m := le_self_pow₀ hδ1.le (by omega)
  have hεn_ge : ε ≤ ε ^ n := le_self_pow₀ hε.le (by omega)
  have hε_inv_pos : 0 < ε ^ (-(n : ℤ)) := zpow_pos hε_pos _
  -- Step 1: Eq. `eq:epsdelta`
  have hepsdelta :
      ε ^ n / Real.sqrt b - δ ^ m = ε ^ (-(n : ℤ)) / Real.sqrt b + δ ^ (-(m : ℤ)) := by
    have hmul := congrArg (· * 2) heq
    have hleft : (δ ^ m + δ ^ (-(m : ℤ))) / 2 * 2 = δ ^ m + δ ^ (-(m : ℤ)) := by ring
    have hright : (ε ^ n - ε ^ (-(n : ℤ))) / (2 * Real.sqrt b) * 2 =
        ε ^ n / Real.sqrt b - ε ^ (-(n : ℤ)) / Real.sqrt b := by
      field_simp [hs_pos.ne']
    linarith [hmul, hleft, hright]
  have hlt_main : δ ^ m < ε ^ n / Real.sqrt b := by
    have hpos_rhs : 0 < ε ^ (-(n : ℤ)) / Real.sqrt b + δ ^ (-(m : ℤ)) := by positivity
    linarith
  -- Step 2: Eq. `eq:epsdelta_bounds`
  have hquot_eq :
      (ε ^ n / Real.sqrt b) * (δ ^ m)⁻¹ - 1 =
        (δ ^ m)⁻¹ ^ 2 + ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹ / Real.sqrt b := by
    have h := congrArg (· * (δ ^ m)⁻¹) hepsdelta
    rw [sub_mul, mul_inv_cancel₀ hδm_pos.ne', add_mul] at h
    rw [h, neg_zpow_natCast_eq_inv m, sq, div_mul_eq_mul_div, add_comm]
  have hinv_δ_lt : (δ ^ m)⁻¹ < 1 / (2 * Real.sqrt b) := by
    rw [one_div]
    exact inv_strictAnti₀ (by positivity) (lt_of_lt_of_le hδ hδm_ge)
  have hinv_δ_sq_lt : (δ ^ m)⁻¹ ^ 2 < 1 / (4 * (b : ℝ)) := by
    have hsq := pow_lt_pow_left₀ hinv_δ_lt (inv_nonneg.mpr hδm_pos.le) (by decide : 2 ≠ 0)
    have hrhs : (1 / (2 * Real.sqrt b)) ^ 2 = 1 / (4 * (b : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hbR.le]; ring
    exact hsq.trans_eq hrhs
  have hinv_ε_le : ε ^ (-(n : ℤ)) ≤ ε⁻¹ := by
    rw [neg_zpow_natCast_eq_inv n]
    exact inv_anti₀ hε_pos hεn_ge
  have hcross_lt : ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹ / Real.sqrt b < 1 / (2 * (b : ℝ) * ε) := by
    have h1 : ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹ < ε⁻¹ * (1 / (2 * Real.sqrt b)) := by
      calc ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹
          ≤ ε⁻¹ * (δ ^ m)⁻¹ := mul_le_mul_of_nonneg_right hinv_ε_le (inv_nonneg.mpr hδm_pos.le)
        _ < ε⁻¹ * (1 / (2 * Real.sqrt b)) := mul_lt_mul_of_pos_left hinv_δ_lt (inv_pos.mpr hε_pos)
    have h2 : ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹ / Real.sqrt b <
        (ε⁻¹ * (1 / (2 * Real.sqrt b))) / Real.sqrt b :=
      div_lt_div_of_pos_right h1 hs_pos
    have h3 : (ε⁻¹ * (1 / (2 * Real.sqrt b))) / Real.sqrt b = 1 / (2 * (b : ℝ) * ε) := by
      field_simp [hs_pos.ne', hε_pos.ne']
      rw [Real.sq_sqrt hbR.le]
    exact h2.trans_eq h3
  have hub_c1 : ε ^ n / Real.sqrt b < cOne b ε * δ ^ m := by
    have hsub1 : (ε ^ n / Real.sqrt b) * (δ ^ m)⁻¹ < cOne b ε := by
      rw [cOne_def]; linarith
    calc ε ^ n / Real.sqrt b
        = ((ε ^ n / Real.sqrt b) * (δ ^ m)⁻¹) * δ ^ m := by
            rw [mul_assoc, inv_mul_cancel₀ hδm_pos.ne', mul_one]
      _ < cOne b ε * δ ^ m := mul_lt_mul_of_pos_right hsub1 hδm_pos
  -- Step 3: `log ξ = -m log δ + n log ε - log √b`
  set ξ : ℝ := (ε ^ n / Real.sqrt b) * (δ ^ m)⁻¹
  have hξ_gt1 : 1 < ξ := by
    dsimp [ξ]
    rw [← div_eq_mul_inv]
    exact (one_lt_div hδm_pos).mpr hlt_main
  have hξ_pos : 0 < ξ := zero_lt_one.trans hξ_gt1
  have hlog_ξ_eq : Real.log ξ =
      -(m : ℝ) * Real.log δ + (n : ℝ) * Real.log ε - Real.log (Real.sqrt b) := by
    dsimp [ξ]
    rw [Real.log_mul (div_pos hεn_pos hs_pos).ne' (inv_pos.mpr hδm_pos).ne',
      Real.log_div hεn_pos.ne' hs_pos.ne', Real.log_inv,
      Real.log_pow, Real.log_pow]
    ring
  have hlog_pos : 0 < Real.log ξ := Real.log_pos hξ_gt1
  have hlog_lt_sub : Real.log ξ < ξ - 1 :=
    Real.log_lt_sub_one_of_pos hξ_pos hξ_gt1.ne'
  -- Step 4: Eq. `eq:linearform`
  have hε_inv_bound : ε ^ (-(n : ℤ)) < (δ ^ m)⁻¹ / Real.sqrt b := by
    have hmul : Real.sqrt b * δ ^ m < ε ^ n := (lt_div_iff₀' hs_pos).mp hlt_main
    have hmul_pos : 0 < Real.sqrt b * δ ^ m := by positivity
    rw [neg_zpow_natCast_eq_inv n, div_eq_mul_inv (δ ^ m)⁻¹, ← mul_inv,
      mul_comm (δ ^ m) (Real.sqrt b)]
    exact inv_strictAnti₀ hmul_pos hmul
  have hcross_delta : ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹ / Real.sqrt b < (δ ^ m)⁻¹ ^ 2 / (b : ℝ) := by
    have h1 := div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_right hε_inv_bound (inv_pos.mpr hδm_pos)) hs_pos
    have h2 : ((δ ^ m)⁻¹ / Real.sqrt b) * (δ ^ m)⁻¹ / Real.sqrt b = (δ ^ m)⁻¹ ^ 2 / (b : ℝ) := by
      field_simp [hs_pos.ne', hδm_pos.ne']
      rw [Real.sq_sqrt hbR.le]
    exact h1.trans_eq h2
  have hξ_sub_lt : ξ - 1 < (1 + 1 / (b : ℝ)) * δ ^ (-2 * (m : ℤ)) := by
    rw [zpow_neg_two_mul_eq_inv_sq_pow]
    calc ξ - 1
        = (δ ^ m)⁻¹ ^ 2 + ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹ / Real.sqrt b := hquot_eq
      _ < (δ ^ m)⁻¹ ^ 2 + (δ ^ m)⁻¹ ^ 2 / (b : ℝ) := by linarith
      _ = (1 + 1 / (b : ℝ)) * (δ ^ m)⁻¹ ^ 2 := by ring
  have hlin_delta :
      Real.log ξ < (1 + 1 / (b : ℝ)) * δ ^ (-2 * (m : ℤ)) :=
    hlog_lt_sub.trans hξ_sub_lt
  -- Step 5: Eq. `eq:linearformbyeps`
  have hδ_inv_bound : (δ ^ m)⁻¹ < cOne b ε * Real.sqrt b * (ε ^ n)⁻¹ := by
    have h1 : ε ^ n < cOne b ε * Real.sqrt b * δ ^ m := by
      calc ε ^ n
          = (ε ^ n / Real.sqrt b) * Real.sqrt b := (div_mul_cancel₀ _ hs_pos.ne').symm
        _ < (cOne b ε * δ ^ m) * Real.sqrt b := mul_lt_mul_of_pos_right hub_c1 hs_pos
        _ = cOne b ε * Real.sqrt b * δ ^ m := by ring
    have h2 := mul_lt_mul_of_pos_right h1 (inv_pos.mpr hδm_pos)
    have h3 : (cOne b ε * Real.sqrt b * δ ^ m) * (δ ^ m)⁻¹ = cOne b ε * Real.sqrt b := by
      rw [mul_assoc, mul_inv_cancel₀ hδm_pos.ne', mul_one]
    rw [h3] at h2
    have h4 := mul_lt_mul_of_pos_right h2 (inv_pos.mpr hεn_pos)
    have h5 : (ε ^ n * (δ ^ m)⁻¹) * (ε ^ n)⁻¹ = (δ ^ m)⁻¹ := by
      rw [mul_right_comm, mul_inv_cancel₀ hεn_pos.ne', one_mul]
    rw [h5] at h4
    exact h4
  have hδ_inv_sq : (δ ^ m)⁻¹ ^ 2 < cOne b ε ^ 2 * (b : ℝ) * (ε ^ n)⁻¹ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hδ_inv_bound (inv_nonneg.mpr hδm_pos.le) (by decide : 2 ≠ 0)
    have hrhs : (cOne b ε * Real.sqrt b * (ε ^ n)⁻¹) ^ 2 =
        cOne b ε ^ 2 * (b : ℝ) * (ε ^ n)⁻¹ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hbR.le]
    exact hsq.trans_eq hrhs
  have hcross_eps : ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹ / Real.sqrt b < cOne b ε * (ε ^ n)⁻¹ ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hδ_inv_bound hε_inv_pos
    have h2 := div_lt_div_of_pos_right h1 hs_pos
    have hrhs : ε ^ (-(n : ℤ)) * (cOne b ε * Real.sqrt b * (ε ^ n)⁻¹) / Real.sqrt b =
        cOne b ε * (ε ^ n)⁻¹ ^ 2 := by
      rw [neg_zpow_natCast_eq_inv n]
      field_simp [hs_pos.ne', hεn_pos.ne']
    exact h2.trans_eq hrhs
  have hlin_eps :
      Real.log ξ < (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n : ℤ)) := by
    rw [zpow_neg_two_mul_eq_inv_sq_pow]
    have hsum : ξ - 1 < (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * (ε ^ n)⁻¹ ^ 2 := by
      calc ξ - 1
          = (δ ^ m)⁻¹ ^ 2 + ε ^ (-(n : ℤ)) * (δ ^ m)⁻¹ / Real.sqrt b := hquot_eq
        _ < cOne b ε ^ 2 * (b : ℝ) * (ε ^ n)⁻¹ ^ 2 + cOne b ε * (ε ^ n)⁻¹ ^ 2 := by linarith
        _ = (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * (ε ^ n)⁻¹ ^ 2 := by ring
    exact hlog_lt_sub.trans hsum
  rw [hlog_ξ_eq] at hlog_pos hlin_delta hlin_eps
  exact ⟨hepsdelta, hlt_main, hub_c1, hξ_sub_lt, hlog_pos, hlin_delta, hlin_eps⟩

/-- Power parameterization and linear-form bounds for any positive
solution `(x, y, z)` to `IsSimultaneousSol a b x y z` with `2 ≤ b < a`. -/
theorem simultaneousSol_power_params {a b x y z : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (hsol : IsSimultaneousSol a b x y z) :
    ¬ IsSquare (a : ℤ) ∧ ¬ IsSquare (b : ℤ) ∧
      ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
        (x : ℝ) = ((pellOneUnit a) ^ m + (pellOneUnit a) ^ (-(m : ℤ))) / 2 ∧
        (x : ℝ) = ((pellOneUnit b) ^ n - (pellOneUnit b) ^ (-(n : ℤ))) / (2 * Real.sqrt b) ∧
        (pellOneUnit a) ^ m < (pellOneUnit b) ^ n / Real.sqrt b ∧
        (pellOneUnit b) ^ n / Real.sqrt b <
          cOne b (pellOneUnit b) * (pellOneUnit a) ^ m ∧
        ((pellOneUnit b) ^ n / Real.sqrt b) * ((pellOneUnit a) ^ m)⁻¹ - 1 <
          (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m : ℤ)) ∧
        0 < -(m : ℝ) * Real.log (pellOneUnit a) + (n : ℝ) * Real.log (pellOneUnit b) -
          Real.log (Real.sqrt b) ∧
        -(m : ℝ) * Real.log (pellOneUnit a) + (n : ℝ) * Real.log (pellOneUnit b) -
          Real.log (Real.sqrt b) <
          (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m : ℤ)) ∧
        -(m : ℝ) * Real.log (pellOneUnit a) + (n : ℝ) * Real.log (pellOneUnit b) -
          Real.log (Real.sqrt b) <
          (cOne b (pellOneUnit b) ^ 2 * (b : ℝ) + cOne b (pellOneUnit b)) *
            (pellOneUnit b) ^ (-2 * (n : ℤ)) := by
  rcases isSimultaneousSol_iff.mp hsol with ⟨hx1, hy1, hz1, ha_eq, hb_eq⟩
  have hsq_a : ¬ IsSquare (a : ℤ) := not_isSquare_of_pell_one (by omega) hx1 hy1 ha_eq
  have hsq_b : ¬ IsSquare (b : ℤ) := not_isSquare_of_pell_one (by omega) hz1 hx1 hb_eq
  obtain ⟨m, hm1, _, hxm⟩ :=
    exists_pos_pellOne_power (d := (a : ℤ)) (u := (x : ℤ)) (v := (y : ℤ))
      (by exact_mod_cast (by omega : 2 ≤ a)) (by exact_mod_cast hx1) (by exact_mod_cast hy1) ha_eq
  obtain ⟨n, hn1, hadd_b, _⟩ :=
    exists_pos_pellOne_power (d := (b : ℤ)) (u := (z : ℤ)) (v := (x : ℤ))
      (by exact_mod_cast hb) (by exact_mod_cast hz1) (by exact_mod_cast hx1) hb_eq
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit (by exact_mod_cast hb) hsq_b
  have hadd_b' : (z : ℝ) + (x : ℝ) * Real.sqrt b = (pellOneUnit b) ^ n := by
    simpa using hadd_b
  have hsub_b : (z : ℝ) - (x : ℝ) * Real.sqrt b = (pellOneUnit b) ^ (-(n : ℤ)) := by
    have hmul : ((z : ℝ) + (x : ℝ) * Real.sqrt b) * ((z : ℝ) - (x : ℝ) * Real.sqrt b) = 1 := by
      have hbR : (z : ℝ) ^ 2 - (b : ℝ) * (x : ℝ) ^ 2 = 1 := by exact_mod_cast hb_eq
      nlinarith [Real.sq_sqrt hb_pos.le]
    rw [hadd_b'] at hmul
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_right hmul
  have hxn : (x : ℝ) =
      ((pellOneUnit b) ^ n - (pellOneUnit b) ^ (-(n : ℤ))) / (2 * Real.sqrt b) := by
    have hdiff :
        2 * Real.sqrt b * (x : ℝ) = (pellOneUnit b) ^ n - (pellOneUnit b) ^ (-(n : ℤ)) := by
      linarith [hadd_b', hsub_b]
    field_simp [hs_pos.ne']
    linarith
  have hxm_cast : (x : ℝ) = ((pellOneUnit a) ^ m + (pellOneUnit a) ^ (-(m : ℤ))) / 2 := by
    simpa using hxm
  have hδ_gt : 2 * Real.sqrt b < pellOneUnit a := by
    have hs_lt : Real.sqrt b < Real.sqrt a := Real.sqrt_lt_sqrt hb_pos.le (by exact_mod_cast hba)
    have hδa := two_mul_sqrt_lt_pellOneUnit (d := (a : ℤ))
      (by exact_mod_cast (by omega : 2 ≤ a)) hsq_a
    have hs_eq : Real.sqrt ((a : ℤ) : ℝ) = Real.sqrt a := by norm_cast
    linarith
  have hbounds := pell_diff_bounds_of_power_eq hb hm1 hn1 hδ_gt hε1 (hxm_cast.symm.trans hxn)
  exact ⟨hsq_a, hsq_b, m, n, hm1, hn1, hxm_cast, hxn, hbounds.2.1, hbounds.2.2.1,
    hbounds.2.2.2.1, hbounds.2.2.2.2.1, hbounds.2.2.2.2.2.1, hbounds.2.2.2.2.2.2⟩

/-! ### Section 3: Matveev Bound Analysis & Disproof of Literal `0.52` Bound -/

/-- **Counterexample to the literal `0.52` inequality in Section 3** (`main.tex`, line 301):
(1) At `b = 3` and `ε = pellOneUnit 3`, `log(c₁ √3) / log(2 √3) > 0.52` (in fact for all `b ≥ 3`);
(2) On the genuine simultaneous Pell solution `(a, b, x, y, z) = (120, 119, 11, 1, 120)` with
`m = 1`, the Matveev `j = 3` weight `|b₃| A₃ / A₁ = log b / log δ_a` exceeds `m + 0.52 = 1.52`. -/
theorem exists_not_line301_point52_bound :
    (0.52 < Real.log (cOne 3 (pellOneUnit 3) * Real.sqrt 3) / Real.log (2 * Real.sqrt 3)) ∧
      ∃ a b x y z : ℕ, 2 ≤ b ∧ b < a ∧ IsSimultaneousSol a b x y z ∧
        (0.52 + 1 : ℝ) < (4 * Real.log (Real.sqrt b)) / (2 * Real.log (pellOneUnit a)) := by
  constructor
  · have hns3 : ¬ IsSquare (3 : ℤ) := by
      rintro ⟨k, hk⟩
      have hk_le : k ≤ 2 := by nlinarith
      have hk_ge : -2 ≤ k := by nlinarith
      interval_cases k <;> omega
    have hsol3 : (2 : ℤ) ^ 2 - (3 : ℤ) * (1 : ℤ) ^ 2 = 1 := by decide
    obtain ⟨m3, hm3, hadd3, _⟩ := exists_pos_pellOne_power (d := 3) (u := 2) (v := 1)
      (by decide) (by decide) (by decide) hsol3
    have hε1 : 1 < pellOneUnit 3 := one_lt_pellOneUnit (by decide) hns3
    have hε_le : pellOneUnit 3 ≤ (2 : ℝ) + Real.sqrt 3 := by
      have hpow : pellOneUnit 3 ≤ pellOneUnit 3 ^ m3 := le_self_pow₀ hε1.le (by omega)
      have hadd3' : (2 : ℝ) + Real.sqrt 3 = pellOneUnit 3 ^ m3 := by simpa using hadd3
      linarith
    have hs3_lt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hε_lt4 : pellOneUnit 3 < 4 := by linarith
    have hε_pos : 0 < pellOneUnit 3 := zero_lt_one.trans hε1
    have hc1_gt : (1.12 : ℝ) < cOne 3 (pellOneUnit 3) := by
      rw [cOne_def]
      have hdiv : (1 : ℝ) / 24 < 1 / (2 * (3 : ℕ) * pellOneUnit 3) :=
        one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
      norm_num at hdiv ⊢
      linarith
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have h2s3_gt1 : 1 < 2 * Real.sqrt 3 := by
      have : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hlog_den_pos : 0 < Real.log (2 * Real.sqrt 3) := Real.log_pos h2s3_gt1
    have hpow_nat : (2 * Real.sqrt 3) ^ 13 < (1.12 * Real.sqrt 3) ^ 25 := by
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hl : (2 * Real.sqrt 3) ^ 13 = (2 ^ 13 * 3 ^ 6 : ℝ) * Real.sqrt 3 := by
        calc (2 * Real.sqrt 3) ^ 13
            = 2 ^ 13 * (Real.sqrt 3 ^ 2) ^ 6 * Real.sqrt 3 := by ring
          _ = (2 ^ 13 * 3 ^ 6 : ℝ) * Real.sqrt 3 := by rw [hsq3]
      have hr : (1.12 * Real.sqrt 3) ^ 25 = (1.12 ^ 25 * 3 ^ 12 : ℝ) * Real.sqrt 3 := by
        calc (1.12 * Real.sqrt 3) ^ 25
            = 1.12 ^ 25 * (Real.sqrt 3 ^ 2) ^ 12 * Real.sqrt 3 := by ring
          _ = (1.12 ^ 25 * 3 ^ 12 : ℝ) * Real.sqrt 3 := by rw [hsq3]
      rw [hl, hr]
      refine mul_lt_mul_of_pos_right ?_ hs3_pos
      norm_num
    have hpow_lt : (2 * Real.sqrt 3) ^ 13 < (cOne 3 (pellOneUnit 3) * Real.sqrt 3) ^ 25 :=
      hpow_nat.trans (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hc1_gt hs3_pos) (by positivity)
        (by decide))
    have hlog_lt := Real.log_lt_log (by positivity) hpow_lt
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    rw [lt_div_iff₀ hlog_den_pos]
    norm_num at hlog_lt ⊢
    linarith
  · refine ⟨120, 119, 11, 1, 120, by decide, by decide, by decide, ?_⟩
    have hns120 : ¬ IsSquare (120 : ℤ) := by
      rintro ⟨k, hk⟩
      have hk_le : k ≤ 11 := by nlinarith
      have hk_ge : -11 ≤ k := by nlinarith
      interval_cases k <;> omega
    have hsol120 : (11 : ℤ) ^ 2 - (120 : ℤ) * (1 : ℤ) ^ 2 = 1 := by decide
    obtain ⟨m0, hm0, hadd0, _⟩ := exists_pos_pellOne_power (d := 120) (u := 11) (v := 1)
      (by decide) (by decide) (by decide) hsol120
    have hδ1 : 1 < pellOneUnit 120 := one_lt_pellOneUnit (by decide) hns120
    have hδ_pos : 0 < pellOneUnit 120 := zero_lt_one.trans hδ1
    have hδ_le : pellOneUnit 120 ≤ (11 : ℝ) + Real.sqrt 120 := by
      have hpow : pellOneUnit 120 ≤ pellOneUnit 120 ^ m0 := le_self_pow₀ hδ1.le (by omega)
      have hadd0' : (11 : ℝ) + Real.sqrt 120 = pellOneUnit 120 ^ m0 := by simpa using hadd0
      linarith
    have hs120_lt : Real.sqrt 120 < 11 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hδ_lt22 : pellOneUnit 120 < 22 := by linarith
    have hlogδ_pos : 0 < Real.log (pellOneUnit 120) := Real.log_pos hδ1
    have hlog_cmp : 19 * Real.log 22 < 25 * Real.log (Real.sqrt 119) := by
      have hsq119 : Real.sqrt 119 ^ 2 = 119 := Real.sq_sqrt (by norm_num)
      have h19 : (22 : ℝ) ^ 38 < (119 : ℝ) ^ 25 := by norm_num
      have hpow : (22 : ℝ) ^ 19 < (Real.sqrt 119) ^ 25 := by
        have hsq_pos : 0 < (Real.sqrt 119) ^ 25 := by positivity
        nlinarith [pow_two (Real.sqrt 119 ^ 25),
          show (Real.sqrt 119 ^ 25) ^ 2 = (119 : ℝ) ^ 25 by
            rw [← pow_mul, mul_comm 25 2, pow_mul, hsq119],
          show ((22 : ℝ) ^ 19) ^ 2 = (22 : ℝ) ^ 38 by ring]
      have hl := Real.log_lt_log (by positivity) hpow
      rwa [Real.log_pow, Real.log_pow] at hl
    have hlog_δ_lt : Real.log (pellOneUnit 120) < Real.log 22 :=
      Real.log_lt_log hδ_pos hδ_lt22
    have hden_pos : 0 < 2 * Real.log (pellOneUnit 120) := by positivity
    refine (lt_div_iff₀ hden_pos).mpr ?_
    push_cast
    nlinarith

/-- Sharp upper bound `log(1 + 1/b) / log δ < 0.39` (`main.tex`, line 309) for `b ≥ 2` and
`δ > 2 √b`. -/
lemma log_one_add_inv_div_lt_039 {b : ℕ} (hb : 2 ≤ b) {δ : ℝ} (hδ : 2 * Real.sqrt b < δ) :
    Real.log (1 + 1 / (b : ℝ)) / Real.log δ < 0.39 := by
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb_pos : (0 : ℝ) < b := by linarith
  have hs_ge : Real.sqrt 2 ≤ Real.sqrt b := Real.sqrt_le_sqrt hb2
  have h2s2_gt1 : 1 < 2 * Real.sqrt 2 := by
    have : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  have hlog2s2_pos : 0 < Real.log (2 * Real.sqrt 2) := Real.log_pos h2s2_gt1
  have hlogδ_ge : Real.log (2 * Real.sqrt 2) < Real.log δ :=
    Real.log_lt_log (by positivity) (by linarith)
  have hnum_le : Real.log (1 + 1 / (b : ℝ)) ≤ Real.log (3 / 2 : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    have hinv : 1 / (b : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hb2
    linarith
  have hbase : Real.log (3 / 2 : ℝ) < 0.39 * Real.log (2 * Real.sqrt 2) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hnum_lt : (3 : ℝ) ^ 200 < (2 : ℝ) ^ 200 * (2 : ℝ) ^ 117 := by norm_num
    have h200 : ((3 / 2 : ℝ) ^ 100) ^ 2 < ((2 * Real.sqrt 2) ^ 39) ^ 2 := by
      have hl : ((3 / 2 : ℝ) ^ 100) ^ 2 = (3 : ℝ) ^ 200 / (2 : ℝ) ^ 200 := by ring
      have hr : ((2 * Real.sqrt 2) ^ 39) ^ 2 = (2 : ℝ) ^ 117 := by
        calc ((2 * Real.sqrt 2) ^ 39) ^ 2
            = 2 ^ 78 * (Real.sqrt 2 ^ 2) ^ 39 := by ring
          _ = 2 ^ 78 * 2 ^ 39 := by rw [hsq2]
          _ = (2 : ℝ) ^ 117 := by ring
      rw [hl, hr, div_lt_iff₀ (by positivity)]
      linarith
    have h100 : (3 / 2 : ℝ) ^ 100 < (2 * Real.sqrt 2) ^ 39 := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3 / 2) 100,
        pow_pos (by positivity : 0 < 2 * Real.sqrt 2) 39]
    have hl := Real.log_lt_log (by positivity) h100
    rw [Real.log_pow, Real.log_pow] at hl
    norm_num at hl ⊢
    linarith
  rw [div_lt_iff₀ (hlog2s2_pos.trans hlogδ_ge)]
  linarith

private lemma sqrt_intCast_mem_adjoin_pellOneUnit {d : ℤ} (hd : 2 ≤ d) (hsq : ¬ IsSquare d) :
    Real.sqrt d ∈ ℚ⟮pellOneUnit d⟯ := by
  by_cases hs : Pell.fundSign d = 1
  · have hadd : pellOneUnit d = (Pell.fundX d : ℝ) + (Pell.fundY d : ℝ) * Real.sqrt d := by
      simp [pellOneUnit_def, hs, Pell.fundUnit_def]
    have hy_ne : (Pell.fundY d : ℝ) ≠ 0 := by
      exact_mod_cast (by linarith [Pell.one_le_fundY hd hsq] : Pell.fundY d ≠ 0)
    have heq : Real.sqrt d = (pellOneUnit d - (Pell.fundX d : ℝ)) / (Pell.fundY d : ℝ) := by
      field_simp [hy_ne]; linarith
    rw [heq]
    exact div_mem (sub_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
      (intCast_mem _ _)) (intCast_mem _ _)
  · have hadd2 : pellOneUnit d =
        (Pell.pellX d 2 : ℝ) + (Pell.pellY d 2 : ℝ) * Real.sqrt d := by
      rw [pellOneUnit_def, ite_eq_right_iff.mpr (fun h ↦ (hs h).elim)]
      exact (Pell.pellX_add_pellY_mul_sqrt (by omega : 0 ≤ d) 2).symm
    have hy_ne : (Pell.pellY d 2 : ℝ) ≠ 0 := by
      exact_mod_cast (by linarith [Pell.one_le_pellY hd hsq (by decide : 1 ≤ 2)] :
        Pell.pellY d 2 ≠ 0)
    have heq : Real.sqrt d =
        (pellOneUnit d - (Pell.pellX d 2 : ℝ)) / (Pell.pellY d 2 : ℝ) := by
      field_simp [hy_ne]; linarith
    rw [heq]
    exact div_mem (sub_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
      (intCast_mem _ _)) (intCast_mem _ _)

/-- `Real.sqrt d` lies in `ℚ⟮pellOneUnit d⟯` for any nonsquare natural number `d ≥ 2`. -/
lemma sqrt_mem_adjoin_pellOneUnit {d : ℕ} (hd : 2 ≤ d) (hsq : ¬ IsSquare (d : ℤ)) :
    Real.sqrt d ∈ ℚ⟮pellOneUnit d⟯ := by
  have h : Real.sqrt ((d : ℤ) : ℝ) ∈ ℚ⟮pellOneUnit (d : ℤ)⟯ :=
    sqrt_intCast_mem_adjoin_pellOneUnit (by exact_mod_cast hd) hsq
  simpa using h

/-- For every `d : ℕ`, `NumberField.absLogHeight₁ (Real.sqrt d) = Real.log (Real.sqrt d)`. -/
lemma absLogHeight₁_sqrt (d : ℕ) :
    NumberField.absLogHeight₁ (Real.sqrt d) = Real.log (Real.sqrt d) := by
  have h2 := NumberField.absLogHeight₁_pow (Real.sqrt d) 2
  rw [Real.sq_sqrt (Nat.cast_nonneg d), NumberField.absLogHeight₁_natCast] at h2
  have hs := Real.log_sqrt (Nat.cast_nonneg d)
  push_cast at h2
  linarith

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  nlinarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hlt := Real.log_lt_log (Real.exp_pos _) exp_half_lt_two
  rwa [Real.log_exp] at hlt

/-- Matveev's explicit lower bound constant `K(b)` (without the `1 + log B` factor) over
`E = ℚ⟮pellOneUnit a, pellOneUnit b⟯` with `D ≤ 4`. -/
noncomputable def matveevCoeffConst (b : ℕ) : ℝ :=
  1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) *
    (2 * (2 * Real.log (pellOneUnit b)) * (4 * Real.log (Real.sqrt b)))

/-- Definitional formula for `matveevCoeffConst`. -/
lemma matveevCoeffConst_def (b : ℕ) :
    matveevCoeffConst b =
      1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) *
        (2 * (2 * Real.log (pellOneUnit b)) * (4 * Real.log (Real.sqrt b))) :=
  rfl

/-- Positivity of `matveevCoeffConst b` for nonsquare `b ≥ 2`. -/
lemma matveevCoeffConst_pos {b : ℕ} (hb : 2 ≤ b) (hsq_b : ¬ IsSquare (b : ℤ)) :
    0 < matveevCoeffConst b := by
  rw [matveevCoeffConst_def]
  have hbR : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hlogε : 0 < Real.log (pellOneUnit b) :=
    Real.log_pos (one_lt_pellOneUnit (by exact_mod_cast hb) hsq_b)
  have hs1 : 1 < Real.sqrt b := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hlog_sb : 0 < Real.log (Real.sqrt b) := Real.log_pos hs1
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hrpow : 0 < (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  positivity

/-- Single-solution Matveev bound: applying
`PaperLib.Real.mul_log_sub_log_lt_of_matveev` to `\label{eq:linearform}` over
`E = ℚ⟮pellOneUnit a, pellOneUnit b⟯` (`D ≤ 4`) gives
`2 * m < matveevCoeffConst b * (1 + Real.log B) + 0.39` whenever `m ≤ B` and `n ≤ B`. -/
theorem single_solution_matveev_bound {a b m n : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (hsq_a : ¬ IsSquare (a : ℤ)) (hsq_b : ¬ IsSquare (b : ℤ))
    (hm : 1 ≤ m)
    (hdiff : (pellOneUnit a) ^ m < (pellOneUnit b) ^ n / Real.sqrt b)
    (hξ_ub : ((pellOneUnit b) ^ n / Real.sqrt b) * ((pellOneUnit a) ^ m)⁻¹ - 1 <
      (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m : ℤ)))
    {B : ℝ} (hmB : (m : ℝ) ≤ B) (hnB : (n : ℝ) ≤ B) :
    2 * (m : ℝ) < matveevCoeffConst b * (1 + Real.log B) + 0.39 := by
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  obtain ⟨_, hfin_a, _, hht_a⟩ := pellOneUnit_quadratic_props ha2 hsq_a
  obtain ⟨_, hfin_b, _, hht_b⟩ := pellOneUnit_quadratic_props hb2 hsq_b
  let Ea := ℚ⟮pellOneUnit a⟯
  let Eb := ℚ⟮pellOneUnit b⟯
  let E : IntermediateField ℚ ℝ := Ea ⊔ Eb
  have hfin_a_fin : FiniteDimensional ℚ Ea :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_a]; decide)
  have hfin_b_fin : FiniteDimensional ℚ Eb :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_b]; decide)
  have hfin_E : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_sup Ea Eb
  have hD_pos : 1 ≤ Module.finrank ℚ E := Module.finrank_pos
  have hD_le4 : Module.finrank ℚ E ≤ 4 := by
    calc Module.finrank ℚ E
        ≤ Module.finrank ℚ Ea * Module.finrank ℚ Eb := IntermediateField.finrank_sup_le Ea Eb
      _ = 2 * 2 := by rw [hfin_a, hfin_b]
      _ = 4 := by norm_num
  have hD_le4R : (Module.finrank ℚ E : ℝ) ≤ 4 := by exact_mod_cast hD_le4
  have hD_posR : (1 : ℝ) ≤ Module.finrank ℚ E := by exact_mod_cast hD_pos
  have hmem_a : pellOneUnit a ∈ E :=
    (le_sup_left : Ea ≤ E) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hmem_b : pellOneUnit b ∈ E :=
    (le_sup_right : Eb ≤ E) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  have hmem_sb : Real.sqrt b ∈ E :=
    (le_sup_right : Eb ≤ E) (sqrt_mem_adjoin_pellOneUnit hb hsq_b)
  let γ : Fin 3 → E := ![⟨pellOneUnit a, hmem_a⟩, ⟨pellOneUnit b, hmem_b⟩, ⟨Real.sqrt b, hmem_sb⟩]
  let bexp : Fin 3 → ℤ := ![-(m : ℤ), (n : ℤ), -1]
  let A : Fin 3 → ℝ :=
    ![2 * Real.log (pellOneUnit a), 2 * Real.log (pellOneUnit b), 4 * Real.log (Real.sqrt b)]
  have hδ_gt : 2 * Real.sqrt b < pellOneUnit a := by
    have hbR : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hs_lt : Real.sqrt b < Real.sqrt a := Real.sqrt_lt_sqrt hbR (by exact_mod_cast hba)
    have hδa := two_mul_sqrt_lt_pellOneUnit ha2 hsq_a
    have hs_eq : Real.sqrt ((a : ℤ) : ℝ) = Real.sqrt a := by norm_cast
    linarith
  have hδ1 : 1 < pellOneUnit a := one_lt_pellOneUnit ha2 hsq_a
  have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit hb2 hsq_b
  have hδ_pos : 0 < pellOneUnit a := zero_lt_one.trans hδ1
  have hε_pos : 0 < pellOneUnit b := zero_lt_one.trans hε1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have h2log2 : (1 : ℝ) < 2 * Real.log 2 := by linarith [half_lt_log_two]
  have hlogδ_pos : 0 < Real.log (pellOneUnit a) := Real.log_pos hδ1
  have hlogε_pos : 0 < Real.log (pellOneUnit b) := Real.log_pos hε1
  have hlog_sb_pos : 0 < Real.log (Real.sqrt b) := by
    rw [Real.log_sqrt hb_pos.le]
    have : Real.log 2 ≤ Real.log b := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
    linarith
  have hγ_pos : ∀ i : Fin 3, 0 < (γ i : ℝ) := by
    intro i; fin_cases i
    · exact hδ_pos
    · exact hε_pos
    · exact hs_pos
  have hΛ_eq : PaperLib.Real.mulLinearFormSubOne bexp (fun i ↦ (γ i : ℝ)) =
      ((pellOneUnit b) ^ n / Real.sqrt b) * ((pellOneUnit a) ^ m)⁻¹ - 1 := by
    rw [PaperLib.Real.mulLinearFormSubOne_def, Fin.prod_univ_three]
    simp only [γ, bexp, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_neg, zpow_natCast]
    norm_num
    ring
  have hΛ_pos : 0 < PaperLib.Real.mulLinearFormSubOne bexp (fun i ↦ (γ i : ℝ)) := by
    rw [hΛ_eq, ← div_eq_mul_inv, sub_pos, one_lt_div (pow_pos hδ_pos m)]
    exact hdiff
  have hΛ_ne : PaperLib.Real.mulLinearFormSubOne bexp (fun i ↦ (γ i : ℝ)) ≠ 0 := hΛ_pos.ne'
  have hB_bound : ∀ i : Fin 3, |(bexp i : ℝ)| ≤ B := by
    intro i; fin_cases i
    · change |(bexp 0 : ℝ)| ≤ B
      simp only [bexp, Matrix.cons_val_zero, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
      exact hmB
    · change |(bexp 1 : ℝ)| ≤ B
      simp only [bexp, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_natCast, Nat.abs_cast]
      exact hnB
    · change |((-1 : ℤ) : ℝ)| ≤ B
      norm_num
      exact (by exact_mod_cast hm : (1 : ℝ) ≤ m).trans hmB
  have hA_bound : ∀ i : Fin 3,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i : ℝ))
        (max |Real.log (γ i : ℝ)| 0.16) ≤ A i := by
    have hlog2_le_b : Real.log 2 ≤ Real.log b :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hb)
    have h2log_sb : 0.16 ≤ 2 * Real.log (Real.sqrt b) := by
      rw [Real.log_sqrt hb_pos.le]; linarith
    have hlogδ_ge : Real.log (Real.sqrt b) < Real.log (pellOneUnit a) :=
      Real.log_lt_log hs_pos (by linarith)
    have hlogε_ge : Real.log (Real.sqrt b) < Real.log (pellOneUnit b) := by
      have hε_gt := two_mul_sqrt_lt_pellOneUnit hb2 hsq_b
      have hs_eq : Real.sqrt ((b : ℤ) : ℝ) = Real.sqrt b := by norm_cast
      exact Real.log_lt_log hs_pos (by linarith)
    intro i; fin_cases i
    · change max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (pellOneUnit a))
        (max |Real.log (pellOneUnit a)| 0.16) ≤ 2 * Real.log (pellOneUnit a)
      rw [hht_a, abs_of_pos hlogδ_pos]
      refine max_le ?_ (max_le (by linarith) (by linarith))
      nlinarith
    · change max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (pellOneUnit b))
        (max |Real.log (pellOneUnit b)| 0.16) ≤ 2 * Real.log (pellOneUnit b)
      rw [hht_b, abs_of_pos hlogε_pos]
      refine max_le ?_ (max_le (by linarith) (by linarith))
      nlinarith
    · change max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (Real.sqrt b))
        (max |Real.log (Real.sqrt b)| 0.16) ≤ 4 * Real.log (Real.sqrt b)
      rw [absLogHeight₁_sqrt b, abs_of_pos hlog_sb_pos]
      refine max_le ?_ (max_le (by linarith) (by linarith))
      nlinarith
  have hub_mat :
      |PaperLib.Real.mulLinearFormSubOne bexp (fun i ↦ (γ i : ℝ))| ≤
        (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-(2 * (m : ℝ))) := by
    rw [abs_of_pos hΛ_pos, hΛ_eq]
    have hpow_eq : (pellOneUnit a) ^ (-2 * (m : ℤ)) = (pellOneUnit a) ^ (-(2 * (m : ℝ))) := by
      rw [show (-2 * (m : ℤ) : ℤ) = -((2 * m : ℕ) : ℤ) by push_cast; ring,
        ← Real.rpow_intCast (pellOneUnit a)]
      push_cast; ring_nf
    exact hξ_ub.le.trans_eq (by rw [hpow_eq])
  have hmat := PaperLib.Real.mul_log_sub_log_lt_of_matveev E hγ_pos hΛ_ne hB_bound hA_bound
    (by positivity : 0 < 1 + 1 / (b : ℝ)) hδ_pos hub_mat
  have hrhs_le :
      PaperLib.Real.matveevLowerBoundRHS 3 (Module.finrank ℚ E) B A ≤
        matveevCoeffConst b * (1 + Real.log B) * Real.log (pellOneUnit a) := by
    rw [PaperLib.Real.matveevLowerBoundRHS_def, matveevCoeffConst_def, Fin.prod_univ_three]
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hD_sq_le : (Module.finrank ℚ E : ℝ) ^ 2 ≤ 16 := by nlinarith
    have hlogD_le : 1 + Real.log (Module.finrank ℚ E : ℝ) ≤ 1 + Real.log 4 := by
      gcongr
    have hprod_le :
        1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
          (1 + Real.log (Module.finrank ℚ E : ℝ)) ≤
        1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) := by
      have hconst_pos : (0 : ℝ) ≤ 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) := by positivity
      have hlogD_pos : 0 ≤ 1 + Real.log (Module.finrank ℚ E : ℝ) := by
        linarith [Real.log_nonneg hD_posR]
      calc 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
            (1 + Real.log (Module.finrank ℚ E : ℝ))
          ≤ 1.4 * 30 ^ (3 + 3) * (3 : ℝ) ^ (4.5 : ℝ) * 16 *
            (1 + Real.log (Module.finrank ℚ E : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ hlogD_pos
              exact mul_le_mul_of_nonneg_left hD_sq_le hconst_pos
        _ ≤ 1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4) := by
              gcongr
    have hB1 : 1 ≤ B := (by exact_mod_cast hm : (1 : ℝ) ≤ m).trans hmB
    have hlogB_nn : 0 ≤ 1 + Real.log B := by linarith [Real.log_nonneg hB1]
    have hmul_tail :
        0 ≤ (1 + Real.log B) *
          (2 * Real.log (pellOneUnit a) * (2 * Real.log (pellOneUnit b)) *
            (4 * Real.log (Real.sqrt b))) := by positivity
    calc 1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ E : ℝ) ^ 2 *
          (1 + Real.log (Module.finrank ℚ E : ℝ)) * (1 + Real.log B) *
          (2 * Real.log (pellOneUnit a) * (2 * Real.log (pellOneUnit b)) *
            (4 * Real.log (Real.sqrt b)))
        ≤ (1.4 * 30 ^ 6 * (3 : ℝ) ^ (4.5 : ℝ) * 16 * (1 + Real.log 4)) *
          ((1 + Real.log B) *
            (2 * Real.log (pellOneUnit a) * (2 * Real.log (pellOneUnit b)) *
              (4 * Real.log (Real.sqrt b)))) := by
          rw [mul_assoc (1.4 * 30 ^ (3 + 3) * ((3 : ℕ) : ℝ) ^ (4.5 : ℝ) *
            (Module.finrank ℚ E : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ E : ℝ)))]
          push_cast
          exact mul_le_mul_of_nonneg_right hprod_le hmul_tail
      _ = matveevCoeffConst b * (1 + Real.log B) * Real.log (pellOneUnit a) := by
          rw [matveevCoeffConst_def]; ring
  have hcomb :
      2 * (m : ℝ) * Real.log (pellOneUnit a) - Real.log (1 + 1 / (b : ℝ)) <
        matveevCoeffConst b * (1 + Real.log B) * Real.log (pellOneUnit a) := by
    have hmul : (2 * (m : ℝ)) * Real.log (pellOneUnit a) =
        2 * (m : ℝ) * Real.log (pellOneUnit a) := by ring
    linarith
  have hdiv := (div_lt_div_iff_of_pos_right hlogδ_pos).mpr hcomb
  rw [sub_div, mul_div_cancel_right₀ _ hlogδ_pos.ne',
    mul_div_cancel_right₀ _ hlogδ_pos.ne'] at hdiv
  have h039 := log_one_add_inv_div_lt_039 hb hδ_gt
  linarith

private lemma lt_add_mul_log_of_two_mul_lt_log_add {m K W : ℝ} (hm : 0 < m) (hK : 0 < K)
    (hW : 1 ≤ W) (hlt : 2 * m < K * (1 + Real.log (m * W)) + 0.39) :
    m < K * Real.log (K * W) + 0.39 := by
  have hlog_sub : Real.log (m * W) ≤ m / K + Real.log (K * W) - 1 := by
    have hpos : 0 < (m * W) / (K * W) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hpos
    rw [Real.log_div (by positivity) (by positivity),
      show (m * W) / (K * W) = m / K by field_simp [hK.ne', (zero_lt_one.trans_le hW).ne']] at h1
    linarith
  have hmul_le : K * (1 + Real.log (m * W)) ≤ m + K * Real.log (K * W) := by
    calc K * (1 + Real.log (m * W))
        ≤ K * (m / K + Real.log (K * W)) := mul_le_mul_of_nonneg_left (by linarith) hK.le
      _ = m + K * Real.log (K * W) := by rw [mul_add, mul_div_cancel₀ m hK.ne']
  linarith

/-- Explicit constant `c_m(b, n₁)` bounding both `m₁` and `m₂` purely in terms of `b` and `n₁`
via `single_solution_matveev_bound` whenever `(m₁, n₁)` is a positive solution to Eq. `eq:pell`. -/
lemma single_solution_m_bound_of_n1 {a b m n m₁ n₁ : ℕ} (hb : 2 ≤ b) (hba : b < a)
    (hsq_a : ¬ IsSquare (a : ℤ)) (hsq_b : ¬ IsSquare (b : ℤ))
    (hm : 1 ≤ m)
    (hdiff : (pellOneUnit a) ^ m < (pellOneUnit b) ^ n / Real.sqrt b)
    (hub_c1 : (pellOneUnit b) ^ n / Real.sqrt b < cOne b (pellOneUnit b) * (pellOneUnit a) ^ m)
    (hξ_ub : ((pellOneUnit b) ^ n / Real.sqrt b) * ((pellOneUnit a) ^ m)⁻¹ - 1 <
      (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m : ℤ)))
    (h1_lt : (pellOneUnit a) ^ m₁ < (pellOneUnit b) ^ n₁ / Real.sqrt b)
    (hm₁ : 1 ≤ m₁) (hn₁ : 1 ≤ n₁) :
    (m : ℝ) < matveevCoeffConst b *
      Real.log (matveevCoeffConst b *
        ((n₁ : ℝ) +
          Real.log (cOne b (pellOneUnit b) * Real.sqrt b) / Real.log (pellOneUnit b) + 2)) +
      0.39 := by
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hδ1 : 1 < pellOneUnit a := one_lt_pellOneUnit ha2 hsq_a
  have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit hb2 hsq_b
  have hδ_pos : 0 < pellOneUnit a := zero_lt_one.trans hδ1
  have hε_pos : 0 < pellOneUnit b := zero_lt_one.trans hε1
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hlogδ_pos : 0 < Real.log (pellOneUnit a) := Real.log_pos hδ1
  have hlogε_pos : 0 < Real.log (pellOneUnit b) := Real.log_pos hε1
  have hc1_gt1 : 1 < cOne b (pellOneUnit b) := one_lt_cOne (by omega) hε_pos
  have hs_ge1 : (1 : ℝ) < Real.sqrt b := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
  have hc1s_gt1 : 1 < cOne b (pellOneUnit b) * Real.sqrt b := by nlinarith
  have hlog_c1s_pos : 0 < Real.log (cOne b (pellOneUnit b) * Real.sqrt b) := Real.log_pos hc1s_gt1
  have hratio_lt : Real.log (pellOneUnit a) / Real.log (pellOneUnit b) < (n₁ : ℝ) := by
    have h1 : (pellOneUnit a) ^ (1 : ℕ) ≤ (pellOneUnit a) ^ m₁ := pow_le_pow_right₀ hδ1.le hm₁
    rw [pow_one] at h1
    have h2 : pellOneUnit a < (pellOneUnit b) ^ n₁ / Real.sqrt b := h1.trans_lt h1_lt
    have h3 : pellOneUnit a < (pellOneUnit b) ^ n₁ := by
      have hdiv_lt : (pellOneUnit b) ^ n₁ / Real.sqrt b < (pellOneUnit b) ^ n₁ :=
        div_lt_self (pow_pos hε_pos n₁) hs_ge1
      exact h2.trans hdiv_lt
    have hlog := Real.log_lt_log hδ_pos h3
    rw [Real.log_pow] at hlog
    exact (div_lt_iff₀ hlogε_pos).mpr hlog
  have hn_le : (n : ℝ) ≤ (m : ℝ) * (Real.log (pellOneUnit a) / Real.log (pellOneUnit b)) +
      Real.log (cOne b (pellOneUnit b) * Real.sqrt b) / Real.log (pellOneUnit b) := by
    have hmul : (pellOneUnit b) ^ n <
        cOne b (pellOneUnit b) * Real.sqrt b * (pellOneUnit a) ^ m := by
      have h := mul_lt_mul_of_pos_right hub_c1 hs_pos
      rw [div_mul_cancel₀ _ hs_pos.ne'] at h
      linarith
    have hlog := Real.log_lt_log (pow_pos hε_pos n) hmul
    rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos hδ_pos m).ne', Real.log_pow] at hlog
    have hdiv := (div_lt_div_iff_of_pos_right hlogε_pos).mpr hlog
    rw [mul_div_cancel_right₀ _ hlogε_pos.ne', add_div] at hdiv
    have heq : (m : ℝ) * Real.log (pellOneUnit a) / Real.log (pellOneUnit b) =
        (m : ℝ) * (Real.log (pellOneUnit a) / Real.log (pellOneUnit b)) := by ring
    linarith
  set W : ℝ := (n₁ : ℝ) + Real.log (cOne b (pellOneUnit b) * Real.sqrt b) /
      Real.log (pellOneUnit b) + 2
  have hW_ge2 : 2 ≤ W := by
    dsimp [W]
    have h1 : (0 : ℝ) ≤ Real.log (cOne b (pellOneUnit b) * Real.sqrt b) /
        Real.log (pellOneUnit b) := by positivity
    have h2 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
    linarith
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_le_mW : (n : ℝ) ≤ (m : ℝ) * W := by
    have hmul_le : (m : ℝ) * (Real.log (pellOneUnit a) / Real.log (pellOneUnit b)) +
        Real.log (cOne b (pellOneUnit b) * Real.sqrt b) / Real.log (pellOneUnit b) ≤
        (m : ℝ) * W := by
      have hstep := mul_le_mul_of_nonneg_left hratio_lt.le hm_pos.le
      have hc1s_nonneg : (0 : ℝ) ≤ Real.log (cOne b (pellOneUnit b) * Real.sqrt b) /
          Real.log (pellOneUnit b) := by positivity
      dsimp [W]
      nlinarith
    exact hn_le.trans hmul_le
  have hm_le_mW : (m : ℝ) ≤ (m : ℝ) * W := by nlinarith
  have hmat := single_solution_matveev_bound hb hba hsq_a hsq_b hm hdiff hξ_ub hm_le_mW hn_le_mW
  exact lt_add_mul_log_of_two_mul_lt_log_add hm_pos (matveevCoeffConst_pos hb hsq_b)
    (by linarith) hmat

end Papers.arxiv_2406_06191
