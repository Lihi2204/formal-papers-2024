module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.MainTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.RealSqrt
import TauCeti.NumberTheory.Height.NumberField

/-!
# Two-Solution Elimination and Main Theorem on Unique Solvability

This module completes the proof of Theorem 1.2 in Section 3 of Hilgart and
Ziegler (`arXiv:2406.06191v1`): multiplicative independence of `pellOneUnit b` and `√b`,
elimination of `log δ_a` between two solutions, the effective upper bound `n₁ < C_{n₁}(b)` via
Laurent–Mignotte–Nesterenko, and existence of the effective threshold `a₀` above which
`x^2 - a y^2 = 1` and `z^2 - b x^2 = 1` have at most one positive integer solution.

## Main declarations

- `Papers.arxiv_2406_06191.isMulIndepPair_pellOneUnit_sqrt`:
  multiplicative independence of `pellOneUnit b` and `Real.sqrt b` for nonsquare `b ≥ 2`.
- `Papers.arxiv_2406_06191.two_solutions_linearForm_noDelta`:
  two-solution elimination (`\label{eq:linearform_noDelta}` and `\label{eq:n2_bound}`).
- `Papers.arxiv_2406_06191.exists_n1_bound_of_two_solutions`:
  effective upper bound `n₁ < C_{n₁}(b)` depending only on `b`.
- `Papers.arxiv_2406_06191.exists_a0_atMostOneSolution`:
  main finiteness theorem: for every `b ≥ 2`, there exists `a₀ > b` such
  that `AtMostOneSolution a b` holds for all `a ≥ a₀`.
-/

@[expose] public section

open Real IntermediateField

namespace Papers.arxiv_2406_06191

/-! ### Multiplicative Independence and Two-Solution Elimination -/

private lemma not_isIntegral_int_sqrt_pow {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) :
    ¬ IsIntegral ℤ ((Real.sqrt b) ^ (-((2 * k : ℕ) : ℤ))) := by
  intro hint
  have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hpow : (Real.sqrt b) ^ (-((2 * k : ℕ) : ℤ)) = ((b : ℚ) ^ (-(k : ℤ)) : ℚ) := by
    rw [zpow_neg, zpow_natCast, pow_mul, Real.sq_sqrt hb_nn]
    push_cast
    rw [zpow_neg, zpow_natCast]
  rw [hpow,
    show (((b : ℚ) ^ (-(k : ℤ)) : ℚ) : ℝ) = algebraMap ℚ ℝ ((b : ℚ) ^ (-(k : ℤ))) by simp]
    at hint
  have hq : IsIntegral ℤ ((b : ℚ) ^ (-(k : ℤ))) :=
    (isIntegral_algHom_iff (Rat.castHom ℝ).toIntAlgHom Rat.cast_injective).mp hint
  obtain ⟨z, hz⟩ := (isIntegrallyClosed_iff ℚ).mp inferInstance hq
  have hm' : (z : ℚ) = ((b : ℚ) ^ k)⁻¹ := by simpa [zpow_neg, zpow_natCast] using hz
  have hmulQ : (z : ℚ) * (b : ℚ) ^ k = 1 := by
    rw [hm', inv_mul_cancel₀ (pow_ne_zero k (by exact_mod_cast (by omega : b ≠ 0)))]
  have hmulZ : z * (b : ℤ) ^ k = 1 := by exact_mod_cast hmulQ
  have hble : (2 : ℤ) ≤ (b : ℤ) ^ k := by
    have hb2 : (2 : ℤ) ≤ b := by exact_mod_cast hb
    exact hb2.trans (le_self_pow₀ (by omega) (by omega))
  rcases le_or_gt z 0 with hz0 | hz_pos
  · have : z * (b : ℤ) ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hz0 (by positivity)
    omega
  · have : (2 : ℤ) ≤ z * (b : ℤ) ^ k := by nlinarith
    omega

/-- For nonsquare `b ≥ 2`, `pellOneUnit b` and `Real.sqrt b` are multiplicatively independent
because `pellOneUnit b` is a unit in `integralClosure ℤ ℝ` whereas `(√b)^2 = b ≥ 2` is not. -/
theorem isMulIndepPair_pellOneUnit_sqrt {b : ℕ} (hb : 2 ≤ b) (hsq_b : ¬ IsSquare (b : ℤ)) :
    PaperLib.Real.IsMulIndepPair (pellOneUnit b) (Real.sqrt b) := by
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit hb2 hsq_b
  have hε_pos : 0 < pellOneUnit b := zero_lt_one.trans hε1
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
  obtain ⟨_, _, hunit, _⟩ := pellOneUnit_quadratic_props hb2 hsq_b
  have hinv_int : IsIntegral ℤ (pellOneUnit b)⁻¹ := by
    obtain ⟨u, hu⟩ := hunit
    have hcoe : (u.1 : ℝ) * (u⁻¹.1 : ℝ) = 1 :=
      congrArg (fun x : integralClosure ℤ ℝ ↦ (x : ℝ)) u.mul_inv
    have hueq : (u.1 : ℝ) = pellOneUnit b :=
      congrArg (fun x : integralClosure ℤ ℝ ↦ (x : ℝ)) hu
    have hinv_eq : (u⁻¹.1 : ℝ) = (pellOneUnit b)⁻¹ := by
      rw [hueq] at hcoe
      exact eq_inv_of_mul_eq_one_right hcoe
    rw [← hinv_eq]
    exact u⁻¹.1.2
  have hzpow_int : ∀ k : ℤ, IsIntegral ℤ ((pellOneUnit b) ^ k) := by
    intro k
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact (isIntegral_int_pellOneUnit (by omega)).pow m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hinv_int.pow m
  rw [PaperLib.Real.isMulIndepPair_iff]
  refine ⟨hε_pos.ne', hs_pos.ne', fun k₁ k₂ hmul ↦ ?_⟩
  have hk₂ : k₂ = 0 := by
    by_contra hk₂_ne
    have hpow_eq : (Real.sqrt b) ^ (-k₂) = (pellOneUnit b) ^ k₁ := by
      rw [zpow_neg]
      have hmul' : (Real.sqrt b) ^ k₂ * (pellOneUnit b) ^ k₁ = 1 := by linarith
      exact (eq_inv_of_mul_eq_one_right hmul').symm
    have h2pow : (Real.sqrt b) ^ (-2 * k₂) = (pellOneUnit b) ^ (2 * k₁) := by
      rw [show (-2 * k₂ : ℤ) = (-k₂) * 2 by ring, show (2 * k₁ : ℤ) = k₁ * 2 by ring,
        zpow_mul, zpow_mul, hpow_eq]
    rcases lt_or_gt_of_ne hk₂_ne with hk₂_neg | hk₂_pos
    · have hk_pos : 1 ≤ (-k₂).toNat := by omega
      have hsub : -((2 * (-k₂).toNat : ℕ) : ℤ) = -(-2 * k₂) := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hint : IsIntegral ℤ ((Real.sqrt b) ^ (-((2 * (-k₂).toNat : ℕ) : ℤ))) := by
        rw [hsub, zpow_neg, h2pow, ← zpow_neg]
        exact hzpow_int (-(2 * k₁))
      exact not_isIntegral_int_sqrt_pow hb hk_pos hint
    · have hk_pos : 1 ≤ k₂.toNat := by omega
      have hsub : -((2 * k₂.toNat : ℕ) : ℤ) = -2 * k₂ := by
        push_cast; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hint : IsIntegral ℤ ((Real.sqrt b) ^ (-((2 * k₂.toNat : ℕ) : ℤ))) := by
        rw [hsub, h2pow]
        exact hzpow_int (2 * k₁)
      exact not_isIntegral_int_sqrt_pow hb hk_pos hint
  subst hk₂
  rw [zpow_zero, mul_one] at hmul
  refine ⟨?_, rfl⟩
  by_contra hk₁_ne
  have hlog := congrArg Real.log hmul
  rw [Real.log_zpow, Real.log_one] at hlog
  exact hk₁_ne (Int.cast_eq_zero.mp ((mul_eq_zero.mp hlog).resolve_right (Real.log_pos hε1).ne'))

private lemma zpow_neg_two_mul_eq_inv_sq_pow {r : ℝ} (m : ℕ) :
    r ^ (-2 * (m : ℤ)) = (r ^ m)⁻¹ ^ 2 := by
  rw [neg_mul, zpow_neg, show (2 * (m : ℤ) : ℤ) = ((m * 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_mul, inv_pow]

/-- Two-solution elimination (`\label{eq:linearform_noDelta}` and `\label{eq:n2_bound}`):
eliminating `log δ_a` from `\label{eq:linearformbyeps}` for two solutions with `n₁ < n₂` and
`m₁, m₂ ≤ C_m` produces an explicit nonzero two-logarithm linear form in `log ε` and `log √b`. -/
theorem two_solutions_linearForm_noDelta {b m₁ n₁ m₂ n₂ : ℕ} {C_m δ ε : ℝ}
    (hb : 2 ≤ b) (hm₁ : 1 ≤ m₁) (hm_lt : m₁ < m₂) (hn_lt : n₁ < n₂)
    (hδ1 : 1 < δ) (hε1 : 1 < ε) (hm₂_le : (m₂ : ℝ) ≤ C_m)
    (h1_low : 0 < -(m₁ : ℝ) * Real.log δ + (n₁ : ℝ) * Real.log ε - Real.log (Real.sqrt b))
    (h1_up : -(m₁ : ℝ) * Real.log δ + (n₁ : ℝ) * Real.log ε - Real.log (Real.sqrt b) <
      (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₁ : ℤ)))
    (h2_low : 0 < -(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b))
    (h2_up : -(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b) <
      (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₂ : ℤ)))
    (h1_diff : δ ^ m₁ < ε ^ n₁ / Real.sqrt b)
    (h2_ub : ε ^ n₂ / Real.sqrt b < cOne b ε * δ ^ m₂) :
    ((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) ≠ 0 ∨ (m₁ : ℤ) - (m₂ : ℤ) ≠ 0) ∧
      |((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) * Real.log ε +
        ((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * Real.log (Real.sqrt b)| <
        C_m * (cOne b ε ^ 2 * (b : ℝ) + cOne b ε) * ε ^ (-2 * (n₁ : ℤ)) ∧
      (n₂ : ℝ) < C_m * ((n₁ : ℝ) + Real.log (Real.sqrt b) / Real.log ε) +
        Real.log (cOne b ε * Real.sqrt b) / Real.log ε := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hε_pos : 0 < ε := zero_lt_one.trans hε1
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ1
  have hlogδ_pos : 0 < Real.log δ := Real.log_pos hδ1
  have hlogε_pos : 0 < Real.log ε := Real.log_pos hε1
  have hm_ne : (m₁ : ℤ) - (m₂ : ℤ) ≠ 0 := by omega
  have hcomb_eq :
      ((m₂ : ℝ) * (n₁ : ℝ) - (m₁ : ℝ) * (n₂ : ℝ)) * Real.log ε +
        ((m₁ : ℝ) - (m₂ : ℝ)) * Real.log (Real.sqrt b) =
      (m₂ : ℝ) * (-(m₁ : ℝ) * Real.log δ + (n₁ : ℝ) * Real.log ε - Real.log (Real.sqrt b)) -
        (m₁ : ℝ) * (-(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b)) := by
    ring
  have hm₁_nn : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg m₁
  have hm₂_nn : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg m₂
  have hm₂_pos : (0 : ℝ) < m₂ := by exact_mod_cast (by omega : 0 < m₂)
  set K : ℝ := cOne b ε ^ 2 * (b : ℝ) + cOne b ε
  have hc1_pos : 0 < cOne b ε := zero_lt_one.trans (one_lt_cOne (by omega) hε_pos)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hpow_neg_le : ε ^ (-2 * (n₂ : ℤ)) ≤ ε ^ (-2 * (n₁ : ℤ)) := by
    rw [zpow_neg_two_mul_eq_inv_sq_pow, zpow_neg_two_mul_eq_inv_sq_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (pow_pos hε_pos n₂).le)
      (inv_anti₀ (pow_pos hε_pos n₁) (pow_le_pow_right₀ hε1.le (by omega))) 2
  have hpow_pos : 0 < ε ^ (-2 * (n₁ : ℤ)) := zpow_pos hε_pos _
  have hdiff_lt :
      |(m₂ : ℝ) * (-(m₁ : ℝ) * Real.log δ + (n₁ : ℝ) * Real.log ε - Real.log (Real.sqrt b)) -
        (m₁ : ℝ) * (-(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b))| <
      C_m * K * ε ^ (-2 * (n₁ : ℤ)) := by
    have hupper :
        (m₂ : ℝ) * (-(m₁ : ℝ) * Real.log δ + (n₁ : ℝ) * Real.log ε - Real.log (Real.sqrt b)) -
          (m₁ : ℝ) * (-(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b)) <
        (m₂ : ℝ) * (K * ε ^ (-2 * (n₁ : ℤ))) := by
      have hterm1 : (m₂ : ℝ) * (-(m₁ : ℝ) * Real.log δ + (n₁ : ℝ) * Real.log ε -
          Real.log (Real.sqrt b)) < (m₂ : ℝ) * (K * ε ^ (-2 * (n₁ : ℤ))) :=
        mul_lt_mul_of_pos_left h1_up hm₂_pos
      have hterm2 : 0 ≤ (m₁ : ℝ) * (-(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε -
          Real.log (Real.sqrt b)) := mul_nonneg hm₁_nn h2_low.le
      linarith
    have hlower :
        -(C_m * K * ε ^ (-2 * (n₁ : ℤ))) <
          (m₂ : ℝ) * (-(m₁ : ℝ) * Real.log δ + (n₁ : ℝ) * Real.log ε - Real.log (Real.sqrt b)) -
            (m₁ : ℝ) *
              (-(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε - Real.log (Real.sqrt b)) := by
      have hterm1 : 0 ≤ (m₂ : ℝ) * (-(m₁ : ℝ) * Real.log δ + (n₁ : ℝ) * Real.log ε -
          Real.log (Real.sqrt b)) := mul_nonneg hm₂_nn h1_low.le
      have hterm2 : (m₁ : ℝ) * (-(m₂ : ℝ) * Real.log δ + (n₂ : ℝ) * Real.log ε -
          Real.log (Real.sqrt b)) < (m₁ : ℝ) * (K * ε ^ (-2 * (n₂ : ℤ))) :=
        mul_lt_mul_of_pos_left h2_up (by exact_mod_cast hm₁)
      have hm1_lt_C : (m₁ : ℝ) < C_m := by
        have hm_le : (m₁ : ℝ) < m₂ := by exact_mod_cast hm_lt
        linarith
      have hterm3 : (m₁ : ℝ) * (K * ε ^ (-2 * (n₂ : ℤ))) < C_m * K * ε ^ (-2 * (n₁ : ℤ)) := by
        calc (m₁ : ℝ) * (K * ε ^ (-2 * (n₂ : ℤ)))
            ≤ (m₁ : ℝ) * (K * ε ^ (-2 * (n₁ : ℤ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_neg_le hK_pos.le) hm₁_nn
          _ < C_m * (K * ε ^ (-2 * (n₁ : ℤ))) :=
              mul_lt_mul_of_pos_right hm1_lt_C (mul_pos hK_pos hpow_pos)
          _ = C_m * K * ε ^ (-2 * (n₁ : ℤ)) := by ring
      linarith
    have hupper_C :
        (m₂ : ℝ) * (K * ε ^ (-2 * (n₁ : ℤ))) ≤ C_m * K * ε ^ (-2 * (n₁ : ℤ)) := by
      calc (m₂ : ℝ) * (K * ε ^ (-2 * (n₁ : ℤ)))
          ≤ C_m * (K * ε ^ (-2 * (n₁ : ℤ))) :=
            mul_le_mul_of_nonneg_right hm₂_le (mul_pos hK_pos hpow_pos).le
        _ = C_m * K * ε ^ (-2 * (n₁ : ℤ)) := by ring
    exact abs_lt.mpr ⟨hlower, hupper.trans_le hupper_C⟩
  have hcast_eq :
      ((m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ) : ℝ) * Real.log ε +
        ((m₁ : ℤ) - (m₂ : ℤ) : ℝ) * Real.log (Real.sqrt b) =
      ((m₂ : ℝ) * (n₁ : ℝ) - (m₁ : ℝ) * (n₂ : ℝ)) * Real.log ε +
        ((m₁ : ℝ) - (m₂ : ℝ)) * Real.log (Real.sqrt b) := by
    push_cast; ring
  have hn₂_bound : (n₂ : ℝ) < C_m * ((n₁ : ℝ) + Real.log (Real.sqrt b) / Real.log ε) +
      Real.log (cOne b ε * Real.sqrt b) / Real.log ε := by
    have hlog2 : (n₂ : ℝ) * Real.log ε <
        (m₂ : ℝ) * Real.log δ + Real.log (cOne b ε * Real.sqrt b) := by
      have hmul : ε ^ n₂ < cOne b ε * Real.sqrt b * δ ^ m₂ := by
        have h := mul_lt_mul_of_pos_right h2_ub hs_pos
        rw [div_mul_cancel₀ _ hs_pos.ne'] at h
        linarith
      have hlog := Real.log_lt_log (pow_pos hε_pos n₂) hmul
      rw [Real.log_pow, Real.log_mul (by positivity) (pow_pos hδ_pos m₂).ne', Real.log_pow] at hlog
      linarith
    have hlog1 : Real.log δ < (n₁ : ℝ) * Real.log ε - Real.log (Real.sqrt b) := by
      have h1 : δ ^ 1 ≤ δ ^ m₁ := pow_le_pow_right₀ hδ1.le hm₁
      rw [pow_one] at h1
      have h2 := Real.log_lt_log hδ_pos (h1.trans_lt h1_diff)
      rw [Real.log_div (pow_pos hε_pos n₁).ne' hs_pos.ne', Real.log_pow] at h2
      exact h2
    have hlog1' : Real.log δ / Real.log ε < (n₁ : ℝ) - Real.log (Real.sqrt b) / Real.log ε := by
      have h := (div_lt_div_iff_of_pos_right hlogε_pos).mpr hlog1
      rwa [sub_div, mul_div_cancel_right₀ _ hlogε_pos.ne'] at h
    have hlog1'' : (0 : ℝ) < Real.log δ / Real.log ε := div_pos hlogδ_pos hlogε_pos
    have hdiv2 : (n₂ : ℝ) < (m₂ : ℝ) * (Real.log δ / Real.log ε) +
        Real.log (cOne b ε * Real.sqrt b) / Real.log ε := by
      have h := (div_lt_div_iff_of_pos_right hlogε_pos).mpr hlog2
      rw [mul_div_cancel_right₀ _ hlogε_pos.ne', add_div] at h
      have hring : (m₂ : ℝ) * Real.log δ / Real.log ε = (m₂ : ℝ) * (Real.log δ / Real.log ε) := by
        ring
      linarith
    have hm_cm : (m₂ : ℝ) * (Real.log δ / Real.log ε) ≤
        C_m * ((n₁ : ℝ) + Real.log (Real.sqrt b) / Real.log ε) := by
      have hsum_gt :
          (Real.log δ / Real.log ε) ≤ (n₁ : ℝ) + Real.log (Real.sqrt b) / Real.log ε := by
        have hs_ge1 : (1 : ℝ) < Real.sqrt b := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
        have hls : 0 < Real.log (Real.sqrt b) / Real.log ε :=
          div_pos (Real.log_pos hs_ge1) hlogε_pos
        linarith
      have hC_pos : 0 < C_m := hm₂_pos.trans_le hm₂_le
      calc (m₂ : ℝ) * (Real.log δ / Real.log ε)
          ≤ C_m * (Real.log δ / Real.log ε) := mul_le_mul_of_nonneg_right hm₂_le hlog1''.le
        _ ≤ C_m * ((n₁ : ℝ) + Real.log (Real.sqrt b) / Real.log ε) :=
            mul_le_mul_of_nonneg_left hsum_gt hC_pos.le
    linarith
  exact ⟨Or.inr hm_ne, by rw [hcast_eq, hcomb_eq]; exact hdiff_lt, hn₂_bound⟩

private lemma log_sq_le_linear {X T : ℝ} (hX : 1 ≤ X) (hT : 0 < T) :
    (Real.log X) ^ 2 ≤ 16 * (X / (2 * T) + T / 2) := by
  have hquarter : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have hxq : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h1 := Real.log_le_sub_one_of_pos hxq
    rw [Real.log_rpow (by linarith)] at h1
    linarith
  have hsqrt_le : (X ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), Real.sqrt_eq_rpow]
    norm_num
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  have hsq : (Real.log X) ^ 2 ≤ 16 * Real.sqrt X := by
    have h := pow_le_pow_left₀ hlog_nn hquarter 2
    rw [mul_pow, hsqrt_le] at h
    norm_num at h
    exact h
  have hamgm : Real.sqrt X ≤ X / (2 * T) + T / 2 := by
    have h1 : 0 ≤ (Real.sqrt X / Real.sqrt T - Real.sqrt T) ^ 2 := sq_nonneg _
    have hX0 : 0 ≤ X := by linarith
    have hsX : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0
    have hsT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT.le
    have hT0 : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    have h2 : (Real.sqrt X / Real.sqrt T - Real.sqrt T) ^ 2 =
        X / T - 2 * Real.sqrt X + T := by
      rw [sub_sq, div_pow, hsX, hsT]
      field_simp [hT0]
    have h3 : (1 / 2 : ℝ) * (Real.sqrt X / Real.sqrt T - Real.sqrt T) ^ 2 =
        X / (2 * T) - Real.sqrt X + T / 2 := by
      rw [h2]; ring
    linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) h1]
  linarith

private lemma cm_le_linear_of_pos {K S n₁ : ℝ} (hK : 0 < K) (hS : 0 < S) (hn₁ : 1 ≤ n₁) :
    K * Real.log (K * (n₁ + S)) + 0.39 ≤ (K * (K + 1) * (1 + S) + 1) * n₁ := by
  have harg_pos : 0 < K * (n₁ + S) := by positivity
  have hlog_le : Real.log (K * (n₁ + S)) ≤ K * (n₁ + S) :=
    (Real.log_le_sub_one_of_pos harg_pos).trans (by linarith)
  have hmul_le : K * Real.log (K * (n₁ + S)) ≤ K * (K * (n₁ + S)) :=
    mul_le_mul_of_nonneg_left hlog_le hK.le
  have hexp1 : K * (K * (n₁ + S)) = K * K * n₁ + K * K * S := by ring
  have hexp2 : (K * (K + 1) * (1 + S) + 1) * n₁ =
      K * K * n₁ + K * K * S * n₁ + K * n₁ + K * S * n₁ + n₁ := by ring
  have h3 : K * K * S ≤ K * K * S * n₁ := le_mul_of_one_le_right (by positivity) hn₁
  have h4 : 0 ≤ K * n₁ + K * S * n₁ := by positivity
  linarith

private lemma lmnLogBound_pellOneUnit_le {b : ℕ} (hb : 2 ≤ b) (hsq_b : ¬ IsSquare (b : ℤ)) :
    PaperLib.Real.lmnLogBound 2 (pellOneUnit b) ≤ Real.log (Real.sqrt (pellOneUnit b)) := by
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  obtain ⟨_, _, _, hht_b⟩ := pellOneUnit_quadratic_props hb2 hsq_b
  have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit hb2 hsq_b
  have hε_pos : 0 < pellOneUnit b := zero_lt_one.trans hε1
  have hlogε_pos : 0 < Real.log (pellOneUnit b) := Real.log_pos hε1
  have h1_lt_log : (1 : ℝ) < Real.log (pellOneUnit b) := by
    have h2s2 : (2.72 : ℝ) < 2 * Real.sqrt 2 := by
      have : (1.36 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hexp : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2sb : 2 * Real.sqrt 2 ≤ 2 * Real.sqrt ((b : ℤ) : ℝ) := by
      have : (2 : ℝ) ≤ ((b : ℤ) : ℝ) := by exact_mod_cast hb2
      have := Real.sqrt_le_sqrt this
      linarith
    have h2_lt := two_mul_sqrt_lt_pellOneUnit hb2 hsq_b
    have hexp_lt : Real.exp 1 < pellOneUnit b := by linarith only [h2s2, hexp, h2sb, h2_lt]
    have hlt := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rwa [Real.log_exp] at hlt
  rw [PaperLib.Real.lmnLogBound_def, Nat.cast_ofNat, hht_b, abs_of_pos hlogε_pos,
    Real.log_sqrt hε_pos.le]
  exact max_le le_rfl (max_le le_rfl (by linarith))

private lemma lmnLogBound_sqrt_le {b : ℕ} (hb : 2 ≤ b) :
    PaperLib.Real.lmnLogBound 2 (Real.sqrt b) ≤ max (Real.log (Real.sqrt b)) (1 / 2) := by
  have hs_gt1 : (1 : ℝ) < Real.sqrt b := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
  have hlog_pos : 0 < Real.log (Real.sqrt b) := Real.log_pos hs_gt1
  rw [PaperLib.Real.lmnLogBound_def, Nat.cast_ofNat, absLogHeight₁_sqrt b, abs_of_pos hlog_pos]
  refine max_le (le_max_left _ _) (max_le ?_ (le_max_right _ _))
  exact le_trans (div_le_self hlog_pos.le (by norm_num)) (le_max_left _ _)

private lemma log_sq_cubic_le_linear {Q2 T n₁ : ℝ} (hQ2 : 1 ≤ Q2) (hT : 1 ≤ T) (hn₁ : 1 ≤ n₁) :
    (Real.log (Q2 * n₁ ^ 3)) ^ 2 ≤ 16 * (Q2 ^ 2 / T + 10 * T + 10 * n₁ / T) := by
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hQ2_pos : 0 < Q2 := zero_lt_one.trans_le hQ2
  have hn₁_pos : 0 < n₁ := zero_lt_one.trans_le hn₁
  have hlog_split : Real.log (Q2 * n₁ ^ 3) = Real.log Q2 + 3 * Real.log n₁ := by
    rw [Real.log_mul hQ2_pos.ne' (by positivity), Real.log_pow]; ring
  have hsq_sum : (Real.log (Q2 * n₁ ^ 3)) ^ 2 ≤ 2 * (Real.log Q2) ^ 2 + 18 * (Real.log n₁) ^ 2 := by
    rw [hlog_split]
    nlinarith [sq_nonneg (Real.log Q2 - 3 * Real.log n₁)]
  have h1 := log_sq_le_linear hQ2 (by positivity : 0 < T / Q2)
  have hr : Q2 / (2 * (T / Q2)) + (T / Q2) / 2 = Q2 ^ 2 / (2 * T) + T / (2 * Q2) := by
    field_simp [hT_pos.ne', hQ2_pos.ne']
  have hTQ : T / (2 * Q2) ≤ T / 2 :=
    div_le_div_of_nonneg_left hT_pos.le (by norm_num) (by linarith only [hQ2])
  have h2 := log_sq_le_linear hn₁ hT_pos
  have hring :
      2 * (16 * (Q2 ^ 2 / (2 * T) + T / 2)) + 18 * (16 * (n₁ / (2 * T) + T / 2)) =
        16 * (Q2 ^ 2 / T + 10 * T + 10 * n₁ / T) - 16 * (n₁ / T) := by ring
  have hpos_n : 0 ≤ n₁ / T := by positivity
  linarith only [hsq_sum, h1, hr, hTQ, h2, hring, hpos_n]

private lemma log_cubic_le_linear {Q2 T n₁ : ℝ} (hQ2 : 1 ≤ Q2) (hT : 1 ≤ T) (hn₁ : 1 ≤ n₁) :
    Real.log (Q2 * n₁ ^ 3) ≤ 12 * Q2 / T + 12 * n₁ / T + 4 * T := by
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hQ2_pos : 0 < Q2 := zero_lt_one.trans_le hQ2
  have hn₁_pos : 0 < n₁ := zero_lt_one.trans_le hn₁
  have hlogT_le : Real.log T ≤ T :=
    (Real.log_le_sub_one_of_pos hT_pos).trans (by linarith only [hT])
  have hsplit : Real.log (Q2 * n₁ ^ 3) = Real.log Q2 + 3 * Real.log n₁ := by
    rw [Real.log_mul hQ2_pos.ne' (by positivity), Real.log_pow]; ring
  have hq_lin : Real.log Q2 ≤ Q2 / T + T := by
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < Q2 / T)
    rw [Real.log_div hQ2_pos.ne' hT_pos.ne'] at hle
    linarith only [hle, hlogT_le]
  have hn_lin : Real.log n₁ ≤ n₁ / T + T := by
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < n₁ / T)
    rw [Real.log_div hn₁_pos.ne' hT_pos.ne'] at hle
    linarith only [hle, hlogT_le]
  have hq_nn : 0 ≤ Q2 / T := by positivity
  have hn_nn : 0 ≤ n₁ / T := by positivity
  have hring : 12 * Q2 / T + 12 * n₁ / T + 4 * T = 12 * (Q2 / T) + 12 * (n₁ / T) + 4 * T := by ring
  linarith only [hsplit, hq_lin, hn_lin, hq_nn, hn_nn, hring]

private lemma lmn_n1_bound_of_lmn_ineq
    {ε B₁ B₂ M_lmn Q1 Q2 T C_m K_c PK : ℝ} {b₁ b₂ : ℤ} {n₁ : ℕ}
    (hε_gt_e : Real.exp 1 < ε) (hn₁ : 1 ≤ n₁)
    (hB₁_pos : 0 < Real.log B₁) (hB₂_pos : 0 < Real.log B₂)
    (hM_eq : M_lmn = 24.34 * 16 * Real.log B₁ * Real.log B₂)
    (hM_ge : 97 * Real.log ε ≤ M_lmn)
    (hQ1_e : Real.exp 1 + 1 ≤ Q1) (hQ1_10 : Real.exp 10.5 ≤ Q1)
    (hQ2_pos : (1 : ℝ) ≤ Q2) (hQ2_e : Real.exp 0.14 * Q1 ≤ Q2) (hQ2_pk : PK ≤ Q2)
    (hT_eq : T = 200 * M_lmn / Real.log ε + 1)
    (hCK_pos : 0 < C_m * K_c) (hCK_le : C_m * K_c ≤ PK * (n₁ : ℝ))
    (hb'_le : PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ ≤ Q1 * (n₁ : ℝ) ^ 3)
    (hlmn : 2 * (n₁ : ℝ) * Real.log ε - Real.log (C_m * K_c) <
      24.34 * ((2 : ℕ) : ℝ) ^ 4 *
        (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
          (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 *
        Real.log B₁ * Real.log B₂) :
    (n₁ : ℝ) <
      (M_lmn * (16 * Q2 ^ 2 / T + 160 * T) + 24 * T + 12 * Q2 / T + 1) / Real.log ε + 1 := by
  have hε1 : 1 < ε := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hε_gt_e
  have hlogε_pos : 0 < Real.log ε := Real.log_pos hε1
  have h1_lt_logε : (1 : ℝ) < Real.log ε := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) hε_gt_e
    rwa [Real.log_exp] at hlt
  have hM_lmn_pos : 0 < M_lmn := by rw [hM_eq]; positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by
    have : 0 ≤ 200 * M_lmn / Real.log ε := by positivity
    linarith only [hT_eq, this]
  have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge1
  have hn₁_ge1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hn₁_nn : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
  have hn1_le_n3 : (n₁ : ℝ) ≤ (n₁ : ℝ) ^ 3 := by
    have : 1 ≤ (n₁ : ℝ) ^ 2 := by nlinarith only [hn₁_ge1]
    nlinarith only [hn₁_ge1, this]
  have harg_le :
      max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
        (max (21 / (2 : ℝ)) (1 / 2)) ≤
        Real.log (Q2 * (n₁ : ℝ) ^ 3) := by
    have hmax_c : max (21 / (2 : ℝ)) (1 / 2) = 10.5 := by norm_num
    rw [hmax_c]
    refine max_le ?_ ?_
    · by_cases hbc0 : PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ ≤ 0
      · have hle : PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ = 0 := by
          rw [PaperLib.Real.lmnCoeffBound_def] at hbc0 ⊢
          have : 0 ≤ |(b₁ : ℝ)| / (2 * Real.log B₂) + |(b₂ : ℝ)| / (2 * Real.log B₁) := by
            positivity
          linarith only [hbc0, this]
        rw [hle, Real.log_zero, zero_add]
        have h3_le : (3 : ℝ) ≤ Q2 * (n₁ : ℝ) ^ 3 := by
          have hexp014 : 1 ≤ Real.exp 0.14 := Real.one_le_exp (by norm_num)
          have hq1 : 3 ≤ Q1 := by linarith [Real.exp_one_gt_d9]
          have hq2 : 3 ≤ Q2 := by nlinarith only [hexp014, hq1, hQ2_e]
          have hn3 : 1 ≤ (n₁ : ℝ) ^ 3 := by nlinarith only [hn₁_ge1, hn1_le_n3]
          nlinarith only [hq2, hn3]
        have hexp014_le : Real.exp 0.14 ≤ 3 := by
          have : Real.exp 0.14 ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
          linarith [Real.exp_one_lt_d9]
        have hlt := Real.log_le_log (Real.exp_pos 0.14) (hexp014_le.trans h3_le)
        rwa [Real.log_exp] at hlt
      · push Not at hbc0
        have hlog_b' : Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14 =
            Real.log (Real.exp 0.14 * PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) := by
          rw [Real.log_mul (Real.exp_pos 0.14).ne' hbc0.ne', Real.log_exp, add_comm]
        rw [hlog_b']
        refine Real.log_le_log (by positivity) ?_
        have hmul : Real.exp 0.14 * PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ ≤
            (Real.exp 0.14 * Q1) * (n₁ : ℝ) ^ 3 := by
          have := mul_le_mul_of_nonneg_left hb'_le (Real.exp_pos 0.14).le
          linarith only [this]
        exact hmul.trans (mul_le_mul_of_nonneg_right hQ2_e (by positivity))
    · have hexp014 : 1 ≤ Real.exp 0.14 := Real.one_le_exp (by norm_num)
      have h10_le_q2 : Real.exp 10.5 ≤ Q2 := by
        nlinarith only [hexp014, hQ1_10, hQ2_e, Real.exp_pos 10.5]
      have hn3 : 1 ≤ (n₁ : ℝ) ^ 3 := by nlinarith only [hn₁_ge1, hn1_le_n3]
      have hle : Real.exp 10.5 ≤ Q2 * (n₁ : ℝ) ^ 3 := by
        nlinarith only [h10_le_q2, hn3, Real.exp_pos 10.5]
      have hl := Real.log_le_log (Real.exp_pos 10.5) hle
      rwa [Real.log_exp] at hl
  have hlog_C : Real.log (C_m * K_c) ≤ Real.log (Q2 * (n₁ : ℝ) ^ 3) := by
    refine Real.log_le_log hCK_pos ?_
    calc C_m * K_c ≤ PK * (n₁ : ℝ) := hCK_le
      _ ≤ Q2 * (n₁ : ℝ) ^ 3 := mul_le_mul hQ2_pk hn1_le_n3 hn₁_nn (by linarith only [hQ2_pos])
  have hmax_nn : 0 ≤ max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
      (max (21 / (2 : ℝ)) (1 / 2)) :=
    le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
  have hsq_bound :
      (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
        (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 ≤ (Real.log (Q2 * (n₁ : ℝ) ^ 3)) ^ 2 :=
    pow_le_pow_left₀ hmax_nn harg_le 2
  have h2434 : 24.34 * ((2 : ℕ) : ℝ) ^ 4 *
      (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
        (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 * Real.log B₁ * Real.log B₂ ≤
      M_lmn * (Real.log (Q2 * (n₁ : ℝ) ^ 3)) ^ 2 := by
    have h_eq : (24.34 : ℝ) * ((2 : ℕ) : ℝ) ^ 4 = 24.34 * 16 := by norm_num
    calc 24.34 * ((2 : ℕ) : ℝ) ^ 4 *
          (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
            (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 * Real.log B₁ * Real.log B₂
        = M_lmn * (max (Real.log (PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂) + 0.14)
            (max (21 / (2 : ℝ)) (1 / 2))) ^ 2 := by
          rw [hM_eq, h_eq]; ring
      _ ≤ M_lmn * (Real.log (Q2 * (n₁ : ℝ) ^ 3)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_bound hM_lmn_pos.le
  have hlog_Q2 := log_sq_cubic_le_linear hQ2_pos hT_ge1 hn₁_ge1
  have hlog_C_lin : Real.log (C_m * K_c) ≤ 12 * Q2 / T + 12 * (n₁ : ℝ) / T + 4 * T :=
    hlog_C.trans (log_cubic_le_linear hQ2_pos hT_ge1 hn₁_ge1)
  have hcoeff1 : 160 * M_lmn / T ≤ 0.8 * Real.log ε := by
    rw [div_le_iff₀ hT_pos]
    have hT_gt : 200 * M_lmn / Real.log ε ≤ T := by linarith only [hT_eq]
    have hmul := mul_le_mul_of_nonneg_left hT_gt (by positivity : (0 : ℝ) ≤ 0.8 * Real.log ε)
    have hsimp : 0.8 * Real.log ε * (200 * M_lmn / Real.log ε) = 160 * M_lmn := by
      field_simp [hlogε_pos.ne']; ring
    linarith only [hmul, hsimp]
  have hcoeff2 : 12 / T ≤ 0.2 * Real.log ε := by
    rw [div_le_iff₀ hT_pos]
    have hdiv_ge : (19400 : ℝ) ≤ 200 * M_lmn / Real.log ε := by
      rw [le_div_iff₀ hlogε_pos]; linarith only [hM_ge]
    have hT_ge : (19400 : ℝ) ≤ T := by linarith only [hT_eq, hdiv_ge]
    have hmul : (19400 : ℝ) * 0.2 ≤ T * (0.2 * Real.log ε) :=
      mul_le_mul hT_ge (by linarith only [h1_lt_logε]) (by norm_num) hT_pos.le
    linarith only [hmul]
  have hlin_n1 : (160 * M_lmn / T + 12 / T) * (n₁ : ℝ) ≤ (n₁ : ℝ) * Real.log ε := by
    have hsum_c : 160 * M_lmn / T + 12 / T ≤ Real.log ε := by linarith only [hcoeff1, hcoeff2]
    have hmul := mul_le_mul_of_nonneg_right hsum_c hn₁_nn
    linarith only [hmul]
  have hmul_q2 := mul_le_mul_of_nonneg_left hlog_Q2 hM_lmn_pos.le
  have hmul_rhs :
      M_lmn * (16 * (Q2 ^ 2 / T + 10 * T + 10 * (n₁ : ℝ) / T)) =
        M_lmn * (16 * Q2 ^ 2 / T + 160 * T) + (160 * M_lmn / T) * (n₁ : ℝ) := by ring
  have hring_n :
      (160 * M_lmn / T + 12 / T) * (n₁ : ℝ) =
        (160 * M_lmn / T) * (n₁ : ℝ) + 12 * (n₁ : ℝ) / T := by ring
  have hstep :
      (n₁ : ℝ) * Real.log ε <
        M_lmn * (16 * Q2 ^ 2 / T + 160 * T) + 24 * T + 12 * Q2 / T + 1 := by
    linarith only [hlmn, h2434, hmul_q2, hmul_rhs, hlog_C_lin, hlin_n1, hring_n, hT_pos]
  have hdiv_fin :
      (n₁ : ℝ) <
        (M_lmn * (16 * Q2 ^ 2 / T + 160 * T) + 24 * T + 12 * Q2 / T + 1) / Real.log ε :=
    (lt_div_iff₀ hlogε_pos).mpr hstep
  linarith only [hdiv_fin]

/-! ### Effective Bound on `n₁` and Proof of Theorem `\label{thm:main}` -/

private lemma exists_n1_bound_body {b : ℕ} (hb : 2 ≤ b) (hsq_b : ¬ IsSquare (b : ℤ))
    {K_mat S_b M_lmn α β γ_b K_c P1 Q1 Q2 T : ℝ}
    (hK_mat_pos : 0 < K_mat) (hS_b_pos : 0 < S_b)
    (hK_mat_eq : K_mat = matveevCoeffConst b)
    (hS_b_eq : S_b = Real.log (cOne b (pellOneUnit b) * Real.sqrt b) /
      Real.log (pellOneUnit b) + 2)
    (hM_eq : M_lmn = 24.34 * 16 * Real.log (Real.sqrt (pellOneUnit b)) *
      Real.log (Real.exp (max (Real.log (Real.sqrt b)) (1 / 2))))
    (hα_eq : α = 1 / (2 * Real.log (Real.exp (max (Real.log (Real.sqrt b)) (1 / 2)))) +
      1 / (2 * Real.log (Real.sqrt (pellOneUnit b))))
    (hβ_eq : β = Real.log (Real.sqrt b) / Real.log (pellOneUnit b))
    (hγ_b_eq : γ_b = Real.log (cOne b (pellOneUnit b) * Real.sqrt b) /
      Real.log (pellOneUnit b))
    (hK_c_eq : K_c = cOne b (pellOneUnit b) ^ 2 * (b : ℝ) + cOne b (pellOneUnit b))
    (hP1_eq : P1 = K_mat * (K_mat + 1) * (1 + S_b) + 1)
    (hQ1_eq : Q1 = α * (P1 * (P1 * (1 + β + γ_b + 1) + 1)) + Real.exp 10.5 + Real.exp 1 + 1)
    (hQ2_eq : Q2 = Real.exp 0.14 * Q1 + P1 * K_c + 1)
    (hT_eq : T = 200 * M_lmn / Real.log (pellOneUnit b) + 1) :
    ∀ a x₁ y₁ z₁ x₂ y₂ z₂ : ℕ, b < a →
      IsSimultaneousSol a b x₁ y₁ z₁ → IsSimultaneousSol a b x₂ y₂ z₂ →
      ∀ m₁ n₁ m₂ n₂ : ℕ, 1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
        n₁ < n₂ → m₁ < m₂ →
        (pellOneUnit a) ^ m₁ < (pellOneUnit b) ^ n₁ / Real.sqrt b →
        (pellOneUnit b) ^ n₁ / Real.sqrt b < cOne b (pellOneUnit b) * (pellOneUnit a) ^ m₁ →
        ((pellOneUnit b) ^ n₁ / Real.sqrt b) * ((pellOneUnit a) ^ m₁)⁻¹ - 1 <
          (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m₁ : ℤ)) →
        0 < -(m₁ : ℝ) * Real.log (pellOneUnit a) + (n₁ : ℝ) * Real.log (pellOneUnit b) -
          Real.log (Real.sqrt b) →
        -(m₁ : ℝ) * Real.log (pellOneUnit a) + (n₁ : ℝ) * Real.log (pellOneUnit b) -
          Real.log (Real.sqrt b) <
          (cOne b (pellOneUnit b) ^ 2 * (b : ℝ) + cOne b (pellOneUnit b)) *
            (pellOneUnit b) ^ (-2 * (n₁ : ℤ)) →
        (pellOneUnit a) ^ m₂ < (pellOneUnit b) ^ n₂ / Real.sqrt b →
        (pellOneUnit b) ^ n₂ / Real.sqrt b < cOne b (pellOneUnit b) * (pellOneUnit a) ^ m₂ →
        ((pellOneUnit b) ^ n₂ / Real.sqrt b) * ((pellOneUnit a) ^ m₂)⁻¹ - 1 <
          (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m₂ : ℤ)) →
        0 < -(m₂ : ℝ) * Real.log (pellOneUnit a) + (n₂ : ℝ) * Real.log (pellOneUnit b) -
          Real.log (Real.sqrt b) →
        -(m₂ : ℝ) * Real.log (pellOneUnit a) + (n₂ : ℝ) * Real.log (pellOneUnit b) -
          Real.log (Real.sqrt b) <
          (cOne b (pellOneUnit b) ^ 2 * (b : ℝ) + cOne b (pellOneUnit b)) *
            (pellOneUnit b) ^ (-2 * (n₂ : ℤ)) →
        (n₁ : ℝ) <
          (M_lmn * (16 * Q2 ^ 2 / T + 160 * T) + 24 * T + 12 * Q2 / T + 1) /
            Real.log (pellOneUnit b) + 1 := by
  have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  obtain ⟨_, hfin_b, _, _⟩ := pellOneUnit_quadratic_props hb2 hsq_b
  let E : IntermediateField ℚ ℝ := ℚ⟮pellOneUnit b⟯
  have hfin_E : FiniteDimensional ℚ E :=
    FiniteDimensional.of_finrank_pos (by rw [hfin_b]; decide)
  have hD_eq : Module.finrank ℚ E = 2 := hfin_b
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hs_ge1 : (1 : ℝ) < Real.sqrt b := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
  have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit hb2 hsq_b
  have hε_pos : 0 < pellOneUnit b := zero_lt_one.trans hε1
  have hlogε_pos : 0 < Real.log (pellOneUnit b) := Real.log_pos hε1
  have hlog_sb_pos : 0 < Real.log (Real.sqrt b) := Real.log_pos hs_ge1
  let ε : ℝ := pellOneUnit b
  let B₁ : ℝ := Real.sqrt ε
  let B₂ : ℝ := Real.exp (max (Real.log (Real.sqrt b)) (1 / 2))
  have hB₁_gt1 : 1 < B₁ := by dsimp [B₁]; rw [Real.lt_sqrt zero_le_one]; linarith
  have hB₂_gt1 : 1 < B₂ := Real.one_lt_exp_iff.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  have hlogB₁_eq : Real.log B₁ = Real.log ε / 2 := Real.log_sqrt hε_pos.le
  have hlogB₂_eq : Real.log B₂ = max (Real.log (Real.sqrt b)) (1 / 2) := Real.log_exp _
  have hlogB₁_pos : 0 < Real.log B₁ := Real.log_pos hB₁_gt1
  have hlogB₂_pos : 0 < Real.log B₂ := Real.log_pos hB₂_gt1
  have hβ_pos : 0 < β := by rw [hβ_eq]; exact div_pos hlog_sb_pos hlogε_pos
  have hγ_b_pos : 0 < γ_b := by
    rw [hγ_b_eq]
    have hc1 : 1 < cOne b ε := one_lt_cOne (by omega) hε_pos
    have : 1 < cOne b ε * Real.sqrt b := by nlinarith
    exact div_pos (Real.log_pos this) hlogε_pos
  have hc1_pos : 0 < cOne b ε := zero_lt_one.trans (one_lt_cOne (by omega) hε_pos)
  have hK_c_pos : 0 < K_c := by rw [hK_c_eq]; positivity
  have hP1_pos : 1 ≤ P1 := by
    have h0 : 0 ≤ K_mat * (K_mat + 1) * (1 + S_b) := by positivity
    linarith only [hP1_eq, h0]
  have hQ1_e : Real.exp 1 + 1 ≤ Q1 := by
    have h0 : 0 ≤ α * (P1 * (P1 * (1 + β + γ_b + 1) + 1)) + Real.exp 10.5 := by
      rw [hα_eq]; positivity
    linarith only [hQ1_eq, h0]
  have hQ1_pos : 0 < Q1 := by
    have h0 : 0 < Real.exp 1 + 1 := by positivity
    linarith only [h0, hQ1_e]
  have hQ1_10 : Real.exp 10.5 ≤ Q1 := by
    have h0 : 0 ≤ α * (P1 * (P1 * (1 + β + γ_b + 1) + 1)) + Real.exp 1 + 1 := by
      rw [hα_eq]; positivity
    linarith only [hQ1_eq, h0]
  have hQ2_pos : 1 ≤ Q2 := by
    have h0 : 0 ≤ Real.exp 0.14 * Q1 + P1 * K_c := by positivity
    linarith only [hQ2_eq, h0]
  have hQ2_e : Real.exp 0.14 * Q1 ≤ Q2 := by
    have h0 : 0 ≤ P1 * K_c := by positivity
    linarith only [hQ2_eq, h0]
  have hQ2_pk : P1 * K_c ≤ Q2 := by
    have h0 : 0 ≤ Real.exp 0.14 * Q1 := by positivity
    linarith only [hQ2_eq, h0]
  have hε_gt_e : Real.exp 1 < ε := by
    have h2s2 : (2.72 : ℝ) < 2 * Real.sqrt 2 := by
      have : (1.36 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hexp : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h2sb : 2 * Real.sqrt 2 ≤ 2 * Real.sqrt ((b : ℤ) : ℝ) := by
      have := Real.sqrt_le_sqrt (by exact_mod_cast hb2 : (2 : ℝ) ≤ ((b : ℤ) : ℝ)); linarith
    have h2_lt := two_mul_sqrt_lt_pellOneUnit hb2 hsq_b
    linarith only [h2s2, hexp, h2sb, h2_lt]
  have hM_ge : 97 * Real.log ε ≤ M_lmn := by
    rw [hM_eq, hlogB₁_eq, hlogB₂_eq]
    have hB2_ge : (1 / 2 : ℝ) ≤ max (Real.log (Real.sqrt b)) (1 / 2) := le_max_right _ _
    have hprod :
        (24.34 * 16 * (Real.log ε / 2)) * (1 / 2) ≤
          (24.34 * 16 * (Real.log ε / 2)) * max (Real.log (Real.sqrt b)) (1 / 2) :=
      mul_le_mul_of_nonneg_left hB2_ge (by positivity)
    linarith only [hprod, hlogε_pos]
  intro a x₁ y₁ z₁ x₂ y₂ z₂ hba hsol₁ hsol₂ m₁ n₁ m₂ n₂
    hm₁ hn₁ hm₂ hn₂ hn_lt hm_lt h1_diff h1_c1 h1_ξ h1_low h1_eps
    h2_diff h2_c1 h2_ξ h2_low h2_eps
  rcases isSimultaneousSol_iff.mp hsol₁ with ⟨hx1, hy1, hz1, ha_eq, hb_eq⟩
  have hsq_a : ¬ IsSquare (a : ℤ) := not_isSquare_of_pell_one (by omega) hx1 hy1 ha_eq
  have hCm1 := single_solution_m_bound_of_n1 hb hba hsq_a hsq_b hm₁ h1_diff h1_c1 h1_ξ
    h1_diff hm₁ hn₁
  have hCm2 := single_solution_m_bound_of_n1 hb hba hsq_a hsq_b hm₂ h2_diff h2_c1 h2_ξ
    h1_diff hm₁ hn₁
  generalize hCm_def : K_mat * Real.log (K_mat * ((n₁ : ℝ) + S_b)) + 0.39 = C_m
  have hCm_eq1 : (m₁ : ℝ) < C_m := by
    rw [← hCm_def, hK_mat_eq, hS_b_eq]
    convert hCm1 using 2
    ring_nf
  have hCm_eq2 : (m₂ : ℝ) < C_m := by
    rw [← hCm_def, hK_mat_eq, hS_b_eq]
    convert hCm2 using 2
    ring_nf
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hCm_pos : 0 < C_m := hm₁_pos.trans hCm_eq1
  have hn₁_ge1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
  have hP1_nn : 0 ≤ P1 := zero_le_one.trans hP1_pos
  have hC_m_lin : C_m ≤ P1 * (n₁ : ℝ) := by
    rw [← hCm_def, hP1_eq]
    exact cm_le_linear_of_pos hK_mat_pos hS_b_pos hn₁_ge1
  have hnoΔ := two_solutions_linearForm_noDelta hb hm₁ hm_lt hn_lt
    (one_lt_pellOneUnit (by exact_mod_cast (by omega : 2 ≤ a)) hsq_a) hε1 hCm_eq2.le
    h1_low h1_eps h2_low h2_eps h1_diff h2_c1
  rcases hnoΔ with ⟨hb_ne, hlin_ub, hn₂_ub⟩
  have hmem_ε : ε ∈ E := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
  have hmem_sb : Real.sqrt b ∈ E := sqrt_mem_adjoin_pellOneUnit hb hsq_b
  let γ₁ : E := ⟨ε, hmem_ε⟩
  let γ₂ : E := ⟨Real.sqrt b, hmem_sb⟩
  have hindep : PaperLib.Real.IsMulIndepPair (γ₁ : ℝ) (γ₂ : ℝ) :=
    isMulIndepPair_pellOneUnit_sqrt hb hsq_b
  have hlogB₁_ge : PaperLib.Real.lmnLogBound (Module.finrank ℚ E) (γ₁ : ℝ) ≤ Real.log B₁ := by
    rw [hD_eq]
    exact lmnLogBound_pellOneUnit_le hb hsq_b
  have hlogB₂_ge : PaperLib.Real.lmnLogBound (Module.finrank ℚ E) (γ₂ : ℝ) ≤ Real.log B₂ := by
    rw [hD_eq, hlogB₂_eq]
    exact lmnLogBound_sqrt_le hb
  let b₁ : ℤ := (m₂ : ℤ) * (n₁ : ℤ) - (m₁ : ℤ) * (n₂ : ℤ)
  let b₂ : ℤ := (m₁ : ℤ) - (m₂ : ℤ)
  have hC_rhs_pos : 0 < C_m * K_c := mul_pos hCm_pos hK_c_pos
  have hub_rpow :
      |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| ≤
        (C_m * K_c) * ε ^ (-((2 * (n₁ : ℝ)) : ℝ)) := by
    have hpow_eq : ε ^ (-2 * (n₁ : ℤ)) = ε ^ (-(2 * (n₁ : ℝ))) := by
      rw [← Real.rpow_intCast ε]
      congr 1
      push_cast
      ring
    have hlin' :
        |(b₁ : ℝ) * Real.log (γ₁ : ℝ) + (b₂ : ℝ) * Real.log (γ₂ : ℝ)| ≤
          (C_m * K_c) * ε ^ (-2 * (n₁ : ℤ)) := by
      dsimp [b₁, b₂, γ₁, γ₂, ε]
      rw [hK_c_eq]
      push_cast
      exact hlin_ub.le
    rwa [hpow_eq] at hlin'
  have hlmn := PaperLib.Real.mul_log_sub_log_lt_of_or_ne_zero E hε_pos hs_pos hindep hb_ne
    hB₁_gt1 hB₂_gt1 hlogB₁_ge hlogB₂_ge hC_rhs_pos hε_pos hub_rpow
  rw [PaperLib.Real.lmnLowerBoundRHS_def, hD_eq, Nat.cast_ofNat] at hlmn
  have hb'_le : PaperLib.Real.lmnCoeffBound 2 B₁ B₂ b₁ b₂ ≤ Q1 * (n₁ : ℝ) ^ 3 := by
    rw [PaperLib.Real.lmnCoeffBound_def]
    have hn₁_nn : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg n₁
    have hn1_sq : (1 : ℝ) ≤ (n₁ : ℝ) ^ 2 := by nlinarith only [hn₁_ge1]
    have hn2_sq : (n₁ : ℝ) ^ 2 ≤ (n₁ : ℝ) ^ 3 := by nlinarith only [hn₁_ge1, hn1_sq]
    have hn1_cube : (n₁ : ℝ) ≤ (n₁ : ℝ) ^ 3 := by nlinarith only [hn₁_ge1, hn1_sq, hn2_sq]
    have hb₁_le : |(b₁ : ℝ)| ≤ (m₂ : ℝ) * (n₁ : ℝ) + (m₁ : ℝ) * (n₂ : ℝ) := by
      have h : (b₁ : ℝ) = (m₂ : ℝ) * (n₁ : ℝ) - (m₁ : ℝ) * (n₂ : ℝ) := by
        dsimp [b₁]; push_cast; ring
      rw [h]
      calc |(m₂ : ℝ) * (n₁ : ℝ) - (m₁ : ℝ) * (n₂ : ℝ)|
          ≤ |(m₂ : ℝ) * (n₁ : ℝ)| + |(m₁ : ℝ) * (n₂ : ℝ)| := abs_sub _ _
        _ = (m₂ : ℝ) * (n₁ : ℝ) + (m₁ : ℝ) * (n₂ : ℝ) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have hn₂_le : (n₂ : ℝ) ≤ (P1 * (1 + β + γ_b + 1)) * (n₁ : ℝ) ^ 2 := by
      have h1 : (n₂ : ℝ) < C_m * ((n₁ : ℝ) + β) + γ_b := by
        rw [hβ_eq, hγ_b_eq]; exact hn₂_ub
      have h2 : (n₁ : ℝ) + β ≤ (1 + β) * (n₁ : ℝ) := by nlinarith only [hn₁_ge1, hβ_pos]
      have h3 : C_m * ((n₁ : ℝ) + β) ≤ (P1 * (n₁ : ℝ)) * ((1 + β) * (n₁ : ℝ)) :=
        mul_le_mul hC_m_lin h2 (by positivity) (by positivity)
      have h4 : γ_b ≤ γ_b * (n₁ : ℝ) ^ 2 := le_mul_of_one_le_right hγ_b_pos.le hn1_sq
      have h5 : (P1 * (n₁ : ℝ)) * ((1 + β) * (n₁ : ℝ)) + γ_b * (n₁ : ℝ) ^ 2 ≤
          (P1 * (1 + β + γ_b + 1)) * (n₁ : ℝ) ^ 2 := by
        have hP_sq : 0 ≤ P1 * (n₁ : ℝ) ^ 2 := by positivity
        have hγ_sq : 0 ≤ γ_b * (n₁ : ℝ) ^ 2 := by positivity
        have heq : (P1 * (1 + β + γ_b + 1)) * (n₁ : ℝ) ^ 2 =
            (P1 * (n₁ : ℝ)) * ((1 + β) * (n₁ : ℝ)) + P1 * (γ_b * (n₁ : ℝ) ^ 2) +
              P1 * (n₁ : ℝ) ^ 2 := by ring
        have hmul_γ : γ_b * (n₁ : ℝ) ^ 2 ≤ P1 * (γ_b * (n₁ : ℝ) ^ 2) :=
          le_mul_of_one_le_left hγ_sq hP1_pos
        linarith only [heq, hmul_γ, hP_sq]
      linarith only [h1, h3, h4, h5]
    have hb₁_poly : |(b₁ : ℝ)| ≤ (P1 * (P1 * (1 + β + γ_b + 1) + 1)) * (n₁ : ℝ) ^ 3 := by
      have h1 : (m₂ : ℝ) * (n₁ : ℝ) ≤ P1 * (n₁ : ℝ) ^ 3 := by
        calc (m₂ : ℝ) * (n₁ : ℝ) ≤ (P1 * (n₁ : ℝ)) * (n₁ : ℝ) :=
              mul_le_mul_of_nonneg_right (hCm_eq2.le.trans hC_m_lin) hn₁_nn
          _ = P1 * (n₁ : ℝ) ^ 2 := by ring
          _ ≤ P1 * (n₁ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hn2_sq hP1_nn
      have h2 : (m₁ : ℝ) * (n₂ : ℝ) ≤ (P1 * (P1 * (1 + β + γ_b + 1))) * (n₁ : ℝ) ^ 3 := by
        calc (m₁ : ℝ) * (n₂ : ℝ)
            ≤ (P1 * (n₁ : ℝ)) * ((P1 * (1 + β + γ_b + 1)) * (n₁ : ℝ) ^ 2) :=
              mul_le_mul (hCm_eq1.le.trans hC_m_lin) hn₂_le (by positivity) (by positivity)
          _ = (P1 * (P1 * (1 + β + γ_b + 1))) * (n₁ : ℝ) ^ 3 := by ring
      have hsum_eq :
          (P1 * (P1 * (1 + β + γ_b + 1))) * (n₁ : ℝ) ^ 3 + P1 * (n₁ : ℝ) ^ 3 =
            (P1 * (P1 * (1 + β + γ_b + 1) + 1)) * (n₁ : ℝ) ^ 3 := by ring
      linarith only [hb₁_le, h1, h2, hsum_eq]
    have hb₂_poly : |(b₂ : ℝ)| ≤ P1 * (n₁ : ℝ) ^ 3 := by
      have h : (b₂ : ℝ) = (m₁ : ℝ) - (m₂ : ℝ) := by dsimp [b₂]; push_cast; ring
      rw [h, abs_of_neg (by exact_mod_cast (by omega : (m₁ : ℤ) - (m₂ : ℤ) < 0)), neg_sub]
      calc (m₂ : ℝ) - (m₁ : ℝ) ≤ C_m := by linarith [show (0 : ℝ) ≤ m₁ by positivity]
        _ ≤ P1 * (n₁ : ℝ) := hC_m_lin
        _ ≤ P1 * (n₁ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hn1_cube hP1_nn
    have hdiv1 : |(b₁ : ℝ)| / (2 * Real.log B₂) ≤
        (1 / (2 * Real.log B₂)) * ((P1 * (P1 * (1 + β + γ_b + 1) + 1)) * (n₁ : ℝ) ^ 3) := by
      rw [div_eq_mul_inv, mul_comm _ (2 * Real.log B₂)⁻¹, ← one_div]
      exact mul_le_mul_of_nonneg_left hb₁_poly (by positivity)
    have hdiv2 : |(b₂ : ℝ)| / (2 * Real.log B₁) ≤
        (1 / (2 * Real.log B₁)) * (P1 * (n₁ : ℝ) ^ 3) := by
      rw [div_eq_mul_inv, mul_comm _ (2 * Real.log B₁)⁻¹, ← one_div]
      exact mul_le_mul_of_nonneg_left hb₂_poly (by positivity)
    have hP_le : P1 ≤ P1 * (P1 * (1 + β + γ_b + 1) + 1) := by
      have h1 : (1 : ℝ) ≤ P1 * (1 + β + γ_b + 1) + 1 := by
        have : 0 ≤ P1 * (1 + β + γ_b + 1) := by positivity
        linarith only [this]
      exact le_mul_of_one_le_right hP1_nn h1
    have hdiv2' : |(b₂ : ℝ)| / (2 * Real.log B₁) ≤
        (1 / (2 * Real.log B₁)) * ((P1 * (P1 * (1 + β + γ_b + 1) + 1)) * (n₁ : ℝ) ^ 3) :=
      hdiv2.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hP_le (by positivity)) (by positivity))
    have hsum_α :
        (1 / (2 * Real.log B₂)) * ((P1 * (P1 * (1 + β + γ_b + 1) + 1)) * (n₁ : ℝ) ^ 3) +
          (1 / (2 * Real.log B₁)) * ((P1 * (P1 * (1 + β + γ_b + 1) + 1)) * (n₁ : ℝ) ^ 3) =
        (α * (P1 * (P1 * (1 + β + γ_b + 1) + 1))) * (n₁ : ℝ) ^ 3 := by
      rw [hα_eq]; ring
    have hα_le_Q1 : α * (P1 * (P1 * (1 + β + γ_b + 1) + 1)) ≤ Q1 := by
      have h0 : 0 ≤ Real.exp 10.5 + Real.exp 1 + 1 := by positivity
      linarith only [hQ1_eq, h0]
    calc |(b₁ : ℝ)| / (2 * Real.log B₂) + |(b₂ : ℝ)| / (2 * Real.log B₁)
        ≤ (α * (P1 * (P1 * (1 + β + γ_b + 1) + 1))) * (n₁ : ℝ) ^ 3 := by
            linarith only [hdiv1, hdiv2', hsum_α]
      _ ≤ Q1 * (n₁ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hα_le_Q1 (by positivity)
  have hCmKc : C_m * K_c ≤ (P1 * K_c) * (n₁ : ℝ) := by
    calc C_m * K_c ≤ (P1 * (n₁ : ℝ)) * K_c := mul_le_mul_of_nonneg_right hC_m_lin hK_c_pos.le
      _ = (P1 * K_c) * (n₁ : ℝ) := by ring
  exact lmn_n1_bound_of_lmn_ineq hε_gt_e hn₁ hlogB₁_pos hlogB₂_pos hM_eq hM_ge
    hQ1_e hQ1_10 hQ2_pos hQ2_e hQ2_pk hT_eq hC_rhs_pos hCmKc hb'_le hlmn

/-- **Main effective bound on the smaller exponent `n₁`** (`\label{eq:linearform_noDelta}` ->
`n₁ < C_{n₁}(b)`): for every `b ≥ 2`, there exists a threshold `C_{n₁} : ℝ` depending only on `b`
such that for any `a > b` admitting two simultaneous Pell solutions with `n₁ < n₂`, `m₁ < m₂`,
`n₁ < C_{n₁}`. -/
theorem exists_n1_bound_of_two_solutions (b : ℕ) (hb : 2 ≤ b) :
    ∃ C_n1 : ℝ, 0 < C_n1 ∧
      ∀ a x₁ y₁ z₁ x₂ y₂ z₂ : ℕ, b < a →
        IsSimultaneousSol a b x₁ y₁ z₁ → IsSimultaneousSol a b x₂ y₂ z₂ →
        ∀ m₁ n₁ m₂ n₂ : ℕ, 1 ≤ m₁ → 1 ≤ n₁ → 1 ≤ m₂ → 1 ≤ n₂ →
          n₁ < n₂ → m₁ < m₂ →
          (pellOneUnit a) ^ m₁ < (pellOneUnit b) ^ n₁ / Real.sqrt b →
          (pellOneUnit b) ^ n₁ / Real.sqrt b < cOne b (pellOneUnit b) * (pellOneUnit a) ^ m₁ →
          ((pellOneUnit b) ^ n₁ / Real.sqrt b) * ((pellOneUnit a) ^ m₁)⁻¹ - 1 <
            (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m₁ : ℤ)) →
          0 < -(m₁ : ℝ) * Real.log (pellOneUnit a) + (n₁ : ℝ) * Real.log (pellOneUnit b) -
            Real.log (Real.sqrt b) →
          -(m₁ : ℝ) * Real.log (pellOneUnit a) + (n₁ : ℝ) * Real.log (pellOneUnit b) -
            Real.log (Real.sqrt b) <
            (cOne b (pellOneUnit b) ^ 2 * (b : ℝ) + cOne b (pellOneUnit b)) *
              (pellOneUnit b) ^ (-2 * (n₁ : ℤ)) →
          (pellOneUnit a) ^ m₂ < (pellOneUnit b) ^ n₂ / Real.sqrt b →
          (pellOneUnit b) ^ n₂ / Real.sqrt b < cOne b (pellOneUnit b) * (pellOneUnit a) ^ m₂ →
          ((pellOneUnit b) ^ n₂ / Real.sqrt b) * ((pellOneUnit a) ^ m₂)⁻¹ - 1 <
            (1 + 1 / (b : ℝ)) * (pellOneUnit a) ^ (-2 * (m₂ : ℤ)) →
          0 < -(m₂ : ℝ) * Real.log (pellOneUnit a) + (n₂ : ℝ) * Real.log (pellOneUnit b) -
            Real.log (Real.sqrt b) →
          -(m₂ : ℝ) * Real.log (pellOneUnit a) + (n₂ : ℝ) * Real.log (pellOneUnit b) -
            Real.log (Real.sqrt b) <
            (cOne b (pellOneUnit b) ^ 2 * (b : ℝ) + cOne b (pellOneUnit b)) *
              (pellOneUnit b) ^ (-2 * (n₂ : ℤ)) →
          (n₁ : ℝ) < C_n1 := by
  by_cases hsq_b : IsSquare (b : ℤ)
  · refine ⟨1, zero_lt_one,
      fun a x₁ y₁ z₁ x₂ y₂ z₂ hba hsol₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
    rcases isSimultaneousSol_iff.mp hsol₁ with ⟨hx1, _, hz1, _, hb_eq⟩
    exact False.elim (not_isSquare_of_pell_one (by omega) hz1 hx1 hb_eq hsq_b)
  · have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
    have hs_ge1 : (1 : ℝ) < Real.sqrt b := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
    have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit hb2 hsq_b
    have hε_pos : 0 < pellOneUnit b := zero_lt_one.trans hε1
    have hlogε_pos : 0 < Real.log (pellOneUnit b) := Real.log_pos hε1
    have hlog_sb_pos : 0 < Real.log (Real.sqrt b) := Real.log_pos hs_ge1
    let ε : ℝ := pellOneUnit b
    let B₁ : ℝ := Real.sqrt ε
    let B₂ : ℝ := Real.exp (max (Real.log (Real.sqrt b)) (1 / 2))
    have hB₁_gt1 : 1 < B₁ := by dsimp [B₁]; rw [Real.lt_sqrt zero_le_one]; linarith
    have hB₂_gt1 : 1 < B₂ :=
      Real.one_lt_exp_iff.mpr (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    have hlogB₁_pos : 0 < Real.log B₁ := Real.log_pos hB₁_gt1
    have hlogB₂_pos : 0 < Real.log B₂ := Real.log_pos hB₂_gt1
    let K_mat : ℝ := matveevCoeffConst b
    have hK_mat_pos : 0 < K_mat := matveevCoeffConst_pos hb hsq_b
    let S_b : ℝ := Real.log (cOne b ε * Real.sqrt b) / Real.log ε + 2
    have hS_b_pos : 0 < S_b := by
      have hc1 : 1 < cOne b ε := one_lt_cOne (by omega) hε_pos
      have : 1 < cOne b ε * Real.sqrt b := by nlinarith
      have : 0 < Real.log (cOne b ε * Real.sqrt b) / Real.log ε :=
        div_pos (Real.log_pos this) hlogε_pos
      dsimp [S_b]; linarith
    let M_lmn : ℝ := 24.34 * 16 * Real.log B₁ * Real.log B₂
    have hM_lmn_pos : 0 < M_lmn := by positivity
    let α : ℝ := 1 / (2 * Real.log B₂) + 1 / (2 * Real.log B₁)
    let β : ℝ := Real.log (Real.sqrt b) / Real.log ε
    let γ_b : ℝ := Real.log (cOne b ε * Real.sqrt b) / Real.log ε
    let K_c : ℝ := cOne b ε ^ 2 * (b : ℝ) + cOne b ε
    let P1 : ℝ := K_mat * (K_mat + 1) * (1 + S_b) + 1
    let Q1 : ℝ := α * (P1 * (P1 * (1 + β + γ_b + 1) + 1)) + Real.exp 10.5 + Real.exp 1 + 1
    let Q2 : ℝ := Real.exp 0.14 * Q1 + P1 * K_c + 1
    let T : ℝ := 200 * M_lmn / Real.log ε + 1
    let C_n1 : ℝ :=
      (M_lmn * (16 * Q2 ^ 2 / T + 160 * T) + 24 * T + 12 * Q2 / T + 1) / Real.log ε + 1
    have hc1_pos : 0 < cOne b ε := zero_lt_one.trans (one_lt_cOne (by omega) hε_pos)
    have hγ_b_pos : 0 < γ_b := by
      have hc1 : 1 < cOne b ε := one_lt_cOne (by omega) hε_pos
      have : 1 < cOne b ε * Real.sqrt b := by nlinarith
      dsimp [γ_b]; exact div_pos (Real.log_pos this) hlogε_pos
    have hC_pos : 0 < C_n1 := by
      have hQ1_pos : 0 < Q1 := by
        have h0 : 0 < Real.exp 1 + 1 := by positivity
        have h1 : 0 ≤ α * (P1 * (P1 * (1 + β + γ_b + 1) + 1)) + Real.exp 10.5 := by
          dsimp [α, β, P1]; positivity
        dsimp [Q1]; linarith only [h0, h1]
      have hQ2_pos : 0 < Q2 := by
        have h0 : 0 ≤ Real.exp 0.14 * Q1 + P1 * K_c := by
          dsimp [P1, K_c]; positivity
        dsimp [Q2]; linarith only [h0]
      have hT_pos : 0 < T := by
        have : 0 ≤ 200 * M_lmn / Real.log ε := by positivity
        dsimp [T]; linarith
      have : 0 ≤ (M_lmn * (16 * Q2 ^ 2 / T + 160 * T) + 24 * T + 12 * Q2 / T + 1) / Real.log ε := by
        positivity
      dsimp [C_n1]; linarith
    exact ⟨C_n1, hC_pos, exists_n1_bound_body hb hsq_b hK_mat_pos hS_b_pos
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩

private lemma half_pow_add_zpow_neg_strictMono {δ : ℝ} (hδ : 1 < δ) {m₁ m₂ : ℕ}
    (hm : m₁ < m₂) :
    (δ ^ m₁ + δ ^ (-(m₁ : ℤ))) / 2 < (δ ^ m₂ + δ ^ (-(m₂ : ℤ))) / 2 := by
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have ha1 : 1 ≤ δ ^ m₁ := one_le_pow₀ hδ.le
  have hab_lt : δ ^ m₁ < δ ^ m₂ := pow_lt_pow_right₀ hδ hm
  have hb1 : 1 < δ ^ m₂ := ha1.trans_lt hab_lt
  have hprod : 1 < δ ^ m₁ * δ ^ m₂ := by nlinarith
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  have hdiff :
      (δ ^ m₂ + (δ ^ m₂)⁻¹) - (δ ^ m₁ + (δ ^ m₁)⁻¹) =
        (δ ^ m₂ - δ ^ m₁) * (1 - (δ ^ m₁ * δ ^ m₂)⁻¹) := by
    field_simp [(pow_pos hδ_pos m₁).ne', (pow_pos hδ_pos m₂).ne']
    ring
  have hinv_lt1 : (δ ^ m₁ * δ ^ m₂)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hprod
  have hpos : 0 < (δ ^ m₂ + (δ ^ m₂)⁻¹) - (δ ^ m₁ + (δ ^ m₁)⁻¹) := by
    rw [hdiff]; exact mul_pos (by linarith) (by linarith)
  linarith

private lemma half_pow_sub_zpow_neg_div_strictMono {δ s : ℝ} (hδ : 1 < δ) (hs : 0 < s)
    {n₁ n₂ : ℕ} (hn : n₁ < n₂) :
    (δ ^ n₁ - δ ^ (-(n₁ : ℤ))) / (2 * s) < (δ ^ n₂ - δ ^ (-(n₂ : ℤ))) / (2 * s) := by
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ
  have hlt1 : δ ^ n₁ < δ ^ n₂ := pow_lt_pow_right₀ hδ hn
  have hlt2 : (δ ^ n₂)⁻¹ < (δ ^ n₁)⁻¹ :=
    inv_strictAnti₀ (pow_pos hδ_pos n₁) hlt1
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- **Main Theorem (`\label{thm:main}` in `main.tex`)**:
For every fixed integer `b ≥ 2`, there exists an effective constant `a₀` depending only on `b`
such that for all `a ≥ a₀`, the simultaneous Pell equations `x^2 - a y^2 = 1` and
`z^2 - b x^2 = 1` have at most one solution `(x, y, z)` in positive integers. -/
theorem exists_a0_atMostOneSolution (b : ℕ) (hb : 2 ≤ b) :
    ∃ a₀ : ℕ, b < a₀ ∧ ∀ a : ℕ, a₀ ≤ a → AtMostOneSolution a b := by
  by_cases hsq_b : IsSquare (b : ℤ)
  · refine ⟨b + 1, Nat.lt_succ_self b, fun a ha x₁ y₁ z₁ _ _ _ hsol₁ _ ↦ ?_⟩
    rcases isSimultaneousSol_iff.mp hsol₁ with ⟨hx1, _, hz1, _, hb_eq⟩
    exact False.elim (not_isSquare_of_pell_one (by omega) hz1 hx1 hb_eq hsq_b)
  · obtain ⟨C_n1, hC_pos, hbound⟩ := exists_n1_bound_of_two_solutions b hb
    set N₁ : ℕ := Nat.ceil C_n1
    set a₀ : ℕ := max (b + 1) (Nat.ceil (((pellOneUnit b) ^ N₁) ^ 2 / 4) + 1)
    refine ⟨a₀, lt_of_lt_of_le (Nat.lt_succ_self b) (le_max_left _ _),
      fun a ha x₁ y₁ z₁ x₂ y₂ z₂ hsol₁ hsol₂ ↦ ?_⟩
    have hba : b < a := lt_of_lt_of_le
      (lt_of_lt_of_le (Nat.lt_succ_self b) (le_max_left _ _)) ha
    have ha_ceil : Nat.ceil (((pellOneUnit b) ^ N₁) ^ 2 / 4) + 1 ≤ a :=
      (le_max_right _ _).trans ha
    have hcontra : ∀ u₁ v₁ w₁ u₂ v₂ w₂ : ℕ,
        IsSimultaneousSol a b u₁ v₁ w₁ → IsSimultaneousSol a b u₂ v₂ w₂ → u₁ < u₂ → False := by
      intro u₁ v₁ w₁ u₂ v₂ w₂ h₁ h₂ hu_lt
      obtain ⟨hsq_a, _, m₁, n₁, hm₁, hn₁, hu₁_a, hu₁_b, h1_diff, h1_c1, h1_ξ, h1_low, _, h1_eps⟩ :=
        simultaneousSol_power_params hb hba h₁
      obtain ⟨_, _, m₂, n₂, hm₂, hn₂, hu₂_a, hu₂_b, h2_diff, h2_c1, h2_ξ, h2_low, _, h2_eps⟩ :=
        simultaneousSol_power_params hb hba h₂
      have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
      have hb2 : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
      have hδ1 : 1 < pellOneUnit a := one_lt_pellOneUnit ha2 hsq_a
      have hε1 : 1 < pellOneUnit b := one_lt_pellOneUnit hb2 hsq_b
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
      have hu_ltR : (u₁ : ℝ) < u₂ := by exact_mod_cast hu_lt
      have hm_lt : m₁ < m₂ := by
        by_contra! hm_ge
        rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
        · linarith
        · have := half_pow_add_zpow_neg_strictMono hδ1 hm_gt
          linarith
      have hn_lt : n₁ < n₂ := by
        by_contra! hn_ge
        rcases eq_or_lt_of_le hn_ge with rfl | hn_gt
        · linarith
        · have := half_pow_sub_zpow_neg_div_strictMono hε1 hs_pos hn_gt
          linarith
      have hn1_lt := hbound a u₁ v₁ w₁ u₂ v₂ w₂ hba h₁ h₂ m₁ n₁ m₂ n₂ hm₁ hn₁ hm₂ hn₂
        hn_lt hm_lt h1_diff h1_c1 h1_ξ h1_low h1_eps h2_diff h2_c1 h2_ξ h2_low h2_eps
      have hn1_le : n₁ ≤ N₁ := Nat.cast_le.mp (hn1_lt.le.trans (Nat.le_ceil C_n1))
      have hs_ge1 : (1 : ℝ) < Real.sqrt b := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast hb)
      have hδ_pow_ge : pellOneUnit a ≤ (pellOneUnit a) ^ m₁ := le_self_pow₀ hδ1.le (by omega)
      have hε_pow_le : (pellOneUnit b) ^ n₁ ≤ (pellOneUnit b) ^ N₁ :=
        pow_le_pow_right₀ hε1.le hn1_le
      have hdiv_lt : (pellOneUnit b) ^ n₁ / Real.sqrt b < (pellOneUnit b) ^ n₁ :=
        div_lt_self (pow_pos (zero_lt_one.trans hε1) n₁) hs_ge1
      have h2sa : 2 * Real.sqrt a < pellOneUnit a := by
        have h := two_mul_sqrt_lt_pellOneUnit ha2 hsq_a
        have hsq : Real.sqrt ((a : ℤ) : ℝ) = Real.sqrt a := by norm_cast
        linarith
      have h2sa_lt : 2 * Real.sqrt a < (pellOneUnit b) ^ N₁ := by linarith
      have hsq_lt : 4 * (a : ℝ) < ((pellOneUnit b) ^ N₁) ^ 2 := by
        have h := pow_lt_pow_left₀ h2sa_lt (by positivity) (by decide : 2 ≠ 0)
        have hl : (2 * Real.sqrt a) ^ 2 = 4 * (a : ℝ) := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg a)]; ring
        linarith
      have ha_geR : ((Nat.ceil (((pellOneUnit b) ^ N₁) ^ 2 / 4) + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast ha_ceil
      have hceil_ge : ((pellOneUnit b) ^ N₁) ^ 2 / 4 ≤ Nat.ceil (((pellOneUnit b) ^ N₁) ^ 2 / 4) :=
        Nat.le_ceil _
      push_cast at ha_geR
      linarith
    have hx_eq : x₁ = x₂ := by
      by_contra hx_ne
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · exact hcontra x₁ y₁ z₁ x₂ y₂ z₂ hsol₁ hsol₂ hlt
      · exact hcontra x₂ y₂ z₂ x₁ y₁ z₁ hsol₂ hsol₁ hgt
    subst hx_eq
    obtain ⟨hy_eq, hz_eq⟩ := eq_of_x_eq_of_isSimultaneousSol (by omega) hsol₁ hsol₂
    exact ⟨rfl, hy_eq, hz_eq⟩

end Papers.arxiv_2406_06191
