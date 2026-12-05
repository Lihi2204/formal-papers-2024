module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxiang Chen, Meng Li, Xiaoming Sun,
   "Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices",
   arXiv:2410.04924, https://arxiv.org/abs/2410.04924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04924.Case2Algebra
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases

/-!
# Case 2 Formal Disproof of Lemma 1 (Section 4.3)

This module constructs an explicit two-stage counterexample refuting Lemma 1 (`lemma:lemma1`,
`main.tex:597-599`) of Chen, Li, and Sun (`arXiv:2410.04924`) under all standing and local
hypotheses, both from `|0̄⟩ = |cc⟩` (`main.tex:610-615`) and from the exact uniform superposition
`uniformInitialState`.

## Main results

- `case2_counterexample_amplitudes`: for every `M ≥ 100000` and `m ≥ 1`, setting `N = 2m, n = m`,
  the two-stage schedule (`case2CounterAlpha`, `case2CounterBeta`) achieves squared overlaps
  `≥ 1 / 4` on both `|bc⟩` and `|cb⟩`, starting from either `|cc⟩` or `uniformInitialState`.
- `not_lemma1`: unconditional disproof of Lemma 1 (`main.tex:597-599`) from `|cc⟩`.
- `not_lemma1_uniform`: unconditional disproof of Lemma 1 from `uniformInitialState`.
- `lemma1_hypotheses_nonvacuity`: non-degenerate standing-hypothesis witness
  (`M = 4, N = 5, n = 2`, matching Figure 2).
-/

public section

namespace Papers.arxiv_2410_04924

open Complex SimpleGraph
open scoped BigOperators Matrix

section Stage1AndTransition

/-- Exact transition step bound: `‖U(π, 0) U(π, π) v_target₁ - v_ca_ac‖ ≤ 2 / √(M - 1)`. -/
private lemma case2_transition_dist {M m : ℕ} (hM : 3 ≤ M) (hm : 1 ≤ m) :
    let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    let v_target₁ : Fin 5 → ℂ := ![-r2, r2, 0, 0, 0]
    let v_ca_ac : Fin 5 → ℂ := ![r2, r2, 0, 0, 0]
    vecNorm5 ((case2Search M (2 * m) m Real.pi 0 * case2Search M (2 * m) m Real.pi Real.pi) *ᵥ
        v_target₁ - v_ca_ac) ≤
      2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
  dsimp only
  set r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  set v_target₁ : Fin 5 → ℂ := ![-r2, r2, 0, 0, 0]
  set v_ca_ac : Fin 5 → ℂ := ![r2, r2, 0, 0, 0]
  set U₁ := case2Search M (2 * m) m Real.pi Real.pi
  set U₀ := case2Search M (2 * m) m Real.pi 0
  obtain ⟨hw_eq, hwa2, h2a, _, _, hsumW⟩ := case2_half_weights hM hm
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hr2_sq : ‖r2‖ ^ 2 = 1 / 2 := by
    dsimp only [r2]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.sqrt_pos.mpr (by norm_num)), inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hstep1 : vecNorm5 (U₁ *ᵥ v_target₁ - v_target₁) = 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_pi_pi_mulVec_eval M (2 * m) m v_target₁
    rw [← hw_eq] at h1 h2 h4
    have hsq : vecNorm5 (U₁ *ᵥ v_target₁ - v_target₁) ^ 2 =
        (1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 := by
      rw [vecNorm5_sq, Fin.sum_univ_five, div_pow, one_pow, Real.sq_sqrt hM1pos.le]
      dsimp only [U₁]
      simp only [Pi.sub_apply]
      rw [h0, h1, h2, h3, h4]
      simp only [v_target₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, sub_zero]
      have hc1 : 2 * (case2Wa M (2 * m) m : ℂ) * ((case2Wa M (2 * m) m : ℂ) * -r2) - -r2 - r2 =
          -(2 * (case2Wa M (2 * m) m : ℂ) ^ 2 * r2) := by ring
      have hc2 : 2 * (case2Wa M (2 * m) m : ℂ) * ((case2Wa M (2 * m) m : ℂ) * -r2) =
          -(2 * (case2Wa M (2 * m) m : ℂ) ^ 2 * r2) := by ring
      have hc4 : 2 * (case2Wc M : ℂ) * ((case2Wa M (2 * m) m : ℂ) * -r2) =
          -(2 * (case2Wc M : ℂ) * (case2Wa M (2 * m) m : ℂ) * r2) := by ring
      have h0' : -r2 - -r2 = 0 := by ring
      rw [h0', hc1, hc2, hc4]
      simp only [norm_zero, zero_pow (by norm_num : 2 ≠ 0), norm_neg, norm_mul, norm_pow,
        norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hr2_sq]
      linear_combination 2 * case2Wa M (2 * m) m ^ 2 * hsumW + h2a
    nlinarith only [hsq, vecNorm5_nonneg (U₁ *ᵥ v_target₁ - v_target₁),
      show 0 ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) by positivity]
  have hstep2 : vecNorm5 (U₀ *ᵥ v_target₁ - v_ca_ac) = 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_pi_zero_mulVec_eval M (2 * m) m v_target₁
    rw [← hw_eq] at h1 h2 h4
    have hsq : vecNorm5 (U₀ *ᵥ v_target₁ - v_ca_ac) ^ 2 =
        (1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 := by
      rw [vecNorm5_sq, Fin.sum_univ_five, div_pow, one_pow, Real.sq_sqrt hM1pos.le]
      dsimp only [U₀]
      simp only [Pi.sub_apply]
      rw [h0, h1, h2, h3, h4]
      simp only [v_target₁, v_ca_ac, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, sub_zero, sub_self, norm_zero]
      have hc1 : 2 * (case2Wa M (2 * m) m : ℂ) * ((case2Wa M (2 * m) m : ℂ) * -r2) - -r2 - r2 =
          -(2 * (case2Wa M (2 * m) m : ℂ) ^ 2 * r2) := by ring
      have hc2 : 2 * (case2Wa M (2 * m) m : ℂ) * ((case2Wa M (2 * m) m : ℂ) * -r2) =
          -(2 * (case2Wa M (2 * m) m : ℂ) ^ 2 * r2) := by ring
      have hc4 : 2 * (case2Wc M : ℂ) * ((case2Wa M (2 * m) m : ℂ) * -r2) =
          -(2 * (case2Wc M : ℂ) * (case2Wa M (2 * m) m : ℂ) * r2) := by ring
      rw [hc1, hc2, hc4]
      simp only [zero_pow (by norm_num : 2 ≠ 0), norm_neg, norm_mul, norm_pow,
        norm_ofNat, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hr2_sq]
      linear_combination 2 * case2Wa M (2 * m) m ^ 2 * hsumW + h2a
    nlinarith only [hsq, vecNorm5_nonneg (U₀ *ᵥ v_target₁ - v_ca_ac),
      show 0 ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) by positivity]
  rw [← Matrix.mulVec_mulVec]
  have htri := vecNorm5_sub_le (U₀ *ᵥ (U₁ *ᵥ v_target₁)) (U₀ *ᵥ v_target₁) v_ca_ac
  have hunit : vecNorm5 (U₀ *ᵥ (U₁ *ᵥ v_target₁) - U₀ *ᵥ v_target₁) =
      vecNorm5 (U₁ *ᵥ v_target₁ - v_target₁) := by
    rw [← Matrix.mulVec_sub]
    exact vecNorm5_mulVec_search hM (by omega) (by omega) Real.pi 0 _
  rw [hunit, hstep1, hstep2] at htri
  have h2s : 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) + 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) =
      2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
  linarith

/-- Stage 1 helper: bounds on `θ₊`, `e^{i θ₊ t₁} - i`, and the coefficient `q - i / 2`. -/
private lemma case2_stage1_q_bound {M m : ℕ} (hM : 100 ≤ M) (hm : 1 ≤ m) :
    let θ := case2ThetaPlus M (2 * m) m
    let t₁ := 2 * Nat.floor (Real.pi / (4 * θ))
    let eP := case2EigenvectorTheta M (2 * m) m θ
    let NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
    let q : ℂ := Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))
    θ ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) ∧
    ‖Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) - Complex.I‖ ≤
      6 / Real.sqrt ((M - 1 : ℕ) : ℝ) ∧
    ‖q - Complex.I / 2‖ ≤ 10 / Real.sqrt ((M - 1 : ℕ) : ℝ) ∧
    2 ≤ NP ∧
    ‖eP 4‖ ^ 2 ≤ 2 := by
  dsimp only
  set θ := case2ThetaPlus M (2 * m) m
  set k₁ := Nat.floor (Real.pi / (4 * θ))
  set t₁ := 2 * k₁
  set eP := case2EigenvectorTheta M (2 * m) m θ
  set NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
  set q : ℂ := Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))
  have hM3 : 3 ≤ M := by omega
  have hmN : m < 2 * m := by omega
  obtain ⟨hw_eq, hwa2, h2a, hwc2, hwc2', _⟩ := case2_half_weights hM3 hm
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM1ge99 : (99 : ℝ) ≤ (M - 1 : ℕ) := by exact_mod_cast (by omega : 99 ≤ M - 1)
  have hsqrtM1_pos : 0 < Real.sqrt ((M - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hM1pos
  have hinv_le : 1 / ((M - 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hM1pos hsqrtM1_pos, one_mul, one_mul]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hM1pos.le]; linarith
    calc Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ Real.sqrt ((M - 1 : ℕ) : ℝ) *
          Real.sqrt ((M - 1 : ℕ) : ℝ) := le_mul_of_one_le_right hsqrtM1_pos.le h1
      _ = ((M - 1 : ℕ) : ℝ) := Real.mul_self_sqrt hM1pos.le
  have hθ := case2ThetaPlus_bounds hM3 hm hmN
  have hθ_pos : 0 < θ := hθ.1
  have hθ_lt : θ < Real.pi / 2 := hθ.2
  have hcos : Real.cos θ = case2CosPlus M (2 * m) m := cos_case2ThetaPlus hM3 hm hmN
  have hgap := case2_one_sub_cosPlus_bounds hM3 hm hmN
  have hgap_ub : 1 - case2CosPlus M (2 * m) m < 1 / (2 * ((M - 1 : ℕ) : ℝ)) := by
    have h1 : (m : ℝ) / (((M - 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ)) =
        1 / (2 * ((M - 1 : ℕ) : ℝ)) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hm0, hM1pos.ne']
    linarith [hgap.2]
  have hθ_ub : θ ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hsin_half_sq : Real.sin (θ / 2) ^ 2 = (1 - case2CosPlus M (2 * m) m) / 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have hss := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, hcos] at h2; linarith
    have hsin_ge : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hsq1 : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      have hEq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp [Real.pi_pos.ne']
      rw [hEq] at hsin_ge
      exact pow_le_pow_left₀ (div_nonneg hθ_pos.le Real.pi_pos.le) hsin_ge 2
    rw [hsin_half_sq, div_pow] at hsq1
    have hpi2 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hθ2 : θ ^ 2 ≤ 9 / ((M - 1 : ℕ) : ℝ) := by
      have h1 : θ ^ 2 ≤ Real.pi ^ 2 * ((1 - case2CosPlus M (2 * m) m) / 2) := by
        rwa [div_le_iff₀ (sq_pos_of_pos Real.pi_pos), mul_comm] at hsq1
      calc θ ^ 2 ≤ 16 * ((1 / (2 * ((M - 1 : ℕ) : ℝ))) / 2) := by
            have h2 : (1 - case2CosPlus M (2 * m) m) / 2 ≤ (1 / (2 * ((M - 1 : ℕ) : ℝ))) / 2 := by
              linarith
            have h3 : 0 ≤ (1 - case2CosPlus M (2 * m) m) / 2 := by
              rw [← hsin_half_sq]; positivity
            exact h1.trans (mul_le_mul hpi2 h2 h3 (by norm_num))
        _ = 4 / ((M - 1 : ℕ) : ℝ) := by ring
        _ ≤ 9 / ((M - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by norm_num) hM1pos.le
    have hsq : θ ^ 2 ≤ (3 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hM1pos.le]; norm_num; exact hθ2
    nlinarith only [hsq, hθ_pos, show 0 ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) by positivity]
  have hcP_gt : (3 / 4 : ℝ) < case2CosPlus M (2 * m) m := by
    have hwc_ge : (3 / 4 : ℝ) ≤ case2Wc M ^ 2 := by
      rw [hwc2, div_le_div_iff₀ (by norm_num) hM1pos]
      have : 3 * ((M - 1 : ℕ) : ℝ) ≤ 4 * ((M - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 * (M - 1) ≤ 4 * (M - 2))
      linarith
    exact lt_of_le_of_lt hwc_ge (case2CosPlus_bounds hM3 hm hmN).1
  have hNP_eq : NP = 2 + 2 * case2Wb M (2 * m) m ^ 2 / case2CosPlus M (2 * m) m ^ 2 :=
    norm_sq_case2EigenvectorThetaPlus hM3 hm hmN
  have hNP_ge2 : 2 ≤ NP := by
    rw [hNP_eq]
    linarith [show 0 ≤ 2 * case2Wb M (2 * m) m ^ 2 / case2CosPlus M (2 * m) m ^ 2 by positivity]
  have hNP_le : NP ≤ 2 + 2 / ((M - 1 : ℕ) : ℝ) := by
    rw [hNP_eq, ← hw_eq, h2a]
    have hc2 : (1 / 2 : ℝ) ≤ case2CosPlus M (2 * m) m ^ 2 := by nlinarith only [hcP_gt]
    have h1 : (1 / ((M - 1 : ℕ) : ℝ)) / case2CosPlus M (2 * m) m ^ 2 ≤ 2 / ((M - 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hM1pos]
      have h2 : 1 / ((M - 1 : ℕ) : ℝ) * ((M - 1 : ℕ) : ℝ) = 1 := by field_simp [hM1pos.ne']
      linarith
    linarith
  have h4_norm_sq : ‖eP 4‖ ^ 2 = 2 * case2Wc M ^ 2 / (1 + case2CosPlus M (2 * m) m) :=
    norm_sq_case2EigenvectorThetaPlus_four hM3 hm hmN
  have hwc1 : case2Wc M ^ 2 ≤ 1 := by
    rw [hwc2, div_le_one hM1pos]; exact_mod_cast (by omega : M - 2 ≤ M - 1)
  have h4_sq_le2 : ‖eP 4‖ ^ 2 ≤ 2 := by
    rw [h4_norm_sq, div_le_iff₀ (by linarith)]; linarith
  have h4_norm_le2 : ‖eP 4‖ ≤ 2 := by nlinarith only [h4_sq_le2, norm_nonneg (eP 4)]
  have hphase_diff : ‖Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) - Complex.I‖ ≤
      6 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hfl1 : Real.pi / (4 * θ) - 1 < (k₁ : ℝ) := by
      have := Nat.lt_floor_add_one (Real.pi / (4 * θ)); linarith
    have hfl2 : (k₁ : ℝ) ≤ Real.pi / (4 * θ) :=
      Nat.floor_le (div_nonneg Real.pi_pos.le (by linarith))
    have ht1_cast : (t₁ : ℝ) = 2 * (k₁ : ℝ) := by dsimp only [t₁]; push_cast; ring
    have hprod1 : Real.pi / 2 - 2 * θ < θ * (t₁ : ℝ) := by
      rw [ht1_cast]
      have hmul := mul_lt_mul_of_pos_left hfl1 (show 0 < 2 * θ by linarith)
      have hEq : 2 * θ * (Real.pi / (4 * θ) - 1) = Real.pi / 2 - 2 * θ := by
        field_simp [hθ_pos.ne']; ring
      linarith
    have hprod2 : θ * (t₁ : ℝ) ≤ Real.pi / 2 := by
      rw [ht1_cast]
      have hmul := mul_le_mul_of_nonneg_left hfl2 (show 0 ≤ 2 * θ by linarith)
      have hEq : 2 * θ * (Real.pi / (4 * θ)) = Real.pi / 2 := by field_simp [hθ_pos.ne']; ring
      linarith
    have habs : |θ * (t₁ : ℝ) - Real.pi / 2| ≤ 2 * θ := by
      rw [abs_le]; constructor <;> linarith
    have h23 : 2 * (3 / Real.sqrt ((M - 1 : ℕ) : ℝ)) = 6 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
    exact (norm_exp_I_sub_I_le _).trans (habs.trans (by linarith))
  have he4_diff : ‖star (eP 4) - 1‖ ≤ 5 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hst : star (eP 4) - 1 = star (eP 4 - 1) := by simp
    rw [hst, norm_star]
    obtain ⟨_, _, _, _, he4⟩ := case2EigenvectorTheta_entries M (2 * m) m θ
    have hden_ge : 1 ≤ ‖1 + Complex.exp (Complex.I * (θ : ℂ))‖ := by
      have hsq : ‖1 + Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 2 * (1 + Real.cos θ) := by
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        have hre : (1 + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).re =
            1 + Real.cos θ := by
          simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero]
        have him : (1 + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).im = Real.sin θ := by
          simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
            Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [hcos] at hsq
      nlinarith only [hsq, hcP_gt, norm_nonneg (1 + Complex.exp (Complex.I * (θ : ℂ)))]
    have hden_ne : 1 + Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show eP 4 = 2 * (case2Wc M : ℂ) / (1 + Complex.exp (Complex.I * (θ : ℂ))) from he4,
      show 2 * (case2Wc M : ℂ) / (1 + Complex.exp (Complex.I * (θ : ℂ))) - 1 =
        (2 * ((case2Wc M : ℂ) - 1) - (Complex.exp (Complex.I * (θ : ℂ)) - 1)) /
          (1 + Complex.exp (Complex.I * (θ : ℂ))) by field_simp [hden_ne]; ring,
      norm_div]
    have hwc_diff : ‖2 * ((case2Wc M : ℂ) - 1)‖ ≤ 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [norm_mul, norm_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs]
      have hwc_ge0 := case2Wc_nonneg M
      have hwc_le1 : case2Wc M ≤ 1 := by nlinarith only [hwc1, hwc_ge0]
      have h1 : 1 - case2Wc M ≤ 1 / ((M - 1 : ℕ) : ℝ) := by
        nlinarith only [hwc2', hwc_ge0, hwc_le1]
      have h21 : 2 * (1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) = 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
      rw [abs_of_nonpos (by linarith)]; linarith
    have hexp_diff : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤
        3 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
      (norm_exp_I_sub_one_le θ).trans (by rw [abs_of_pos hθ_pos]; exact hθ_ub)
    have h235 : 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) + 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) =
        5 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
    have hnum : ‖2 * ((case2Wc M : ℂ) - 1) - (Complex.exp (Complex.I * (θ : ℂ)) - 1)‖ ≤
        5 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      calc ‖2 * ((case2Wc M : ℂ) - 1) - (Complex.exp (Complex.I * (θ : ℂ)) - 1)‖
          ≤ ‖2 * ((case2Wc M : ℂ) - 1)‖ + ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ :=
            norm_sub_le _ _
        _ ≤ 5 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by linarith
    exact (div_le_self (norm_nonneg _) hden_ge).trans hnum
  have hNP_inv_diff : ‖((NP : ℂ))⁻¹ - (2 : ℂ)⁻¹‖ ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hreal : |NP⁻¹ - (2 : ℝ)⁻¹| ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      have hEq : NP⁻¹ - (2 : ℝ)⁻¹ = -(NP - 2) / (2 * NP) := by
        field_simp [show NP ≠ 0 by linarith]; ring
      rw [hEq, abs_div, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by linarith)]
      calc (NP - 2) / (2 * NP) ≤ (2 / ((M - 1 : ℕ) : ℝ)) / 4 :=
            div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
        _ = (1 / 2) * (1 / ((M - 1 : ℕ) : ℝ)) := by ring
        _ ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by linarith
    have hcast : ((NP : ℂ))⁻¹ - (2 : ℂ)⁻¹ = ((NP⁻¹ - (2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]; exact hreal
  have hq_diff : ‖q - Complex.I / 2‖ ≤ 10 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hsplit : q - Complex.I / 2 =
        (Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) - Complex.I) * (star (eP 4) / (NP : ℂ)) +
        Complex.I * ((star (eP 4) - 1) / (NP : ℂ)) +
        Complex.I * (((NP : ℂ))⁻¹ - (2 : ℂ)⁻¹) := by
      dsimp only [q]; ring
    rw [hsplit]
    have hnorm1 : ‖star (eP 4) / (NP : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith), div_le_one (by linarith)]
      linarith
    have h1 := norm_add_le
      ((Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) - Complex.I) * (star (eP 4) / (NP : ℂ)) +
        Complex.I * ((star (eP 4) - 1) / (NP : ℂ)))
      (Complex.I * (((NP : ℂ))⁻¹ - (2 : ℂ)⁻¹))
    have h2 := norm_add_le
      ((Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) - Complex.I) * (star (eP 4) / (NP : ℂ)))
      (Complex.I * ((star (eP 4) - 1) / (NP : ℂ)))
    rw [norm_mul, Complex.norm_I, one_mul] at h1
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul] at h2
    have ht1 : ‖Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) - Complex.I‖ *
        ‖star (eP 4) / (NP : ℂ)‖ ≤ 6 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      calc _ ≤ ‖Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) - Complex.I‖ * 1 :=
            mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg _)
        _ ≤ 6 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by linarith
    have ht2 : ‖(star (eP 4) - 1) / (NP : ℂ)‖ ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      calc ‖star (eP 4) - 1‖ / NP ≤ (5 / Real.sqrt ((M - 1 : ℕ) : ℝ)) / 2 :=
            div_le_div₀ (by positivity) he4_diff (by norm_num) hNP_ge2
        _ = (5 / 2) / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
        _ ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hsqrtM1_pos.le
    have h631 : 6 / Real.sqrt ((M - 1 : ℕ) : ℝ) + 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) +
        1 / Real.sqrt ((M - 1 : ℕ) : ℝ) = 10 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
    linarith
  exact ⟨hθ_ub, hphase_diff, hq_diff, hNP_ge2, h4_sq_le2⟩

/-- Stage 1 helper: `0 < w_a / sin θ₊ - 1 / √2 ≤ 3 / √(M - 1)` and `w_a / sin θ₊ ≤ 1`. -/
private lemma case2_stage1_wa_sin_bound {M m : ℕ} (hM : 100 ≤ M) (hm : 1 ≤ m) :
    let θ := case2ThetaPlus M (2 * m) m
    0 < case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹ ∧
    case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹ ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) ∧
    case2Wa M (2 * m) m / Real.sin θ ≤ 1 := by
  dsimp only
  set θ := case2ThetaPlus M (2 * m) m
  have hM3 : 3 ≤ M := by omega
  have hmN : m < 2 * m := by omega
  obtain ⟨hw_eq, hwa2, _, hwc2, _, hsumW⟩ := case2_half_weights hM3 hm
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM1ge99 : (99 : ℝ) ≤ (M - 1 : ℕ) := by exact_mod_cast (by omega : 99 ≤ M - 1)
  have hsqrtM1_pos : 0 < Real.sqrt ((M - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hM1pos
  have hinv_le : 1 / ((M - 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hM1pos hsqrtM1_pos, one_mul, one_mul]
    have h1 : (1 : ℝ) ≤ Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hM1pos.le]; linarith
    calc Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ Real.sqrt ((M - 1 : ℕ) : ℝ) *
          Real.sqrt ((M - 1 : ℕ) : ℝ) := le_mul_of_one_le_right hsqrtM1_pos.le h1
      _ = ((M - 1 : ℕ) : ℝ) := Real.mul_self_sqrt hM1pos.le
  have hθ := case2ThetaPlus_bounds hM3 hm hmN
  have hcos : Real.cos θ = case2CosPlus M (2 * m) m := cos_case2ThetaPlus hM3 hm hmN
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have hgap := case2_one_sub_cosPlus_bounds hM3 hm hmN
  have hgap_ub : 1 - case2CosPlus M (2 * m) m < 1 / (2 * ((M - 1 : ℕ) : ℝ)) := by
    have h1 : (m : ℝ) / (((M - 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ)) =
        1 / (2 * ((M - 1 : ℕ) : ℝ)) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hm0, hM1pos.ne']
    linarith [hgap.2]
  have hcP_gt : (3 / 4 : ℝ) < case2CosPlus M (2 * m) m := by
    have hwc_ge : (3 / 4 : ℝ) ≤ case2Wc M ^ 2 := by
      rw [hwc2, div_le_div_iff₀ (by norm_num) hM1pos]
      have : 3 * ((M - 1 : ℕ) : ℝ) ≤ 4 * ((M - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 * (M - 1) ≤ 4 * (M - 2))
      linarith
    exact lt_of_le_of_lt hwc_ge (case2CosPlus_bounds hM3 hm hmN).1
  have hcP_lt1 : case2CosPlus M (2 * m) m < 1 := (case2CosPlus_bounds hM3 hm hmN).2
  have hquad := case2CosPlus_quad M (2 * m) m
  rw [← hw_eq] at hquad
  have hwa_pos : 0 < case2Wa M (2 * m) m := by
    have h0 := case2Wa_nonneg M (2 * m) m
    have hsq : 0 < case2Wa M (2 * m) m ^ 2 := by rw [hwa2]; positivity
    nlinarith
  have hsin2 : Real.sin θ ^ 2 =
      (1 - case2CosPlus M (2 * m) m) * (1 + case2CosPlus M (2 * m) m) := by
    have hss := Real.sin_sq_add_cos_sq θ
    rw [hcos] at hss; linarith
  have h1mc : case2CosPlus M (2 * m) m * (1 - case2CosPlus M (2 * m) m) =
      case2Wa M (2 * m) m ^ 2 * (2 * case2CosPlus M (2 * m) m - 1) := by
    linear_combination -hquad - case2CosPlus M (2 * m) m * hsumW
  have hratio_sq : (case2Wa M (2 * m) m / Real.sin θ) ^ 2 - 1 / 2 =
      (1 - case2CosPlus M (2 * m) m) * (1 + 2 * case2CosPlus M (2 * m) m) /
        (2 * (2 * case2CosPlus M (2 * m) m - 1) * (1 + case2CosPlus M (2 * m) m)) := by
    rw [div_pow, hsin2]
    have h1mc_pos : 0 < 1 - case2CosPlus M (2 * m) m := by linarith
    have h1pc_pos : 0 < 1 + case2CosPlus M (2 * m) m := by linarith
    have h2cm1_pos : 0 < 2 * case2CosPlus M (2 * m) m - 1 := by linarith
    have hden1 : (1 - case2CosPlus M (2 * m) m) * (1 + case2CosPlus M (2 * m) m) ≠ 0 := by
      positivity
    have hden2 : 2 * (2 * case2CosPlus M (2 * m) m - 1) *
        (1 + case2CosPlus M (2 * m) m) ≠ 0 := by positivity
    rw [div_sub_div _ _ hden1 (by norm_num), div_eq_div_iff (by positivity) hden2]
    linear_combination -4 * (1 + case2CosPlus M (2 * m) m) * h1mc
  have hsq_pos : 0 < (case2Wa M (2 * m) m / Real.sin θ) ^ 2 - 1 / 2 := by
    rw [hratio_sq]
    exact div_pos (mul_pos (by linarith) (by linarith)) (by nlinarith only [hcP_gt])
  have hsq_ub : (case2Wa M (2 * m) m / Real.sin θ) ^ 2 - 1 / 2 ≤ 3 / ((M - 1 : ℕ) : ℝ) := by
    rw [hratio_sq]
    have hnum : (1 - case2CosPlus M (2 * m) m) * (1 + 2 * case2CosPlus M (2 * m) m) ≤
        (1 / (2 * ((M - 1 : ℕ) : ℝ))) * 3 :=
      mul_le_mul hgap_ub.le (by linarith) (by linarith) (by positivity)
    have hden : (1 : ℝ) ≤ 2 * (2 * case2CosPlus M (2 * m) m - 1) *
        (1 + case2CosPlus M (2 * m) m) := by nlinarith only [hcP_gt]
    calc _ ≤ ((1 / (2 * ((M - 1 : ℕ) : ℝ))) * 3) / 1 :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = (3 / 2) / ((M - 1 : ℕ) : ℝ) := by ring
      _ ≤ 3 / ((M - 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by norm_num) hM1pos.le
  have hr2_sq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  have hgt : (Real.sqrt 2)⁻¹ < case2Wa M (2 * m) m / Real.sin θ := by
    nlinarith only [hsq_pos, hr2_sq, div_pos hwa_pos hsin_pos,
      inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  have hsum_ge1 : 1 ≤ case2Wa M (2 * m) m / Real.sin θ + (Real.sqrt 2)⁻¹ := by
    have h1 : (1 / 2 : ℝ) < (Real.sqrt 2)⁻¹ := by
      rw [lt_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    linarith
  have hdiff_le_M : case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹ ≤
      3 / ((M - 1 : ℕ) : ℝ) := by
    have hprod : (case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹) *
        (case2Wa M (2 * m) m / Real.sin θ + (Real.sqrt 2)⁻¹) =
        (case2Wa M (2 * m) m / Real.sin θ) ^ 2 - 1 / 2 := by linear_combination -hr2_sq
    calc case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹
        ≤ (case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹) *
            (case2Wa M (2 * m) m / Real.sin θ + (Real.sqrt 2)⁻¹) :=
          le_mul_of_one_le_right (by linarith) hsum_ge1
      _ ≤ 3 / ((M - 1 : ℕ) : ℝ) := by linarith
  have hdiff_le : case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹ ≤
      3 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    calc case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹
        ≤ 3 / ((M - 1 : ℕ) : ℝ) := hdiff_le_M
      _ = 3 * (1 / ((M - 1 : ℕ) : ℝ)) := by ring
      _ ≤ 3 * (1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) := by linarith
      _ = 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
  have hle1 : case2Wa M (2 * m) m / Real.sin θ ≤ 1 := by
    have h1 : 3 / ((M - 1 : ℕ) : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hM1pos (by norm_num)]; linarith
    have h2 : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
      rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (4 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 2]
    linarith
  exact ⟨by linarith, hdiff_le, hle1⟩

/-- Stage 1 projection closeness: at `k₁ = ⌊π / (4 θ₊)⌋` (`t₁ = 2 k₁`), the 2-eigenvector
projection `proj₁` of `U(π, π)^{2 k₁} |cc⟩` lies within `40 / √(M - 1)` of `(-|ca⟩ + |ac⟩)/√2`. -/
private lemma case2_stage1_proj_dist {M m : ℕ} (hM : 100 ≤ M) (hm : 1 ≤ m) :
    let θ := case2ThetaPlus M (2 * m) m
    let t₁ := 2 * Nat.floor (Real.pi / (4 * θ))
    let eP := case2EigenvectorTheta M (2 * m) m θ
    let eM := case2EigenvectorTheta M (2 * m) m (-θ)
    let NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
    let proj₁ : Fin 5 → ℂ :=
      (Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
      (Complex.exp (-Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
    let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    vecNorm5 (proj₁ - ![-r2, r2, 0, 0, 0]) ≤ 40 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
  dsimp only
  set θ := case2ThetaPlus M (2 * m) m
  set t₁ := 2 * Nat.floor (Real.pi / (4 * θ))
  set eP := case2EigenvectorTheta M (2 * m) m θ
  set eM := case2EigenvectorTheta M (2 * m) m (-θ)
  set NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
  set proj₁ : Fin 5 → ℂ :=
    (Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
    (Complex.exp (-Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
  set q : ℂ := Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))
  set r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hM3 : 3 ≤ M := by omega
  have hmN : m < 2 * m := by omega
  obtain ⟨hw_eq, hwa2, _, hwc2, _, _⟩ := case2_half_weights hM3 hm
  obtain ⟨hθ_ub, hphase_diff, hq_diff, hNP_ge2, h4_sq_le2⟩ := case2_stage1_q_bound hM hm
  obtain ⟨hwa_sin_pos, hwa_sin_le, he_norm_le1⟩ := case2_stage1_wa_sin_bound hM hm
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hθ := case2ThetaPlus_bounds hM3 hm hmN
  have hcos : Real.cos θ = case2CosPlus M (2 * m) m := cos_case2ThetaPlus hM3 hm hmN
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2])
  have hcP_gt : (1 / 2 : ℝ) < case2CosPlus M (2 * m) m := by
    have hwc_ge : (1 / 2 : ℝ) ≤ case2Wc M ^ 2 := by
      rw [hwc2, div_le_div_iff₀ (by norm_num) hM1pos]
      have : ((M - 1 : ℕ) : ℝ) ≤ 2 * ((M - 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : M - 1 ≤ 2 * (M - 2))
      linarith
    exact lt_of_le_of_lt hwc_ge (case2CosPlus_bounds hM3 hm hmN).1
  obtain ⟨he0, he1, he2, he3, _⟩ := case2EigenvectorTheta_entries M (2 * m) m θ
  have h4_norm_le2 : ‖eP 4‖ ≤ 2 := by nlinarith only [h4_sq_le2, norm_nonneg (eP 4)]
  have hproj_re : ∀ (k : Fin 5) (x : ℝ),
      ‖proj₁ k - (x : ℂ)‖ ≤ 2 * ‖q * eP k - ((x / 2 : ℝ) : ℂ)‖ := fun k x ↦ by
    have h1 : proj₁ k = q * eP k + star (q * eP k) := by
      dsimp only [proj₁, q]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have heMk : eM k = star (eP k) := case2EigenvectorTheta_neg M (2 * m) m θ k
      have hstq : star (Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) =
          Complex.exp (-Complex.I * ((θ * t₁ : ℝ) : ℂ)) * (eP 4 / (NP : ℂ)) := by
        rw [star_mul', star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
          ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [heMk, star_mul', hstq]
    rw [h1, show q * eP k + star (q * eP k) - (x : ℂ) =
        (q * eP k - ((x / 2 : ℝ) : ℂ)) + star (q * eP k - ((x / 2 : ℝ) : ℂ)) by
      simp only [star_sub, Complex.star_def, Complex.conj_ofReal]; push_cast; ring]
    calc ‖(q * eP k - ((x / 2 : ℝ) : ℂ)) + star (q * eP k - ((x / 2 : ℝ) : ℂ))‖
        ≤ ‖q * eP k - ((x / 2 : ℝ) : ℂ)‖ + ‖star (q * eP k - ((x / 2 : ℝ) : ℂ))‖ := norm_add_le _ _
      _ = 2 * ‖q * eP k - ((x / 2 : ℝ) : ℂ)‖ := by rw [norm_star]; ring
  have he1_diff : ‖eP 1 - (-Complex.I * r2)‖ ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    rw [show eP 1 = -Complex.I * (case2Wa M (2 * m) m : ℂ) / (Real.sin θ : ℂ) from he1]
    rw [show -Complex.I * (case2Wa M (2 * m) m : ℂ) / (Real.sin θ : ℂ) - (-Complex.I * r2) =
        (-Complex.I) * (((case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) by
      dsimp only [r2]; push_cast; ring]
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hwa_sin_pos]
    exact hwa_sin_le
  have he0_diff : ‖eP 0 - (Complex.I * r2)‖ ≤ 6 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    rw [show eP 0 = Complex.I * (case2Wa M (2 * m) m : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ / (Real.sin θ : ℂ) from he0]
    have hexp_inv : (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ = Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hexp_inv,
      show Complex.I * (case2Wa M (2 * m) m : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) /
          (Real.sin θ : ℂ) - Complex.I * r2 =
        Complex.I * ((case2Wa M (2 * m) m / Real.sin θ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (θ : ℂ)) - 1) +
        Complex.I * (((case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹ : ℝ) : ℂ)) by
      dsimp only [r2]; push_cast; ring]
    have h1 := norm_add_le
      (Complex.I * ((case2Wa M (2 * m) m / Real.sin θ : ℝ) : ℂ) *
        (Complex.exp (-Complex.I * (θ : ℂ)) - 1))
      (Complex.I * (((case2Wa M (2 * m) m / Real.sin θ - (Real.sqrt 2)⁻¹ : ℝ) : ℂ)))
    have hexp_m : ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      have hEq : -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
      rw [hEq]
      exact (norm_exp_I_sub_one_le (-θ)).trans (by rw [abs_neg, abs_of_pos hθ.1]; exact hθ_ub)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (case2Wa_nonneg _ _ _) hsin_pos.le),
      abs_of_pos hwa_sin_pos] at h1
    have ht1 : case2Wa M (2 * m) m / Real.sin θ * ‖Complex.exp (-Complex.I * (θ : ℂ)) - 1‖ ≤
        3 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_right he_norm_le1 (norm_nonneg _)).trans (by linarith)
    have h336 : 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) + 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) =
        6 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
    linarith
  have hnorm_e0 : ‖eP 0‖ ≤ 1 := by
    rw [show eP 0 = Complex.I * (case2Wa M (2 * m) m : ℂ) *
        (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ / (Real.sin θ : ℂ) from he0,
      norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, inv_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (case2Wa_nonneg _ _ _), abs_of_pos hsin_pos]
    exact he_norm_le1
  have hnorm_e1 : ‖eP 1‖ ≤ 1 := by
    rw [show eP 1 = -Complex.I * (case2Wa M (2 * m) m : ℂ) / (Real.sin θ : ℂ) from he1,
      norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (case2Wa_nonneg _ _ _), abs_of_pos hsin_pos]
    exact he_norm_le1
  have h26eq :
      2 * (10 / Real.sqrt ((M - 1 : ℕ) : ℝ) + (1 / 2) * (6 / Real.sqrt ((M - 1 : ℕ) : ℝ))) =
        26 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
  have hp0 : ‖proj₁ 0 - (-r2)‖ ≤ 26 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hr2_real : (-r2 : ℂ) = ((-(Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by dsimp only [r2]; push_cast; ring
    rw [hr2_real]
    have hmain := hproj_re 0 (-(Real.sqrt 2)⁻¹)
    have hsplit : q * eP 0 - (((-(Real.sqrt 2)⁻¹ / 2 : ℝ) : ℂ)) =
        (q - Complex.I / 2) * eP 0 + (Complex.I / 2) * (eP 0 - Complex.I * r2) := by
      dsimp only [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hsplit] at hmain
    have htri := norm_add_le
      ((q - Complex.I / 2) * eP 0) ((Complex.I / 2) * (eP 0 - Complex.I * r2))
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, norm_ofNat] at htri
    have ht1 : ‖q - Complex.I / 2‖ * ‖eP 0‖ ≤ 10 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hnorm_e0 (norm_nonneg _)).trans (by linarith)
    linarith
  have hp1 : ‖proj₁ 1 - r2‖ ≤ 26 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hr2_real : (r2 : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by dsimp only [r2]; push_cast; ring
    rw [hr2_real]
    have hmain := hproj_re 1 (Real.sqrt 2)⁻¹
    have hsplit : q * eP 1 - ((((Real.sqrt 2)⁻¹ / 2 : ℝ) : ℂ)) =
        (q - Complex.I / 2) * eP 1 + (Complex.I / 2) * (eP 1 - (-Complex.I * r2)) := by
      dsimp only [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hsplit] at hmain
    have htri := norm_add_le
      ((q - Complex.I / 2) * eP 1) ((Complex.I / 2) * (eP 1 - (-Complex.I * r2)))
    rw [norm_mul, norm_mul, norm_div, Complex.norm_I, norm_ofNat] at htri
    have ht1 : ‖q - Complex.I / 2‖ * ‖eP 1‖ ≤ 10 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
      (mul_le_mul_of_nonneg_left hnorm_e1 (norm_nonneg _)).trans (by linarith)
    have h36 : 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ 6 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
    linarith
  have hproj_k : ∀ k : Fin 5, ‖proj₁ k‖ ≤ 2 * ‖eP k‖ := fun k ↦ by
    have hq_le1 : ‖q‖ ≤ 1 := by
      dsimp only [q]
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div,
        norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        div_le_one (by linarith)]
      linarith
    have h1 := hproj_re k 0
    simp only [Complex.ofReal_zero, sub_zero, zero_div] at h1
    rw [norm_mul] at h1
    have : ‖q‖ * ‖eP k‖ ≤ 1 * ‖eP k‖ := mul_le_mul_of_nonneg_right hq_le1 (norm_nonneg _)
    linarith
  have he23_le : ‖eP 2‖ ≤ 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) ∧
      ‖eP 3‖ ≤ 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hwb_le : case2Wb M (2 * m) m ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [← hw_eq]
      have hsq : case2Wa M (2 * m) m ^ 2 ≤ (1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 := by
        rw [hwa2, div_pow, one_pow, Real.sq_sqrt hM1pos.le,
          div_le_div_iff₀ (by positivity) hM1pos]; linarith
      nlinarith only [hsq, case2Wa_nonneg M (2 * m) m,
        show 0 ≤ 1 / Real.sqrt ((M - 1 : ℕ) : ℝ) by positivity]
    have h2 : ‖eP 2‖ = case2Wb M (2 * m) m / case2CosPlus M (2 * m) m := by
      rw [show eP 2 = (case2Wb M (2 * m) m : ℂ) / (Real.cos θ : ℂ) from he2, hcos, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (case2Wb_nonneg _ _ _), abs_of_pos (by linarith)]
    have h3 : ‖eP 3‖ = case2Wb M (2 * m) m / case2CosPlus M (2 * m) m := by
      rw [show eP 3 = (case2Wb M (2 * m) m : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ /
          (Real.cos θ : ℂ) from he3, hcos, norm_div, norm_mul, norm_inv,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, inv_one, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (case2Wb_nonneg _ _ _), abs_of_pos (by linarith)]
    have hdiv : case2Wb M (2 * m) m / case2CosPlus M (2 * m) m ≤
        2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      calc case2Wb M (2 * m) m / case2CosPlus M (2 * m) m
          ≤ (1 / Real.sqrt ((M - 1 : ℕ) : ℝ)) / (1 / 2) :=
            div_le_div₀ (by positivity) hwb_le (by norm_num) (by linarith)
        _ = 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
    exact ⟨by linarith, by linarith⟩
  have h224 : 2 * (2 / Real.sqrt ((M - 1 : ℕ) : ℝ)) = 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
  have hp2 : ‖proj₁ 2‖ ≤ 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by linarith [hproj_k 2, he23_le.1]
  have hp3 : ‖proj₁ 3‖ ≤ 4 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by linarith [hproj_k 3, he23_le.2]
  have hp4 : ‖proj₁ 4‖ ≤ 12 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hcos_sum : Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) +
        Complex.exp (-Complex.I * ((θ * t₁ : ℝ) : ℂ)) = 2 * (Real.cos (θ * t₁) : ℂ) := by
      have h1 : Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) =
          (Real.cos (θ * t₁) : ℂ) + Complex.I * (Real.sin (θ * t₁) : ℂ) := by
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
          ← Complex.ofReal_sin]; ring
      have h2 : Complex.exp (-Complex.I * ((θ * t₁ : ℝ) : ℂ)) =
          (Real.cos (θ * t₁) : ℂ) - Complex.I * (Real.sin (θ * t₁) : ℂ) := by
        rw [show -Complex.I * ((θ * t₁ : ℝ) : ℂ) = ((-(θ * t₁) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
      rw [h1, h2]; ring
    have heM4 : eM 4 = star (eP 4) := case2EigenvectorTheta_neg M (2 * m) m θ 4
    have hp4_eq : proj₁ 4 = (((2 * ‖eP 4‖ ^ 2 / NP) * Real.cos (θ * t₁) : ℝ) : ℂ) := by
      dsimp only [proj₁]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heM4]
      have hst : star (eP 4) * eP 4 = ((‖eP 4‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
      calc Complex.exp (Complex.I * ↑(θ * ↑t₁)) * (star (eP 4) / ↑NP) * eP 4 +
            Complex.exp (-Complex.I * ↑(θ * ↑t₁)) * (eP 4 / ↑NP) * star (eP 4)
          = (Complex.exp (Complex.I * ↑(θ * ↑t₁)) + Complex.exp (-Complex.I * ↑(θ * ↑t₁))) *
              ((star (eP 4) * eP 4) / (NP : ℂ)) := by ring
        _ = (2 * (Real.cos (θ * t₁) : ℂ)) * (((‖eP 4‖ ^ 2 : ℝ) : ℂ) / (NP : ℂ)) := by
            rw [hcos_sum, hst]
        _ = (((2 * ‖eP 4‖ ^ 2 / NP) * Real.cos (θ * t₁) : ℝ) : ℂ) := by push_cast; ring
    have hcos_le : |Real.cos (θ * t₁)| ≤ 6 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      have hre_eq : Real.cos (θ * t₁) =
          (Complex.exp (Complex.I * ((θ * t₁ : ℝ) : ℂ)) - Complex.I).re := by
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero,
          sub_zero]
      rw [hre_eq]
      exact (Complex.abs_re_le_norm _).trans hphase_diff
    have hratio_le : 2 * ‖eP 4‖ ^ 2 / NP ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hp4_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) (by linarith))]
    calc (2 * ‖eP 4‖ ^ 2 / NP) * |Real.cos (θ * t₁)|
        ≤ 2 * (6 / Real.sqrt ((M - 1 : ℕ) : ℝ)) :=
          mul_le_mul hratio_le hcos_le (abs_nonneg _) (by norm_num)
      _ = 12 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
  have hsq_sum : vecNorm5 (proj₁ - ![-r2, r2, 0, 0, 0]) ^ 2 ≤
      (40 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 := by
    rw [vecNorm5_sq, Fin.sum_univ_five, div_pow, Real.sq_sqrt hM1pos.le]
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, sub_zero]
    have h0sq : ‖proj₁ 0 - -r2‖ ^ 2 ≤ (26 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp0 2
    have h1sq : ‖proj₁ 1 - r2‖ ^ 2 ≤ (26 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp1 2
    have h2sq : ‖proj₁ 2‖ ^ 2 ≤ (4 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp2 2
    have h3sq : ‖proj₁ 3‖ ^ 2 ≤ (4 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp3 2
    have h4sq : ‖proj₁ 4‖ ^ 2 ≤ (12 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hp4 2
    simp only [div_pow, Real.sq_sqrt hM1pos.le] at h0sq h1sq h2sq h3sq h4sq
    have hsum_eq : (26 : ℝ) ^ 2 / ((M - 1 : ℕ) : ℝ) + 26 ^ 2 / ((M - 1 : ℕ) : ℝ) +
        4 ^ 2 / ((M - 1 : ℕ) : ℝ) + 4 ^ 2 / ((M - 1 : ℕ) : ℝ) +
        12 ^ 2 / ((M - 1 : ℕ) : ℝ) = 1528 / ((M - 1 : ℕ) : ℝ) := by ring
    have h1528 : 1528 / ((M - 1 : ℕ) : ℝ) ≤ 40 ^ 2 / ((M - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hM1pos.le
    linarith
  nlinarith only [hsq_sum, vecNorm5_nonneg (proj₁ - ![-r2, r2, 0, 0, 0]),
    show 0 ≤ 40 / Real.sqrt ((M - 1 : ℕ) : ℝ) by positivity]

end Stage1AndTransition

section RefutationTheorems

/-- Combined two-stage amplitude lower bound: for every `M ≥ 100000` and `m ≥ 1`, setting
`N = 2m`, `n = m`, there exist `k ≥ 1`, `α : Fin k → ℝ`, and `β : Fin (k + 1) → ℝ` such that BOTH
from `|cc⟩` (`case2Basis M N n 4`) AND from `uniformInitialState`, the squared overlaps with
`|bc⟩` and `|cb⟩` are at least `1 / 4`. -/
theorem case2_counterexample_amplitudes {M m : ℕ} (hM : 100000 ≤ M) (hm : 1 ≤ m) :
    let N := 2 * m
    let n := m
    ∃ (k : ℕ) (_ : 1 ≤ k) (α : Fin k → ℝ) (β : Fin (k + 1) → ℝ),
      let ψ_cc := robustWalkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) k α β
        (case2Basis M N n 4)
      let ψ_unif := robustWalkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) k α β
        (uniformInitialState (completeEquipartiteGraph M N))
      (1 / 4 : ℝ) ≤ ‖@inner ℂ _ _ (case2Basis M N n 2) ψ_cc‖ ^ 2 ∧
      (1 / 4 : ℝ) ≤ ‖@inner ℂ _ _ (case2Basis M N n 3) ψ_cc‖ ^ 2 ∧
      (1 / 4 : ℝ) ≤ ‖@inner ℂ _ _ (case2Basis M N n 2) ψ_unif‖ ^ 2 ∧
      (1 / 4 : ℝ) ≤ ‖@inner ℂ _ _ (case2Basis M N n 3) ψ_unif‖ ^ 2 := by
  dsimp only
  set N := 2 * m
  set n := m
  have hM3 : 3 ≤ M := by omega
  have hM100 : 100 ≤ M := by omega
  have hmN : n < N := by omega
  set θ := case2ThetaPlus M N n
  set k₁ := Nat.floor (Real.pi / (4 * θ))
  set φ := Real.arcsin (1 / ((M - 1 : ℕ) : ℝ))
  set k₂ := Nat.floor (Real.pi / (2 * φ))
  set k := k₁ + 1 + k₂
  refine ⟨k, by omega, case2CounterAlpha k₁ k₂, case2CounterBeta k₁ k₂, ?_⟩
  set W := case2RobustWalkMatrix M N n k (case2CounterAlpha k₁ k₂) (case2CounterBeta k₁ k₂)
  set U₁ := case2Search M N n Real.pi Real.pi
  set U₀ := case2Search M N n Real.pi 0
  set r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  set v_cc : Fin 5 → ℂ := ![0, 0, 0, 0, 1]
  set v_target₁ : Fin 5 → ℂ := ![-r2, r2, 0, 0, 0]
  set v_ca_ac : Fin 5 → ℂ := ![r2, r2, 0, 0, 0]
  set v_bc_cb : Fin 5 → ℂ := ![0, 0, r2, r2, 0]
  set target_final : Fin 5 → ℂ := (-((-1 : ℂ) ^ k₂)) • v_bc_cb
  have hbasis4 : case2Basis M N n 4 = case2Embed M N n v_cc := by
    rw [← case2Embed_basis]
    congr 1; ext i; fin_cases i <;> simp [v_cc]
  have hstate_cc : robustWalkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) k
      (case2CounterAlpha k₁ k₂) (case2CounterBeta k₁ k₂) (case2Basis M N n 4) =
      case2Embed M N n (W *ᵥ v_cc) := by
    rw [hbasis4, robustWalkState_case2Embed hM3 hm hmN]
  have hstate_unif : robustWalkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) k
      (case2CounterAlpha k₁ k₂) (case2CounterBeta k₁ k₂)
      (uniformInitialState (completeEquipartiteGraph M N)) =
      case2Embed M N n (W *ᵥ case2UniformVec M N n) := by
    rw [uniformInitialState_eq_case2Embed hM3 hm hmN, robustWalkState_case2Embed hM3 hm hmN]
  rw [hstate_cc, hstate_unif,
    inner_case2Basis_case2Embed hM3 hm hmN 2, inner_case2Basis_case2Embed hM3 hm hmN 3,
    inner_case2Basis_case2Embed hM3 hm hmN 2, inner_case2Basis_case2Embed hM3 hm hmN 3]
  have hW_fact : W = U₀ ^ (2 * k₂) * (U₀ * U₁) * U₁ ^ (2 * k₁) :=
    case2RobustWalkMatrix_counterexample M N n k₁ k₂
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsqrtM1_pos : 0 < Real.sqrt ((M - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hM1pos
  have hdist_cc : vecNorm5 (W *ᵥ v_cc - target_final) ≤ 55 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    set eP := case2EigenvectorTheta M N n θ
    set eM := case2EigenvectorTheta M N n (-θ)
    set NP : ℝ := ∑ i : Fin 5, ‖eP i‖ ^ 2
    set proj₁ : Fin 5 → ℂ :=
      (Complex.exp (Complex.I * ((θ * (2 * k₁ : ℕ) : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
      (Complex.exp (-Complex.I * ((θ * (2 * k₁ : ℕ) : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
    have h1 : vecNorm5 (U₁ ^ (2 * k₁) *ᵥ v_cc - proj₁) ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      have hsq := case2_pow_cc_proj_err hM3 hm hmN (2 * k₁)
      have hsq' : vecNorm5 (U₁ ^ (2 * k₁) *ᵥ v_cc - proj₁) ^ 2 ≤
          (3 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 := by
        rw [vecNorm5_sq, div_pow, Real.sq_sqrt hM1pos.le]
        have h69 : 6 / ((M - 1 : ℕ) : ℝ) ≤ 9 / ((M - 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) hM1pos.le
        have hsq1 : ∑ i : Fin 5, ‖(U₁ ^ (2 * k₁) *ᵥ v_cc - proj₁) i‖ ^ 2 ≤
            6 / ((M - 1 : ℕ) : ℝ) := by
          simpa only [Pi.sub_apply] using hsq
        exact hsq1.trans (by norm_num; exact h69)
      nlinarith only [hsq', vecNorm5_nonneg (U₁ ^ (2 * k₁) *ᵥ v_cc - proj₁),
        show 0 ≤ 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) by positivity]
    have h2 : vecNorm5 (proj₁ - v_target₁) ≤ 40 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
      case2_stage1_proj_dist hM100 hm
    have h12 : vecNorm5 (U₁ ^ (2 * k₁) *ᵥ v_cc - v_target₁) ≤
        43 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      have hadd : 3 / Real.sqrt ((M - 1 : ℕ) : ℝ) + 40 / Real.sqrt ((M - 1 : ℕ) : ℝ) =
          43 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
      linarith [vecNorm5_sub_le (U₁ ^ (2 * k₁) *ᵥ v_cc) proj₁ v_target₁]
    have h3 : vecNorm5 ((U₀ * U₁) *ᵥ v_target₁ - v_ca_ac) ≤ 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
      case2_transition_dist hM3 hm
    have h4 : vecNorm5 (U₀ ^ (2 * k₂) *ᵥ v_ca_ac - target_final) ≤
        10 / Real.sqrt ((M - 1 : ℕ) : ℝ) := case2_stage2_dist hM3 hm
    have hstepA : vecNorm5 (W *ᵥ v_cc - U₀ ^ (2 * k₂) *ᵥ ((U₀ * U₁) *ᵥ v_target₁)) =
        vecNorm5 (U₁ ^ (2 * k₁) *ᵥ v_cc - v_target₁) := by
      rw [hW_fact, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub,
        vecNorm5_mulVec_search_pow hM3 hm hmN Real.pi 0 (2 * k₂),
        ← Matrix.mulVec_sub, ← Matrix.mulVec_mulVec,
        vecNorm5_mulVec_search hM3 hm hmN Real.pi 0,
        vecNorm5_mulVec_search hM3 hm hmN Real.pi Real.pi]
    have hstepB : vecNorm5 (U₀ ^ (2 * k₂) *ᵥ ((U₀ * U₁) *ᵥ v_target₁) - U₀ ^ (2 * k₂) *ᵥ v_ca_ac) =
        vecNorm5 ((U₀ * U₁) *ᵥ v_target₁ - v_ca_ac) := by
      rw [← Matrix.mulVec_sub, vecNorm5_mulVec_search_pow hM3 hm hmN Real.pi 0 (2 * k₂)]
    have htA := vecNorm5_sub_le (W *ᵥ v_cc) (U₀ ^ (2 * k₂) *ᵥ ((U₀ * U₁) *ᵥ v_target₁)) target_final
    have htB := vecNorm5_sub_le (U₀ ^ (2 * k₂) *ᵥ ((U₀ * U₁) *ᵥ v_target₁))
      (U₀ ^ (2 * k₂) *ᵥ v_ca_ac) target_final
    have h55eq : 43 / Real.sqrt ((M - 1 : ℕ) : ℝ) + 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) +
        10 / Real.sqrt ((M - 1 : ℕ) : ℝ) = 55 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
    linarith
  have hdist_unif_cc : vecNorm5 (W *ᵥ case2UniformVec M N n - W *ᵥ v_cc) ≤
      2 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have hW_norm : vecNorm5 (W *ᵥ case2UniformVec M N n - W *ᵥ v_cc) =
        vecNorm5 (case2UniformVec M N n - v_cc) := by
      rw [← Matrix.mulVec_sub, hW_fact, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        vecNorm5_mulVec_search_pow hM3 hm hmN Real.pi 0 (2 * k₂), ← Matrix.mulVec_mulVec,
        vecNorm5_mulVec_search hM3 hm hmN Real.pi 0,
        vecNorm5_mulVec_search hM3 hm hmN Real.pi Real.pi,
        vecNorm5_mulVec_search_pow hM3 hm hmN Real.pi Real.pi (2 * k₁)]
    rw [hW_norm]
    have hsq : vecNorm5 (case2UniformVec M N n - v_cc) ^ 2 ≤
        (2 / Real.sqrt ((M - 1 : ℕ) : ℝ)) ^ 2 := by
      rw [vecNorm5_sq, div_pow, Real.sq_sqrt hM1pos.le]
      calc ∑ i : Fin 5, ‖(case2UniformVec M N n - v_cc) i‖ ^ 2
          ≤ 4 / (M : ℝ) := norm_sq_case2UniformVec_sub_cc hM3 hmN
        _ ≤ 4 / ((M - 1 : ℕ) : ℝ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) hM1pos]
            have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : M - 1 ≤ M)
            linarith
        _ = 2 ^ 2 / ((M - 1 : ℕ) : ℝ) := by norm_num
    nlinarith [vecNorm5_nonneg (case2UniformVec M N n - v_cc),
      show 0 ≤ 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) by positivity]
  have hdist_unif : vecNorm5 (W *ᵥ case2UniformVec M N n - target_final) ≤
      57 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by
    have h57eq : 2 / Real.sqrt ((M - 1 : ℕ) : ℝ) + 55 / Real.sqrt ((M - 1 : ℕ) : ℝ) =
        57 / Real.sqrt ((M - 1 : ℕ) : ℝ) := by ring
    linarith [vecNorm5_sub_le (W *ᵥ case2UniformVec M N n) (W *ᵥ v_cc) target_final]
  have h57_le : 57 / Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ 1 / 5 := by
    have hsqrt_ge : (300 : ℝ) ≤ Real.sqrt ((M - 1 : ℕ) : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hM1pos.le]
      have : (90000 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 90000 ≤ M - 1)
      linarith
    rw [div_le_div_iff₀ hsqrtM1_pos (by norm_num)]; linarith
  have h55_le : 55 / Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ 1 / 5 := by
    have : 55 / Real.sqrt ((M - 1 : ℕ) : ℝ) ≤ 57 / Real.sqrt ((M - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hsqrtM1_pos.le
    linarith
  have hlower_coord : ∀ (w : Fin 5 → ℂ), vecNorm5 (w - target_final) ≤ 1 / 5 →
      ∀ j : Fin 5, (j = 2 ∨ j = 3) → (1 / 4 : ℝ) ≤ ‖w j‖ ^ 2 := by
    intro w hw j hj
    have htarg_norm : ‖target_final j‖ = (Real.sqrt 2)⁻¹ := by
      have hvj : v_bc_cb j = r2 := by rcases hj with rfl | rfl <;> rfl
      dsimp only [target_final, r2]
      rw [Pi.smul_apply, smul_eq_mul, hvj, norm_mul, norm_neg, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    have hdiff_j : ‖w j - target_final j‖ ≤ 1 / 5 :=
      (norm_entry_le_vecNorm5 (w - target_final) j).trans hw
    have htri : ‖target_final j‖ ≤ ‖w j‖ + ‖w j - target_final j‖ := by
      have := norm_add_le (w j) (target_final j - w j)
      rw [add_sub_cancel, norm_sub_rev] at this; exact this
    have hr2_gt : (7 / 10 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (Real.sqrt 2) ^ 2 ≤ (10 / 7 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hw_ge : (1 / 2 : ℝ) ≤ ‖w j‖ := by linarith
    nlinarith [norm_nonneg (w j)]
  exact ⟨hlower_coord _ (hdist_cc.trans h55_le) 2 (Or.inl rfl),
    hlower_coord _ (hdist_cc.trans h55_le) 3 (Or.inr rfl),
    hlower_coord _ (hdist_unif.trans h57_le) 2 (Or.inl rfl),
    hlower_coord _ (hdist_unif.trans h57_le) 3 (Or.inr rfl)⟩

/-- **Disproof of Lemma 1 (`lemma:lemma1`, `main.tex:597-599`)** from `|0̄⟩ = |cc⟩`
(`main.tex:610-615`): there is NO constant `s` independent of `(M, N, n)` and thresholds `M₀, N₀`
such that every `2k`-step robust quantum walk on `completeEquipartiteGraph M N` with `M ≥ M₀`,
`N ≥ N₀`, `1 ≤ n < N`, `k ≥ 1` keeps `|⟨bc | ψ_{2k}⟩|² < s / M` and `|⟨cb | ψ_{2k}⟩|² < s / M`. -/
theorem not_lemma1 :
    ¬ ∃ (s : ℝ) (M₀ N₀ : ℕ),
      ∀ (M N n k : ℕ), M₀ ≤ M → 3 ≤ M → N₀ ≤ N → 1 ≤ n → n < N → 1 ≤ k →
        ∀ (α : Fin k → ℝ) (β : Fin (k + 1) → ℝ),
          let ψ := robustWalkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) k α β
            (case2Basis M N n 4)
          ‖@inner ℂ _ _ (case2Basis M N n 2) ψ‖ ^ 2 < s / (M : ℝ) ∧
          ‖@inner ℂ _ _ (case2Basis M N n 3) ψ‖ ^ 2 < s / (M : ℝ) := by
  rintro ⟨s, M₀, N₀, hclaim⟩
  set M := max M₀ (max 100000 (Nat.ceil (4 * s) + 1))
  set m := max N₀ 1
  have hM100k : 100000 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm1 : 1 ≤ m := le_max_right _ _
  obtain ⟨k, hk, α, β, hbc, _, _, _⟩ := case2_counterexample_amplitudes hM100k hm1
  have hlt := (hclaim M (2 * m) m k (le_max_left _ _) (by omega)
    (by have : N₀ ≤ m := le_max_left _ _; omega) hm1 (by omega) hk α β).1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hs_le : s / (M : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hMpos]
    have hceil : (Nat.ceil (4 * s) : ℝ) < (M : ℝ) := by
      have : Nat.ceil (4 * s) + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      exact_mod_cast (by omega : Nat.ceil (4 * s) < M)
    have hle : 4 * s ≤ (Nat.ceil (4 * s) : ℝ) := Nat.le_ceil (4 * s)
    linarith
  linarith

/-- **Disproof of Lemma 1 (`lemma:lemma1`, `main.tex:597-599`)** starting from the exact uniform
superposition `uniformInitialState (completeEquipartiteGraph M N)`. -/
theorem not_lemma1_uniform :
    ¬ ∃ (s : ℝ) (M₀ N₀ : ℕ),
      ∀ (M N n k : ℕ), M₀ ≤ M → 3 ≤ M → N₀ ≤ N → 1 ≤ n → n < N → 1 ≤ k →
        ∀ (α : Fin k → ℝ) (β : Fin (k + 1) → ℝ),
          let ψ := robustWalkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) k α β
            (uniformInitialState (completeEquipartiteGraph M N))
          ‖@inner ℂ _ _ (case2Basis M N n 2) ψ‖ ^ 2 < s / (M : ℝ) ∧
          ‖@inner ℂ _ _ (case2Basis M N n 3) ψ‖ ^ 2 < s / (M : ℝ) := by
  rintro ⟨s, M₀, N₀, hclaim⟩
  set M := max M₀ (max 100000 (Nat.ceil (4 * s) + 1))
  set m := max N₀ 1
  have hM100k : 100000 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm1 : 1 ≤ m := le_max_right _ _
  obtain ⟨k, hk, α, β, _, _, hbc, _⟩ := case2_counterexample_amplitudes hM100k hm1
  have hlt := (hclaim M (2 * m) m k (le_max_left _ _) (by omega)
    (by have : N₀ ≤ m := le_max_left _ _; omega) hm1 (by omega) hk α β).1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hs_le : s / (M : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hMpos]
    have hceil : (Nat.ceil (4 * s) : ℝ) < (M : ℝ) := by
      have : Nat.ceil (4 * s) + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      exact_mod_cast (by omega : Nat.ceil (4 * s) < M)
    have hle : 4 * s ≤ (Nat.ceil (4 * s) : ℝ) := Nat.le_ceil (4 * s)
    linarith
  linarith

/-- Non-degenerate standing-hypothesis non-vacuity witness for Case 2 (`M = 4, N = 5, n = 2`,
matching Figure 2 of `main.tex`): all standing graph/marked hypotheses hold and both initial
states (`|cc⟩` and `uniformInitialState`) are unit vectors in the `300`-dimensional dart space. -/
theorem lemma1_hypotheses_nonvacuity :
    ∃ (M N n k : ℕ), 3 ≤ M ∧ 1 ≤ n ∧ n < N ∧ 1 ≤ k ∧
      Fintype.card (completeEquipartiteGraph M N).Dart = 300 ∧
      ‖case2Basis M N n 4‖ = 1 ∧
      ‖uniformInitialState (completeEquipartiteGraph M N)‖ = 1 := by
  refine ⟨4, 5, 2, 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [card_dart_completeEquipartiteGraph]; norm_num
  · have hinner := inner_case2Basis (M := 4) (N := 5) (n := 2) (by omega) (by omega) (by omega) 4 4
    simp only [↓reduceIte] at hinner
    have hre := congrArg Complex.re hinner
    rw [inner_self_eq_norm_sq_to_K] at hre
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at hre
    nlinarith [norm_nonneg (case2Basis 4 5 2 4)]
  · exact norm_uniformInitialState _ (nonempty_dart_completeEquipartiteGraph (by omega) (by omega))

end RefutationTheorems

end Papers.arxiv_2410_04924

end
