module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Erdélyi, "The number of real zeros of
   polynomials with constrained coefficients", arXiv:2409.09553,
   https://arxiv.org/abs/2409.09553. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_09553.Defs

import Mathlib.Analysis.Analytic.Polynomial
import Papers.arxiv_2409_09553.JensenFormula
import Papers.arxiv_2409_09553.RadialCore
import Papers.arxiv_2409_09553.RadialBounds
import Papers.arxiv_2409_09553.TangentCore

/-!
# Boundary-Disk and Internally Tangent Subdisk Zero-Count Bounds

This module formalizes the boundary-disk zero-count bound (Lemma 4.8) and the internally tangent
subdisk zero-count bound (Lemma 4.9) from Section 4 of Tamás Erdélyi, *The number of real zeros of
polynomials with constrained coefficients* (`arXiv:2409.09553`), completely under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_09553.lemma_4_8`:
  uniform upper bound `c₆ * (n ^ (1 / 2) + n * r)` on the number of zeros of a constrained
  polynomial with `M = 1` in any boundary-centered closed disk `Metric.closedBall u r` (`‖u‖ = 1`,
  `0 < r`).
* `Papers.arxiv_2409_09553.lemma_4_9`:
  internally tangent subdisk zero-count bound `cr * δ⁻¹` in `closedBall z₀ (r - δ)` for
  constrained polynomials with `M = 1`.

## Source correspondence

* `main.tex`:
  - Section 4 lines 256–301: `lemma_4_8`, `lemma_4_9`.
-/

public section

open Metric Set Polynomial

namespace Papers.arxiv_2409_09553

/-- Boundary-disk zero-count bound at `u = 1`: there exists `c > 0` such that every constrained
polynomial `P` with `M = 1` has at most `c * (n ^ (1 / 2) + n * r)` zeros in
`Metric.closedBall 1 r` for all `r > 0`. -/
private lemma lemma_4_8_at_one :
    ∃ c > 0, ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P → ∀ {r : ℝ}, 0 < r →
      (zeroCountIn P (Metric.closedBall (1 : ℂ) r) : ℝ) ≤
        c * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * r) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hlem42⟩ := lemma_4_2
  set cbase : ℝ := max 1 ((c₂ + 6) / Real.log 2)
  have hcbase_pos : 0 < cbase := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmid : ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P →
      ∀ {r : ℝ}, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r → r ≤ 1 → 0 < n →
      (zeroCountIn P (Metric.closedBall (1 : ℂ) r) : ℝ) ≤
        cbase * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * r) := by
    intro n P hP r hr_lo hr_hi hn_pos
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_real_pos _) hr_lo
    have hcont : ContinuousOn (fun x : ℝ ↦ P.eval (x : ℂ)) (Set.Icc (1 - r) 1) :=
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P).continuousOn).comp
        Complex.continuous_ofReal.continuousOn (fun _ _ ↦ Set.mem_univ _)
    have h42 := hlem42 hP.isDiskGrowth ⟨hr_pos, hr_hi⟩ hcont
    rw [hP.norm_eval_zero, Real.one_rpow] at h42
    have hexp_le :
        Real.exp (-c₂ / r) ≤ sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc (1 - r) 1) := by
      have hmul := mul_le_mul_of_nonneg_left h42 (Real.exp_pos (-c₂ / r)).le
      have hcancel : Real.exp (-c₂ / r) * (Real.exp (c₂ / r) *
          sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc (1 - r) 1)) =
          sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc (1 - r) 1) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp [neg_div]
      linarith
    obtain ⟨x₀, hx₀_mem, hx₀_ne, hx₀_log⟩ := exists_point_log_norm_ge_of_sSup_Icc
      (by linarith : 1 - r ≤ 1) (Real.exp_pos _) hexp_le
    rw [Real.log_exp, neg_div] at hx₀_log
    have hx₀_bounds : 0 ≤ x₀ ∧ x₀ ≤ 1 := ⟨by linarith [hx₀_mem.1], hx₀_mem.2⟩
    set B : ℝ := (n + 1 : ℝ) * Real.exp (4 * (n : ℝ) * r)
    have hB_ge1 : 1 ≤ B := by
      dsimp [B]
      have hexp1 : 1 ≤ Real.exp (4 * (n : ℝ) * r) := Real.one_le_exp (by positivity)
      exact one_le_mul_of_one_le_of_one_le (by linarith) hexp1
    have hball_bound : ∀ z ∈ Metric.closedBall (x₀ : ℂ) (4 * r), ‖P.eval z‖ ≤ B := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hz_norm : ‖z‖ ≤ 1 + 4 * r := by
        have htri : ‖z‖ ≤ ‖(x₀ : ℂ)‖ + ‖z - (x₀ : ℂ)‖ := by
          simpa using norm_add_le (x₀ : ℂ) (z - (x₀ : ℂ))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx₀_bounds.1] at htri
        linarith
      calc
        ‖P.eval z‖ ≤ (n + 1 : ℝ) * 1 * (1 + 4 * r) ^ n :=
          norm_eval_le_of_norm_le_one_add hP (by positivity) hz_norm
        _ ≤ (n + 1 : ℝ) * Real.exp (4 * r) ^ n := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * r)]) n)
            (by positivity)
        _ = B := by
          dsimp [B]
          rw [← Real.exp_nat_mul]
          ring_nf
    have hjensen := zeroCountIn_closedBall_le_of_bound hP.ne_zero (by positivity : (0 : ℝ) < 2 * r)
      (by linarith : 2 * r < 4 * r) hB_ge1 hx₀_ne hball_bound
    have hdiv2 : (4 * r) / (2 * r) = 2 := by
      field_simp [hr_pos.ne']
      norm_num
    rw [hdiv2] at hjensen
    have hsub_ball : Metric.closedBall (1 : ℂ) r ⊆ Metric.closedBall (x₀ : ℂ) (2 * r) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      have hdiff : ‖(1 : ℂ) - (x₀ : ℂ)‖ ≤ r := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hx₀_mem.2])]
        linarith [hx₀_mem.1]
      calc
        ‖z - (x₀ : ℂ)‖ = ‖(z - 1) + (1 - (x₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖z - 1‖ + ‖(1 : ℂ) - (x₀ : ℂ)‖ := norm_add_le _ _
        _ ≤ 2 * r := by linarith
    have hmono : (zeroCountIn P (Metric.closedBall (1 : ℂ) r) : ℝ) ≤
        (zeroCountIn P (Metric.closedBall (x₀ : ℂ) (2 * r)) : ℝ) :=
      Nat.cast_le.mpr (zeroCountIn_mono P hsub_ball)
    have hinv_r : r⁻¹ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
      have hinv_eq : ((n : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ = (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg hn_real_pos.le, neg_neg]
      rw [← hinv_eq]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_real_pos _) hr_lo
    have hlogn : Real.log ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) :=
      log_add_one_le_two_rpow_half hn_real_pos.le
    have hlog_num : Real.log (B / ‖P.eval (x₀ : ℂ)‖) ≤
        (c₂ + 6) * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * r) := by
      have hP_pos : 0 < ‖P.eval (x₀ : ℂ)‖ := norm_pos_iff.mpr hx₀_ne
      rw [Real.log_div (by positivity) hP_pos.ne']
      have hlogB : Real.log B = Real.log ((n : ℝ) + 1) + 4 * ((n : ℝ) * r) := by
        dsimp [B]
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hsqr_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn_real_pos.le _
      have hnr_nn : 0 ≤ (n : ℝ) * r := by positivity
      have hc2_term : c₂ / r ≤ c₂ * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv_r hc₂.le
      nlinarith
    calc
      (zeroCountIn P (Metric.closedBall (1 : ℂ) r) : ℝ)
        ≤ Real.log (B / ‖P.eval (x₀ : ℂ)‖) / Real.log 2 := hmono.trans hjensen
      _ ≤ ((c₂ + 6) * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * r)) / Real.log 2 :=
        div_le_div_of_nonneg_right hlog_num (Real.log_pos (by norm_num)).le
      _ = ((c₂ + 6) / Real.log 2) * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * r) := by ring
      _ ≤ cbase * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * r) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨2 * cbase, by positivity, fun {n} {P} hP {r} hr ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hdeg0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hP.natDegree_le
    have hzc0 : zeroCountIn P (Metric.closedBall (1 : ℂ) r) = 0 :=
      Nat.eq_zero_of_le_zero ((zeroCountIn_le_natDegree hP.ne_zero _).trans_eq hdeg0)
    rw [hzc0]
    simp
  · have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    by_cases hr_gt1 : 1 < r
    · have hzc_le : (zeroCountIn P (Metric.closedBall (1 : ℂ) r) : ℝ) ≤ (n : ℝ) :=
        (Nat.cast_le.mpr (zeroCountIn_le_natDegree hP.ne_zero _)).trans
          (Nat.cast_le.mpr hP.natDegree_le)
      have hn_le_nr : (n : ℝ) ≤ (n : ℝ) * r := le_mul_of_one_le_right hn_real_pos.le hr_gt1.le
      have hsqr_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn_real_pos.le _
      have hc_ge1 : 1 ≤ 2 * cbase := by
        have := le_max_left (1 : ℝ) ((c₂ + 6) / Real.log 2)
        linarith
      nlinarith
    · push Not at hr_gt1
      by_cases hr_ge_inv : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r
      · exact (hmid hP hr_ge_inv hr_gt1 hn_pos).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · push Not at hr_ge_inv
        set r₀ : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
        have hr₀_le1 : r₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by norm_num)
        have hmono : (zeroCountIn P (Metric.closedBall (1 : ℂ) r) : ℝ) ≤
            (zeroCountIn P (Metric.closedBall (1 : ℂ) r₀) : ℝ) :=
          Nat.cast_le.mpr (zeroCountIn_mono P (Metric.closedBall_subset_closedBall hr_ge_inv.le))
        have hstep := hmid hP le_rfl hr₀_le1 hn_pos
        have hnr₀ : (n : ℝ) * r₀ = (n : ℝ) ^ (1 / 2 : ℝ) := by
          calc
            (n : ℝ) * r₀ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
              dsimp [r₀]
              rw [Real.rpow_one]
            _ = (n : ℝ) ^ (1 + -(1 / 2 : ℝ)) := (Real.rpow_add hn_real_pos _ _).symm
            _ = (n : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        have hsqr_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn_real_pos.le _
        have hnr_nn : 0 ≤ (n : ℝ) * r := by positivity
        nlinarith

/-- Boundary-disk zero-count bound at any unit-circle center `u` (`‖u‖ = 1`): there is an
absolute constant `c₆ > 0` such that every constrained polynomial `P` with `M = 1` has at most
`c₆ * (n ^ (1 / 2) + n * r)` zeros in `Metric.closedBall u r` for all `r > 0`. -/
theorem lemma_4_8 :
    ∃ c₆ > 0, ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P → ∀ {u : ℂ}, ‖u‖ = 1 →
      ∀ {r : ℝ}, 0 < r →
      (zeroCountIn P (Metric.closedBall u r) : ℝ) ≤
        c₆ * ((n : ℝ) ^ (1 / 2 : ℝ) + (n : ℝ) * r) := by
  obtain ⟨c₆, hc₆, h1⟩ := lemma_4_8_at_one
  refine ⟨c₆, hc₆, fun {n} {P} hP {u} hu {r} hr ↦ ?_⟩
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hball_eq : Metric.closedBall u r = (fun z ↦ u * z) '' Metric.closedBall (1 : ℂ) r := by
    ext w
    simp only [Metric.mem_closedBall, dist_eq_norm, Set.mem_image]
    constructor
    · intro hw
      refine ⟨u⁻¹ * w, ?_, mul_inv_cancel_left₀ hu_ne w⟩
      have hdiff : u⁻¹ * w - 1 = u⁻¹ * (w - u) := by
        rw [mul_sub, inv_mul_cancel₀ hu_ne]
      rw [hdiff, norm_mul, norm_inv, hu, inv_one, one_mul]
      exact hw
    · rintro ⟨z, hz, rfl⟩
      have hdiff : u * z - u = u * (z - 1) := by ring
      rw [hdiff, norm_mul, hu, one_mul]
      exact hz
  rw [hball_eq]
  have hrot := Nat.cast_le (α := ℝ).mpr
    (zeroCountIn_image_mul_le_comp_unit hP.ne_zero hu (Metric.closedBall (1 : ℂ) r))
  exact hrot.trans (h1 (hP.comp_unit_smul_X hu) hr)

/-- Internally tangent subdisk zero-count bound: for `r ∈ [3 / 4, 1)`, there exists a constant
`cr > 0` depending only on `r` such that every constrained polynomial `P` with `M = 1` has at
most `cr * δ⁻¹` zeros in `Metric.closedBall z₀ (r - δ)` whenever `0 < δ < r` and
`Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1` shares a boundary point with `sphere 0 1`. -/
theorem lemma_4_9 {r : ℝ} (hr : r ∈ Set.Icc (3 / 4 : ℝ) 1) (hr_lt : r < 1) :
    ∃ cr > 0, ∀ {n : ℕ} {P : ℂ[X]}, IsConstrainedPoly n 1 P →
      ∀ {z₀ : ℂ}, Metric.closedBall z₀ r ⊆ Metric.closedBall 0 1 →
      (Metric.sphere z₀ r ∩ Metric.sphere 0 1).Nonempty →
      ∀ {δ : ℝ}, 0 < δ → δ < r →
      (zeroCountIn P (Metric.closedBall z₀ (r - δ)) : ℝ) ≤ cr * δ⁻¹ := by
  have hr_ico : r ∈ Set.Ico (3 / 4 : ℝ) 1 := ⟨hr.1, hr_lt⟩
  have hr_pos : 0 < r := by linarith [hr.1]
  have hlog23 : -(1 : ℝ) ≤ Real.log (2 / 3) := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    linarith
  obtain ⟨c_avg, hc_avg_pos, havg⟩ := lemma_4_7_circleAverage hr_ico
  refine ⟨c_avg + 1, by linarith, fun {n} {P} hP {z₀} hsub htan {δ} hδ_pos hδ_lt ↦ ?_⟩
  have hz₀_le : ‖z₀‖ ≤ 1 / 4 := by
    by_cases hz₀ : z₀ = 0
    · simp [hz₀]
    · have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
      set w' : ℂ := z₀ + ((r / ‖z₀‖ : ℝ) : ℂ) * z₀
      have hw'_mem : w' ∈ Metric.closedBall z₀ r := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub_eq : w' - z₀ = ((r / ‖z₀‖ : ℝ) : ℂ) * z₀ := add_sub_cancel_left z₀ _
        rw [hsub_eq, norm_mul, Complex.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hz₀_pos.ne']
      have hw'_le : ‖w'‖ ≤ 1 := by
        have h0 := hsub hw'_mem
        rwa [Metric.mem_closedBall, dist_zero_right] at h0
      have hw'_eq : ‖w'‖ = ‖z₀‖ + r := by
        have hfac : w' = ((1 + r / ‖z₀‖ : ℝ) : ℂ) * z₀ := by
          dsimp [w']
          push_cast
          ring
        rw [hfac, norm_mul, Complex.norm_of_nonneg (by positivity), add_mul, one_mul,
          div_mul_cancel₀ _ hz₀_pos.ne']
      linarith [hr.1]
  have hPz₀_ge : (2 / 3 : ℝ) ≤ ‖P.eval z₀‖ := hP.norm_eval_ge_two_thirds hz₀_le
  have hPz₀_ne : P.eval z₀ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hlog_Pz₀ : Real.log (2 / 3) ≤ Real.log ‖P.eval z₀‖ :=
    Real.log_le_log (by norm_num) hPz₀_ge
  have hjensen := zeroCountIn_closedBall_mul_log_div_le_circleAverage hP.ne_zero
    (r₁ := r - δ) (r₂ := r) (sub_pos.mpr hδ_lt) (by linarith) hPz₀_ne
  have havg_le : Real.circleAverage (fun z ↦ Real.log ‖P.eval z‖) z₀ r ≤ c_avg :=
    havg hP.isDiskGrowth hsub htan
  have hlog_ratio : δ ≤ Real.log (r / (r - δ)) := by
    have h1 : 0 < 1 - δ / r := by
      rw [sub_pos, div_lt_one hr_pos]
      exact hδ_lt
    have hlog_sub := Real.log_le_sub_one_of_pos h1
    have hinv_eq : (1 - δ / r)⁻¹ = r / (r - δ) := by
      field_simp [hr_pos.ne', (sub_pos.mpr hδ_lt).ne']
    have hlog_eq : Real.log (r / (r - δ)) = -Real.log (1 - δ / r) := by
      rw [← hinv_eq, Real.log_inv]
    have hδ_le_div : δ ≤ δ / r := by
      rw [le_div_iff₀ hr_pos]
      nlinarith
    linarith
  have hzc_nn : 0 ≤ (zeroCountIn P (Metric.closedBall z₀ (r - δ)) : ℝ) := Nat.cast_nonneg _
  have hprod_le : (zeroCountIn P (Metric.closedBall z₀ (r - δ)) : ℝ) * δ ≤ c_avg + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_ratio hzc_nn
    linarith
  rw [← div_eq_mul_inv, le_div_iff₀ hδ_pos]
  exact hprod_le

end Papers.arxiv_2409_09553
