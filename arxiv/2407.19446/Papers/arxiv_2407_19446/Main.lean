module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianming Wang, Ke Wei, "Leave-One-Out
   Analysis for Nonconvex Robust Matrix Completion with General Thresholding Functions",
   arXiv:2407.19446 (v2), https://arxiv.org/abs/2407.19446v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19446.BaseCase
public import Papers.arxiv_2407_19446.Concentration
public import Papers.arxiv_2407_19446.InductionStep

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Main Convergence Theorems for Nonconvex RMC (`arXiv:2407.19446v2`)

Main convergence guarantees of Wang & Wei (`arXiv:2407.19446v2`) for nonconvex robust matrix
completion with general thresholding functions (`Algorithm 1`):

* `rmc_loo_induction_of_goodEvent`: deterministic induction over `1 ≤ t ≤ T_max` on `RMCGoodEvent`.
* `rmc_general_threshold_convergence_of_goodEvent`: deterministic Algorithm 1 recovery over
  `0 ≤ t ≤ T_max` on `RMCGoodEvent`.
* `rmc_loo_induction`: Theorem 2 (`\label{thm:induction}`, `main.tex:351–361`) on the canonical
  homogeneous Bernoulli product measure `ProbabilityTheory.bernoulliHomMeasure`.
* `rmc_general_threshold_convergence`: Theorem 1 (`\label{thm:noiseless}`, `main.tex:187–202`).
* `rmc_noiseless_convergence`: Remark 3 (`main.tex:218–219`) specialization to noiseless low-rank
  matrix completion (`S^\star = 0`, `α = 0`), where Algorithm 1 reduces to SVP.
* `exists_rmc_nonvacuous_witness`: joint non-vacuity witness with genuine rank-1 `L^\star ≠ 0`,
  nonzero sparse `S^\star ≠ 0`, `p₀ ∈ (0, 1)`, `α > 0`, soft-thresholding, and success
  probability strictly exceeding `1 / 2`.

## Source correspondence

Compiled source `main.tex` (`arXiv:2407.19446v2`):
* Section 2.1 (`\label{thm:noiseless}`, `Remark 3`), Section 3 (`\label{thm:induction}`,
  Proof of Theorem 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19446

open Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Deterministic Convergence on `RMCGoodEvent` -/

section DeterministicMain

private lemma rmc_p_bounds_of_sample {n r : ℕ} (P : RMCProblem n r) {p γ μ a : ℝ}
    (hn : 2 ≤ n) (hinc : P.IsIncoherent μ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (ha : 2 ≤ a)
    (hp : (16 * (6 * a) ^ 2 * (103680 * a) ^ 2 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤ p) :
    let c₄ := 6 * a
    let c₅ := 6 * Real.sqrt (2 * a)
    let C₁₀ := 12 * a
    let C₀ := 8640 * C₁₀
    (2 * a * Real.log n / n ≤ p) ∧
      ((16 * c₄ ^ 2 * C₀ ^ 2 / γ ^ 2) *
        (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤ p) ∧
      (1152 * c₅ ^ 2 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 *
        (Real.log n / n) ≤ p) ∧
      (230400 * C₁₀ ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n) ≤ p) ∧
      (640000 * C₁₀ ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n) ≤ p) ∧
      (3 * (a + 1) * Real.log n / n ≤ p) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
  have hlog_nn : 0 ≤ Real.log n := (Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)).le
  have hlogn_nn : 0 ≤ Real.log n / n := div_nonneg hlog_nn hn_pos.le
  have hμ1 : 1 ≤ μ := hinc.one_le
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hκ1 : 1 ≤ P.κ := P.one_le_κ
  have hγsq_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ0
  have hγsq_le : γ ^ 2 ≤ 1 := by nlinarith
  have hinvγ : 1 ≤ 1 / γ ^ 2 := (one_le_div hγsq_pos).mpr hγsq_le
  have hpow_ge : 1 ≤ P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hκ1)
      (one_le_pow₀ hμ1)) (one_le_pow₀ hr1)
  have hbase : 16 * (6 * a) ^ 2 * (103680 * a) ^ 2 = 6191736422400 * a ^ 4 := by ring
  have hcsq : (6 * Real.sqrt (2 * a)) ^ 2 = 72 * a := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have hκ24 : P.κ ^ 2 ≤ P.κ ^ 4 := pow_le_pow_right₀ hκ1 (by norm_num : 2 ≤ 4)
  have hμ13 : μ ≤ μ ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hμ1 (by norm_num : 1 ≤ 3)
  have hμ23 : μ ^ 2 ≤ μ ^ 3 := pow_le_pow_right₀ hμ1 (by norm_num : 2 ≤ 3)
  have hr13 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hr1 (by norm_num : 1 ≤ 3)
  have hr23 : (r : ℝ) ^ 2 ≤ (r : ℝ) ^ 3 := pow_le_pow_right₀ hr1 (by norm_num : 2 ≤ 3)
  have ha2 : 2 ≤ a := ha
  have ha_pow3 : a ^ 3 ≤ a ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 4)
  have ha_pow2 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 4)
  have ha_pow1 : a ≤ a ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ a) (by norm_num : 1 ≤ 4)
  have ha1_le : a + 1 ≤ a ^ 4 := by
    have : 2 * a ≤ a ^ 2 := by nlinarith
    linarith [ha_pow2]
  have hp_rw : (6191736422400 * a ^ 4 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * (Real.log n / n)) ≤ p := by
    simpa only [hbase, mul_div_assoc] using hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hp_rw
    have hc : 2 * a ≤ 6191736422400 * a ^ 4 := by linarith
    have hcγ : 2 * a ≤ 6191736422400 * a ^ 4 / γ ^ 2 := by
      calc 2 * a = (2 * a) * 1 := by ring
        _ ≤ (6191736422400 * a ^ 4) * (1 / γ ^ 2) :=
            mul_le_mul hc hinvγ zero_le_one (by positivity)
        _ = 6191736422400 * a ^ 4 / γ ^ 2 := by ring
    calc 2 * a * Real.log n / n = (2 * a) * (1 * (Real.log n / n)) := by ring
      _ ≤ (6191736422400 * a ^ 4 / γ ^ 2) *
            (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * (Real.log n / n)) := by gcongr
  · simpa only [show 8640 * (12 * a) = 103680 * a by ring] using hp
  · refine le_trans ?_ hp_rw
    have hc : 1152 * (6 * Real.sqrt (2 * a)) ^ 2 * (12 * a) ^ 2 ≤ 6191736422400 * a ^ 4 := by
      rw [hcsq]; nlinarith [ha_pow3]
    calc 1152 * (6 * Real.sqrt (2 * a)) ^ 2 * (12 * a) ^ 2 *
            P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 / γ ^ 2 * (Real.log n / n)
        = (1152 * (6 * Real.sqrt (2 * a)) ^ 2 * (12 * a) ^ 2 / γ ^ 2) *
            (P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 3 * (Real.log n / n)) := by ring
      _ ≤ (6191736422400 * a ^ 4 / γ ^ 2) *
            (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * (Real.log n / n)) := by gcongr
  · refine le_trans ?_ hp_rw
    have hc : 230400 * (12 * a) ^ 2 ≤ 6191736422400 * a ^ 4 := by nlinarith [ha_pow2]
    calc 230400 * (12 * a) ^ 2 * P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 / γ ^ 2 * (Real.log n / n)
        = (230400 * (12 * a) ^ 2 / γ ^ 2) *
            (P.κ ^ 4 * μ ^ 2 * (r : ℝ) ^ 2 * (Real.log n / n)) := by ring
      _ ≤ (6191736422400 * a ^ 4 / γ ^ 2) *
            (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * (Real.log n / n)) := by gcongr
  · refine le_trans ?_ hp_rw
    have hc : 640000 * (12 * a) ^ 2 ≤ 6191736422400 * a ^ 4 := by nlinarith [ha_pow2]
    calc 640000 * (12 * a) ^ 2 * P.κ ^ 2 * μ * r / γ ^ 2 * (Real.log n / n)
        = (640000 * (12 * a) ^ 2 / γ ^ 2) *
            (P.κ ^ 2 * μ * (r : ℝ) * (Real.log n / n)) := by ring
      _ ≤ (6191736422400 * a ^ 4 / γ ^ 2) *
            (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * (Real.log n / n)) := by gcongr
  · refine le_trans ?_ hp_rw
    have hc : 3 * (a + 1) ≤ 6191736422400 * a ^ 4 := by linarith
    have hcγ : 3 * (a + 1) ≤ 6191736422400 * a ^ 4 / γ ^ 2 := by
      calc 3 * (a + 1) = (3 * (a + 1)) * 1 := by ring
        _ ≤ (6191736422400 * a ^ 4) * (1 / γ ^ 2) :=
            mul_le_mul hc hinvγ zero_le_one (by positivity)
        _ = 6191736422400 * a ^ 4 / γ ^ 2 := by ring
    calc 3 * (a + 1) * Real.log n / n = (3 * (a + 1)) * (1 * (Real.log n / n)) := by ring
      _ ≤ (6191736422400 * a ^ 4 / γ ^ 2) *
            (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * (Real.log n / n)) := by gcongr

private lemma rmc_alpha_up2_of_up1 {n r : ℕ} (P : RMCProblem n r)
    {K B α γ μ C₀ C_init : ℝ} (hK : 0 < K) (hB : 0 < B) (hμ1 : 1 ≤ μ) (hγ0 : 0 < γ)
    (hC₀ : 2000 ≤ 4 * C₀) (hC_init : 1 ≤ C_init)
    (hα_up1 : α ≤ (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init))) :
    α ≤ (1 / (P.κ * μ * (r : ℝ) * Real.sqrt r)) * (γ / (2000 * K)) := by
  have hr1 : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr P.hr_pos
  have hκ1 : 1 ≤ P.κ := P.one_le_κ
  have hsqrt_le : Real.sqrt r ≤ r := by
    calc Real.sqrt r ≤ Real.sqrt (r * r) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r := Real.sqrt_mul_self (by positivity)
  have hdenom1 : P.κ * μ * (r : ℝ) * Real.sqrt r ≤ P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 := by
    have hκ : P.κ ≤ P.κ ^ 2 := by nlinarith
    have hμ : μ ≤ μ ^ 2 := by nlinarith
    have hrr : (r : ℝ) * Real.sqrt r ≤ (r : ℝ) ^ 2 := by
      calc (r : ℝ) * Real.sqrt r ≤ (r : ℝ) * r := by gcongr
        _ = (r : ℝ) ^ 2 := (sq _).symm
    calc P.κ * μ * (r : ℝ) * Real.sqrt r
        = P.κ * μ * ((r : ℝ) * Real.sqrt r) := by ring
      _ ≤ P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 := by gcongr
  have hdenom2 : 2000 * K ≤ 4 * C₀ * ((K + B) * C_init) := by
    have hKB : K ≤ (K + B) * C_init := by nlinarith
    exact mul_le_mul hC₀ hKB hK.le (by linarith)
  have hinv1 : 1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2) ≤ 1 / (P.κ * μ * (r : ℝ) * Real.sqrt r) :=
    one_div_le_one_div_of_le (by positivity) hdenom1
  have hinv2 : γ / (4 * C₀ * ((K + B) * C_init)) ≤ γ / (2000 * K) :=
    div_le_div_of_nonneg_left hγ0.le (by positivity) hdenom2
  refine hα_up1.trans ?_
  calc (1 / (4 * C₀)) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) * (γ / ((K + B) * C_init))
      = (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) * (γ / (4 * C₀ * ((K + B) * C_init))) := by
        have h1 : (4 : ℝ) * C₀ ≠ 0 := by linarith
        have h2 : P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2 ≠ 0 := by
          have := P.κ_pos; positivity
        have h3 : (K + B) * C_init ≠ 0 := by positivity
        field_simp [h1, h2, h3]
    _ ≤ (1 / (P.κ * μ * (r : ℝ) * Real.sqrt r)) * (γ / (2000 * K)) := by gcongr

/-- Deterministic leave-one-out induction over `1 ≤ t ≤ T_max` on `RMCGoodEvent`. -/
theorem rmc_loo_induction_of_goodEvent {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ a C_init : ℝ} {T_max : ℕ}
    (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (ha : 2 ≤ a) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hgood : RMCGoodEvent P Ω T p β γ T_max (6 * a) (6 * Real.sqrt (2 * a)) (12 * a))
    (hp_sample : (16 * (6 * a) ^ 2 * (103680 * a) ^ 2 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤ p)
    (hα_up : α ≤ (1 / (4 * (103680 * a))) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init))) :
    ∀ t, 1 ≤ t → t ≤ T_max → RMCInductionHyp P Ω T p β γ μ (12 * a) (103680 * a) t := by
  have hn : 2 ≤ n := by have := P.hr_pos; have := P.hr_lt; omega
  obtain ⟨-, -, hp1_step, hp2, hp3, -⟩ :=
    rmc_p_bounds_of_sample P hn hinc hγ0 hγ1 ha hp_sample
  have hα_up2 := rmc_alpha_up2_of_up1 P hT.hK hT.hB hinc.one_le hγ0 (by linarith) hC_init hα_up
  have hc₄ : 1 < 6 * a := by linarith
  have hc₅ : 0 < 6 * Real.sqrt (2 * a) := by positivity
  have hC₁₀ : 21 ≤ 12 * a := by linarith
  have hC₀ : 8640 * (12 * a) ≤ 103680 * a := by linarith
  intro t ht1 ht_le
  induction t with
  | zero => omega
  | succ s ih =>
    rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
    · exact rmc_induction_base_case P Ω hT hn (by omega) hinc hp0 hp1 hα0 hγ0 hγ1 hc₄ hC₁₀ hC₀
        hC_init hβ_low hβ_up hSstar hgood hp_sample hα_up
    · exact rmc_induction_step P Ω hT hn hs_pos (by omega) hinc hp0 hp1 hα0 hγ0 hγ1 hc₅ hC₁₀ hC₀
        hC_init hβ_low hβ_up hSstar hgood hp1_step hp2 hp3 hα_up hα_up2 (ih hs_pos (by omega))

/-- Deterministic Algorithm 1 recovery over `0 ≤ t ≤ T_max` on `RMCGoodEvent`
(Proof of Theorem 1, `main.tex:365–385`). -/
theorem rmc_general_threshold_convergence_of_goodEvent {n r : ℕ} (P : RMCProblem n r)
    (Ω : Fin n → Fin n → Bool) {T : ℝ → ℝ → ℝ} {K B : ℝ} (hT : IsGeneralThreshold T K B)
    {p α β γ μ a C_init : ℝ} {T_max : ℕ}
    (hinc : P.IsIncoherent μ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (ha : 2 ≤ a) (hC_init : 1 ≤ C_init)
    (hβ_low : (μ * r / n) * P.σ1 ≤ β) (hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
    (hSstar : IsOutlierSparse Ω P.Sstar α p)
    (hgood : RMCGoodEvent P Ω T p β γ T_max (6 * a) (6 * Real.sqrt (2 * a)) (12 * a))
    (hp_sample : (16 * (6 * a) ^ 2 * (103680 * a) ^ 2 / γ ^ 2) *
      (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤ p)
    (hα_up : α ≤ (1 / (4 * (103680 * a))) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init))) :
    ∀ t ≤ T_max,
      maxAbsNorm (rmcSeq (P.Lstar + P.Sstar) Ω T p β γ r t - P.Lstar) ≤
          ((μ * r / n) * P.σ1) * γ ^ t ∧
        (∀ j k : Fin n, rmcSeqS (P.Lstar + P.Sstar) Ω T p β γ r t j k ≠ 0 →
          obsProj Ω P.Sstar j k ≠ 0) ∧
        maxAbsNorm (obsProj Ω (rmcSeqS (P.Lstar + P.Sstar) Ω T p β γ r t - P.Sstar)) ≤
          ((K + B) * C_init) * (((μ * r / n) * P.σ1) * γ ^ t) := by
  have hind := rmc_loo_induction_of_goodEvent P Ω hT hinc hp0 hp1 hα0 hγ0 hγ1 ha hC_init hβ_low
    hβ_up hSstar hgood hp_sample hα_up
  intro t ht
  have hL_loo : maxAbsNorm (rmcLooL P.Lstar P.Sstar Ω T p β γ r 0 t - P.Lstar) ≤
      ((μ * r / n) * P.σ1) * γ ^ t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [rmcLooL_zero_step, zero_sub, maxAbsNorm_neg, pow_zero, mul_one]
      exact hinc.maxAbsNorm_Lstar_le
    · exact (rmcLooL_linf_err_of_induction P Ω T hinc hγ0 hγ1 (by linarith) (by linarith) ht_pos
        (hind t ht_pos ht) 0).2
  have hμ_pos : 0 < μ := lt_of_lt_of_le zero_lt_one hinc.one_le
  obtain ⟨hsupp, hSerr⟩ := outlier_threshold_support_and_bound P Ω hT hμ_pos hγ0 hC_init hβ_low
    hβ_up 0 t hL_loo
  rw [rmcSeq_eq_rmcLooL_zero, rmcSeqS_eq_rmcLooS_zero]
  exact ⟨hL_loo, by simpa only [obsProjLOO_zero] using hsupp,
    by simpa only [obsProjLOO_zero] using hSerr⟩

end DeterministicMain

/-! ### 2. High-Probability Theorems (Theorems 1–2 and Remark 3) -/

section ProbabilisticMain

private lemma rmc_failure_prob_le_poly {n : ℕ} {T_max d : ℕ} {p a C₂ : ℝ}
    (hn : 2 ≤ n) (hT_poly : T_max ≤ n ^ d) (hC₂ : 0 < C₂)
    (ha : C₂ + (d : ℝ) + 1 ≤ a) (hp_exp : 3 * (a + 1) * Real.log n / n ≤ p) :
    (2 + 4 * (T_max : ℝ) * n) * (2 * n : ℝ) ^ (-a) + 2 * (n : ℝ) * Real.exp (-(p * n) / 3) ≤
      8 * (n : ℝ) ^ (-C₂) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have ha_pos : 0 < a := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have h2n_pow : (2 * n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-a) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos a)
      (Real.rpow_le_rpow hn_pos.le (by linarith) ha_pos.le)
  have hexp_arg : -(p * n) / 3 ≤ -(a + 1) * Real.log n := by
    have hmul : 3 * (a + 1) * Real.log n ≤ p * n := by
      have := mul_le_mul_of_nonneg_right hp_exp hn_pos.le
      rwa [div_mul_cancel₀ _ hn_pos.ne'] at this
    linarith
  have hexp_le : 2 * (n : ℝ) * Real.exp (-(p * n) / 3) ≤ 2 * (n : ℝ) ^ (-a) := by
    have h1 : Real.exp (-(p * n) / 3) ≤ (n : ℝ) ^ (-(a + 1)) := by
      calc Real.exp (-(p * n) / 3) ≤ Real.exp (-(a + 1) * Real.log n) :=
            Real.exp_le_exp.mpr hexp_arg
        _ = Real.exp (Real.log n * -(a + 1)) := by ring_nf
        _ = (n : ℝ) ^ (-(a + 1)) := (Real.rpow_def_of_pos hn_pos _).symm
    calc 2 * (n : ℝ) * Real.exp (-(p * n) / 3)
        ≤ 2 * (n : ℝ) * (n : ℝ) ^ (-(a + 1)) := by gcongr
      _ = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(a + 1))) := by rw [Real.rpow_one]; ring
      _ = 2 * (n : ℝ) ^ ((1 : ℝ) + -(a + 1)) := by rw [← Real.rpow_add hn_pos]
      _ = 2 * (n : ℝ) ^ (-a) := by ring_nf
  have hTn : (T_max : ℝ) * n ≤ (n : ℝ) ^ ((d : ℝ) + 1) := by
    have hT_r : (T_max : ℝ) ≤ (n : ℝ) ^ d := by exact_mod_cast hT_poly
    calc (T_max : ℝ) * n ≤ (n : ℝ) ^ d * (n : ℝ) := by gcongr
      _ = (n : ℝ) ^ (d : ℝ) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_natCast, Real.rpow_one]
      _ = (n : ℝ) ^ ((d : ℝ) + 1) := (Real.rpow_add hn_pos _ _).symm
  have h1_le_nd1 : (1 : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) + 1) := Real.one_le_rpow hn1 (by positivity)
  have hpow_neg : (n : ℝ) ^ ((d : ℝ) + 1) * (n : ℝ) ^ (-a) ≤ (n : ℝ) ^ (-C₂) := by
    rw [← Real.rpow_add hn_pos]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc (2 + 4 * (T_max : ℝ) * n) * (2 * n : ℝ) ^ (-a) + 2 * (n : ℝ) * Real.exp (-(p * n) / 3)
      ≤ (2 + 4 * (T_max : ℝ) * n) * (n : ℝ) ^ (-a) + 2 * (n : ℝ) ^ (-a) :=
        add_le_add (mul_le_mul_of_nonneg_left h2n_pow (by positivity)) hexp_le
    _ = (4 + 4 * ((T_max : ℝ) * n)) * (n : ℝ) ^ (-a) := by ring
    _ ≤ (4 * (n : ℝ) ^ ((d : ℝ) + 1) + 4 * (n : ℝ) ^ ((d : ℝ) + 1)) * (n : ℝ) ^ (-a) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le _)
    _ = 8 * ((n : ℝ) ^ ((d : ℝ) + 1) * (n : ℝ) ^ (-a)) := by ring
    _ ≤ 8 * (n : ℝ) ^ (-C₂) := by gcongr

private lemma measureReal_ge_one_sub_of_compl_le {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {E : Set α} {δ : ℝ}
    (hcompl : μ.real Eᶜ ≤ δ) : 1 - δ ≤ μ.real E := by
  have hadd : μ.real E + μ.real Eᶜ = 1 := by
    have hdisj : Disjoint E Eᶜ := disjoint_compl_right
    have hunion : E ∪ Eᶜ = Set.univ := Set.union_compl_self E
    rw [← measureReal_union hdisj MeasurableSet.of_discrete, hunion, Measure.real, measure_univ,
      ENNReal.toReal_one]
  linarith

/-- Theorem 2 (`\label{thm:induction}`, `main.tex:351–361`): under the assumptions of Theorem 1,
for every target high-probability exponent `C₂ > 0` and polynomial horizon degree `d`
(`T_max ≤ n ^ d`), the leave-one-out induction bounds `(5a)–(5c)` hold simultaneously for all
iterations `1 ≤ t ≤ T_max` with probability at least `1 - C₁ * n ^ (-C₂)` on the canonical
homogeneous Bernoulli product measure `ProbabilityTheory.bernoulliHomMeasure`. -/
theorem rmc_loo_induction (C₂ : ℝ) (hC₂ : 0 < C₂) (d : ℕ) :
    ∃ (C_sample c_outlier C₁₀ C₀ C₁ : ℝ),
      0 < C_sample ∧ 0 < c_outlier ∧ 21 ≤ C₁₀ ∧ 8640 * C₁₀ ≤ C₀ ∧ 0 < C₁ ∧
      ∀ {n r : ℕ} (P : RMCProblem n r) {T : ℝ → ℝ → ℝ} {K B : ℝ}
        (_hT : IsGeneralThreshold T K B) {α β γ μ C_init : ℝ} {T_max : ℕ}
        (p₀ : unitInterval)
        (_hinc : P.IsIncoherent μ) (_hα0 : 0 ≤ α)
        (_hγ0 : 0 < γ) (_hγ1 : γ < 1) (_hC_init : 1 ≤ C_init)
        (_hβ_low : (μ * r / n) * P.σ1 ≤ β) (_hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
        (_hT_poly : T_max ≤ n ^ d)
        (_hp_sample : (C_sample / γ ^ 2) * (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤
          (p₀ : ℝ))
        (_hα_up : α ≤ (c_outlier / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) * (γ / ((K + B) * C_init))),
        1 - C₁ * (n : ℝ) ^ (-C₂) ≤
          (bernoulliHomMeasure (Fin n × Fin n) p₀).real
            {ω | IsOutlierSparse (maskOfConfig ω) P.Sstar α (p₀ : ℝ) →
              ∀ t, 1 ≤ t → t ≤ T_max →
                (∀ i : Fin (2 * n + 1),
                  Matrix.spectralNorm
                      (rmcLooE P.Lstar P.Sstar (maskOfConfig ω) T (p₀ : ℝ) β γ r i (t - 1)) ≤
                    (1 / C₀) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ t) ∧
                (∀ i : Fin (2 * n + 1),
                  (rmcLooDelta P (maskOfConfig ω) T (p₀ : ℝ) β γ i t).maxRowEuclideanNorm ≤
                    (5 * C₁₀ / C₀) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) ∧
                (∀ i m : Fin (2 * n + 1),
                  frobNorm (rmcLooD P (maskOfConfig ω) T (p₀ : ℝ) β γ i m t) ≤
                    (8 * C₁₀ / C₀) * ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)} := by
  let a : ℝ := max 2 (C₂ + (d : ℝ) + 1)
  have ha2 : 2 ≤ a := le_max_left _ _
  have ha_poly : C₂ + (d : ℝ) + 1 ≤ a := le_max_right _ _
  refine ⟨16 * (6 * a) ^ 2 * (103680 * a) ^ 2, 1 / (4 * (103680 * a)), 12 * a, 103680 * a, 8,
    by positivity, by positivity, by linarith, by linarith, by norm_num, ?_⟩
  intro n r P T K B hT α β γ μ C_init T_max p₀ hinc hα0 hγ0 hγ1 hC_init hβ_low hβ_up hT_poly
    hp_sample hα_up
  have hn : 2 ≤ n := by have := P.hr_pos; have := P.hr_lt; omega
  have hp₀_pos : 0 < (p₀ : ℝ) := lt_of_lt_of_le (by
    have hμ1 := hinc.one_le
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
    have hκ_pos := P.κ_pos; have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
    positivity) hp_sample
  obtain ⟨hp₀_low, -, -, -, -, hp_exp⟩ :=
    rmc_p_bounds_of_sample P hn hinc hγ0 hγ1.le ha2 hp_sample
  have hα_up' : α ≤ (1 / (4 * (103680 * a))) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hα_up
  refine measureReal_ge_one_sub_of_compl_le (bernoulliHomMeasure (Fin n × Fin n) p₀) ?_
  have hsub : {ω | IsOutlierSparse (maskOfConfig ω) P.Sstar α (p₀ : ℝ) →
        ∀ t, 1 ≤ t → t ≤ T_max →
          (∀ i : Fin (2 * n + 1),
            Matrix.spectralNorm
                (rmcLooE P.Lstar P.Sstar (maskOfConfig ω) T (p₀ : ℝ) β γ r i (t - 1)) ≤
              (1 / (103680 * a)) * ((1 / (P.κ * μ * r)) * P.σr) * γ ^ t) ∧
          (∀ i : Fin (2 * n + 1),
            (rmcLooDelta P (maskOfConfig ω) T (p₀ : ℝ) β γ i t).maxRowEuclideanNorm ≤
              (5 * (12 * a) / (103680 * a)) * ((1 / (μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t) ∧
          (∀ i m : Fin (2 * n + 1),
            frobNorm (rmcLooD P (maskOfConfig ω) T (p₀ : ℝ) β γ i m t) ≤
              (8 * (12 * a) / (103680 * a)) *
                ((1 / (P.κ * μ * r)) * Real.sqrt (μ * r / n)) * γ ^ t)}ᶜ ⊆
      {ω | RMCGoodEvent P (maskOfConfig ω) T (p₀ : ℝ) β γ T_max (6 * a)
        (6 * Real.sqrt (2 * a)) (12 * a)}ᶜ := by
    intro ω hnot hgood
    apply hnot
    intro hSstar t ht1 ht_le
    have hind := rmc_loo_induction_of_goodEvent P (maskOfConfig ω) hT hinc hp₀_pos p₀.2.2 hα0 hγ0
      hγ1.le ha2 hC_init hβ_low hβ_up hSstar hgood hp_sample hα_up' t ht1 ht_le
    rw [rmcInductionHyp_def] at hind
    exact ⟨hind.1, hind.2.1, hind.2.2.1⟩
  exact (measureReal_mono hsub).trans
    ((measureReal_rmcGoodEvent_compl_le P T p₀ β γ T_max hp₀_pos (by linarith) hp₀_low le_rfl
      le_rfl le_rfl).trans (rmc_failure_prob_le_poly hn hT_poly hC₂ ha_poly hp_exp))

/-- Theorem 1 (`\label{thm:noiseless}`, `main.tex:187–202`): linear convergence of Algorithm 1
with any general thresholding function satisfying `(P.1)`–`(P.3)`. For every target
high-probability exponent `C₂ > 0` and polynomial horizon degree `d` (`T_max ≤ n ^ d`), there
exist universal constants `C_sample, c_outlier, C₁ > 0` such that under Assumptions 1–3, the
iterates `(L^t, S^t)` satisfy exact support recovery and geometric entrywise decay for all
`0 ≤ t ≤ T_max` with probability at least `1 - C₁ * n ^ (-C₂)`. -/
theorem rmc_general_threshold_convergence (C₂ : ℝ) (hC₂ : 0 < C₂) (d : ℕ) :
    ∃ (C_sample c_outlier C₁ : ℝ),
      0 < C_sample ∧ 0 < c_outlier ∧ 0 < C₁ ∧
      ∀ {n r : ℕ} (P : RMCProblem n r) {T : ℝ → ℝ → ℝ} {K B : ℝ}
        (_hT : IsGeneralThreshold T K B) {α β γ μ C_init : ℝ} {T_max : ℕ}
        (p₀ : unitInterval)
        (_hinc : P.IsIncoherent μ) (_hα0 : 0 ≤ α)
        (_hγ0 : 0 < γ) (_hγ1 : γ < 1) (_hC_init : 1 ≤ C_init)
        (_hβ_low : (μ * r / n) * P.σ1 ≤ β) (_hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
        (_hT_poly : T_max ≤ n ^ d)
        (_hp_sample : (C_sample / γ ^ 2) * (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤
          (p₀ : ℝ))
        (_hα_up : α ≤ (c_outlier / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) * (γ / ((K + B) * C_init))),
        1 - C₁ * (n : ℝ) ^ (-C₂) ≤
          (bernoulliHomMeasure (Fin n × Fin n) p₀).real
            {ω | IsOutlierSparse (maskOfConfig ω) P.Sstar α (p₀ : ℝ) →
              ∀ t ≤ T_max,
                maxAbsNorm (rmcSeq (P.Lstar + P.Sstar) (maskOfConfig ω) T (p₀ : ℝ) β γ r t -
                    P.Lstar) ≤ ((μ * r / n) * P.σ1) * γ ^ t ∧
                  (∀ j k : Fin n,
                    rmcSeqS (P.Lstar + P.Sstar) (maskOfConfig ω) T (p₀ : ℝ) β γ r t j k ≠ 0 →
                    obsProj (maskOfConfig ω) P.Sstar j k ≠ 0) ∧
                  maxAbsNorm (obsProj (maskOfConfig ω)
                    (rmcSeqS (P.Lstar + P.Sstar) (maskOfConfig ω) T (p₀ : ℝ) β γ r t - P.Sstar)) ≤
                    ((K + B) * C_init) * (((μ * r / n) * P.σ1) * γ ^ t)} := by
  let a : ℝ := max 2 (C₂ + (d : ℝ) + 1)
  have ha2 : 2 ≤ a := le_max_left _ _
  have ha_poly : C₂ + (d : ℝ) + 1 ≤ a := le_max_right _ _
  refine ⟨16 * (6 * a) ^ 2 * (103680 * a) ^ 2, 1 / (4 * (103680 * a)), 8,
    by positivity, by positivity, by norm_num, ?_⟩
  intro n r P T K B hT α β γ μ C_init T_max p₀ hinc hα0 hγ0 hγ1 hC_init hβ_low hβ_up hT_poly
    hp_sample hα_up
  have hn : 2 ≤ n := by have := P.hr_pos; have := P.hr_lt; omega
  have hp₀_pos : 0 < (p₀ : ℝ) := lt_of_lt_of_le (by
    have hμ1 := hinc.one_le
    have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
    have hκ_pos := P.κ_pos; have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr P.hr_pos
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.zero_lt_n
    positivity) hp_sample
  obtain ⟨hp₀_low, -, -, -, -, hp_exp⟩ :=
    rmc_p_bounds_of_sample P hn hinc hγ0 hγ1.le ha2 hp_sample
  have hα_up' : α ≤ (1 / (4 * (103680 * a))) * (1 / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)) := by
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hα_up
  refine measureReal_ge_one_sub_of_compl_le (bernoulliHomMeasure (Fin n × Fin n) p₀) ?_
  have hsub : {ω | IsOutlierSparse (maskOfConfig ω) P.Sstar α (p₀ : ℝ) →
        ∀ t ≤ T_max,
          maxAbsNorm (rmcSeq (P.Lstar + P.Sstar) (maskOfConfig ω) T (p₀ : ℝ) β γ r t -
              P.Lstar) ≤ ((μ * r / n) * P.σ1) * γ ^ t ∧
            (∀ j k : Fin n,
              rmcSeqS (P.Lstar + P.Sstar) (maskOfConfig ω) T (p₀ : ℝ) β γ r t j k ≠ 0 →
              obsProj (maskOfConfig ω) P.Sstar j k ≠ 0) ∧
            maxAbsNorm (obsProj (maskOfConfig ω)
              (rmcSeqS (P.Lstar + P.Sstar) (maskOfConfig ω) T (p₀ : ℝ) β γ r t - P.Sstar)) ≤
              ((K + B) * C_init) * (((μ * r / n) * P.σ1) * γ ^ t)}ᶜ ⊆
      {ω | RMCGoodEvent P (maskOfConfig ω) T (p₀ : ℝ) β γ T_max (6 * a)
        (6 * Real.sqrt (2 * a)) (12 * a)}ᶜ := by
    intro ω hnot hgood
    apply hnot
    intro hSstar
    exact rmc_general_threshold_convergence_of_goodEvent P (maskOfConfig ω) hT hinc hp₀_pos p₀.2.2
      hα0 hγ0 hγ1.le ha2 hC_init hβ_low hβ_up hSstar hgood hp_sample hα_up'
  exact (measureReal_mono hsub).trans
    ((measureReal_rmcGoodEvent_compl_le P T p₀ β γ T_max hp₀_pos (by linarith) hp₀_low le_rfl
      le_rfl le_rfl).trans (rmc_failure_prob_le_poly hn hT_poly hC₂ ha_poly hp_exp))

/-- Remark 3 (`main.tex:218–219`): noiseless low-rank matrix completion (`S^\star = 0`, `α = 0`).
Algorithm 1 satisfies `S^t = 0` at every iteration `0 ≤ t ≤ T_max` (reducing identically to
Singular Value Projection) and achieves sample complexity `O(κ⁴ μ³ r³ log n / n)`. -/
theorem rmc_noiseless_convergence (C₂ : ℝ) (hC₂ : 0 < C₂) (d : ℕ) :
    ∃ (C_sample C₁ : ℝ), 0 < C_sample ∧ 0 < C₁ ∧
      ∀ {n r : ℕ} (P : RMCProblem n r) (_hS0 : P.Sstar = 0)
        {T : ℝ → ℝ → ℝ} {K B : ℝ} (_hT : IsGeneralThreshold T K B)
        {β γ μ C_init : ℝ} {T_max : ℕ} (p₀ : unitInterval)
        (_hinc : P.IsIncoherent μ) (_hγ0 : 0 < γ) (_hγ1 : γ < 1) (_hC_init : 1 ≤ C_init)
        (_hβ_low : (μ * r / n) * P.σ1 ≤ β) (_hβ_up : β ≤ C_init * ((μ * r / n) * P.σ1))
        (_hT_poly : T_max ≤ n ^ d)
        (_hp_sample : (C_sample / γ ^ 2) * (P.κ ^ 4 * μ ^ 3 * (r : ℝ) ^ 3 * Real.log n / n) ≤
          (p₀ : ℝ)),
        1 - C₁ * (n : ℝ) ^ (-C₂) ≤
          (bernoulliHomMeasure (Fin n × Fin n) p₀).real
            {ω | ∀ t ≤ T_max,
              rmcSeqS P.Lstar (maskOfConfig ω) T (p₀ : ℝ) β γ r t = 0 ∧
                maxAbsNorm (rmcSeq P.Lstar (maskOfConfig ω) T (p₀ : ℝ) β γ r t - P.Lstar) ≤
                  ((μ * r / n) * P.σ1) * γ ^ t} := by
  obtain ⟨C_sample, c_outlier, C₁, hCs, hco, hC₁, hthm⟩ :=
    rmc_general_threshold_convergence C₂ hC₂ d
  refine ⟨C_sample, C₁, hCs, hC₁, ?_⟩
  intro n r P hS0 T K B hT β γ μ C_init T_max p₀ hinc hγ0 hγ1 hC_init hβ_low hβ_up hT_poly
    hp_sample
  have hα_up : (0 : ℝ) ≤ (c_outlier / (P.κ ^ 2 * μ ^ 2 * (r : ℝ) ^ 2)) *
      (γ / ((K + B) * C_init)) := by
    have hK := hT.hK; have hB := hT.hB
    have hμ : 0 < μ := lt_of_lt_of_le zero_lt_one hinc.one_le
    have hκ := P.κ_pos
    positivity
  have hmain := hthm P hT p₀ hinc le_rfl hγ0 hγ1 hC_init hβ_low hβ_up hT_poly hp_sample hα_up
  refine hmain.trans (measureReal_mono ?_)
  intro ω hω t ht
  have hsp : IsOutlierSparse (maskOfConfig ω) P.Sstar 0 (p₀ : ℝ) := by
    rw [isOutlierSparse_iff, isRowColSparse_iff, hS0, obsProj_zero]
    simp
  obtain ⟨hL, hS, -⟩ := hω hsp t ht
  rw [hS0, add_zero] at hL hS
  refine ⟨?_, hL⟩
  ext j k
  by_contra hne
  have := hS j k hne
  simp [obsProj_apply] at this

end ProbabilisticMain

/-! ### 3. Joint Non-Vacuity Witness -/

section NonVacuity

private lemma exists_large_n_for_rmc (C_sample c_outlier C₁ C₂ : ℝ)
    (hCs : 0 < C_sample) (hco : 0 < c_outlier) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ n : ℕ, 2 ≤ n ∧
      (C_sample / (1 / 2 : ℝ) ^ 2) * (Real.log n / n) ≤ 1 / 2 ∧
      (1 : ℝ) ≤ 2 * (c_outlier * ((1 / 2 : ℝ) / 2)) * (1 / 2 : ℝ) * n ∧
      C₁ * (n : ℝ) ^ (-C₂) < 1 / 2 := by
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_one] using h.comp tendsto_natCast_atTop_atTop
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-C₂)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hC₂).comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / (n : ℝ) <
      (1 / 2 : ℝ) / (C_sample / (1 / 2 : ℝ) ^ 2) :=
    hlog.eventually (gt_mem_nhds (by positivity))
  have h2 : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-C₂) < (1 / 2 : ℝ) / C₁ :=
    hpow.eventually (gt_mem_nhds (by positivity))
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / (c_outlier / 4) ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Filter.eventually_ge_atTop _)
  have h4 : ∀ᶠ n : ℕ in Filter.atTop, 2 ≤ n := Filter.eventually_ge_atTop 2
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (h1.and (h2.and (h3.and h4))).exists
  refine ⟨n, hn4, ?_, ?_, ?_⟩
  · exact ((lt_div_iff₀' (by positivity : 0 < C_sample / (1 / 2 : ℝ) ^ 2)).mp hn1).le
  · have hmul : 1 ≤ (c_outlier / 4) * (n : ℝ) := (div_le_iff₀' (by positivity)).mp hn3
    linarith [show 2 * (c_outlier * ((1 / 2 : ℝ) / 2)) * (1 / 2 : ℝ) * n =
      (c_outlier / 4) * n by ring]
  · exact (lt_div_iff₀' hC₁).mp hn2

/-- Joint non-vacuity witness for Theorems 1–2: for any target exponent `C₂ > 0`, horizon degree
`d : ℕ`, and positive constants `C_sample, c_outlier, C₁`, there exists a genuine non-degenerate
RMC instance with `2 ≤ n`, rank-1 incoherent `L^\star ≠ 0` (`μ = 1`, `κ = 1`), nonzero sparse
outlier matrix `S^\star ≠ 0`, nontrivial sampling probability `p₀ = 1/2 ∈ (0, 1)`, positive
outlier rate `α > 0`, soft-thresholding (`K = B = 1`), and success probability strictly above
`1 / 2`. -/
theorem exists_rmc_nonvacuous_witness {C_sample c_outlier C₁ C₂ : ℝ} (d : ℕ)
    (hCs : 0 < C_sample) (hco : 0 < c_outlier) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ (n : ℕ) (P : RMCProblem n 1) (p₀ : unitInterval) (α β γ μ C_init : ℝ) (T_max : ℕ),
      2 ≤ n ∧ P.Lstar ≠ 0 ∧ P.Sstar ≠ 0 ∧
      0 < (p₀ : ℝ) ∧ (p₀ : ℝ) < 1 ∧ 0 < α ∧
      IsGeneralThreshold Real.softThreshold 1 1 ∧
      P.IsIncoherent μ ∧ 0 < γ ∧ γ < 1 ∧ 1 ≤ C_init ∧
      (μ * (1 : ℕ) / n) * P.σ1 ≤ β ∧ β ≤ C_init * ((μ * (1 : ℕ) / n) * P.σ1) ∧
      T_max ≤ n ^ d ∧
      (C_sample / γ ^ 2) * (P.κ ^ 4 * μ ^ 3 * ((1 : ℕ) : ℝ) ^ 3 * Real.log n / n) ≤ (p₀ : ℝ) ∧
      α ≤ (c_outlier / (P.κ ^ 2 * μ ^ 2 * ((1 : ℕ) : ℝ) ^ 2)) * (γ / ((1 + 1) * C_init)) ∧
      (∀ ω : Fin n × Fin n → Bool, IsOutlierSparse (maskOfConfig ω) P.Sstar α (p₀ : ℝ)) ∧
      (1 / 2 : ℝ) < 1 - C₁ * (n : ℝ) ^ (-C₂) := by
  obtain ⟨n, hn, hp_le, hαn, hprob⟩ :=
    exists_large_n_for_rmc C_sample c_outlier C₁ C₂ hCs hco hC₁ hC₂
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let u : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt n
  have hu_orth : uᵀ * u = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp only [u, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← sq, _root_.one_div_pow, Real.sq_sqrt hnr_pos.le, mul_one_div_cancel hnr_pos.ne']
  let S₀ : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ if i = ⟨0, hn_pos⟩ ∧ j = ⟨0, hn_pos⟩ then 1 else 0
  let P : RMCProblem n 1 :=
    { Lstar := u * Matrix.diagonal (fun _ ↦ (1 : ℝ)) * uᵀ
      Ustar := u
      σstar := fun _ ↦ 1
      Vstar := u
      Sstar := S₀
      hr_pos := le_rfl
      hr_lt := hn
      hU_orth := hu_orth
      hV_orth := hu_orth
      hσ_anti := fun _ _ _ ↦ le_rfl
      hσ_pos := fun _ ↦ zero_lt_one
      hL_eq := rfl }
  have hL_ne : P.Lstar ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun h0 ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
    simp only [P, u, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, ↓reduceIte, mul_one] at hent
    have hpos : 0 < (1 / Real.sqrt n) * (1 / Real.sqrt n) := by positivity
    linarith
  have hS_ne : P.Sstar ≠ 0 := by
    intro h0
    have hent := congrFun (congrFun h0 ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
    simp [P, S₀] at hent
  have hu_row : u.maxRowEuclideanNorm ≤ Real.sqrt (1 * (1 : ℕ) / n) := by
    rw [u.maxRowEuclideanNorm_le_iff_rowL2Norm (Real.sqrt_nonneg _)]
    intro i
    rw [u.rowL2Norm_def]
    simp only [u, Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Nat.cast_one, mul_one]
    rw [_root_.one_div_pow, Real.sq_sqrt hnr_pos.le]
  have hinc : P.IsIncoherent 1 := (P.isIncoherent_iff 1).mpr ⟨zero_lt_one, hu_row, hu_row⟩
  have hκ : P.κ = 1 := by rw [RMCProblem.κ_def, RMCProblem.σ1_def, RMCProblem.σr_def]; simp [P]
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let α : ℝ := c_outlier * ((1 / 2 : ℝ) / 2)
  refine ⟨n, P, p₀, α, (1 * (1 : ℕ) / n) * P.σ1, 1 / 2, 1, 1, n ^ d,
    hn, hL_ne, hS_ne, by norm_num [p₀], by norm_num [p₀], by dsimp only [α]; positivity,
    generalThreshold_softThreshold, hinc, by norm_num, by norm_num, le_rfl,
    le_rfl, by simp only [one_mul, le_rfl], le_rfl, ?_, ?_, ?_, by linarith⟩
  · simpa only [hκ, one_pow, Nat.cast_one, one_mul, p₀] using hp_le
  · simp only [hκ, one_pow, Nat.cast_one, div_one, mul_one, α]
    norm_num
  · intro ω
    rw [isOutlierSparse_iff, isRowColSparse_iff]
    have hcard_le (f : Fin n → ℝ) (hf : ∀ x, f x ≠ 0 → x = ⟨0, hn_pos⟩) :
        ((Finset.univ.filter fun x : Fin n ↦ f x ≠ 0).card : ℝ) ≤ 1 := by
      have hsub : Finset.univ.filter (fun x : Fin n ↦ f x ≠ 0) ⊆ {⟨0, hn_pos⟩} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hx ⊢
        exact hf x hx
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    refine ⟨fun i ↦ (hcard_le _ fun j hj ↦ ?_).trans hαn,
      fun j ↦ (hcard_le _ fun i hi ↦ ?_).trans hαn⟩
    · simp only [obsProj_apply, P, S₀, Matrix.of_apply] at hj
      split_ifs at hj with h1 h2
      · exact h2.2
      · exact absurd rfl hj
      · exact absurd rfl hj
    · simp only [obsProj_apply, P, S₀, Matrix.of_apply] at hi
      split_ifs at hi with h1 h2
      · exact h2.1
      · exact absurd rfl hi
      · exact absurd rfl hi

end NonVacuity

end Papers.arxiv_2407_19446
