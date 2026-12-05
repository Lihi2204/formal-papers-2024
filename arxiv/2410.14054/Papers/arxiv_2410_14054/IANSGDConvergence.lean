module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yufeng Yang, Erin E. Tripp, Yifan Sun, Shaofeng Zou, and Yi Zhou, "Adaptive Gradient Normalization
and Independent Sampling for (Stochastic) Generalized-Smooth Optimization", arXiv:2410.14054 (TMLR
07/2025 camera-ready source), https://arxiv.org/abs/2410.14054. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_14054.IANSGD

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Notation

/-!
# Convergence of IAN-SGD (Theorem 2, Appendix I)

Formalization of Theorem 2 (, Section 6.3, lines 463–471; Appendix I,
, lines 1491–1632) of Yang, Tripp, Sun, Zou, and Zhou, *Adaptive Gradient
Normalization and Independent Sampling for (Stochastic) Generalized-Smooth Optimization*
(`arXiv:2410.14054`, TMLR 07/2025 camera-ready source).

## Main declarations

- `Optimization.ianSgdStepSize`: canonical Theorem 2 learning rate
  `γ = min (1 / (4 L₀ (2 τ₁² + 1)), 1 / (4 L₁ (2 τ₁² + 1)), 1 / √T, ...)`
- `Optimization.ianSgd_convergence`: Theorem 2 for `0 < β ≤ 1` (`α ≤ β`) establishing
  `P(∃ t < T, ‖∇ F(w_t)‖ ≤ ε) ≥ 1 / 2` under Assumptions 1, 3, and 4 and the exact sample
  complexity bound of eq. `\ref{stochastic iteration complexity}`.
- `Optimization.ianSgd_convergence_zero_beta`: companion unnormalized `α = β = 0` theorem
  (with arbitrary scaling `Γ : ℝ`, avoiding `1 / 0`).

## Source correspondence

Read against `main.tex` (compiled section numbering):
- Section 6.3, Theorem 2 (, lines 463–471;
  eq. `\ref{stochastic iteration complexity}`; Appendix I, ):
  `Optimization.ianSgdStepSize`, `Optimization.ianSgd_convergence`,
  `Optimization.ianSgd_convergence_zero_beta`.

## Formalization Notes

None for Theorem 2's statement; see `README.md#formalization-notes` for a proof note on
Appendix I's random-index-set argument and our direct Markov proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped Gradient RealInnerProductSpace

namespace Optimization

section Theorem2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- Canonical IAN-SGD learning rate
`γ = min (1 / (4 L₀ (2 τ₁² + 1))) (min (1 / (4 L₁ (2 τ₁² + 1)))`
`  (min (1 / √T) (1 / (8 L₁ (2 τ₁² + 1) (2 τ₂ / (1 - τ₁))^β))))`. -/
noncomputable def ianSgdStepSize (L₀ L₁ τ₁ τ₂ β : ℝ) (T : ℕ) : ℝ :=
  min (1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
    (min (1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)))
      (min (1 / Real.sqrt (T : ℝ))
        (1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β))))

/-- Definitional unfolding of `Optimization.ianSgdStepSize`. -/
theorem ianSgdStepSize_def (L₀ L₁ τ₁ τ₂ β : ℝ) (T : ℕ) :
    ianSgdStepSize L₀ L₁ τ₁ τ₂ β T =
      min (1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)))
        (min (1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)))
          (min (1 / Real.sqrt (T : ℝ))
            (1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β)))) := rfl

/-- Positivity of `ianSgdStepSize` when `L₀, L₁, τ₂ > 0`, `τ₁ < 1`, and `T > 0`. -/
theorem ianSgdStepSize_pos {L₀ L₁ τ₁ τ₂ β : ℝ} {T : ℕ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hτ₁ : τ₁ < 1) (hτ₂ : 0 < τ₂) (hT : 0 < T) :
    0 < ianSgdStepSize L₀ L₁ τ₁ τ₂ β T := by
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hpow : 0 < (2 * τ₂ / (1 - τ₁)) ^ β := Real.rpow_pos_of_pos (div_pos (by linarith) h1τ) β
  simp only [ianSgdStepSize]
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

private lemma inv_ianSgdStepSize_le (L₀ L₁ τ₁ τ₂ β : ℝ) (T : ℕ)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hτ₁ : τ₁ < 1) (hτ₂ : 0 < τ₂) (hT : 0 < T) :
    1 / ianSgdStepSize L₀ L₁ τ₁ τ₂ β T ≤
      max (4 * L₀ * (2 * τ₁ ^ 2 + 1))
        (max (4 * L₁ * (2 * τ₁ ^ 2 + 1))
          (max (Real.sqrt (T : ℝ))
            (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β))) := by
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hrt_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 hTpos
  have hpow : 0 < (2 * τ₂ / (1 - τ₁)) ^ β := Real.rpow_pos_of_pos (div_pos (by linarith) h1τ) β
  set a := 4 * L₀ * (2 * τ₁ ^ 2 + 1)
  set b := 4 * L₁ * (2 * τ₁ ^ 2 + 1)
  set c := Real.sqrt (T : ℝ)
  set d := 8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hc : 0 < c := hrt_pos
  have hd : 0 < d := by positivity
  change 1 / min (1 / a) (min (1 / b) (min (1 / c) (1 / d))) ≤ max a (max b (max c d))
  rcases le_total (1 / a) (min (1 / b) (min (1 / c) (1 / d))) with h | h
  · rw [min_eq_left h, one_div_one_div]; exact le_max_left _ _
  · rw [min_eq_right h]
    rcases le_total (1 / b) (min (1 / c) (1 / d)) with h2 | h2
    · rw [min_eq_left h2, one_div_one_div]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [min_eq_right h2]
      rcases le_total (1 / c) (1 / d) with h3 | h3
      · rw [min_eq_left h3, one_div_one_div]
        exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · rw [min_eq_right h3, one_div_one_div]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

private lemma threshold_le_T_mul_min {L₀ L₁ β τ₁ τ₂ ε Λ : ℝ} {T : ℕ}
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hτ₁0 : 0 ≤ τ₁) (hτ₁1 : τ₁ < 1) (hτ₂ : 0 < τ₂)
    (hε : 0 < ε) (hΛ : 0 < Λ) (hT_pos : 0 < T)
    (hT : Λ * max (256 * Λ / ε ^ 4)
        (max (64 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β / ((1 - τ₁) ^ β * ε ^ (2 - β)))
          ((2 * τ₁ ^ 2 + 1) *
            (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) / ε ^ 2)) ≤ (T : ℝ)) :
    let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
    let C₁ := (1 + τ₁) / (1 - τ₁)
    let C_k := 16 * L₁ * (2 * C₁) ^ β * (2 * τ₁ ^ 2 + 1)
    2 * Λ ≤ (T : ℝ) * min ((γ / 4) * ε ^ 2) (ε ^ (2 - β) / C_k) := by
  intro γ C₁ C_k
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 hτ₁1
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hγ_pos : 0 < γ := ianSgdStepSize_pos hL₀ hL₁ hτ₁1 hτ₂ hT_pos
  have hC₁_pos : 0 < C₁ := div_pos (by linarith) h1τ
  have hC_k_pos : 0 < C_k := mul_pos (mul_pos (mul_pos (by norm_num) hL₁)
    (Real.rpow_pos_of_pos (by positivity) β)) hτ_pos
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
  refine le_min ?_ ?_
  · have hT1 : 256 * Λ ^ 2 / ε ^ 4 ≤ (T : ℝ) := by
      have h1 := (mul_le_mul_of_nonneg_left (le_max_left _ _) hΛ.le).trans hT
      have hsq : Λ * (256 * Λ / ε ^ 4) = 256 * Λ ^ 2 / ε ^ 4 := by ring
      linarith
    have hT3 : Λ * ((2 * τ₁ ^ 2 + 1) *
        (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) / ε ^ 2) ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) hΛ.le).trans hT
    have hinv_le := inv_ianSgdStepSize_le L₀ L₁ τ₁ τ₂ β T hL₀ hL₁ hτ₁1 hτ₂ hT_pos
    have hpos_p : 0 ≤ (2 * τ₂ / (1 - τ₁)) ^ β := Real.rpow_nonneg (by positivity) β
    have hcoeff_nn : 0 ≤ 8 * Λ / ε ^ 2 := by positivity
    have h8_le : 8 * Λ / ε ^ 2 * (1 / γ) ≤ (T : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hinv_le hcoeff_nn).trans ?_
      rw [mul_max_of_nonneg _ _ hcoeff_nn, mul_max_of_nonneg _ _ hcoeff_nn,
        mul_max_of_nonneg _ _ hcoeff_nn]
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · have hL : 32 * L₀ ≤ 64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β := by
          nlinarith [mul_nonneg hL₁.le hpos_p]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL (mul_nonneg hΛ.le hτ_pos.le))
          (inv_nonneg.2 (sq_nonneg ε))
        have hl : 8 * Λ / ε ^ 2 * (4 * L₀ * (2 * τ₁ ^ 2 + 1)) =
            Λ * (2 * τ₁ ^ 2 + 1) * (32 * L₀) * (ε ^ 2)⁻¹ := by ring
        have hr : Λ * ((2 * τ₁ ^ 2 + 1) *
            (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) / ε ^ 2) =
            Λ * (2 * τ₁ ^ 2 + 1) *
              (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) * (ε ^ 2)⁻¹ := by ring
        linarith
      · have hL : 32 * L₁ ≤ 64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β := by
          nlinarith [mul_nonneg hL₁.le hpos_p]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL (mul_nonneg hΛ.le hτ_pos.le))
          (inv_nonneg.2 (sq_nonneg ε))
        have hl : 8 * Λ / ε ^ 2 * (4 * L₁ * (2 * τ₁ ^ 2 + 1)) =
            Λ * (2 * τ₁ ^ 2 + 1) * (32 * L₁) * (ε ^ 2)⁻¹ := by ring
        have hr : Λ * ((2 * τ₁ ^ 2 + 1) *
            (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) / ε ^ 2) =
            Λ * (2 * τ₁ ^ 2 + 1) *
              (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) * (ε ^ 2)⁻¹ := by ring
        linarith
      · have hsq : (8 * Λ / ε ^ 2) ^ 2 ≤ (T : ℝ) := by
          have h1 : (8 * Λ / ε ^ 2) ^ 2 = 64 * Λ ^ 2 / ε ^ 4 := by ring
          have h2 : 256 * Λ ^ 2 / ε ^ 4 = 64 * Λ ^ 2 / ε ^ 4 + 192 * Λ ^ 2 / ε ^ 4 := by ring
          have hgap : 0 ≤ 192 * Λ ^ 2 / ε ^ 4 := by positivity
          linarith
        have hrt : 8 * Λ / ε ^ 2 ≤ Real.sqrt (T : ℝ) := by
          rw [← Real.sqrt_sq hcoeff_nn]
          exact Real.sqrt_le_sqrt hsq
        calc 8 * Λ / ε ^ 2 * Real.sqrt (T : ℝ)
            ≤ Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) :=
              mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
          _ = (T : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg T)
      · have hL : 64 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β ≤
            64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β := by
          nlinarith [mul_nonneg hL₁.le hpos_p]
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL (mul_nonneg hΛ.le hτ_pos.le))
          (inv_nonneg.2 (sq_nonneg ε))
        have hl : 8 * Λ / ε ^ 2 * (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β) =
            Λ * (2 * τ₁ ^ 2 + 1) * (64 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) * (ε ^ 2)⁻¹ := by ring
        have hr : Λ * ((2 * τ₁ ^ 2 + 1) *
            (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) / ε ^ 2) =
            Λ * (2 * τ₁ ^ 2 + 1) *
              (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) * (ε ^ 2)⁻¹ := by ring
        linarith
    have hmul := mul_le_mul_of_nonneg_right h8_le (by positivity : 0 ≤ (γ / 4) * ε ^ 2)
    have hlhs : 8 * Λ / ε ^ 2 * (1 / γ) * ((γ / 4) * ε ^ 2) = 2 * Λ := by
      field_simp [hγ_pos.ne', hε.ne']; ring
    linarith
  · have hT2 : Λ * (64 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β /
        ((1 - τ₁) ^ β * ε ^ (2 - β))) ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hΛ.le).trans hT
    have h2C₁ : (2 * C₁) ^ β = (2 + 2 * τ₁) ^ β / (1 - τ₁) ^ β := by
      have : 2 * C₁ = (2 + 2 * τ₁) / (1 - τ₁) := by simp only [C₁]; ring
      rw [this, Real.div_rpow (by linarith) h1τ.le]
    have hne1 : (1 - τ₁) ^ β ≠ 0 := (Real.rpow_pos_of_pos h1τ β).ne'
    have hne2 : ε ^ (2 - β) ≠ 0 := (Real.rpow_pos_of_pos hε (2 - β)).ne'
    have hC_k_eq : 2 * Λ * C_k / ε ^ (2 - β) =
        Λ * (32 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β /
          ((1 - τ₁) ^ β * ε ^ (2 - β))) := by
      simp only [C_k, h2C₁]
      field_simp [hne1, hne2]; ring
    have hterm_nn : 0 ≤ Λ * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β /
        ((1 - τ₁) ^ β * ε ^ (2 - β)) := by
      have h2β_nn : 0 ≤ (2 + 2 * τ₁) ^ β := Real.rpow_nonneg (by linarith) β
      have h1τ_nn : 0 ≤ (1 - τ₁) ^ β := Real.rpow_nonneg h1τ.le β
      have hε_nn : 0 ≤ ε ^ (2 - β) := Real.rpow_nonneg hε.le (2 - β)
      positivity
    have hle_T : 2 * Λ * C_k / ε ^ (2 - β) ≤ (T : ℝ) := by
      rw [hC_k_eq]
      have h1 : Λ * (32 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β /
          ((1 - τ₁) ^ β * ε ^ (2 - β))) =
          32 * (Λ * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β /
            ((1 - τ₁) ^ β * ε ^ (2 - β))) := by ring
      have h2 : Λ * (64 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β /
          ((1 - τ₁) ^ β * ε ^ (2 - β))) =
          64 * (Λ * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β /
            ((1 - τ₁) ^ β * ε ^ (2 - β))) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hle_T
      (div_nonneg (Real.rpow_nonneg hε.le (2 - β)) hC_k_pos.le)
    have hlhs : 2 * Λ * C_k / ε ^ (2 - β) * (ε ^ (2 - β) / C_k) = 2 * Λ := by
      field_simp [hC_k_pos.ne', hne2]
    linarith

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma ianSgd_T_pos_of_bound {L₀ L₁ α β τ₁ τ₂ ε : ℝ} {F : E → ℝ} {T : ℕ}
    (hF : IsAsymGenSmooth L₀ L₁ α F) (hε : 0 < ε) (w₀ : E)
    (hT :
      let Λ := F w₀ - (⨅ w, F w) + (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2
      Λ * max (256 * Λ / ε ^ 4)
        (max (64 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β / ((1 - τ₁) ^ β * ε ^ (2 - β)))
          ((2 * τ₁ ^ 2 + 1) *
            (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) / ε ^ 2)) ≤ (T : ℝ)) :
    0 < F w₀ - (⨅ w, F w) + (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 ∧ 0 < T := by
  set Λ : ℝ := F w₀ - (⨅ w, F w) + (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2
  have hΛ_pos : 0 < Λ := by
    have hgap : 0 ≤ F w₀ - ⨅ w, F w := hF.sub_iInf_nonneg w₀
    have h2 : 0 < (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 :=
      mul_pos (mul_pos (by norm_num) (add_pos hF.L₀_pos hF.L₁_pos)) (by positivity)
    change 0 < (F w₀ - ⨅ w, F w) + (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2
    linarith
  have hT_pos : 0 < T := by
    have h1 : 0 < Λ * (256 * Λ / ε ^ 4) := by positivity
    have h2 : Λ * (256 * Λ / ε ^ 4) ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hΛ_pos.le).trans hT
    exact_mod_cast (h1.trans_le h2)
  exact ⟨hΛ_pos, hT_pos⟩

private lemma ianSgd_progress_step_integrable {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α β τ₁ τ₂ γ Γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hγ_pos : 0 < γ)
    (hγτ₂ : γ ≤ 1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β))
    (hhβ_max : ∀ v : E,
      (ianSgdNorm (1 / (1 - τ₁)) Γ (τ₂ / (1 - τ₁)) v) ^ β =
        max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * ((1 / (1 - τ₁)) * ‖v‖ + τ₂ / (1 - τ₁)) ^ β))
    (w₀ : E) {ξ ξ' : ℕ → Ω → Ξ} (hξ_meas : ∀ t, Measurable (ξ t))
    (hξ'_meas : ∀ t, Measurable (ξ' t)) (hξ'_map : ∀ t, μ.map (ξ' t) = P) (t : ℕ)
    (hind_wx't :
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      IndepFun (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t) (ξ' t) μ)
    (hwt_bdd :
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μ, ‖ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω‖ ≤ R)
    (hstep_desc_t :
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      let w := ianSgdIterate g γ β A Γ δ w₀ ξ ξ'
      let ht := fun ω ↦ ianSgdNorm A Γ δ (g (ξ' t ω) (w t ω))
      Integrable (fun ω ↦ F (w t ω)) μ ∧
      Integrable (fun ω ↦ F (w (t + 1) ω)) μ ∧
      Integrable (fun ω ↦ (γ / (4 * (ht ω) ^ β)) * ‖∇ F (w t ω)‖ ^ 2) μ ∧
      ∫ ω, (γ / (4 * (ht ω) ^ β)) * ‖∇ F (w t ω)‖ ^ 2 ∂μ ≤
        ∫ ω, F (w t ω) ∂μ - ∫ ω, F (w (t + 1) ω) ∂μ +
          (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2) :
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let w := ianSgdIterate g γ β A Γ δ w₀ ξ ξ'
    let C₁ := (1 + τ₁) / (1 - τ₁)
    let C_k := 16 * L₁ * (2 * C₁) ^ β * (2 * τ₁ ^ 2 + 1)
    let φ : Ω → ℝ := fun ω ↦ min ((γ / 4) * ‖∇ F (w t ω)‖ ^ 2) (‖∇ F (w t ω)‖ ^ (2 - β) / C_k)
    Integrable (fun ω ↦ F (w t ω)) μ ∧
    Integrable (fun ω ↦ F (w (t + 1) ω)) μ ∧
    Integrable φ μ ∧
    ∫ ω, φ ω ∂μ ≤ ∫ ω, F (w t ω) ∂μ - ∫ ω, F (w (t + 1) ω) ∂μ +
      (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 := by
  intro A δ w C₁ C_k φ
  have hβ0 : 0 ≤ β := hF.alpha_nonneg.trans hαβ
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 herr.2.1
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hC₁_pos : 0 < C₁ := div_pos (by linarith [herr.1]) h1τ
  have hC_k_pos : 0 < C_k := by
    have : 0 < (2 * C₁) ^ β := Real.rpow_pos_of_pos (by positivity) β
    exact mul_pos (mul_pos (mul_pos (by norm_num) hF.L₁_pos) this) hτ_pos
  have hwt_meas : Measurable (w t) :=
    measurable_ianSgdIterate hg_meas γ β A Γ δ w₀ hξ_meas hξ'_meas t
  obtain ⟨hIntFt, hIntFt1, hIntLhs, hdesc⟩ := hstep_desc_t
  have hφ_meas : Measurable φ := by
    have hgn : Measurable (fun ω ↦ ‖∇ F (w t ω)‖) :=
      (hF.continuous_gradient.measurable.comp hwt_meas).norm
    exact (measurable_const.mul (hgn.pow_const 2)).min ((hgn.pow_const (2 - β)).div_const C_k)
  have hφ_int : Integrable φ μ := by
    obtain ⟨R, _, hR⟩ := hwt_bdd
    set K0 : ℝ := L₀ + L₁ * ‖∇ F 0‖ ^ α
    have hK0 : 0 ≤ K0 := add_nonneg hF.L₀_pos.le
      (mul_nonneg hF.L₁_pos.le (Real.rpow_nonneg (norm_nonneg _) _))
    set G0 : ℝ := ‖∇ F 0‖ + K0 * R
    refine Integrable.of_bound hφ_meas.aestronglyMeasurable ((γ / 4) * G0 ^ 2) ?_
    filter_upwards [hR] with ω hωR
    have hgrad_le : ‖∇ F (w t ω)‖ ≤ G0 := by
      have h1 := hF.norm_gradient_le_add_mul 0 (w t ω)
      rw [sub_zero] at h1
      linarith [mul_le_mul_of_nonneg_left hωR hK0]
    have hφ_nn : 0 ≤ φ ω := le_min (by positivity)
      (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hC_k_pos.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hφ_nn]
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hgrad_le 2) (by positivity))
  have hae_x' : ∀ᵐ ω ∂μ, ‖g (ξ' t ω) (w t ω) - ∇ F (w t ω)‖ ≤ τ₁ * ‖∇ F (w t ω)‖ + τ₂ :=
    ae_of_indepFun_forall_ae hwt_meas (hξ'_meas t) hind_wx't (hξ'_map t)
      (measurableSet_affineGradError hF.continuous_gradient hg_meas τ₁ τ₂) herr.2.2.2
  have hφ_le : ∀ᵐ ω ∂μ, φ ω ≤
      (γ / (4 * (ianSgdNorm A Γ δ (g (ξ' t ω) (w t ω))) ^ β)) * ‖∇ F (w t ω)‖ ^ 2 := by
    filter_upwards [hae_x'] with ω hωx'
    have hg'_le := (norm_bounds_of_affine_error herr.2.1 hωx').2
    have hlow := ianSgd_progress_lower_bound hF.L₁_pos hβ0 hβ1 herr.1 herr.2.1 herr.2.2.1
      hγ_pos hγτ₂ (norm_nonneg _) (norm_nonneg _) hg'_le
    have hhβ_eq := hhβ_max (g (ξ' t ω) (w t ω))
    have hdiv4 := div_le_div_of_nonneg_right hlow (by norm_num : (0 : ℝ) ≤ 4)
    have hlhs : min (γ * ‖∇ F (w t ω)‖ ^ 2)
        (‖∇ F (w t ω)‖ ^ (2 - β) / (4 * (2 * C₁) ^ β * L₁ * (2 * τ₁ ^ 2 + 1))) / 4 = φ ω := by
      rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 4)]
      simp only [φ, C_k]
      congr 1
      · ring
      · rw [div_div]
        congr 1
        ring
    have hrhs : γ * ‖∇ F (w t ω)‖ ^ 2 /
        max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) * (A * ‖g (ξ' t ω) (w t ω)‖ + δ) ^ β) / 4 =
        (γ / (4 * (ianSgdNorm A Γ δ (g (ξ' t ω) (w t ω))) ^ β)) * ‖∇ F (w t ω)‖ ^ 2 := by
      rw [← hhβ_eq]; ring
    linarith
  have hmono : ∫ ω, φ ω ∂μ ≤
      ∫ ω, (γ / (4 * (ianSgdNorm A Γ δ (g (ξ' t ω) (w t ω))) ^ β)) * ‖∇ F (w t ω)‖ ^ 2 ∂μ :=
    integral_mono_ae hφ_int hIntLhs hφ_le
  exact ⟨hIntFt, hIntFt1, hφ_int, hmono.trans hdesc⟩

private lemma ianSgd_convergence_core {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α β τ₁ τ₂ ε Γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (w₀ : E) {T : ℕ}
    {ξ ξ' : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ_map : ∀ t, μ.map (ξ t) = P) (hξ'_map : ∀ t, μ.map (ξ' t) = P)
    (hind_pair : ∀ t < T,
      let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      IndepFun (fun ω ↦ (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω, ξ' t ω)) (ξ t) μ)
    (hind_wx' : ∀ t < T,
      let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      IndepFun (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t) (ξ' t) μ)
    (hT :
      let Λ := F w₀ - (⨅ w, F w) + (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2
      Λ * max (256 * Λ / ε ^ 4)
        (max (64 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β / ((1 - τ₁) ^ β * ε ^ (2 - β)))
          ((2 * τ₁ ^ 2 + 1) *
            (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) / ε ^ 2)) ≤ (T : ℝ))
    (hhβ_max : ∀ v : E,
      let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
      (ianSgdNorm (1 / (1 - τ₁)) Γ (τ₂ / (1 - τ₁)) v) ^ β =
        max 1 (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) *
          ((1 / (1 - τ₁)) * ‖v‖ + τ₂ / (1 - τ₁)) ^ β))
    (hstep_desc : ∀ t < T,
      let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      let w := ianSgdIterate g γ β A Γ δ w₀ ξ ξ'
      let ht := fun ω ↦ ianSgdNorm A Γ δ (g (ξ' t ω) (w t ω))
      (∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μ, ‖w t ω‖ ≤ R) →
      Integrable (fun ω ↦ F (w t ω)) μ ∧
      Integrable (fun ω ↦ F (w (t + 1) ω)) μ ∧
      Integrable (fun ω ↦ (γ / (4 * (ht ω) ^ β)) * ‖∇ F (w t ω)‖ ^ 2) μ ∧
      ∫ ω, (γ / (4 * (ht ω) ^ β)) * ‖∇ F (w t ω)‖ ^ 2 ∂μ ≤
        ∫ ω, F (w t ω) ∂μ - ∫ ω, F (w (t + 1) ω) ∂μ +
          (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2) :
    let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    (1 / 2 : ℝ) ≤ μ.real {ω | ∃ t < T, ‖∇ F (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω)‖ ≤ ε} := by
  intro γ A δ
  set Λ : ℝ := F w₀ - (⨅ w, F w) + (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2
  have hβ0 : 0 ≤ β := hF.alpha_nonneg.trans hαβ
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 herr.2.1
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  obtain ⟨hΛ_pos, hT_pos⟩ := ianSgd_T_pos_of_bound hF hε w₀ hT
  change 0 < Λ at hΛ_pos
  have hγ_pos : 0 < γ := ianSgdStepSize_pos hF.L₀_pos hF.L₁_pos herr.2.1 herr.2.2.1 hT_pos
  have hγT : γ ≤ 1 / Real.sqrt (T : ℝ) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγτ₂ : γ ≤ 1 / (8 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 * τ₂ / (1 - τ₁)) ^ β) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set w : ℕ → Ω → E := ianSgdIterate g γ β A Γ δ w₀ ξ ξ'
  set C₁ : ℝ := (1 + τ₁) / (1 - τ₁)
  set C_k : ℝ := 16 * L₁ * (2 * C₁) ^ β * (2 * τ₁ ^ 2 + 1)
  have hC₁_pos : 0 < C₁ := div_pos (by linarith [herr.1]) h1τ
  have hC_k_pos : 0 < C_k := by
    have : 0 < (2 * C₁) ^ β := Real.rpow_pos_of_pos (by positivity) β
    exact mul_pos (mul_pos (mul_pos (by norm_num) hF.L₁_pos) this) hτ_pos
  let φ : ℕ → Ω → ℝ := fun t ω ↦
    min ((γ / 4) * ‖∇ F (w t ω)‖ ^ 2) (‖∇ F (w t ω)‖ ^ (2 - β) / C_k)
  have hw_bdd : ∀ t ≤ T, ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ ω ∂μ, ‖w t ω‖ ≤ R :=
    ianSgdIterate_ae_bdd hF herr hg_meas hγ_pos hβ0 w₀ hξ_meas hξ'_meas hξ_map
      (fun t ht ↦ (hind_pair t ht).comp measurable_fst measurable_id)
  have hstep_int : ∀ t < T,
      Integrable (fun ω ↦ F (w t ω)) μ ∧
      Integrable (fun ω ↦ F (w (t + 1) ω)) μ ∧
      Integrable (φ t) μ ∧
      ∫ ω, φ t ω ∂μ ≤ ∫ ω, F (w t ω) ∂μ - ∫ ω, F (w (t + 1) ω) ∂μ +
        (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2 := fun t ht ↦
    ianSgd_progress_step_integrable hF herr hg_meas hαβ hβ1 hγ_pos hγτ₂ hhβ_max w₀
      hξ_meas hξ'_meas hξ'_map t (hind_wx' t ht) (hw_bdd t ht.le)
      (hstep_desc t ht (hw_bdd t ht.le))
  have htele : ∫ ω, (∑ t ∈ Finset.range T, φ t ω) ∂μ ≤ Λ := by
    rw [MeasureTheory.integral_finsetSum _ fun t ht ↦ (hstep_int t (Finset.mem_range.1 ht)).2.2.1]
    have hsum_le : ∑ t ∈ Finset.range T, ∫ ω, φ t ω ∂μ ≤
        ∑ t ∈ Finset.range T, ((∫ ω, F (w t ω) ∂μ - ∫ ω, F (w (t + 1) ω) ∂μ) +
          (1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2) :=
      Finset.sum_le_sum fun t ht ↦ (hstep_int t (Finset.mem_range.1 ht)).2.2.2
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hdiff_sum : ∑ t ∈ Finset.range T, (∫ ω, F (w t ω) ∂μ - ∫ ω, F (w (t + 1) ω) ∂μ) =
        ∫ ω, F (w 0 ω) ∂μ - ∫ ω, F (w T ω) ∂μ := by
      have hneg := Finset.sum_range_sub (fun t ↦ ∫ ω, F (w t ω) ∂μ) T
      have : ∑ t ∈ Finset.range T, (∫ ω, F (w t ω) ∂μ - ∫ ω, F (w (t + 1) ω) ∂μ) =
          -(∑ t ∈ Finset.range T, (∫ ω, F (w (t + 1) ω) ∂μ - ∫ ω, F (w t ω) ∂μ)) := by
        rw [← Finset.sum_neg_distrib]; congr 1; ext t; ring
      rw [this, hneg]; ring
    rw [hdiff_sum] at hsum_le
    have hF0 : ∫ ω, F (w 0 ω) ∂μ = F w₀ := by
      simp [w, ianSgdIterate_zero, integral_const, probReal_univ]
    have hFT_ge : ⨅ x, F x ≤ ∫ ω, F (w T ω) ∂μ := by
      have hIntFT : Integrable (fun ω ↦ F (w T ω)) μ := by
        have hT1 : T - 1 < T := Nat.sub_lt hT_pos Nat.one_pos
        have := (hstep_int (T - 1) hT1).2.1
        rwa [Nat.sub_add_cancel hT_pos] at this
      have hle := integral_mono (integrable_const (⨅ x, F x)) hIntFT
        (fun ω ↦ ciInf_le hF.bddBelow (w T ω))
      simpa [integral_const, probReal_univ] using hle
    have hTγ2 : (T : ℝ) * γ ^ 2 ≤ 1 := by
      have hsq : γ ^ 2 ≤ (1 / Real.sqrt (T : ℝ)) ^ 2 := pow_le_pow_left₀ hγ_pos.le hγT 2
      have hsqrt : (1 / Real.sqrt (T : ℝ)) ^ 2 = 1 / (T : ℝ) := by
        rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
      rw [hsqrt] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg T)
      rwa [mul_one_div_cancel (Nat.cast_pos.2 hT_pos).ne'] at hmul
    have hnoise_le : (T : ℝ) * ((1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2) ≤
        (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2 := by
      have hrew : (T : ℝ) * ((1 / 2 : ℝ) * (L₀ + L₁) * γ ^ 2 * (1 + 4 * τ₂ ^ 2) ^ 2) =
          ((T : ℝ) * γ ^ 2) * ((1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2) := by ring
      rw [hrew]
      exact mul_le_of_le_one_left
        (mul_nonneg (mul_nonneg (by norm_num) (add_pos hF.L₀_pos hF.L₁_pos).le) (by positivity))
        hTγ2
    simp only [Λ]
    linarith
  set S_good : Set Ω := {ω | ∃ t < T, ‖∇ F (w t ω)‖ ≤ ε}
  set B_bad : Set Ω := S_goodᶜ
  have hS_meas : MeasurableSet S_good := by
    have heq : S_good = ⋃ t ∈ Finset.range T, {ω | ‖∇ F (w t ω)‖ ≤ ε} := by
      ext ω; simp [S_good]
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun t _ ↦ ?_
    exact measurableSet_le ((hF.continuous_gradient.measurable.comp
      (measurable_ianSgdIterate hg_meas γ β A Γ δ w₀ hξ_meas hξ'_meas t)).norm) measurable_const
  set m_eps : ℝ := min ((γ / 4) * ε ^ 2) (ε ^ (2 - β) / C_k)
  have hm_pos : 0 < m_eps := lt_min (by positivity)
    (div_pos (Real.rpow_pos_of_pos hε _) hC_k_pos)
  have hTm_ge : 2 * Λ ≤ (T : ℝ) * m_eps :=
    threshold_le_T_mul_min hF.L₀_pos hF.L₁_pos herr.1 herr.2.1 herr.2.2.1 hε hΛ_pos hT_pos hT
  have hSum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, φ t ω) μ :=
    MeasureTheory.integrable_finsetSum _ fun t ht ↦ (hstep_int t (Finset.mem_range.1 ht)).2.2.1
  have hSum_nn : ∀ ω, 0 ≤ ∑ t ∈ Finset.range T, φ t ω := fun ω ↦
    Finset.sum_nonneg fun t _ ↦ le_min (by positivity)
      (div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hC_k_pos.le)
  have hInd_le : ∀ ω, B_bad.indicator (fun _ ↦ (T : ℝ) * m_eps) ω ≤
      ∑ t ∈ Finset.range T, φ t ω := by
    intro ω
    by_cases hω : ω ∈ B_bad
    · rw [Set.indicator_of_mem hω]
      have hall : ∀ t ∈ Finset.range T, ε < ‖∇ F (w t ω)‖ := by
        intro t ht
        by_contra hle
        push Not at hle
        exact hω ⟨t, Finset.mem_range.1 ht, hle⟩
      have hterm : ∀ t ∈ Finset.range T, m_eps ≤ φ t ω := fun t ht ↦ by
        have hgt := hall t ht
        refine min_le_min ?_ ?_
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hgt.le 2) (by positivity)
        · exact div_le_div_of_nonneg_right
            (Real.rpow_le_rpow hε.le hgt.le (by linarith)) hC_k_pos.le
      calc (T : ℝ) * m_eps = ∑ _ ∈ Finset.range T, m_eps := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ t ∈ Finset.range T, φ t ω := Finset.sum_le_sum hterm
    · rw [Set.indicator_of_notMem hω]
      exact hSum_nn ω
  have hmarkov : ((T : ℝ) * m_eps) * μ.real B_bad ≤ Λ := by
    have hInt_ind : Integrable (B_bad.indicator (fun _ ↦ (T : ℝ) * m_eps)) μ :=
      (integrable_const _).indicator hS_meas.compl
    have hint := integral_mono hInt_ind hSum_int hInd_le
    rw [integral_indicator_const _ hS_meas.compl, smul_eq_mul, mul_comm] at hint
    exact hint.trans htele
  have hbad_le : μ.real B_bad ≤ 1 / 2 := by
    have h1 : (2 * Λ) * μ.real B_bad ≤ Λ :=
      (mul_le_mul_of_nonneg_right hTm_ge measureReal_nonneg).trans hmarkov
    nlinarith
  have hcompl : μ.real B_bad = 1 - μ.real S_good := probReal_compl_eq_one_sub hS_meas
  linarith

/-- Convergence of IAN-SGD for `0 < β ≤ 1` (`α ≤ β`): under asymmetric `(L₀, L₁, α)`-generalized
smoothness, unbiasedness, affine stochastic gradient error, and independent sampling streams
`ξ, ξ'` with marginal `P`, using `γ = ianSgdStepSize L₀ L₁ τ₁ τ₂ β T`, `A = 1 / (1 - τ₁)`,
`δ = τ₂ / (1 - τ₁)`, `Γ = (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)`, and
`Λ = F w₀ - F* + (1 / 2) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2`, any `T : ℕ` satisfying the
complexity lower bound achieves `μ.real {ω | ∃ t < T, ‖∇ F (w_t ω)‖ ≤ ε} ≥ 1 / 2`. -/
theorem ianSgd_convergence {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ α β τ₁ τ₂ ε : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ α F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hβ_pos : 0 < β) (hαβ : α ≤ β) (hβ1 : β ≤ 1) (hε : 0 < ε) (w₀ : E) {T : ℕ}
    {ξ ξ' : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ_map : ∀ t, μ.map (ξ t) = P) (hξ'_map : ∀ t, μ.map (ξ' t) = P)
    (hind_pair : ∀ t < T,
      let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      let Γ := (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)
      IndepFun (fun ω ↦ (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω, ξ' t ω)) (ξ t) μ)
    (hind_wx' : ∀ t < T,
      let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      let Γ := (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)
      IndepFun (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t) (ξ' t) μ)
    (hT :
      let Λ := F w₀ - (⨅ w, F w) + (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2
      Λ * max (256 * Λ / ε ^ 4)
        (max (64 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ β / ((1 - τ₁) ^ β * ε ^ (2 - β)))
          ((2 * τ₁ ^ 2 + 1) *
            (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ β) / ε ^ 2)) ≤ (T : ℝ)) :
    let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ β T
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    let Γ := (4 * L₁ * γ * (2 * τ₁ ^ 2 + 1)) ^ (1 / β)
    (1 / 2 : ℝ) ≤ μ.real {ω | ∃ t < T, ‖∇ F (ianSgdIterate g γ β A Γ δ w₀ ξ ξ' t ω)‖ ≤ ε} := by
  intro γ A δ Γ
  have h1τ : 0 < 1 - τ₁ := sub_pos.2 herr.2.1
  have hT_pos : 0 < T := (ianSgd_T_pos_of_bound hF hε w₀ hT).2
  have hγ_pos : 0 < γ := ianSgdStepSize_pos hF.L₀_pos hF.L₁_pos herr.2.1 herr.2.2.1 hT_pos
  have hγL₀ : γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)) := min_le_left _ _
  have hγL₁ : γ ≤ 1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  exact ianSgd_convergence_core (Γ := Γ) hF herr hg_meas hαβ hβ1 hε w₀
    hξ_meas hξ'_meas hξ_map hξ'_map hind_pair hind_wx' hT
    (fun v ↦ ianSgdNorm_rpow_eq_max hF.L₁_pos hγ_pos hβ_pos (div_nonneg zero_le_one h1τ.le)
      (div_nonneg herr.2.2.1.le h1τ.le) v)
    (fun t ht hbdd ↦ ianSgd_one_step_expected_descent hF hunb herr hg_meas hβ_pos hαβ hβ1 hγ_pos
      hγL₀ hγL₁ (measurable_ianSgdIterate hg_meas γ β A Γ δ w₀ hξ_meas hξ'_meas t)
      (hξ_meas t) (hξ'_meas t) (hξ_map t) (hξ'_map t) (hind_pair t ht) (hind_wx' t ht) hbdd)

/-- Convergence of IAN-SGD in the unnormalized `α = β = 0` regime (for arbitrary scaling `Γ : ℝ`,
since `h ^ 0 = 1`), avoiding division by `β = 0`. -/
theorem ianSgd_convergence_zero_beta {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure Ξ} [IsProbabilityMeasure P]
    {L₀ L₁ τ₁ τ₂ ε Γ : ℝ} {F : E → ℝ} {g : Ξ → E → E}
    (hF : IsAsymGenSmooth L₀ L₁ 0 F)
    (hunb : IsUnbiasedStochasticGrad P F g)
    (herr : HasAffineGradError P τ₁ τ₂ F g)
    (hg_meas : Measurable (Function.uncurry g))
    (hε : 0 < ε) (w₀ : E) {T : ℕ}
    {ξ ξ' : ℕ → Ω → Ξ}
    (hξ_meas : ∀ t, Measurable (ξ t)) (hξ'_meas : ∀ t, Measurable (ξ' t))
    (hξ_map : ∀ t, μ.map (ξ t) = P) (hξ'_map : ∀ t, μ.map (ξ' t) = P)
    (hind_pair : ∀ t < T,
      let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ 0 T
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      IndepFun (fun ω ↦ (ianSgdIterate g γ 0 A Γ δ w₀ ξ ξ' t ω, ξ' t ω)) (ξ t) μ)
    (hind_wx' : ∀ t < T,
      let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ 0 T
      let A := 1 / (1 - τ₁)
      let δ := τ₂ / (1 - τ₁)
      IndepFun (ianSgdIterate g γ 0 A Γ δ w₀ ξ ξ' t) (ξ' t) μ)
    (hT :
      let Λ := F w₀ - (⨅ w, F w) + (1 / 2 : ℝ) * (L₀ + L₁) * (1 + 4 * τ₂ ^ 2) ^ 2
      Λ * max (256 * Λ / ε ^ 4)
        (max (64 * L₁ * (2 * τ₁ ^ 2 + 1) * (2 + 2 * τ₁) ^ (0 : ℝ) /
            ((1 - τ₁) ^ (0 : ℝ) * ε ^ ((2 : ℝ) - 0)))
          ((2 * τ₁ ^ 2 + 1) *
            (64 * (L₀ + L₁) + 128 * L₁ * (2 * τ₂ / (1 - τ₁)) ^ (0 : ℝ)) / ε ^ 2)) ≤ (T : ℝ)) :
    let γ := ianSgdStepSize L₀ L₁ τ₁ τ₂ 0 T
    let A := 1 / (1 - τ₁)
    let δ := τ₂ / (1 - τ₁)
    (1 / 2 : ℝ) ≤ μ.real {ω | ∃ t < T, ‖∇ F (ianSgdIterate g γ 0 A Γ δ w₀ ξ ξ' t ω)‖ ≤ ε} := by
  intro γ A δ
  have hT_pos : 0 < T := (ianSgd_T_pos_of_bound hF hε w₀ hT).2
  have hγ_pos : 0 < γ := ianSgdStepSize_pos hF.L₀_pos hF.L₁_pos herr.2.1 herr.2.2.1 hT_pos
  have hγL₀ : γ ≤ 1 / (4 * L₀ * (2 * τ₁ ^ 2 + 1)) := min_le_left _ _
  have hγL₁ : γ ≤ 1 / (4 * L₁ * (2 * τ₁ ^ 2 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hτ_pos : 0 < 2 * τ₁ ^ 2 + 1 := by positivity
  have hγL₁' : 4 * L₁ * γ * (2 * τ₁ ^ 2 + 1) ≤ 1 := by
    have := (le_div_iff₀ (mul_pos (mul_pos (by norm_num) hF.L₁_pos) hτ_pos)).1 hγL₁
    linarith
  exact ianSgd_convergence_core (Γ := Γ) hF herr hg_meas le_rfl zero_le_one hε w₀
    hξ_meas hξ'_meas hξ_map hξ'_map hind_pair hind_wx' hT
    (fun v ↦ ianSgdNorm_rpow_zero_eq_max hγL₁' v)
    (fun t ht hbdd ↦ ianSgd_one_step_expected_descent_zero_beta (Γ := Γ) hF hunb herr hg_meas
      hγ_pos hγL₀ hγL₁ (measurable_ianSgdIterate hg_meas γ 0 A Γ δ w₀ hξ_meas hξ'_meas t)
      (hξ_meas t) (hξ'_meas t) (hξ_map t) (hξ'_map t) (hind_pair t ht) (hind_wx' t ht) hbdd)

end Theorem2

end Optimization
