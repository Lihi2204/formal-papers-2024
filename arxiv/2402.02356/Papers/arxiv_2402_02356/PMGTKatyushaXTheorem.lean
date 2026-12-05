/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.KatyushaXConvergence
public import Papers.arxiv_2402_02356.KatyushaXParameters

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PMGT-KatyushaX Convergence Theorem and Complexity Bounds (`arXiv:2402.02356v1`)

Proves the main strongly convex convergence theorems (`theorem_strong_convex_of_params`,
`theorem_strong_convex`, `theorem_strong_convex_zero_psi`) and the SFO / communication
complexity bounds (`remark_strong_convex_complexity`, `corollary_strong_complexity`,
`pmgt_katyushaX_complexity`).

## Main declarations

* `theorem_strong_convex_of_params`, `theorem_strong_convex`: repaired strongly convex linear
  convergence bounds valid for arbitrary convex continuous `σψ`-strongly convex `ψ`.
* `theorem_strong_convex_zero_psi`: literal smooth-`ψ = 0` specialization recovering the
  coefficients `3`, `128 L / σ`, and `1750 L / (σ τ⁴)` of `main.tex:634-648`.
* `remark_strong_convex_complexity`, `corollary_strong_complexity`, `pmgt_katyushaX_complexity`:
  explicit SFO and communication round complexities (`main.tex:650-678`).

## Source correspondence

* `main.tex:634-649`, `appendix.tex:855-1141`:
  `theorem_strong_convex_of_params`, `theorem_strong_convex`, `theorem_strong_convex_zero_psi`.
* `main.tex:650-663` (Remark): `remark_strong_convex_complexity`.
* `main.tex:668-678`: `corollary_strong_complexity`.

## Formalization Notes

* `main.tex:642, 647` (`appendix.tex:1112, 1136`): the literal `128 L / σ` and `1750 L / (σ τ⁴)`
  iterate bounds use `F(ȳ^0) - F(x*) ≤ (L / 2) ‖ȳ^0 - x*‖²`, which fails when `ψ` is
  nonsmooth or has `σψ ≫ L`. `theorem_strong_convex` proves the general repaired bounds with
  `‖x0 - x*‖² + (C / σ) (F(x0) - F(x*))`, while `theorem_strong_convex_zero_psi` recovers the
  exact source constants when `ψ = 0`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section StronglyConvexConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma lyapunov_extract_subopt_and_q {σ τ rInv Δ₀ ρ m b J : ℝ} {k K : ℕ}
    (hσ : 0 < σ) (hτ : 0 < τ) (hrInv : 0 < rInv) (hΔ₀ : 0 ≤ Δ₀) (hkK : k ≤ K)
    (hKρ : 96 * (K : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 1) (hm : 0 ≤ ρ ^ 2 * m * b * J)
    {EΔ EQ : ℝ} (hEΔ : 0 ≤ EΔ) (hEQ : 0 ≤ EQ)
    (hΨ : (2 / σ) * EΔ + ((1 + τ / 2) / 2) * EQ ≤
      (13 / 4 + 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ) * rInv ^ k * (Δ₀ / σ)) :
    EΔ ≤ 2 * rInv ^ k * Δ₀ ∧ EQ ≤ (8 / σ) * rInv ^ k * Δ₀ := by
  have hk_le_K : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hk_bnd : 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 2 / 3 := by
    have h96 : 0 ≤ 96 * ρ ^ 2 * m * b * J / σ := by
      rw [show 96 * ρ ^ 2 * m * b * J = 96 * (ρ ^ 2 * m * b * J) by ring]
      exact div_nonneg (mul_nonneg (by norm_num) hm) hσ.le
    have h1 := mul_le_mul_of_nonneg_right hk_le_K h96
    have h2 : 96 * (k : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 1 := by
      linarith only [h1, hKρ,
        show 96 * (k : ℝ) * ρ ^ 2 * m * b * J / σ = (k : ℝ) * (96 * ρ ^ 2 * m * b * J / σ) by ring,
        show 96 * (K : ℝ) * ρ ^ 2 * m * b * J / σ = (K : ℝ) * (96 * ρ ^ 2 * m * b * J / σ) by ring]
    linarith only [h2,
      show 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ =
        (2 / 3 : ℝ) * (96 * (k : ℝ) * ρ ^ 2 * m * b * J / σ) by ring]
  have hΨ4 : (2 / σ) * EΔ + ((1 + τ / 2) / 2) * EQ ≤ (4 / σ) * rInv ^ k * Δ₀ := by
    have h4 : 13 / 4 + 64 * (k : ℝ) * ρ ^ 2 * m * b * J / σ ≤ 4 := by linarith only [hk_bnd]
    have hfac := mul_le_mul_of_nonneg_right h4
      (mul_nonneg (pow_nonneg hrInv.le k) (div_nonneg hΔ₀ hσ.le))
    linarith only [hΨ, hfac, show 4 * (rInv ^ k * (Δ₀ / σ)) = (4 / σ) * rInv ^ k * Δ₀ by ring]
  refine ⟨?_, ?_⟩
  · have hq : 0 ≤ ((1 + τ / 2) / 2) * EQ := mul_nonneg (by positivity) hEQ
    have hEΔ_le : (2 / σ) * EΔ ≤ (4 / σ) * rInv ^ k * Δ₀ := by linarith only [hΨ4, hq]
    have hm2 := mul_le_mul_of_nonneg_left hEΔ_le (by positivity : 0 ≤ σ / 2)
    rwa [← mul_assoc, div_mul_div_comm, mul_comm σ 2, div_self (by positivity), one_mul,
      show (σ / 2) * ((4 / σ) * rInv ^ k * Δ₀) = 2 * rInv ^ k * Δ₀ by
        field_simp [hσ.ne']; ring] at hm2
  · have hd : 0 ≤ (2 / σ) * EΔ := mul_nonneg (by positivity) hEΔ
    have h12 : (1 / 2 : ℝ) * EQ ≤ ((1 + τ / 2) / 2) * EQ :=
      mul_le_mul_of_nonneg_right (by linarith only [hτ]) hEQ
    linarith only [hΨ4, hd, h12,
      show (8 / σ) * rInv ^ k * Δ₀ = 2 * ((4 / σ) * rInv ^ k * Δ₀) by ring]

/-- **Parametric Strongly Convex Convergence Theorem (`main.tex:634`, `appendix.tex:855`)**:
for any valid outer hyperparameters `(η, τ, α, M, b, t₀, p, K)`, yields integrability and the
three repaired linear-rate bounds valid for arbitrary convex continuous `σψ`-strongly convex `ψ`. -/
theorem theorem_strong_convex_of_params [CompleteSpace H] (P : ProblemSpec H m n) {η τ α : ℝ}
    (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) (M : ℕ)
    {b t₀ K : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) (hα1 : α = (t₀ : ℝ) * η / (2 * τ))
    (hα2 : α = 2 * τ / totalStrong P) {p : unitInterval} (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (hρ_tau : 64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1)
    (hKρ : 96 * (K : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b * innerJ P b η / totalStrong P ≤ 1)
    (x0 xStar : H) (hxStar : IsMinOn (compObj P) univ xStar) :
    let σ := totalStrong P
    let rInv : ℝ := (1 + τ / 2)⁻¹
    let Δ₀ : ℝ := compObj P x0 - compObj P xStar
    let tr := katyushaXTrace P η hη.le τ α M b t₀ x0
    ∀ k ≤ K,
      katyushaXTraceIntegrable P η τ α hη.le M b t₀ p x0 xStar k ∧
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
            ∂katyushaXMeasure k m b n p ≤
          3 * rInv ^ k * Δ₀ ∧
      ∫ ξ, ‖TauCeti.finiteMean ℝ (tr k ξ).xCurr - xStar‖ ^ 2
            ∂katyushaXMeasure k m b n p ≤
          rInv ^ k * (‖x0 - xStar‖ ^ 2 + (128 / σ) * Δ₀) ∧
      ∫ ξ, ‖TauCeti.finiteMean ℝ (tr k ξ).qCurr - xStar‖ ^ 2
            ∂katyushaXMeasure k m b n p ≤
          rInv ^ k * (‖x0 - xStar‖ ^ 2 + (1750 / (σ * τ ^ 4)) * Δ₀) := by
  intro σ rInv Δ₀ tr k hkK
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.mpr (hxStar (mem_univ _))
  have hrInv_pos : 0 < rInv := by dsimp [rInv]; positivity
  have hint := katyushaXTrace_integrable P hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2 hp_eq hp_bound
    hρ hJρ hρ_tau x0 xStar hxStar k
  have hlyap := katyushaXTrace_lyapunov_zOut_le P hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2 hp_eq
    hp_bound hρ hJρ hρ_tau hKρ x0 xStar hxStar k hkK
  dsimp only at hlyap
  have hΔ_nn : 0 ≤ ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
      ∂katyushaXMeasure k m b n p := integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _))
  have hQ_nn : 0 ≤ ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
      ∂katyushaXMeasure k m b n p := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨hΔ_le2, hQ_le8⟩ := lyapunov_extract_subopt_and_q hσ_pos hτ_pos hrInv_pos hΔ₀_nn hkK
    hKρ (by positivity) hΔ_nn hQ_nn hlyap.1
  refine ⟨hint, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ rInv ^ k * Δ₀ := mul_nonneg (pow_nonneg hrInv_pos.le k) hΔ₀_nn
    linarith only [hΔ_le2, hnn]
  · have h15_128 : (15 / σ) * rInv ^ k * Δ₀ ≤ (128 / σ) * rInv ^ k * Δ₀ := by
      have hnn : 0 ≤ rInv ^ k * Δ₀ / σ := by positivity
      linarith only [hnn, show (15 / σ) * rInv ^ k * Δ₀ = 15 * (rInv ^ k * Δ₀ / σ) by ring,
        show (128 / σ) * rInv ^ k * Δ₀ = 128 * (rInv ^ k * Δ₀ / σ) by ring]
    have hx_nn : 0 ≤ rInv ^ k * ‖x0 - xStar‖ ^ 2 := by positivity
    linarith only [hlyap.2.1, h15_128, hx_nn,
      show rInv ^ k * (‖x0 - xStar‖ ^ 2 + (128 / σ) * Δ₀) =
        rInv ^ k * ‖x0 - xStar‖ ^ 2 + (128 / σ) * rInv ^ k * Δ₀ by ring]
  · have hτ4_le : τ ^ 4 ≤ 1 := pow_le_one₀ hτ_pos.le (hτ_le.trans (by norm_num))
    have h8_1750 : 8 / σ ≤ 1750 / (σ * τ ^ 4) := by
      rw [div_le_div_iff₀ hσ_pos (by positivity)]; nlinarith only [hσ_pos, hτ4_le]
    have hmul := mul_le_mul_of_nonneg_right h8_1750 (mul_nonneg (pow_nonneg hrInv_pos.le k) hΔ₀_nn)
    have hx_nn : 0 ≤ rInv ^ k * ‖x0 - xStar‖ ^ 2 := by positivity
    simp_rw [norm_sub_rev xStar _] at hQ_le8
    linarith only [hQ_le8, hmul, hx_nn,
      show (8 / σ) * (rInv ^ k * Δ₀) = (8 / σ) * rInv ^ k * Δ₀ by ring,
      show (1750 / (σ * τ ^ 4)) * (rInv ^ k * Δ₀) + rInv ^ k * ‖x0 - xStar‖ ^ 2 =
        rInv ^ k * (‖x0 - xStar‖ ^ 2 + (1750 / (σ * τ ^ 4)) * Δ₀) by ring]

/-- **Theorem 1 (`main.tex:634`, `theorem_strong_convex`, unconditional canonical version)**:
for any `b > 0`, `t₀ ≥ 1`, and `K : ℕ`, there exists an explicit logarithmic `FastMix` round
count `M : ℕ` such that Algorithm 1 with canonical parameters enjoys linear convergence at rate
`(1 + τ / 2)⁻¹` for all `k ≤ K`. -/
theorem theorem_strong_convex [CompleteSpace H] (P : ProblemSpec H m n) {b t₀ : ℕ}
    (hb : 0 < b) (ht₀ : 1 ≤ t₀) (K : ℕ) (x0 : H) {xStar : H}
    (hxStar : IsMinOn (compObj P) univ xStar) :
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let α := katyushaXDualStep P b t₀
    let p := epochStopProb t₀ ht₀
    let σ := totalStrong P
    let rInv : ℝ := (1 + τ / 2)⁻¹
    let Δ₀ : ℝ := compObj P x0 - compObj P xStar
    ∃ M : ℕ,
      (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
        Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K)) ∧
      ∀ k ≤ K,
        katyushaXTraceIntegrable P η τ α (katyushaX_params_valid P hb ht₀).1.le
            M b t₀ p x0 xStar k ∧
        ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (katyushaXTrace P η
              (katyushaX_params_valid P hb ht₀).1.le τ α M b t₀ x0 k ξ).yCurr) - compObj P xStar)
              ∂katyushaXMeasure k m b n p ≤
            3 * rInv ^ k * Δ₀ ∧
        ∫ ξ, ‖TauCeti.finiteMean ℝ (katyushaXTrace P η
              (katyushaX_params_valid P hb ht₀).1.le τ α M b t₀ x0 k ξ).xCurr - xStar‖ ^ 2
              ∂katyushaXMeasure k m b n p ≤
            rInv ^ k * (‖x0 - xStar‖ ^ 2 + (128 / σ) * Δ₀) ∧
        ∫ ξ, ‖TauCeti.finiteMean ℝ (katyushaXTrace P η
              (katyushaX_params_valid P hb ht₀).1.le τ α M b t₀ x0 k ξ).qCurr - xStar‖ ^ 2
              ∂katyushaXMeasure k m b n p ≤
            rInv ^ k * (‖x0 - xStar‖ ^ 2 + (1750 / (σ * τ ^ 4)) * Δ₀) := by
  intro η τ α p σ rInv Δ₀
  obtain ⟨hη, hηL, hτ_pos, hτ_le, hα1, hα2, hp_bnd⟩ := katyushaX_params_valid P hb ht₀
  obtain ⟨M, hMT, hM_log⟩ := exists_fastMix_rounds P.hW_gm
    (katyushaXMixingThreshold P η τ b K)
  obtain ⟨hρ, hJρ, hρ_tau, hKρ⟩ := mixing_bounds_of_threshold P hη τ M b K hMT
  exact ⟨M, hM_log, theorem_strong_convex_of_params P hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2
    (coe_epochStopProb t₀ ht₀) hp_bnd hρ hJρ hρ_tau hKρ x0 xStar hxStar⟩

/-- **Literal `ψ = 0` specialization of Theorem 1 (`main.tex:642, 647`)**: when `ψ = 0`,
`compObj P x0 - compObj P xStar ≤ (P.L / 2) * ‖x0 - xStar‖ ^ 2` recovers the exact source
coefficients `3`, `128 L / σ`, and `1750 L / (σ τ⁴)`. -/
theorem theorem_strong_convex_zero_psi [CompleteSpace H] (P : ProblemSpec H m n)
    (hψ : ∀ x : H, P.ψ x = 0) {η τ α : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L))
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 2) (M : ℕ) {b t₀ K : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀)
    (hα1 : α = (t₀ : ℝ) * η / (2 * τ)) (hα2 : α = 2 * τ / totalStrong P) {p : unitInterval}
    (hp_eq : (p : ℝ) = (t₀ : ℝ)⁻¹) (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (hρ_tau : 64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1)
    (hKρ : 96 * (K : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b * innerJ P b η / totalStrong P ≤ 1)
    (x0 xStar : H) (hxStar : IsMinOn (compObj P) univ xStar) :
    let σ := totalStrong P
    let rInv : ℝ := (1 + τ / 2)⁻¹
    let Δ₀ : ℝ := compObj P x0 - compObj P xStar
    let tr := katyushaXTrace P η hη.le τ α M b t₀ x0
    ∀ k ≤ K,
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
            ∂katyushaXMeasure k m b n p ≤
          3 * rInv ^ k * Δ₀ ∧
      ∫ ξ, ‖TauCeti.finiteMean ℝ (tr k ξ).xCurr - xStar‖ ^ 2
            ∂katyushaXMeasure k m b n p ≤
          (128 * P.L / σ) * rInv ^ k * ‖x0 - xStar‖ ^ 2 ∧
      ∫ ξ, ‖TauCeti.finiteMean ℝ (tr k ξ).qCurr - xStar‖ ^ 2
            ∂katyushaXMeasure k m b n p ≤
          (1750 * P.L / (σ * τ ^ 4)) * rInv ^ k * ‖x0 - xStar‖ ^ 2 := by
  intro σ rInv Δ₀ tr k hkK
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
  have hrInv_pos : 0 < rInv := by dsimp [rInv]; positivity
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.mpr (hxStar (mem_univ _))
  have hthm := theorem_strong_convex_of_params P hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2 hp_eq
    hp_bound hρ hJρ hρ_tau hKρ x0 xStar hxStar k hkK
  dsimp only at hthm
  have hlyap := katyushaXTrace_lyapunov_zOut_le P hη hηL hτ_pos hτ_le M hb ht₀ hα1 hα2 hp_eq
    hp_bound hρ hJρ hρ_tau hKρ x0 xStar hxStar k hkK
  dsimp only at hlyap
  have hL_pos : 0 < P.L := P.hL_pos
  have hΔ_L : Δ₀ ≤ (P.L / 2) * ‖x0 - xStar‖ ^ 2 := by
    have hcomp_eq : compObj P =
        fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j x := by
      ext x; rw [compObj_def, hψ x, add_zero, globalSmooth_def]
    have hxStar_f : IsMinOn (fun x ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
        (n : ℝ)⁻¹ * ∑ j : Fin n, P.fComp i j x) univ xStar := by rwa [← hcomp_eq]
    have hsub := P.hf_smooth.sub_le_half_mul_norm_sub_sq_of_isMin hxStar_f x0
    dsimp only [Δ₀]
    rw [hcomp_eq]
    linarith only [hsub]
  have hΔ_nn : 0 ≤ ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (tr k ξ).yCurr) - compObj P xStar)
      ∂katyushaXMeasure k m b n p := integral_nonneg fun _ ↦ sub_nonneg.mpr (hxStar (mem_univ _))
  have hQ_nn : 0 ≤ ∫ ξ, ‖xStar - TauCeti.finiteMean ℝ (tr k ξ).qCurr‖ ^ 2
      ∂katyushaXMeasure k m b n p := integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨_, hQ_le8⟩ := lyapunov_extract_subopt_and_q hσ_pos hτ_pos hrInv_pos hΔ₀_nn hkK
    hKρ (by positivity) hΔ_nn hQ_nn hlyap.1
  refine ⟨hthm.2.1, ?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hΔ_L (by positivity : 0 ≤ (15 / σ) * rInv ^ k)
    have h15 : (15 / σ) * rInv ^ k * ((P.L / 2) * ‖x0 - xStar‖ ^ 2) ≤
        (128 * P.L / σ) * rInv ^ k * ‖x0 - xStar‖ ^ 2 := by
      have hnn : 0 ≤ P.L / σ * rInv ^ k * ‖x0 - xStar‖ ^ 2 := by positivity
      linarith only [hnn,
        show (15 / σ) * rInv ^ k * ((P.L / 2) * ‖x0 - xStar‖ ^ 2) =
          7.5 * (P.L / σ * rInv ^ k * ‖x0 - xStar‖ ^ 2) by ring,
        show (128 * P.L / σ) * rInv ^ k * ‖x0 - xStar‖ ^ 2 =
          128 * (P.L / σ * rInv ^ k * ‖x0 - xStar‖ ^ 2) by ring]
    exact hlyap.2.1.trans (hm.trans h15)
  · have hm := mul_le_mul_of_nonneg_left hΔ_L (by positivity : 0 ≤ (8 / σ) * rInv ^ k)
    have hτ4 : τ ^ 4 ≤ 1 := pow_le_one₀ hτ_pos.le (hτ_le.trans (by norm_num))
    have h4_1750 : 4 * P.L / σ * rInv ^ k * ‖x0 - xStar‖ ^ 2 ≤
        (1750 * P.L / (σ * τ ^ 4)) * rInv ^ k * ‖x0 - xStar‖ ^ 2 := by
      have hcoe : 4 ≤ 1750 / τ ^ 4 := by
        rw [le_div_iff₀ (pow_pos hτ_pos 4)]; linarith only [hτ4]
      have hm2 := mul_le_mul_of_nonneg_right hcoe
        (by positivity : 0 ≤ P.L / σ * rInv ^ k * ‖x0 - xStar‖ ^ 2)
      rw [show 4 * (P.L / σ * rInv ^ k * ‖x0 - xStar‖ ^ 2) =
            4 * P.L / σ * rInv ^ k * ‖x0 - xStar‖ ^ 2 by ring,
          show 1750 / τ ^ 4 * (P.L / σ * rInv ^ k * ‖x0 - xStar‖ ^ 2) =
            (1750 * P.L / (σ * τ ^ 4)) * rInv ^ k * ‖x0 - xStar‖ ^ 2 by
              field_simp [hσ_pos.ne', (pow_pos hτ_pos 4).ne']] at hm2
      exact hm2
    simp_rw [norm_sub_rev xStar _] at hQ_le8
    exact hQ_le8.trans ((hm.trans_eq (by ring)).trans h4_1750)

end StronglyConvexConvergence

section ComplexityBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma pow_inv_one_add_half_le_exp {τ : ℝ} (hτ : 0 < τ) (K : ℕ) :
    ((1 + τ / 2)⁻¹) ^ K ≤ Real.exp (-((K : ℝ) * (1 + 2 / τ)⁻¹)) := by
  have h12 : (1 + τ / 2)⁻¹ = 1 - (1 + 2 / τ)⁻¹ := by
    field_simp [hτ.ne']; ring
  have hexp : (1 + τ / 2)⁻¹ ≤ Real.exp (-(1 + 2 / τ)⁻¹) := by
    rw [h12]; linarith [Real.add_one_le_exp (-(1 + 2 / τ)⁻¹)]
  calc ((1 + τ / 2)⁻¹) ^ K
      ≤ (Real.exp (-(1 + 2 / τ)⁻¹)) ^ K := pow_le_pow_left₀ (by positivity) hexp K
    _ = Real.exp (-((K : ℝ) * (1 + 2 / τ)⁻¹)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Complexity Remark (`main.tex:650-663`)**: for any batch size `b > 0`, `t₀ ≥ 1`, and target
accuracy `ε > 0`, yields `M, K : ℕ` (`1 ≤ K`) achieving `𝔼[F(ȳ^K) - F(x*)] ≤ ε`, with
`K ≤ 1 + (5 + 8 √(L / (t₀ σ)) + 8 √2 (ℓ₁ ℓ₂)^{1/4} / (√σ (t₀ b)^{1/4})) log(max 1 (3 Δ₀ / ε))`
and explicit logarithmic `FastMix` round count `M`. -/
theorem remark_strong_convex_complexity [CompleteSpace H] (P : ProblemSpec H m n) {b t₀ : ℕ}
    (hb : 0 < b) (ht₀ : 1 ≤ t₀) (x0 : H) {xStar : H}
    (hxStar : IsMinOn (compObj P) univ xStar) {ε : ℝ} (hε : 0 < ε) :
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let α := katyushaXDualStep P b t₀
    let p := epochStopProb t₀ ht₀
    let σ := totalStrong P
    let Δ₀ : ℝ := compObj P x0 - compObj P xStar
    ∃ M K : ℕ, 1 ≤ K ∧
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (katyushaXTrace P η
            (katyushaX_params_valid P hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) -
            compObj P xStar) ∂katyushaXMeasure K m b n p ≤ ε ∧
      (K : ℝ) ≤ 1 + (5 + 8 * Real.sqrt (P.L / ((t₀ : ℝ) * σ)) +
          8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
            (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ))) *
          Real.log (max 1 (3 * Δ₀ / ε)) ∧
      (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
          Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K)) := by
  intro η τ α p σ Δ₀
  have hσ_pos : 0 < σ := totalStrong_pos P
  obtain ⟨hη, _, hτ_pos, _, _, _, _⟩ := katyushaX_params_valid P hb ht₀
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.mpr (hxStar (mem_univ _))
  set R : ℝ := max 1 (3 * Δ₀ / ε)
  have hR_ge : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith only [hR_ge]
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge
  set xK : ℝ := (1 + 2 / τ) * Real.log R
  have hxK_nn : 0 ≤ xK := mul_nonneg (by positivity) hlog_nn
  set K : ℕ := max 1 (Nat.ceil xK)
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK_ge_x : xK ≤ (K : ℝ) :=
    (Nat.le_ceil xK).trans (by exact_mod_cast le_max_right 1 (Nat.ceil xK))
  obtain ⟨M, hM_log, hthm⟩ := theorem_strong_convex P hb ht₀ K x0 hxStar
  refine ⟨M, K, hK1, ?_, ?_, hM_log⟩
  · have h3 := (hthm K le_rfl).2.1
    have hlog_le : Real.log R ≤ (K : ℝ) * (1 + 2 / τ)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_right hK_ge_x (by positivity : 0 ≤ (1 + 2 / τ)⁻¹)
      rwa [show xK * (1 + 2 / τ)⁻¹ = Real.log R by
        dsimp [xK]
        rw [mul_assoc, mul_comm (Real.log R), ← mul_assoc, mul_inv_cancel₀ (by positivity),
          one_mul]] at hm
    have hexp : ((1 + τ / 2)⁻¹) ^ K ≤ R⁻¹ := by
      refine (pow_inv_one_add_half_le_exp hτ_pos K).trans ?_
      rw [← Real.exp_log hR_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [hlog_le])
    have h3Δ : 3 * Δ₀ ≤ ε * R :=
      ((div_le_iff₀ hε).mp (le_max_right (1 : ℝ) (3 * Δ₀ / ε))).trans_eq (mul_comm R ε)
    calc ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (katyushaXTrace P η
            (katyushaX_params_valid P hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) - compObj P xStar)
            ∂katyushaXMeasure K m b n p
        ≤ (3 * Δ₀) * ((1 + τ / 2)⁻¹) ^ K := h3.trans_eq (by ring)
      _ ≤ (ε * R) * R⁻¹ := mul_le_mul h3Δ hexp (by positivity) (by positivity)
      _ = ε := by field_simp [hR_pos.ne']
  · have hK_ub : (K : ℝ) ≤ 1 + xK := by
      by_cases hc : Nat.ceil xK = 0
      · have hKeq : K = 1 := by simp [K, hc]
        rw [hKeq, Nat.cast_one]; linarith only [hxK_nn]
      · have hpos : 1 ≤ Nat.ceil xK := Nat.one_le_iff_ne_zero.mpr hc
        have hKeq : K = Nat.ceil xK := max_eq_right hpos
        rw [hKeq]; linarith only [Nat.ceil_lt_add_one hxK_nn]
    have hτ_inv := katyushaXMomentum_inv_le P hb ht₀
    have hcoeff : 1 + 2 / τ ≤ 5 + 8 * Real.sqrt (P.L / ((t₀ : ℝ) * σ)) +
        8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) := by
      dsimp only [τ, σ]
      linarith only [hτ_inv,
        show 2 / katyushaXMomentum P b t₀ = 2 * (katyushaXMomentum P b t₀)⁻¹ by ring,
        show 8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
              (Real.sqrt (totalStrong P) * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) =
            2 * (4 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
              (Real.sqrt (totalStrong P) * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ))) by ring]
    exact hK_ub.trans (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hcoeff hlog_nn))

private lemma corollary_k_sqrt_n_le (P : ProblemSpec H m n) (Δ₀ ε : ℝ) {K : ℕ}
    (hK_bnd : (K : ℝ) ≤ 1 + (5 + 8 * Real.sqrt (P.L /
        ((Nat.ceil ((n : ℝ) / Nat.ceil (Real.sqrt n)) : ℝ) * totalStrong P)) +
        8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt (totalStrong P) *
            ((Nat.ceil ((n : ℝ) / Nat.ceil (Real.sqrt n)) : ℝ) *
              (Nat.ceil (Real.sqrt n) : ℝ)) ^ (1 / 4 : ℝ))) *
          Real.log (max 1 (3 * Δ₀ / ε))) :
    (K : ℝ) ≤ 1 + (5 + 8 * Real.sqrt 2 *
        ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
          (Real.sqrt (totalStrong P) * (n : ℝ) ^ (1 / 4 : ℝ)))) *
        Real.log (max 1 (3 * Δ₀ / ε)) := by
  set b : ℕ := Nat.ceil (Real.sqrt n)
  set t₀ : ℕ := Nat.ceil ((n : ℝ) / b)
  set σ := totalStrong P
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast P.hn
  have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hn_pos)
  have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos hn_pos (Nat.cast_pos.mpr hb))
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hsqn_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn_ge1
  have hb_le_2sqn : (b : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg n); linarith only [h1, hsqn_ge1]
  have ht₀b_ge_n : (n : ℝ) ≤ (t₀ : ℝ) * (b : ℝ) := by
    rw [← div_le_iff₀ hb_pos]; exact Nat.le_ceil _
  have hL_term : Real.sqrt (P.L / ((t₀ : ℝ) * σ)) ≤
      Real.sqrt 2 * (P.L ^ (1 / 2 : ℝ) / (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) := by
    have h1 : (n : ℝ) ≤ (t₀ : ℝ) * (2 * Real.sqrt n) :=
      ht₀b_ge_n.trans (mul_le_mul_of_nonneg_left hb_le_2sqn ht₀_pos.le)
    have hsq : Real.sqrt n / 2 ≤ (t₀ : ℝ) := by
      have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_pos.mpr hn_pos).le
      have h3 : Real.sqrt n = (n : ℝ) / Real.sqrt n := (Real.div_sqrt).symm
      have h4 : (t₀ : ℝ) * (2 * Real.sqrt n) / Real.sqrt n = 2 * (t₀ : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      linarith only [h2, h3, h4]
    have ht₀_b_div : P.L / ((t₀ : ℝ) * σ) ≤ 2 * P.L / (σ * Real.sqrt n) := by
      calc P.L / ((t₀ : ℝ) * σ)
          ≤ P.L / ((Real.sqrt n / 2) * σ) :=
            div_le_div_of_nonneg_left P.hL_pos.le (by positivity)
              (mul_le_mul_of_nonneg_right hsq hσ_pos.le)
        _ = 2 * P.L / (σ * Real.sqrt n) := by ring
    have hL_pos : 0 < P.L := P.hL_pos
    have heq : Real.sqrt (2 * P.L / (σ * Real.sqrt n)) =
        Real.sqrt 2 * (P.L ^ (1 / 2 : ℝ) / (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul hσ_pos.le,
        Real.sqrt_eq_rpow P.L, Real.sqrt_eq_rpow (Real.sqrt n), Real.sqrt_eq_rpow (n : ℝ),
        ← Real.rpow_mul hn_pos.le]
      norm_num; ring
    exact (Real.sqrt_le_sqrt ht₀_b_div).trans_eq heq
  have hℓ_term : (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
        (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) ≤
      (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) / (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ)) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (mul_nonneg P.hℓ₁_nonneg P.hℓ₂_pos.le) _)
      (by positivity) (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hn_pos.le ht₀b_ge_n (by norm_num)) (Real.sqrt_nonneg σ))
  have hlog_nn : 0 ≤ Real.log (max 1 (3 * Δ₀ / ε)) := Real.log_nonneg (le_max_left _ _)
  have h1 : 5 + 8 * Real.sqrt (P.L / ((t₀ : ℝ) * σ)) +
        8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) ≤
      5 + 8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
        (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) := by
    have hL' := mul_le_mul_of_nonneg_left hL_term (by norm_num : (0 : ℝ) ≤ 8)
    have hℓ' := mul_le_mul_of_nonneg_left hℓ_term (by positivity : 0 ≤ 8 * Real.sqrt 2)
    linarith only [hL', hℓ',
      show 8 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
            (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) =
          (8 * Real.sqrt 2) * ((P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
            (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ))) by ring,
      show 8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) =
          8 * (Real.sqrt 2 * (P.L ^ (1 / 2 : ℝ) / (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ)))) +
            (8 * Real.sqrt 2) * ((P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
              (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) by ring]
  exact hK_bnd.trans (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right h1 hlog_nn))

/-- **Corollary 1 (`main.tex:668-678`, `corollary_strong`)**: choosing `b = ⌈√n⌉₊` and
`t₀ = ⌈n / b⌉₊` yields `M, K : ℕ` (`1 ≤ K`) achieving `𝔼[F(ȳ^K) - F(x*)] ≤ ε`, expected SFO count
`K * (n + t₀ * b) = O((n + (L^{1/2} + (ℓ₁ ℓ₂)^{1/4}) / √σ * n^{3/4}) log(max 1 (3 Δ₀ / ε)))`,
and outer communication steps `K * t₀ = O((√n + (L^{1/2} + (ℓ₁ ℓ₂)^{1/4}) / √σ * n^{1/4}) log(...))`
times `M = O((1 / √(1 - λ₂(W))) log(...))` inner gossip rounds. -/
theorem corollary_strong_complexity [CompleteSpace H] (P : ProblemSpec H m n)
    (x0 : H) {xStar : H} (hxStar : IsMinOn (compObj P) univ xStar) {ε : ℝ} (hε : 0 < ε) :
    let b : ℕ := Nat.ceil (Real.sqrt n)
    let t₀ : ℕ := Nat.ceil ((n : ℝ) / b)
    have hb : 0 < b := Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr P.hn))
    have ht₀ : 1 ≤ t₀ := Nat.ceil_pos.mpr (div_pos (Nat.cast_pos.mpr P.hn) (Nat.cast_pos.mpr hb))
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let α := katyushaXDualStep P b t₀
    let p := epochStopProb t₀ ht₀
    let σ := totalStrong P
    let Δ₀ : ℝ := compObj P x0 - compObj P xStar
    ∃ M K : ℕ, 1 ≤ K ∧
      ∫ ξ, (compObj P (TauCeti.finiteMean ℝ (katyushaXTrace P η
            (katyushaX_params_valid P hb ht₀).1.le τ α M b t₀ x0 K ξ).yCurr) - compObj P xStar)
            ∂katyushaXMeasure K m b n p ≤ ε ∧
      (K : ℝ) * ((n : ℝ) + (t₀ : ℝ) * (b : ℝ)) ≤
        4 * (n : ℝ) +
          4 * (5 * (n : ℝ) +
            8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              Real.sqrt σ) * (n : ℝ) ^ (3 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε)) ∧
      (K : ℝ) * (t₀ : ℝ) ≤
        2 * Real.sqrt n +
          2 * (5 * Real.sqrt n +
            8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              Real.sqrt σ) * (n : ℝ) ^ (1 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε)) ∧
      (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
          Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K)) ∧
      (K : ℝ) * (t₀ : ℝ) * (M : ℝ) ≤
        (2 * Real.sqrt n +
          2 * (5 * Real.sqrt n +
            8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              Real.sqrt σ) * (n : ℝ) ^ (1 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε))) *
        (1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
          Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K))) := by
  intro b t₀ hb ht₀ η τ α p σ Δ₀
  have hσ_pos : 0 < σ := totalStrong_pos P
  have hL_pos : 0 < P.L := P.hL_pos
  have hℓ₁_nn : 0 ≤ P.ℓ₁ := P.hℓ₁_nonneg
  have hℓ₂_pos : 0 < P.ℓ₂ := P.hℓ₂_pos
  have hlog_nn : 0 ≤ Real.log (max 1 (3 * Δ₀ / ε)) := Real.log_nonneg (le_max_left _ _)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast P.hn
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hsqn_ge1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn_ge1
  have hsqn_le_b : Real.sqrt n ≤ (b : ℝ) := Nat.le_ceil _
  have hb_le_2sqn : (b : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg n); linarith only [h1, hsqn_ge1]
  have ht₀_le_2sqn : (t₀ : ℝ) ≤ 2 * Real.sqrt n := by
    have h1 : (t₀ : ℝ) ≤ (n : ℝ) / (b : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (n : ℝ) / (b : ℝ) ≤ Real.sqrt n :=
      (div_le_div_of_nonneg_left hn_pos.le (Real.sqrt_pos.mpr hn_pos) hsqn_le_b).trans_eq
        Real.div_sqrt
    linarith only [h1, h2, hsqn_ge1]
  have ht₀b_le_3n : (t₀ : ℝ) * (b : ℝ) ≤ 3 * (n : ℝ) := by
    have h1 : (t₀ : ℝ) ≤ (n : ℝ) / (b : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (t₀ : ℝ) * (b : ℝ) ≤ (n : ℝ) + (b : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right h1 hb_pos.le
      rwa [add_mul, one_mul, div_mul_cancel₀ _ hb_pos.ne'] at hm
    have hsqn_le_n : Real.sqrt n ≤ (n : ℝ) := by
      conv_rhs => rw [← Real.sqrt_sq hn_pos.le]
      exact Real.sqrt_le_sqrt (by nlinarith only [hn_ge1])
    linarith only [h2, hb_le_2sqn, hsqn_le_n]
  obtain ⟨M, K, hK1, hε_le, hK_bnd, hM_bnd⟩ :=
    remark_strong_convex_complexity P hb ht₀ x0 hxStar hε
  have hK_n := corollary_k_sqrt_n_le P Δ₀ ε hK_bnd
  have hKt0 : (K : ℝ) * (t₀ : ℝ) ≤
      2 * Real.sqrt n +
        2 * (5 * Real.sqrt n +
          8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            Real.sqrt σ) * (n : ℝ) ^ (1 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε)) := by
    have hsqrpow : Real.sqrt n / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
      norm_num
    have hm2 := mul_le_mul hK_n ht₀_le_2sqn ht₀_pos.le (by positivity)
    refine hm2.trans_eq ?_
    have heq : Real.sqrt n * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
          (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) =
        ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt σ) *
          (n : ℝ) ^ (1 / 4 : ℝ) := by
      conv_rhs => rw [← hsqrpow]
      ring
    calc (1 + (5 + 8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ)))) * Real.log (max 1 (3 * Δ₀ / ε))) *
          (2 * Real.sqrt n)
        = 2 * Real.sqrt n + 2 * (5 * Real.sqrt n + 8 * Real.sqrt 2 *
            (Real.sqrt n * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))))) * Real.log (max 1 (3 * Δ₀ / ε)) := by ring
      _ = 2 * Real.sqrt n + 2 * (5 * Real.sqrt n + 8 * Real.sqrt 2 *
            ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt σ) *
              (n : ℝ) ^ (1 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε)) := by rw [heq]; ring
  have hKt0M : (K : ℝ) * (t₀ : ℝ) * (M : ℝ) ≤
      (2 * Real.sqrt n +
        2 * (5 * Real.sqrt n +
          8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            Real.sqrt σ) * (n : ℝ) ^ (1 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε))) *
      (1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap P.hW_gm.isHermitian)) *
        Real.log (max 1 (14 * katyushaXMixingThreshold P η τ b K))) :=
    mul_le_mul hKt0 hM_bnd (Nat.cast_nonneg M) (by positivity)
  refine ⟨M, K, hK1, hε_le, ?_, hKt0, hM_bnd, hKt0M⟩
  · have hnrpow : (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]; norm_num
    have hSFO : (n : ℝ) + (t₀ : ℝ) * (b : ℝ) ≤ 4 * (n : ℝ) := by linarith only [ht₀b_le_3n]
    have hm1 := mul_le_mul hK_n hSFO (by positivity) (by positivity)
    refine hm1.trans_eq ?_
    have heq : (n : ℝ) * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
          (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))) =
        ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt σ) *
          (n : ℝ) ^ (3 / 4 : ℝ) := by
      conv_rhs => rw [← hnrpow]
      ring
    calc (1 + (5 + 8 * Real.sqrt 2 * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
            (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ)))) * Real.log (max 1 (3 * Δ₀ / ε))) * (4 * (n : ℝ))
        = 4 * (n : ℝ) + 4 * (5 * (n : ℝ) + 8 * Real.sqrt 2 *
            ((n : ℝ) * ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) /
              (Real.sqrt σ * (n : ℝ) ^ (1 / 4 : ℝ))))) * Real.log (max 1 (3 * Δ₀ / ε)) := by ring
      _ = 4 * (n : ℝ) + 4 * (5 * (n : ℝ) + 8 * Real.sqrt 2 *
            ((P.L ^ (1 / 2 : ℝ) + (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ)) / Real.sqrt σ) *
              (n : ℝ) ^ (3 / 4 : ℝ)) * Real.log (max 1 (3 * Δ₀ / ε)) := by rw [heq]; ring

end ComplexityBounds

/-- Standalone alias of `corollary_strong_complexity` for downstream Tikhonov-regularized
reductions (`GeneralConvex.lean`). -/
abbrev pmgt_katyushaX_complexity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m n : ℕ} (P : ProblemSpec H m n) :=
  corollary_strong_complexity P

end Papers.arxiv_2402_02356

end
