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

public import Papers.arxiv_2402_02356.InnerSVRG

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hyperparameter Constructors and `FastMix` Round Thresholds for PMGT-KatyushaX

Defines the canonical PMGT-KatyushaX step size, momentum, dual step size, geometric epoch stop
probability, and logarithmic `FastMix` round-count guarantee (`exists_fastMix_rounds`) for
`arXiv:2402.02356v1` (`main.tex:555`, `appendix.tex:856`).

## Main declarations

* `exists_fastMix_rounds`: explicit logarithmic `FastMix` round count `M` ensuring
  `fastMixRate hgm M ^ 2 * T ≤ 1` for any gossip-mixing matrix `W` and threshold `T ≥ 0`.
* `katyushaXDenominator`, `katyushaXStepSize`, `katyushaXMomentum`, `katyushaXDualStep`,
  `epochStopProb`, `katyushaX_params_valid`: explicit non-singular hyperparameter choice matching
  Algorithm 1 (`main.tex:555`) and `appendix.tex:856`.
* `katyushaXMomentum_inv_le`: explicit upper bound on `τ⁻¹`.
* `katyushaXMixingThreshold`, `mixing_bounds_of_threshold`: combined `fastMixRate P.hW_gm M ^ 2`
  threshold absorbing all four mixing assumptions simultaneously.

## Source correspondence

* `main.tex:555`, `appendix.tex:856`, `appendix.tex:1020`: `katyushaXStepSize`,
  `katyushaXMomentum`, `katyushaXDualStep`, `katyushaX_params_valid`.
* `main.tex:689` (`fastmix_lemma`): `exists_fastMix_rounds`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section FastMixRoundsAndParams

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    have hnn : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
    linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  exact Real.sqrt_le_sqrt h1

private lemma one_sub_inv_sqrt_two_ge : (1 / 4 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by
  have hsq2 : (3 * Real.sqrt 2) ^ 2 = 18 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h4 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4),
      ← Real.sqrt_sq (by positivity : 0 ≤ 3 * Real.sqrt 2), hsq2]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv : 1 / Real.sqrt 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ hs2 (by norm_num)]
    linarith only [h4]
  linarith only [hinv]

/-- **Explicit `FastMix` round count**: for any gossip-mixing matrix `W : Matrix (Fin m) (Fin m) ℝ`
and threshold `T : ℝ`, there exists `M : ℕ` with `fastMixRate hgm M ^ 2 * T ≤ 1` and
`M ≤ 1 + (2 / √(hermitianSpectralGap hW)) * log (max 1 (14 * T))`. -/
theorem exists_fastMix_rounds {W : Matrix (Fin m) (Fin m) ℝ} (hgm : Matrix.IsGossipMixing W)
    (T : ℝ) :
    ∃ M : ℕ, fastMixRate hgm M ^ 2 * T ≤ 1 ∧
      (M : ℝ) ≤ 1 + (2 / Real.sqrt (Matrix.hermitianSpectralGap hgm.isHermitian)) *
        Real.log (max 1 (14 * T)) := by
  set γ : ℝ := Matrix.hermitianSpectralGap hgm.isHermitian
  have hγ_pos : 0 < γ := Matrix.hermitianSpectralGap_pos hgm.isHermitian
  have hγ_le : γ ≤ 1 := Matrix.hermitianSpectralGap_le_one hgm.isHermitian
  set c : ℝ := (1 - 1 / Real.sqrt 2) * Real.sqrt γ
  have hc_ge : Real.sqrt γ / 4 ≤ c := by
    have hm := mul_le_mul_of_nonneg_right one_sub_inv_sqrt_two_ge (Real.sqrt_nonneg γ)
    linarith only [hm, show (1 / 4 : ℝ) * Real.sqrt γ = Real.sqrt γ / 4 by ring]
  have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
  have hc_le : c ≤ 1 := by
    have h1 : 1 - 1 / Real.sqrt 2 ≤ 1 := by
      have : 0 ≤ 1 / Real.sqrt 2 := by positivity
      linarith
    have h2 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr hγ_le
    nlinarith [Real.sqrt_nonneg γ]
  set R : ℝ := max 1 (14 * T)
  have hR_ge : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith only [hR_ge]
  have hlog_nn : 0 ≤ Real.log R := Real.log_nonneg hR_ge
  set x : ℝ := (2 * c)⁻¹ * Real.log R
  have hx_nn : 0 ≤ x := mul_nonneg (by positivity) hlog_nn
  refine ⟨Nat.ceil x, ?_, ?_⟩
  · have hx_le : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have hlog_le : Real.log R ≤ 2 * c * (Nat.ceil x : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hx_le (by positivity : 0 ≤ 2 * c)
      rwa [show 2 * c * ((2 * c)⁻¹ * Real.log R) = Real.log R by field_simp [hc_pos.ne']] at hm
    have hexp_1c : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    have h1c_nn : 0 ≤ 1 - c := sub_nonneg.mpr hc_le
    have hpow : ((1 - c) ^ Nat.ceil x) ^ 2 ≤ Real.exp (-(2 * c * (Nat.ceil x : ℝ))) := by
      calc ((1 - c) ^ Nat.ceil x) ^ 2
          ≤ (Real.exp (-c) ^ Nat.ceil x) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg h1c_nn _) (pow_le_pow_left₀ h1c_nn hexp_1c _) 2
        _ = Real.exp (-(2 * c * (Nat.ceil x : ℝ))) := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
            congr 1; push_cast; ring
    have hexp_R : Real.exp (-(2 * c * (Nat.ceil x : ℝ))) ≤ R⁻¹ := by
      rw [← Real.exp_log hR_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [hlog_le])
    have hrate : fastMixRate hgm (Nat.ceil x) ^ 2 = 14 * ((1 - c) ^ Nat.ceil x) ^ 2 := by
      rw [fastMixRate_def, mul_pow, Real.sq_sqrt (by norm_num)]
    calc fastMixRate hgm (Nat.ceil x) ^ 2 * T
        = (14 * T) * ((1 - c) ^ Nat.ceil x) ^ 2 := by rw [hrate]; ring
      _ ≤ R * R⁻¹ := mul_le_mul (le_max_right _ _) (hpow.trans hexp_R) (by positivity) hR_pos.le
      _ = 1 := mul_inv_cancel₀ hR_pos.ne'
  · have hceil : (Nat.ceil x : ℝ) ≤ 1 + x := by
      have h := Nat.ceil_lt_add_one hx_nn; linarith only [h]
    have hc_inv : (2 * c)⁻¹ ≤ 2 / Real.sqrt γ := by
      have h1 : Real.sqrt γ / 2 ≤ 2 * c := by linarith only [hc_ge]
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hγ_pos)]
      linarith only [h1]
    have hm := mul_le_mul_of_nonneg_right hc_inv hlog_nn
    linarith only [hceil, hm]

/-- Denominator `max (4 L) (max (t₀ σ) (8 √(ℓ₁ ℓ₂ t₀ / b)))` of the canonical outer step size,
avoiding division by zero when `ℓ₁ = 0`. -/
def katyushaXDenominator (P : ProblemSpec H m n) (b t₀ : ℕ) : ℝ :=
  max (4 * P.L) (max ((t₀ : ℝ) * totalStrong P)
    (8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ))))

theorem katyushaXDenominator_def (P : ProblemSpec H m n) (b t₀ : ℕ) :
    katyushaXDenominator P b t₀ = max (4 * P.L) (max ((t₀ : ℝ) * totalStrong P)
      (8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ)))) := by rfl

theorem katyushaXDenominator_pos (P : ProblemSpec H m n) (b t₀ : ℕ) :
    0 < katyushaXDenominator P b t₀ := by
  have hL := P.hL_pos
  rw [katyushaXDenominator_def]
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Canonical PMGT-KatyushaX step size `η = (katyushaXDenominator P b t₀)⁻¹`. -/
def katyushaXStepSize (P : ProblemSpec H m n) (b t₀ : ℕ) : ℝ :=
  (katyushaXDenominator P b t₀)⁻¹

theorem katyushaXStepSize_def (P : ProblemSpec H m n) (b t₀ : ℕ) :
    katyushaXStepSize P b t₀ = (katyushaXDenominator P b t₀)⁻¹ := by rfl

/-- Canonical momentum `τ = √(t₀ η σ) / 2` (`main.tex:555`, `appendix.tex:856`). -/
def katyushaXMomentum (P : ProblemSpec H m n) (b t₀ : ℕ) : ℝ :=
  Real.sqrt ((t₀ : ℝ) * katyushaXStepSize P b t₀ * totalStrong P) / 2

theorem katyushaXMomentum_def (P : ProblemSpec H m n) (b t₀ : ℕ) :
    katyushaXMomentum P b t₀ =
      Real.sqrt ((t₀ : ℝ) * katyushaXStepSize P b t₀ * totalStrong P) / 2 := by rfl

/-- Canonical dual step size `α = 2 τ / σ = t₀ η / (2 τ)` (`appendix.tex:1020`). -/
def katyushaXDualStep (P : ProblemSpec H m n) (b t₀ : ℕ) : ℝ :=
  2 * katyushaXMomentum P b t₀ / totalStrong P

theorem katyushaXDualStep_def (P : ProblemSpec H m n) (b t₀ : ℕ) :
    katyushaXDualStep P b t₀ = 2 * katyushaXMomentum P b t₀ / totalStrong P := by rfl

/-- Geometric epoch stopping probability `p = t₀⁻¹ : unitInterval` for `1 ≤ t₀`. -/
def epochStopProb (t₀ : ℕ) (ht₀ : 1 ≤ t₀) : unitInterval :=
  ⟨(t₀ : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg t₀),
    inv_le_one_of_one_le₀ (by exact_mod_cast ht₀)⟩

@[simp] theorem coe_epochStopProb (t₀ : ℕ) (ht₀ : 1 ≤ t₀) :
    ((epochStopProb t₀ ht₀ : unitInterval) : ℝ) = (t₀ : ℝ)⁻¹ := by rfl

/-- All scalar hyperparameter inequalities required by `katyushaXTrace_lyapunov_zOut_le` hold for
the canonical parameters `katyushaXStepSize`, `katyushaXMomentum`, `katyushaXDualStep`, and
`epochStopProb`. -/
theorem katyushaX_params_valid (P : ProblemSpec H m n) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) :
    let η := katyushaXStepSize P b t₀
    let τ := katyushaXMomentum P b t₀
    let α := katyushaXDualStep P b t₀
    0 < η ∧ η ≤ 1 / (4 * P.L) ∧ 0 < τ ∧ τ ≤ 1 / 2 ∧
      α = (t₀ : ℝ) * η / (2 * τ) ∧ α = 2 * τ / totalStrong P ∧
      64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ) := by
  intro η τ α
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hd_pos : 0 < katyushaXDenominator P b t₀ := katyushaXDenominator_pos P b t₀
  have hη_pos : 0 < η := inv_pos.mpr hd_pos
  have h4L : 4 * P.L ≤ katyushaXDenominator P b t₀ := by
    rw [katyushaXDenominator_def]; exact le_max_left _ _
  have hηL : η ≤ 1 / (4 * P.L) := by
    dsimp only [η]
    rw [katyushaXStepSize_def, one_div]
    exact inv_anti₀ (by have := P.hL_pos; positivity) h4L
  have ht₀σ : (t₀ : ℝ) * totalStrong P ≤ katyushaXDenominator P b t₀ := by
    rw [katyushaXDenominator_def]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hprod_le : (t₀ : ℝ) * η * totalStrong P ≤ 1 := by
    dsimp only [η]
    rw [katyushaXStepSize_def]
    calc (t₀ : ℝ) * (katyushaXDenominator P b t₀)⁻¹ * totalStrong P
        = ((t₀ : ℝ) * totalStrong P) / katyushaXDenominator P b t₀ := by ring
      _ ≤ 1 := (div_le_one hd_pos).mpr ht₀σ
  have hτ_pos : 0 < τ := by dsimp only [τ]; rw [katyushaXMomentum_def]; positivity
  have hτ_le : τ ≤ 1 / 2 := by
    dsimp only [τ]
    rw [katyushaXMomentum_def]
    have hs : Real.sqrt ((t₀ : ℝ) * η * totalStrong P) ≤ 1 := Real.sqrt_le_one.mpr hprod_le
    linarith only [hs]
  have hα2 : α = 2 * τ / totalStrong P := katyushaXDualStep_def P b t₀
  have hα1 : α = (t₀ : ℝ) * η / (2 * τ) := by
    have hsq : (2 * τ) ^ 2 = (t₀ : ℝ) * η * totalStrong P := by
      dsimp only [τ, η]
      rw [katyushaXMomentum_def,
        show 2 * (Real.sqrt ((t₀ : ℝ) * katyushaXStepSize P b t₀ * totalStrong P) / 2) =
          Real.sqrt ((t₀ : ℝ) * katyushaXStepSize P b t₀ * totalStrong P) by ring,
        Real.sq_sqrt (by positivity)]
    rw [hα2]; field_simp [hτ_pos.ne', hσ_pos.ne']; nlinarith only [hsq]
  have h8r : 8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ)) ≤
      katyushaXDenominator P b t₀ := by
    rw [katyushaXDenominator_def]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hℓ_nn : 0 ≤ P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ) := by
    have hℓ₁ := P.hℓ₁_nonneg; have hℓ₂ := P.hℓ₂_pos.le; positivity
  have h8sq : 64 * (P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ)) ≤
      katyushaXDenominator P b t₀ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) h8r 2
    rwa [mul_pow, Real.sq_sqrt hℓ_nn, show (8 : ℝ) ^ 2 = 64 by norm_num] at h1
  have hp_bnd : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) * η ^ 2 ≤ (b : ℝ) := by
    dsimp only [η]
    rw [katyushaXStepSize_def]
    have h1 : 64 * P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ) *
        (katyushaXDenominator P b t₀)⁻¹ ^ 2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (sq_pos_of_pos hd_pos)]
      exact h8sq.trans_eq' (by ring)
    have hm := mul_le_mul_of_nonneg_left h1 hb_pos.le
    refine (hm.trans_eq' ?_).trans_eq (mul_one _)
    field_simp [hb_pos.ne']
  exact ⟨hη_pos, hηL, hτ_pos, hτ_le, hα1, hα2, hp_bnd⟩

/-- Explicit upper bound on `τ⁻¹` matching `1 + √(L / (t₀ σ)) + (ℓ₁ ℓ₂)^{1/4} / (√σ (t₀ b)^{1/4})`.
-/
theorem katyushaXMomentum_inv_le (P : ProblemSpec H m n) {b t₀ : ℕ} (hb : 0 < b) (ht₀ : 1 ≤ t₀) :
    (katyushaXMomentum P b t₀)⁻¹ ≤
      2 + 4 * Real.sqrt (P.L / ((t₀ : ℝ) * totalStrong P)) +
        4 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt (totalStrong P) * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
  have hℓ₁ := P.hℓ₁_nonneg
  have hℓ₂ := P.hℓ₂_pos.le
  have hL := P.hL_pos.le
  set σ := totalStrong P
  set d := katyushaXDenominator P b t₀
  have hd_pos : 0 < d := katyushaXDenominator_pos P b t₀
  have hτ_inv : (katyushaXMomentum P b t₀)⁻¹ = 2 * Real.sqrt (d / ((t₀ : ℝ) * σ)) := by
    rw [katyushaXMomentum_def, katyushaXStepSize_def]
    have hdiv : (t₀ : ℝ) * d⁻¹ * σ = (d / ((t₀ : ℝ) * σ))⁻¹ := by
      field_simp [hd_pos.ne', ht₀_pos.ne', hσ_pos.ne']
    rw [hdiv, Real.sqrt_inv, inv_div, div_eq_mul_inv, inv_inv]
  have hd_le : d ≤ 4 * P.L + (t₀ : ℝ) * σ +
      8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ)) := by
    dsimp only [d]
    rw [katyushaXDenominator_def]
    have h1 : 0 ≤ 4 * P.L := by positivity
    have h2 : 0 ≤ (t₀ : ℝ) * σ := by positivity
    have h3 : 0 ≤ 8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ)) := by positivity
    exact max_le (by linarith only [h2, h3])
      (max_le (by linarith only [h1, h3]) (by linarith only [h1, h2]))
  have hdiv_le : d / ((t₀ : ℝ) * σ) ≤
      4 * P.L / ((t₀ : ℝ) * σ) + 1 +
        8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ / ((t₀ : ℝ) * (b : ℝ))) / σ := by
    have hm := div_le_div_of_nonneg_right hd_le (by positivity : 0 ≤ (t₀ : ℝ) * σ)
    refine hm.trans_eq ?_
    have hsr : Real.sqrt (P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ)) / ((t₀ : ℝ) * σ) =
        Real.sqrt (P.ℓ₁ * P.ℓ₂ / ((t₀ : ℝ) * (b : ℝ))) / σ := by
      have heq : P.ℓ₁ * P.ℓ₂ * (t₀ : ℝ) / (b : ℝ) =
          (t₀ : ℝ) ^ 2 * (P.ℓ₁ * P.ℓ₂ / ((t₀ : ℝ) * (b : ℝ))) := by
        field_simp [ht₀_pos.ne', hb_pos.ne']
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht₀_pos.le]
      field_simp [ht₀_pos.ne', hσ_pos.ne']
    rw [add_div, add_div, div_self (by positivity), mul_div_assoc 8, hsr, ← mul_div_assoc 8]
  have hrt1 : Real.sqrt (d / ((t₀ : ℝ) * σ)) ≤
      Real.sqrt (4 * P.L / ((t₀ : ℝ) * σ)) + 1 +
        Real.sqrt (8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ / ((t₀ : ℝ) * (b : ℝ))) / σ) := by
    refine (Real.sqrt_le_sqrt hdiv_le).trans ?_
    refine (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity)).trans ?_
    have h1 := sqrt_add_le_sqrt_add_sqrt (by positivity : 0 ≤ 4 * P.L / ((t₀ : ℝ) * σ)) zero_le_one
    rw [Real.sqrt_one] at h1
    linarith only [h1]
  have hterm1 : Real.sqrt (4 * P.L / ((t₀ : ℝ) * σ)) =
      2 * Real.sqrt (P.L / ((t₀ : ℝ) * σ)) := by
    rw [show 4 * P.L / ((t₀ : ℝ) * σ) = 2 ^ 2 * (P.L / ((t₀ : ℝ) * σ)) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hterm3 : Real.sqrt (8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ / ((t₀ : ℝ) * (b : ℝ))) / σ) =
      2 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
        (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) := by
    have hr4 : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.sqrt x) = x ^ (1 / 4 : ℝ) := fun x hx ↦ by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num
    rw [show 8 * Real.sqrt (P.ℓ₁ * P.ℓ₂ / ((t₀ : ℝ) * (b : ℝ))) / σ =
        2 ^ 2 * (2 * Real.sqrt (P.ℓ₁ * P.ℓ₂)) / (σ * Real.sqrt ((t₀ : ℝ) * (b : ℝ))) by
      rw [Real.sqrt_div (by positivity)]; ring]
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by norm_num), Real.sqrt_mul hσ_pos.le, Real.sqrt_sq (by norm_num),
      hr4 _ (by positivity), hr4 _ (by positivity)]
    ring
  rw [hτ_inv]
  linarith only [hrt1, hterm1, hterm3,
    show 2 * (2 * Real.sqrt (P.L / ((t₀ : ℝ) * σ)) + 1 +
        2 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ))) =
      2 + 4 * Real.sqrt (P.L / ((t₀ : ℝ) * σ)) +
        4 * Real.sqrt 2 * (P.ℓ₁ * P.ℓ₂) ^ (1 / 4 : ℝ) /
          (Real.sqrt σ * ((t₀ : ℝ) * (b : ℝ)) ^ (1 / 4 : ℝ)) by ring]

/-- Combined `fastMixRate P.hW_gm M ^ 2` threshold absorbing `hρ`, `hJρ`, `hρ_tau`, and `hKρ`
simultaneously. -/
def katyushaXMixingThreshold (P : ProblemSpec H m n) (η τ : ℝ) (b K : ℕ) : ℝ :=
  (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) + 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η +
    64 * (1 + (b : ℝ) + τ⁻¹ ^ 4) + 96 * (K : ℝ) * m * b * innerJ P b η / totalStrong P

theorem katyushaXMixingThreshold_def (P : ProblemSpec H m n) (η τ : ℝ) (b K : ℕ) :
    katyushaXMixingThreshold P η τ b K =
      (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) + 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η +
        64 * (1 + (b : ℝ) + τ⁻¹ ^ 4) +
        96 * (K : ℝ) * m * b * innerJ P b η / totalStrong P := by rfl

theorem katyushaXMixingThreshold_nonneg (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (τ : ℝ) (b K : ℕ) : 0 ≤ katyushaXMixingThreshold P η τ b K := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
  rw [katyushaXMixingThreshold_def]; positivity

/-- Extracts the four individual mixing inequalities from the combined `katyushaXMixingThreshold`
bound. -/
theorem mixing_bounds_of_threshold (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η) (τ : ℝ)
    (M b K : ℕ) (hT : fastMixRate P.hW_gm M ^ 2 * katyushaXMixingThreshold P η τ b K ≤ 1) :
    fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1 ∧
      16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1 ∧
      64 * fastMixRate P.hW_gm M ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) ≤ 1 ∧
      96 * (K : ℝ) * fastMixRate P.hW_gm M ^ 2 * m * b * innerJ P b η / totalStrong P ≤ 1 := by
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
  set ρ := fastMixRate P.hW_gm M
  have h1 : 0 ≤ 40 + 128 * η ^ 2 * P.ℓ₂ ^ 2 := by positivity
  have h2 : 0 ≤ 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η := by positivity
  have h3 : 0 ≤ 64 * (1 + (b : ℝ) + τ⁻¹ ^ 4) := by positivity
  have h4 : 0 ≤ 96 * (K : ℝ) * m * b * innerJ P b η / totalStrong P := by positivity
  have hT' : ρ ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) +
      16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * ρ ^ 2 +
      64 * ρ ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) +
      96 * (K : ℝ) * ρ ^ 2 * m * b * innerJ P b η / totalStrong P ≤ 1 := by
    have h0 : ρ ^ 2 * katyushaXMixingThreshold P η τ b K =
        ρ ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) +
          16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * ρ ^ 2 +
          64 * ρ ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) +
          96 * (K : ℝ) * ρ ^ 2 * m * b * innerJ P b η / totalStrong P := by
      rw [katyushaXMixingThreshold_def]; ring
    linarith only [hT, h0]
  have hp1 : 0 ≤ ρ ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) := mul_nonneg (sq_nonneg ρ) h1
  have hp2 : 0 ≤ 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * ρ ^ 2 :=
    mul_nonneg h2 (sq_nonneg ρ)
  have hp3 : 0 ≤ 64 * ρ ^ 2 * (1 + (b : ℝ) + τ⁻¹ ^ 4) := by positivity
  have hp4 : 0 ≤ 96 * (K : ℝ) * ρ ^ 2 * m * b * innerJ P b η / totalStrong P := by positivity
  exact ⟨by linarith only [hT', hp2, hp3, hp4], by linarith only [hT', hp1, hp3, hp4],
    by linarith only [hT', hp1, hp2, hp4], by linarith only [hT', hp1, hp2, hp3]⟩

end FastMixRoundsAndParams

end Papers.arxiv_2402_02356

end
