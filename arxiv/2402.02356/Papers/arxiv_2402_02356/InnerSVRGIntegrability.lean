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

public import Papers.arxiv_2402_02356.Defs
public import Papers.arxiv_2402_02356.FastMix
public import Papers.arxiv_2402_02356.InnerSVRGConsensus
public import Papers.arxiv_2402_02356.InnerSVRGMeasures
public import Papers.arxiv_2402_02356.InnerSVRGTrace
public import Papers.arxiv_2402_02356.InnerSVRGVariance

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Inner SVRG Lyapunov Contraction and Geometric Integrability (`arXiv:2402.02356v1`)

Combines `inner_lemma_2`, `variance_lemma`, and `innerConsensusStep_le` to establish the
step-`t` descent bound, single-step Lyapunov potential contraction at `xStar`, geometric
summability under `geometricMeasure p`, and `geometricMeasure p` integrability of the consensus
and iterate-distance sequences.

## Main declarations

* `inner_step_descent_le`: combines `inner_lemma_2` and `variance_lemma` at step `t`.
* `inner_step_potential_le`: single-step Lyapunov contraction at a minimizer `xStar`.
* `inner_geometric_summable`: summability of `(1 - p)^t * p * Φ(t)`.
* `integrable_geometric_innerConsensusErr`, `integrable_geometric_innerWMean_dist_sq`,
  `integrable_geometric_innerWMean_disp_sq`: `geometricMeasure p` integrability guarantees.

## Source correspondence

* `appendix.tex:458-501`: step-`t` descent and geometric potential integrability underlying
  `lemma_inner`.

## Formalization Notes

* Inherits the `σ_f = 0` (`totalStrong P`) and off-consensus `P.ℓ₂²` repairs from
  `InnerSVRGVariance.lean`.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section InnerIntegrability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m n : ℕ}

private lemma integral_mean_innerW_succ_cast_int (P : ProblemSpec H m n) (η : ℝ) (hη : 0 ≤ η)
    (M b : ℕ) (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H) (t : ℕ) (φ : H → ℝ) :
    ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        φ (TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1)))
        ∂unifTapeMeasure (t + 1) m b n =
      ∫ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
        φ (TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1)))
        ∂unifTapeMeasure (t + 2) m b n := by
  have hcongr : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
      innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1) =
        innerW P η hη M b w0 sInit muVec (padTape P.hn fun j ↦ ξ j.castSucc) (t + 1) :=
    fun ξ ↦ (innerState_congr P η hη M b w0 sInit muVec (t + 1) fun a ha ↦ by
      rw [padTape_of_lt P.hn ξ (Nat.lt_succ_of_lt ha),
        padTape_of_lt P.hn (fun j ↦ ξ j.castSucc) ha]
      rfl).1
  have h := integral_unifTapeMeasure_castSucc (t + 1) m b P.hn
    (fun ξ₀ ↦ φ (TauCeti.finiteMean ℝ
      (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ₀) (t + 1))))
  dsimp only at h
  have h2 : ∀ ξ : Fin (t + 2) → Fin m → Fin b → Fin n,
      φ (TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec
        (padTape P.hn fun s ↦ ξ s.castSucc) (t + 1))) =
      φ (TauCeti.finiteMean ℝ (innerW P η hη M b w0 sInit muVec (padTape P.hn ξ) (t + 1))) :=
    fun ξ ↦ by rw [hcongr ξ]
  simp_rw [h2] at h
  exact h.symm

private lemma integrable_geom_iff_int {p : unitInterval} (hp : p ≠ 0) {D : ℕ → ℝ} :
    Integrable D (geometricMeasure p) ↔
      Summable fun n : ℕ ↦ (1 - (p : ℝ)) ^ n * (p : ℝ) * ‖D n‖ := by
  have hmu : geometricMeasure p =
      Measure.sum fun n : ℕ ↦ geometricMeasure p {n} • Measure.dirac n :=
    (Measure.sum_smul_dirac (geometricMeasure p)).symm
  rw [hmu, integrable_sum_dirac_iff (fun n ↦ measure_ne_top _ _)]
  refine summable_congr fun n ↦ ?_
  have hnn : 0 ≤ (1 - (p : ℝ)) ^ n * (p : ℝ) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1
  rw [geometricMeasure_singleton hp n, ENNReal.toReal_ofReal hnn]

/-- Step-`t` inner-loop descent inequality combining `inner_lemma_2` and `variance_lemma`. -/
theorem inner_step_descent_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    (u : H) (t : ℕ) :
    let w := fun ξ : Fin (t + 1) → Fin m → Fin b → Fin n ↦
      innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ)
    let wBar := fun k ξ ↦ TauCeti.finiteMean ℝ (w ξ k)
    let w0Bar := TauCeti.finiteMean ℝ w0
    ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        (compObj P (wBar (t + 1) ξ) - compObj P u) ∂unifTapeMeasure (t + 1) m b n ≤
      (12 * η * P.ℓ₁ * P.ℓ₂ / b) *
          ∫ ξ, ‖wBar t ξ - w0Bar‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
        (∫ ξ, ‖u - wBar t ξ‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n) / (2 * η) -
        (1 / (2 * η) + totalStrong P / 8) *
          ∫ ξ, ‖u - wBar (t + 1) ξ‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
        innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec t +
        (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by
  intro w wBar w0Bar
  have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hσ_pos : 0 < totalStrong P := totalStrong_pos P
  have h2 := inner_lemma_2 P hη hηL M hb w0 sInit muVec hmean_s hmean_mu u t
  have hv := variance_lemma P η hη.le M hb w0 sInit muVec hmean_s hmean_mu t
  dsimp only at h2 hv
  have hv4 := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4 * η)
  set W_t := ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
    ‖w ξ t - WithLp.toLp 2 (fun _ : Fin m ↦ wBar t ξ)‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n
  set S_t := ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
    ‖innerS P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t -
      WithLp.toLp 2 (fun _ : Fin m ↦
        TauCeti.finiteMean ℝ (innerS P η hη.le M b w0 sInit muVec
          (padTape P.hn ξ) t))‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n
  have hW_nn : 0 ≤ W_t := integral_nonneg fun _ ↦ sq_nonneg _
  have hS_nn : 0 ≤ S_t := integral_nonneg fun _ ↦ sq_nonneg _
  have hZ_eq : innerConsensusErr P η hη.le M b w0 sInit muVec t = W_t + η ^ 2 * S_t := by
    rw [innerConsensusErr_def, integral_add Integrable.of_finite Integrable.of_finite,
      integral_const_mul]
  have hcW : 4 * η * (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + P.ℓ₂ ^ 2 / m) +
      ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m + (1 + η) / (2 * m * η)) ≤ innerJ P b η := by
    rw [innerJ_def]
    have h12 : 12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) ≤ 48 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) :=
      div_le_div_of_nonneg_right (by linarith [mul_nonneg hη.le (sq_nonneg P.ℓ₂)]) (by positivity)
    have htail : 0 ≤ (4 * η + 1 / 2) / (m * η ^ 2) := by positivity
    linarith [show 4 * η * (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + P.ℓ₂ ^ 2 / m) =
      12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + 4 * η * P.ℓ₂ ^ 2 / m by ring]
  have hcS : (4 * η + 1 / 2) / (m * η ^ 2) ≤ innerJ P b η := by
    rw [innerJ_def]
    have h1 : 0 ≤ (48 * η * P.ℓ₂ ^ 2) / ((m : ℝ) * b) := by positivity
    have h2' : 0 ≤ (4 * η * P.ℓ₂ ^ 2) / m := by positivity
    have h3 : 0 ≤ (2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m := by positivity
    have h4 : 0 ≤ (1 + η) / (2 * m * η) := by positivity
    linarith
  have hW_le : (4 * η * (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + P.ℓ₂ ^ 2 / m) +
      ((2 * η + 2 / totalStrong P) * P.ℓ₂ ^ 2 / m + (1 + η) / (2 * m * η))) * W_t ≤
      innerJ P b η * W_t := mul_le_mul_of_nonneg_right hcW hW_nn
  have hS_eq : ((4 * η + 1 / 2) / m) * S_t = ((4 * η + 1 / 2) / (m * η ^ 2)) * (η ^ 2 * S_t) := by
    field_simp [hm_pos.ne', hη.ne']
  have hS_le : ((4 * η + 1 / 2) / m) * S_t ≤ innerJ P b η * (η ^ 2 * S_t) := by
    rw [hS_eq]
    exact mul_le_mul_of_nonneg_right hcS (mul_nonneg (sq_nonneg η) hS_nn)
  have hrhs_rew : 4 * η *
        ((3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + P.ℓ₂ ^ 2 / m) * W_t +
          (3 * P.ℓ₁ * P.ℓ₂ / b) *
            ∫ ξ, ‖wBar t ξ - w0Bar‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
          (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
            ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2) =
      4 * η * (3 * P.ℓ₂ ^ 2 / ((m : ℝ) * b) + P.ℓ₂ ^ 2 / m) * W_t +
        (12 * η * P.ℓ₁ * P.ℓ₂ / b) *
          ∫ ξ, ‖wBar t ξ - w0Bar‖ ^ 2 ∂unifTapeMeasure (t + 1) m b n +
        (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b)) *
          ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ w0Bar)‖ ^ 2 := by ring
  rw [hZ_eq]
  linarith [h2, hv4, hrhs_rew, hW_le, hS_le]

/-- Single-step Lyapunov contraction at a minimizer `xStar` of `compObj P`, used to establish
geometric summability and integrability under `epochMeasure`. -/
theorem inner_step_potential_le [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (xStar : H) (hxStar : IsMinOn (compObj P) univ xStar) (t : ℕ) :
    let wBar0 := TauCeti.finiteMean ℝ w0
    let G := fun k : ℕ ↦ ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
      (compObj P (TauCeti.finiteMean ℝ
        (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (k + 1))) - compObj P xStar)
      ∂unifTapeMeasure (k + 1) m b n
    let U := fun k : ℕ ↦ ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
      ‖xStar - TauCeti.finiteMean ℝ
        (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)‖ ^ 2
      ∂unifTapeMeasure (k + 1) m b n
    let Z := innerConsensusErr P η hη.le M b w0 sInit muVec
    let Φ := fun k : ℕ ↦ ((1 - (p : ℝ) / 8) / (2 * η)) * U k + 2 * innerJ P b η * Z k
    let ρ := fastMixRate P.hW_gm M
    let C := (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) +
        48 * innerJ P b η * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) *
        ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2 +
      (15 / 32 : ℝ) * ((p : ℝ) / η) * ‖wBar0 - xStar‖ ^ 2
    0 ≤ G t ∧ 0 ≤ U t ∧ 0 ≤ Z t ∧
      G t + Φ (t + 1) ≤ ((1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)) * Φ t + C := by
  intro wBar0 G U Z Φ ρ C
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (by
    intro h0
    apply hp
    exact Subtype.ext h0.symm)
  have h1p8_pos : 0 < 1 - (p : ℝ) / 8 := by linarith [p.2.2]
  have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
  have hG_nn : 0 ≤ G t :=
    integral_nonneg fun ξ ↦ sub_nonneg.mpr (hxStar (mem_univ _))
  have hU_nn : 0 ≤ U t := integral_nonneg fun _ ↦ sq_nonneg _
  have hU1_nn : 0 ≤ U (t + 1) := integral_nonneg fun _ ↦ sq_nonneg _
  have hZ_nn : 0 ≤ Z t := innerConsensusErr_nonneg ..
  refine ⟨hG_nn, hU_nn, hZ_nn, ?_⟩
  set D : ℕ → ℝ := fun k ↦ ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
    ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k) -
      wBar0‖ ^ 2 ∂unifTapeMeasure (k + 1) m b n
  have hdesc := inner_step_descent_le P hη hηL M hb w0 sInit muVec hmean_s hmean_mu xStar t
  dsimp only at hdesc
  have hU_cast : ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖xStar - TauCeti.finiteMean ℝ
        (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) (t + 1))‖ ^ 2
      ∂unifTapeMeasure (t + 1) m b n = U (t + 1) :=
    integral_mean_innerW_succ_cast_int P η hη.le M b w0 sInit muVec t (fun y ↦ ‖xStar - y‖ ^ 2)
  rw [hU_cast] at hdesc
  have hcons := innerConsensusStep_le P hη M hb w0 sInit muVec hρ t
  have hcons2 := mul_le_mul_of_nonneg_left hcons (by linarith : 0 ≤ 2 * innerJ P b η)
  have hD_le : ∀ k : ℕ, D k ≤ 2 * U k + 2 * ‖wBar0 - xStar‖ ^ 2 := fun k ↦ by
    have := isProbabilityMeasure_unifTapeMeasure (k + 1) m b P.hn
    have hpt : ∀ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
        ‖TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k) -
            wBar0‖ ^ 2 ≤
          2 * ‖xStar - TauCeti.finiteMean ℝ
            (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)‖ ^ 2 +
          2 * ‖wBar0 - xStar‖ ^ 2 := fun ξ ↦ by
      set y := TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)
      have hid : y - wBar0 = -(xStar - y) - (wBar0 - xStar) := by abel
      rw [hid]
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (-(xStar - y)) (wBar0 - xStar)) 2
      rw [norm_neg] at htri
      nlinarith [sq_nonneg (‖xStar - y‖ - ‖wBar0 - xStar‖)]
    have hm := integral_mono (μ := unifTapeMeasure (k + 1) m b n)
      Integrable.of_finite Integrable.of_finite hpt
    rwa [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hm
  have hcD0 : 12 * η * P.ℓ₁ * P.ℓ₂ / b ≤ (3 / 16 : ℝ) * ((p : ℝ) / η) := by
    have h1 : 12 * η * P.ℓ₁ * P.ℓ₂ / b = (3 / (16 * η * b)) * (64 * P.ℓ₁ * P.ℓ₂ * η ^ 2) := by
      field_simp [hη.ne', hb_pos.ne']
      ring
    have h2 : (3 / (16 * η * b)) * ((b : ℝ) * (p : ℝ)) = (3 / 16 : ℝ) * ((p : ℝ) / η) := by
      field_simp [hη.ne', hb_pos.ne']
    rw [h1, ← h2]
    exact mul_le_mul_of_nonneg_left hp_bound (by positivity)
  have hcD1 : 2 * innerJ P b η * (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) ≤
      (3 / 128 : ℝ) * ((p : ℝ) / η) := by
    have h1 : 2 * innerJ P b η * (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) =
        (16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * ρ ^ 2) *
          ((3 / (128 * η * b)) * (64 * P.ℓ₁ * P.ℓ₂ * η ^ 2)) := by
      field_simp [hη.ne', hb_pos.ne', hm_pos.ne']
      ring
    have h2 : (3 / (128 * η * b)) * (64 * P.ℓ₁ * P.ℓ₂ * η ^ 2) ≤ (3 / 128 : ℝ) * ((p : ℝ) / η) := by
      have hmul := mul_le_mul_of_nonneg_left hp_bound (by positivity : 0 ≤ 3 / (128 * η * b))
      refine hmul.trans_eq ?_
      field_simp [hη.ne', hb_pos.ne']
    have h3 : 0 ≤ (3 / (128 * η * b)) * (64 * P.ℓ₁ * P.ℓ₂ * η ^ 2) := by
      have hℓ₁ : 0 ≤ P.ℓ₁ := P.hℓ₁_nonneg
      have hℓ₂ : 0 ≤ P.ℓ₂ := P.hℓ₂_pos.le
      positivity
    rw [h1]
    exact (mul_le_mul_of_nonneg_right hJρ h3).trans (by simpa [one_mul] using h2)
  have hD_t := hD_le t
  have hD_t1 := hD_le (t + 1)
  have hD_t_nn : 0 ≤ D t := integral_nonneg fun _ ↦ sq_nonneg _
  have hD_t1_nn : 0 ≤ D (t + 1) := integral_nonneg fun _ ↦ sq_nonneg _
  have hDt_bound : (12 * η * P.ℓ₁ * P.ℓ₂ / b +
      2 * innerJ P b η * (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m)) * D t ≤
      ((27 / 64 : ℝ) * ((p : ℝ) / η)) * U t +
        ((27 / 64 : ℝ) * ((p : ℝ) / η)) * ‖wBar0 - xStar‖ ^ 2 := by
    have hsum : 12 * η * P.ℓ₁ * P.ℓ₂ / b +
        2 * innerJ P b η * (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m) ≤
        (27 / 128 : ℝ) * ((p : ℝ) / η) := by linarith
    have hm1 := mul_le_mul_of_nonneg_right hsum hD_t_nn
    have hm2 := mul_le_mul_of_nonneg_left hD_t (by positivity : 0 ≤ (27 / 128 : ℝ) * ((p : ℝ) / η))
    refine (hm1.trans hm2).trans_eq ?_
    ring
  have hDt1_bound : (2 * innerJ P b η * (12 * ρ ^ 2 * η ^ 2 * P.ℓ₁ * P.ℓ₂ * m)) * D (t + 1) ≤
      ((3 / 64 : ℝ) * ((p : ℝ) / η)) * U (t + 1) +
        ((3 / 64 : ℝ) * ((p : ℝ) / η)) * ‖wBar0 - xStar‖ ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_right hcD1 hD_t1_nn
    have hm2 := mul_le_mul_of_nonneg_left hD_t1 (by positivity : 0 ≤ (3 / 128 : ℝ) * ((p : ℝ) / η))
    refine (hm1.trans hm2).trans_eq ?_
    ring
  have hdrop_strong : 0 ≤ (totalStrong P / 8) * U (t + 1) :=
    mul_nonneg (by linarith [totalStrong_pos P]) hU1_nn
  have hZ_up : 2 * innerJ P b η * Z t ≤
      ((1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)) * (2 * innerJ P b η * Z t) := by
    have hle1 : (1 : ℝ) ≤ (1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8) := by
      rw [one_le_div h1p8_pos]
      linarith
    exact le_mul_of_one_le_left (by positivity) hle1
  have hU_up : (1 / (2 * η) + (27 / 64 : ℝ) * ((p : ℝ) / η)) * U t ≤
      ((1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)) * (((1 - (p : ℝ) / 8) / (2 * η)) * U t) := by
    have heq : ((1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)) * ((1 - (p : ℝ) / 8) / (2 * η)) =
        1 / (2 * η) + (7 / 16 : ℝ) * ((p : ℝ) / η) := by
      have h8p : (8 : ℝ) - (p : ℝ) ≠ 0 := by linarith [p.2.2]
      field_simp [h1p8_pos.ne', hη.ne', h8p]
      ring
    rw [← mul_assoc, heq]
    have hcoeff : 1 / (2 * η) + (27 / 64 : ℝ) * ((p : ℝ) / η) ≤
        1 / (2 * η) + (7 / 16 : ℝ) * ((p : ℝ) / η) := by
      have hpη : 0 ≤ (p : ℝ) / η := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hU_nn
  have hU1_low : ((1 - (p : ℝ) / 8) / (2 * η)) * U (t + 1) ≤
      (1 / (2 * η) - (3 / 64 : ℝ) * ((p : ℝ) / η)) * U (t + 1) := by
    have heq : (1 - (p : ℝ) / 8) / (2 * η) = 1 / (2 * η) - (1 / 16 : ℝ) * ((p : ℝ) / η) := by
      field_simp [hη.ne']
      ring
    rw [heq]
    have hcoeff : 1 / (2 * η) - (1 / 16 : ℝ) * ((p : ℝ) / η) ≤
        1 / (2 * η) - (3 / 64 : ℝ) * ((p : ℝ) / η) := by
      have hpη : 0 ≤ (p : ℝ) / η := by positivity
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff hU1_nn
  have hdiv_rew : U t / (2 * η) = (1 / (2 * η)) * U t := by ring
  have hcomb : G t + (1 / (2 * η) - (3 / 64 : ℝ) * ((p : ℝ) / η)) * U (t + 1) +
        2 * innerJ P b η * Z (t + 1) ≤
      (1 / (2 * η) + (27 / 64 : ℝ) * ((p : ℝ) / η)) * U t + 2 * innerJ P b η * Z t + C := by
    dsimp only [C]
    linarith [hdesc, hcons2, hDt_bound, hDt1_bound, hdrop_strong, hdiv_rew]
  dsimp only [Φ]
  have hphi_rhs : ((1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)) *
        (((1 - (p : ℝ) / 8) / (2 * η)) * U t + 2 * innerJ P b η * Z t) =
      ((1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)) * (((1 - (p : ℝ) / 8) / (2 * η)) * U t) +
        ((1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)) * (2 * innerJ P b η * Z t) := by ring
  linarith [hcomb, hU1_low, hU_up, hZ_up, hphi_rhs]

/-- Geometric summability of the inner-loop potential `(1 - p)^t * p * Φ(t)` (`t : ℕ`). -/
theorem inner_geometric_summable [CompleteSpace H] (P : ProblemSpec H m n) {η : ℝ} (hη : 0 < η)
    (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (xStar : H) (hxStar : IsMinOn (compObj P) univ xStar) :
    let U := fun k : ℕ ↦ ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
      ‖xStar - TauCeti.finiteMean ℝ
        (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)‖ ^ 2
      ∂unifTapeMeasure (k + 1) m b n
    let Z := innerConsensusErr P η hη.le M b w0 sInit muVec
    let Φ := fun k : ℕ ↦ ((1 - (p : ℝ) / 8) / (2 * η)) * U k + 2 * innerJ P b η * Z k
    Summable fun t : ℕ ↦ (1 - (p : ℝ)) ^ t * (p : ℝ) * Φ t := by
  intro U Z Φ
  by_cases hp1 : (p : ℝ) = 1
  · refine summable_of_ne_finset_zero (s := {0}) fun t ht ↦ ?_
    have ht0 : t ≠ 0 := by simpa using ht
    simp [hp1, ht0]
  · have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
    have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
    have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
    have h1p8_pos : 0 < 1 - (p : ℝ) / 8 := by linarith
    have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
    set ρ := fastMixRate P.hW_gm M
    set wBar0 := TauCeti.finiteMean ℝ w0
    set C : ℝ := (12 * η * P.ℓ₂ ^ 2 / ((m : ℝ) * b) +
        48 * innerJ P b η * ρ ^ 2 * η ^ 2 * P.ℓ₂ ^ 2) *
        ‖w0 - WithLp.toLp 2 (fun _ : Fin m ↦ wBar0)‖ ^ 2 +
      (15 / 32 : ℝ) * ((p : ℝ) / η) * ‖wBar0 - xStar‖ ^ 2
    have hC_nn : 0 ≤ C := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr P.hm
      have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
      positivity
    set r : ℝ := (1 + 7 * (p : ℝ) / 8) / (1 - (p : ℝ) / 8)
    set q : ℝ := (1 - (p : ℝ)) * r
    have hq_lt1 : q < 1 := by
      have hnum : (1 - (p : ℝ)) * (1 + 7 * (p : ℝ) / 8) < 1 - (p : ℝ) / 8 := by
        nlinarith [sq_pos_of_pos hp_pos]
      dsimp only [q, r]
      rw [← mul_div_assoc, div_lt_one h1p8_pos]
      exact hnum
    have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
    have hΦ_nn : ∀ t : ℕ, 0 ≤ Φ t := fun t ↦ by
      have h := inner_step_potential_le P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
        hp hp_bound hρ hJρ xStar hxStar t
      dsimp only at h
      have : 0 ≤ (1 - (p : ℝ) / 8) / (2 * η) := by positivity
      nlinarith [h.2.1, h.2.2.1, hJ_pos]
    have hΦ_step : ∀ t : ℕ, Φ (t + 1) ≤ r * Φ t + C := fun t ↦ by
      have h := inner_step_potential_le P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
        hp hp_bound hρ hJρ xStar hxStar t
      dsimp only at h
      dsimp only [Φ, U, Z, r, C, ρ, wBar0]
      exact (le_add_of_nonneg_left h.1).trans h.2.2.2
    set a : ℕ → ℝ := fun t ↦ (1 - (p : ℝ)) ^ t * Φ t
    have ha_nn : ∀ t : ℕ, 0 ≤ a t := fun t ↦ mul_nonneg (pow_nonneg h1p_pos.le _) (hΦ_nn t)
    have ha_step : ∀ t : ℕ, a (t + 1) ≤ q * a t + (1 - (p : ℝ)) ^ (t + 1) * C := fun t ↦ by
      have hm := mul_le_mul_of_nonneg_left (hΦ_step t) (pow_nonneg h1p_pos.le (t + 1))
      refine hm.trans_eq ?_
      dsimp only [a, q]
      rw [pow_succ']
      ring
    have hbound : ∀ N : ℕ, ∑ t ∈ Finset.range N, a t ≤ (Φ 0 + C / (p : ℝ)) / (1 - q) := fun N ↦ by
      have hsum_step : ∑ t ∈ Finset.range N, a (t + 1) ≤
          q * ∑ t ∈ Finset.range N, a t + C * ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ (t + 1) := by
        have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.range N) ↦ ha_step t
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hs
        linarith
      have hlhs : ∑ t ∈ Finset.range N, a t - Φ 0 ≤ ∑ t ∈ Finset.range N, a (t + 1) := by
        have h1 := Finset.sum_range_succ' a N
        have h2 := Finset.sum_range_succ a N
        have ha0 : a 0 = Φ 0 := by simp [a]
        linarith [ha_nn N]
      have hp_geo : ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ (t + 1) ≤ (p : ℝ)⁻¹ := by
        have hterm : ∀ t : ℕ, (1 - (p : ℝ)) ^ (t + 1) ≤ (1 - (p : ℝ)) ^ t := fun t ↦ by
          rw [pow_succ']
          exact mul_le_of_le_one_left (pow_nonneg h1p_pos.le _) (sub_le_self _ hp_pos.le)
        have hle1 : ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ (t + 1) ≤
            ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ t := Finset.sum_le_sum fun t _ ↦ hterm t
        have hmul_p : (p : ℝ) * ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ t =
            1 - (1 - (p : ℝ)) ^ N := by
          rw [Finset.mul_sum]
          have hdiff : ∀ t : ℕ, (p : ℝ) * (1 - (p : ℝ)) ^ t =
              (1 - (p : ℝ)) ^ t - (1 - (p : ℝ)) ^ (t + 1) := fun t ↦ by
            rw [pow_succ']
            ring
          simp_rw [hdiff]
          rw [Finset.sum_range_sub' (fun t ↦ (1 - (p : ℝ)) ^ t) N, pow_zero]
        have hle2 : ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ t ≤ (p : ℝ)⁻¹ := by
          have h1n : (p : ℝ) * ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ t ≤ 1 := by
            linarith [pow_nonneg h1p_pos.le N]
          exact (le_div_iff₀ hp_pos).mpr (by linarith) |>.trans_eq (one_div _)
        exact hle1.trans hle2
      have hC_geo : C * ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ (t + 1) ≤ C / (p : ℝ) := by
        calc C * ∑ t ∈ Finset.range N, (1 - (p : ℝ)) ^ (t + 1)
            ≤ C * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hp_geo hC_nn
          _ = C / (p : ℝ) := by rw [div_eq_mul_inv]
      have h1qS : (1 - q) * ∑ t ∈ Finset.range N, a t ≤ Φ 0 + C / (p : ℝ) := by
        linarith [hlhs, hsum_step, hC_geo]
      exact (le_div_iff₀ h1q_pos).mpr (by linarith)
    have hsum_a : Summable a := summable_of_sum_range_le ha_nn hbound
    exact (hsum_a.mul_left (p : ℝ)).congr fun t ↦ by dsimp only [a]; ring

/-- Integrability of `innerConsensusErr` under `geometricMeasure p`. -/
theorem integrable_geometric_innerConsensusErr [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1) :
    Integrable (innerConsensusErr P η hη.le M b w0 sInit muVec) (geometricMeasure p) := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_minimizer P
  have hsum := inner_geometric_summable P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
    hp hp_bound hρ hJρ xStar hxStar
  dsimp only at hsum
  have hΦ_int : Integrable (fun k : ℕ ↦
      ((1 - (p : ℝ) / 8) / (2 * η)) * (∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)‖ ^ 2
        ∂unifTapeMeasure (k + 1) m b n) +
        2 * innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec k)
      (geometricMeasure p) := by
    refine (integrable_geom_iff_int hp).mpr (hsum.congr fun t ↦ ?_)
    have hU_nn : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ sq_nonneg _
    have hZ_nn : 0 ≤ innerConsensusErr P η hη.le M b w0 sInit muVec t :=
      innerConsensusErr_nonneg ..
    have h1p8_nn : 0 ≤ (1 - (p : ℝ) / 8) / (2 * η) := by
      have : 0 ≤ 1 - (p : ℝ) / 8 := by linarith [p.2.2]
      positivity
    have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
    have hnn : 0 ≤ ((1 - (p : ℝ) / 8) / (2 * η)) * (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n) +
        2 * innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec t := by positivity
    rw [Real.norm_of_nonneg hnn]
  have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
  refine ((hΦ_int.const_mul (2 * innerJ P b η)⁻¹).mono'
    MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_))
  have hZ_nn : 0 ≤ innerConsensusErr P η hη.le M b w0 sInit muVec t :=
    innerConsensusErr_nonneg ..
  have hU_nn : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖xStar - TauCeti.finiteMean ℝ
        (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
      ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ sq_nonneg _
  have h1p8_nn : 0 ≤ (1 - (p : ℝ) / 8) / (2 * η) := by
    have : 0 ≤ 1 - (p : ℝ) / 8 := by linarith [p.2.2]
    positivity
  rw [Real.norm_of_nonneg hZ_nn]
  have hle : 2 * innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec t ≤
      ((1 - (p : ℝ) / 8) / (2 * η)) * (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n) +
        2 * innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec t := by
    linarith [mul_nonneg h1p8_nn hU_nn]
  have hm := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 * innerJ P b η)⁻¹)
  refine hm.trans_eq' ?_
  field_simp [hJ_pos.ne']

/-- Integrability of `𝔼_ξ[‖u - w̄^t‖²]` under `geometricMeasure p` for any `u : H`. -/
theorem integrable_geometric_innerWMean_dist_sq [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1)
    (u : H) :
    Integrable (fun t : ℕ ↦
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖u - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n) (geometricMeasure p) := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_minimizer P
  have hsum := inner_geometric_summable P hη hηL M hb w0 sInit muVec hmean_s hmean_mu
    hp hp_bound hρ hJρ xStar hxStar
  dsimp only at hsum
  have h1p8_pos : 0 < (1 - (p : ℝ) / 8) / (2 * η) := by
    have : 0 < 1 - (p : ℝ) / 8 := by linarith [p.2.2]
    positivity
  have hJ_pos : 0 < innerJ P b η := innerJ_pos P b hη
  have hΦ_int : Integrable (fun k : ℕ ↦
      ((1 - (p : ℝ) / 8) / (2 * η)) * (∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)‖ ^ 2
        ∂unifTapeMeasure (k + 1) m b n) +
        2 * innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec k)
      (geometricMeasure p) := by
    refine (integrable_geom_iff_int hp).mpr (hsum.congr fun t ↦ ?_)
    have hU_nn : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ sq_nonneg _
    have hZ_nn : 0 ≤ innerConsensusErr P η hη.le M b w0 sInit muVec t :=
      innerConsensusErr_nonneg ..
    have hnn : 0 ≤ ((1 - (p : ℝ) / 8) / (2 * η)) * (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n) +
        2 * innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec t := by positivity
    rw [Real.norm_of_nonneg hnn]
  have hxStar_int : Integrable (fun k : ℕ ↦
      ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) k)‖ ^ 2
        ∂unifTapeMeasure (k + 1) m b n) (geometricMeasure p) := by
    refine (hΦ_int.const_mul (((1 - (p : ℝ) / 8) / (2 * η))⁻¹)).mono'
      MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
    have hU_nn : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ sq_nonneg _
    have hZ_nn : 0 ≤ innerConsensusErr P η hη.le M b w0 sInit muVec t :=
      innerConsensusErr_nonneg ..
    rw [Real.norm_of_nonneg hU_nn]
    have hle : ((1 - (p : ℝ) / 8) / (2 * η)) * (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n) ≤
        ((1 - (p : ℝ) / 8) / (2 * η)) * (∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          ‖xStar - TauCeti.finiteMean ℝ
            (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
          ∂unifTapeMeasure (t + 1) m b n) +
          2 * innerJ P b η * innerConsensusErr P η hη.le M b w0 sInit muVec t := by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * innerJ P b η) hZ_nn]
    have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h1p8_pos.le)
    have h8p : (8 : ℝ) - (p : ℝ) ≠ 0 := by linarith [p.2.2]
    refine hm.trans_eq' ?_
    field_simp [h1p8_pos.ne', h8p]
  refine ((hxStar_int.const_mul 2).add (integrable_const (2 * ‖u - xStar‖ ^ 2))).mono'
    MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
  have := isProbabilityMeasure_unifTapeMeasure (t + 1) m b P.hn
  have hnn : 0 ≤ ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖u - TauCeti.finiteMean ℝ
        (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2
      ∂unifTapeMeasure (t + 1) m b n := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have hpt : ∀ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      ‖u - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2 ≤
        2 * ‖xStar - TauCeti.finiteMean ℝ
          (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)‖ ^ 2 +
        2 * ‖u - xStar‖ ^ 2 := fun ξ ↦ by
    set y := TauCeti.finiteMean ℝ (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t)
    have hid : u - y = (u - xStar) + (xStar - y) := by abel
    rw [hid]
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u - xStar) (xStar - y)) 2
    nlinarith [sq_nonneg (‖u - xStar‖ - ‖xStar - y‖)]
  have hm := integral_mono (μ := unifTapeMeasure (t + 1) m b n)
    Integrable.of_finite Integrable.of_finite hpt
  rw [integral_add Integrable.of_finite (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hm
  exact hm

/-- Integrability of `𝔼_ξ[‖w̄^t - w̄^0‖²]` under `geometricMeasure p`. -/
theorem integrable_geometric_innerWMean_disp_sq [CompleteSpace H] (P : ProblemSpec H m n)
    {η : ℝ} (hη : 0 < η) (hηL : η ≤ 1 / (4 * P.L)) (M : ℕ) {b : ℕ} (hb : 0 < b)
    (w0 sInit muVec : PiLp 2 fun _ : Fin m ↦ H)
    (hmean_s : TauCeti.finiteMean ℝ sInit = TauCeti.finiteMean ℝ muVec)
    (hmean_mu : TauCeti.finiteMean ℝ muVec = (m : ℝ)⁻¹ • ∑ i : Fin m, localGrad P i (w0 i))
    {p : unitInterval} (hp : p ≠ 0)
    (hp_bound : 64 * P.ℓ₁ * P.ℓ₂ * η ^ 2 ≤ (b : ℝ) * (p : ℝ))
    (hρ : fastMixRate P.hW_gm M ^ 2 * (40 + 128 * η ^ 2 * P.ℓ₂ ^ 2) ≤ 1)
    (hJρ : 16 * (b : ℝ) * (m : ℝ) * η * innerJ P b η * fastMixRate P.hW_gm M ^ 2 ≤ 1) :
    Integrable (fun t : ℕ ↦
      ∫ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        ‖TauCeti.finiteMean ℝ
            (innerW P η hη.le M b w0 sInit muVec (padTape P.hn ξ) t) -
          TauCeti.finiteMean ℝ w0‖ ^ 2
        ∂unifTapeMeasure (t + 1) m b n) (geometricMeasure p) := by
  have hint := integrable_geometric_innerWMean_dist_sq P hη hηL M hb w0 sInit muVec
    hmean_s hmean_mu hp hp_bound hρ hJρ (TauCeti.finiteMean ℝ w0)
  refine hint.congr (ae_of_all _ fun t ↦ integral_congr_ae (ae_of_all _ fun ξ ↦ ?_))
  dsimp only
  rw [norm_sub_rev]

end InnerIntegrability

end Papers.arxiv_2402_02356

end
