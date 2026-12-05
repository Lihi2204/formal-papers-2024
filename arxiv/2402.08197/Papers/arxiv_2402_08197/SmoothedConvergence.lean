/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoli Ivanov, Sergiy Shelyag, "Explicit
   Periodic Solutions in a Delay Differential Equation", arXiv:2402.08197,
   https://arxiv.org/abs/2402.08197. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2402_08197.Defs
public import Papers.arxiv_2402_08197.ExplicitPeriodic
public import Papers.arxiv_2402_08197.SmoothedPeriodic
public import Papers.arxiv_2402_08197.StepMethod

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Convergence and Repaired Persistence for Smoothed Periodic Solutions

Defines the unified solution family `smoothedFamily` (`δ = 0` gives `fixedPeriodicSol`, `δ > 0`
gives `smoothedFixedPeriodicSol`), proves an explicit `O(δ)` uniform error bound on `ℝ`, proves
uniform convergence `sup_{t ∈ ℝ} |x_δ(t) - x_*(t)| → 0` as `δ → 0⁺`, proves the repaired Theorem 2
(`theorem2_repaired`) under `FixedShapeAdmissible`, and records the counterexample at
`(4, 1, 5 / 2, 1 / 2)` (`literal_theorem2_counterexample`).

## Main declarations

* `Papers.arxiv_2402_08197.smoothedFamily`, `Papers.arxiv_2402_08197.smoothedFamily_def`,
  `Papers.arxiv_2402_08197.smoothedFamily_apply`,
  `Papers.arxiv_2402_08197.smoothedFamily_zero`,
  `Papers.arxiv_2402_08197.smoothedFamily_of_ne_zero`.
* `Papers.arxiv_2402_08197.smoothedFixedPeriodicSol_sub_fixedPeriodicSol_le`,
  `Papers.arxiv_2402_08197.bddAbove_abs_smoothedFamily_sub`,
  `Papers.arxiv_2402_08197.sSup_abs_smoothedFamily_sub_le`,
  `Papers.arxiv_2402_08197.tendsto_sSup_smoothedFamily_sub`,
  `Papers.arxiv_2402_08197.theorem2_repaired`.
* `Papers.arxiv_2402_08197.literal_theorem2_counterexample_exists`,
  `Papers.arxiv_2402_08197.literal_theorem2_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2402.08197`), Subsection `\label{Smooth}`
  (lines 245--261): Theorem `\label{Thm2}` (`smoothedFamily`, `tendsto_sSup_smoothedFamily_sub`,
  `theorem2_repaired`).

## Formalization Notes

* `\label{Thm2}` (`main.tex:247--253`) inherits the hypotheses of `\label{Thm1}` without
  requiring `t₁* + 2 < p₁ < t₁* + 3 < p₁ + p₂`; refuted at `(4, 1, 5 / 2, 1 / 2)` by
  `literal_theorem2_counterexample`.
-/

public section

namespace Papers.arxiv_2402_08197

open Filter Set intervalIntegral
open MeasureTheory (volume)
open scoped Topology

/-! ### 1. Unified Parameterized Solution Family `smoothedFamily` -/

/-- Unified family of `(p₁ + p₂)`-periodic solutions parameterized by smoothing scale `δ`:
equals `fixedPeriodicSol` at `δ = 0` and `smoothedFixedPeriodicSol` for `δ ≠ 0`. -/
noncomputable def smoothedFamily (a₁ a₂ p₁ p₂ δ : ℝ) : ℝ → ℝ :=
  if δ = 0 then fixedPeriodicSol a₁ a₂ p₁ p₂ else smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ

/-- Definitional unfolding of `smoothedFamily`. -/
theorem smoothedFamily_def (a₁ a₂ p₁ p₂ δ : ℝ) :
    smoothedFamily a₁ a₂ p₁ p₂ δ =
      if δ = 0 then fixedPeriodicSol a₁ a₂ p₁ p₂ else smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ := by
  unfold smoothedFamily; rfl

/-- Pointwise evaluation of `smoothedFamily`. -/
theorem smoothedFamily_apply (a₁ a₂ p₁ p₂ δ t : ℝ) :
    smoothedFamily a₁ a₂ p₁ p₂ δ t =
      if δ = 0 then fixedPeriodicSol a₁ a₂ p₁ p₂ t
      else smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ t := by
  rw [smoothedFamily_def]; split_ifs <;> rfl

/-- At `δ = 0`, `smoothedFamily` reduces to `fixedPeriodicSol`. -/
@[simp]
theorem smoothedFamily_zero (a₁ a₂ p₁ p₂ : ℝ) :
    smoothedFamily a₁ a₂ p₁ p₂ 0 = fixedPeriodicSol a₁ a₂ p₁ p₂ := by
  rw [smoothedFamily_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- For `δ ≠ 0`, `smoothedFamily` reduces to `smoothedFixedPeriodicSol`. -/
theorem smoothedFamily_of_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (a₁ a₂ p₁ p₂ : ℝ) :
    smoothedFamily a₁ a₂ p₁ p₂ δ = smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ := by
  rw [smoothedFamily_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hδ

/-! ### 2. Explicit `O(δ)` Uniform Error Bound -/

private lemma lipschitz_glue {f : ℝ → ℝ} {L c u v : ℝ}
    (h1 : ∀ {x y : ℝ}, u ≤ x → x ≤ y → y ≤ c → |f y - f x| ≤ L * (y - x))
    (h2 : ∀ {x y : ℝ}, c ≤ x → x ≤ y → y ≤ v → |f y - f x| ≤ L * (y - x))
    (huv : u ≤ v) : |f v - f u| ≤ L * (v - u) := by
  rcases le_or_gt v c with hvc | hcv
  · exact h1 le_rfl huv hvc
  rcases le_or_gt c u with hcu | huc
  · exact h2 hcu huv le_rfl
  have ha := h1 le_rfl huc.le le_rfl; have hb := h2 le_rfl hcv.le le_rfl
  calc |f v - f u| = |(f v - f c) + (f c - f u)| := by ring_nf
    _ ≤ |f v - f c| + |f c - f u| := abs_add_le _ _
    _ ≤ L * (v - c) + L * (c - u) := add_le_add hb ha
    _ = L * (v - u) := by ring

private lemma explicitPiece_time_lipschitz {a₁ a₂ p₁ h : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (ha₂₁ : a₂ ≤ a₁) (h1 : firstZero a₁ h + 1 < p₁) (hp₁ : p₁ < firstZero a₁ h + 3)
    {u v : ℝ} (huv : u ≤ v) :
    |explicitPiece a₁ a₂ p₁ h v - explicitPiece a₁ a₂ p₁ h u| ≤ a₁ * (v - u) := by
  let t₁ := firstZero a₁ h
  have seg1 : ∀ {x y : ℝ}, x ≤ y → y ≤ t₁ + 1 →
      |explicitPiece a₁ a₂ p₁ h y - explicitPiece a₁ a₂ p₁ h x| ≤ a₁ * (y - x) :=
    fun {x y} hxy hy ↦ by
      rw [explicitPiece_of_le_t1_add_one hy, explicitPiece_of_le_t1_add_one (hxy.trans hy),
        show h - a₁ * y - (h - a₁ * x) = -(a₁ * (y - x)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg ha₁.le (sub_nonneg.mpr hxy))]
  have seg2 : ∀ {x y : ℝ}, t₁ + 1 ≤ x → x ≤ y → y ≤ p₁ →
      |explicitPiece a₁ a₂ p₁ h y - explicitPiece a₁ a₂ p₁ h x| ≤ a₁ * (y - x) :=
    fun {x y} hx hxy hy ↦ by
      rw [explicitPiece_of_mem_Icc_two ha₁.ne' ⟨hx.trans hxy, hy⟩,
        explicitPiece_of_mem_Icc_two ha₁.ne' ⟨hx, hxy.trans hy⟩,
        show -h + a₁ * y - 2 * a₁ - (-h + a₁ * x - 2 * a₁) = a₁ * (y - x) by ring,
        abs_of_nonneg (mul_nonneg ha₁.le (sub_nonneg.mpr hxy))]
  have seg3 : ∀ {x y : ℝ}, p₁ ≤ x → x ≤ y → y ≤ t₁ + 3 →
      |explicitPiece a₁ a₂ p₁ h y - explicitPiece a₁ a₂ p₁ h x| ≤ a₁ * (y - x) :=
    fun {x y} hx hxy hy ↦ by
      rw [explicitPiece_of_mem_Icc_three h1 ⟨hx.trans hxy, hy⟩, explicitPiece_of_mem_Icc_three h1
        ⟨hx, hxy.trans hy⟩, show valAtP1 a₁ p₁ h + a₂ * (y - p₁) - (valAtP1 a₁ p₁ h + a₂ * (x - p₁))
        = a₂ * (y - x) by ring, abs_of_nonneg (mul_nonneg ha₂.le (sub_nonneg.mpr hxy))]
      exact mul_le_mul_of_nonneg_right ha₂₁ (sub_nonneg.mpr hxy)
  have seg4 : ∀ {x y : ℝ}, t₁ + 3 ≤ x → x ≤ y →
      |explicitPiece a₁ a₂ p₁ h y - explicitPiece a₁ a₂ p₁ h x| ≤ a₁ * (y - x) :=
    fun {x y} hx hxy ↦ by
      rw [explicitPiece_of_ge_t1_add_three ha₁.ne' hp₁ (hx.trans hxy),
        explicitPiece_of_ge_t1_add_three ha₁.ne' hp₁ hx, show valAtPeak a₁ a₂ p₁ h -
        a₂ * (y - (t₁ + 3)) - (valAtPeak a₁ a₂ p₁ h - a₂ * (x - (t₁ + 3))) = -(a₂ * (y - x)) by
        ring, abs_neg, abs_of_nonneg (mul_nonneg ha₂.le (sub_nonneg.mpr hxy))]
      exact mul_le_mul_of_nonneg_right ha₂₁ (sub_nonneg.mpr hxy)
  exact lipschitz_glue (fun _ hxy hy ↦ lipschitz_glue (fun _ h1' h2' ↦ seg1 h1' h2')
      (fun h1' h2' h3' ↦ seg2 h1' h2' (h3'.trans hy)) hxy) (fun hx hxy _ ↦ lipschitz_glue
      (fun h1' h2' h3' ↦ seg3 (hx.trans h1') h2' h3') (fun h1' h2' _ ↦ seg4 h1' h2') hxy) huv

private lemma smoothedPiece_sub_eq_integral {a₁ a₂ p₁ p₂ δ h u v : ℝ}
    (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁) (hp₁ : 2 * δ < p₁) (hp₂ : 2 * δ < p₂) :
    smoothedPiece a₁ a₂ p₁ p₂ δ h v - smoothedPiece a₁ a₂ p₁ p₂ δ h u =
      ∫ s in u..v, aDelta a₁ a₂ p₁ p₂ δ s *
        baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) := by
  have hc : Continuous (fun s ↦ aDelta a₁ a₂ p₁ p₂ δ s *
      baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h)) :=
    (continuous_aDelta (a₁ := a₁) (a₂ := a₂) hδ hp₁ hp₂).mul
      ((continuous_baseDrive hδ ha₁ hδa).comp (continuous_sub_right _))
  rw [smoothedPiece_apply, smoothedPiece_apply, add_sub_add_left_eq_sub, sub_eq_iff_eq_add',
    integral_add_adjacent_intervals (hc.intervalIntegrable 0 u) (hc.intervalIntegrable u v)]

private lemma smoothedPiece_time_lipschitz {a₁ a₂ p₁ p₂ δ h u v : ℝ}
    (hδ : 0 < δ) (ha₂ : 0 < a₂) (ha₂₁ : a₂ ≤ a₁) (hδa : δ < a₁)
    (hp₁ : 2 * δ < p₁) (hp₂ : 2 * δ < p₂) (huv : u ≤ v) :
    |smoothedPiece a₁ a₂ p₁ p₂ δ h v - smoothedPiece a₁ a₂ p₁ p₂ δ h u| ≤ a₁ * (v - u) := by
  have ha₁ : 0 < a₁ := ha₂.trans_le ha₂₁
  let g : ℝ → ℝ := fun s ↦ aDelta a₁ a₂ p₁ p₂ δ s *
    baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h)
  have hc : Continuous g := (continuous_aDelta (a₁ := a₁) (a₂ := a₂) hδ hp₁ hp₂).mul
    ((continuous_baseDrive hδ ha₁ hδa).comp (continuous_sub_right _))
  have hint_bd : ∫ s in u..v, |g s| ≤ ∫ _ in u..v, a₁ :=
    integral_mono_on huv (hc.abs.intervalIntegrable u v) (continuous_const.intervalIntegrable u v)
      fun s _ ↦ by
        have hm := aDelta_mem_Icc ha₂₁ hδ hp₁ hp₂ s
        dsimp [g]; rw [abs_mul]
        exact (mul_le_mul (abs_le.mpr ⟨by linarith [hm.1], hm.2⟩)
          (abs_baseDrive_le_one hδ ha₁ hδa _) (abs_nonneg _) ha₁.le).trans_eq (mul_one a₁)
  rw [smoothedPiece_sub_eq_integral hδ ha₁ hδa hp₁ hp₂]
  exact (abs_integral_le_integral_abs huv).trans
    (hint_bd.trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]))

private lemma smoothedPiece_sub_eq_const_mul {a₁ a₂ p₁ p₂ δ h u t c : ℝ}
    (hδ : 0 < δ) (ha₁ : 0 < a₁) (hδa : δ < a₁) (hp₁ : 2 * δ < p₁) (hp₂ : 2 * δ < p₂)
    (hut : u ≤ t) (hcongr : ∀ s ∈ Icc u t,
      aDelta a₁ a₂ p₁ p₂ δ s * baseDrive δ a₁ (s - smoothedFirstZero a₁ a₂ δ h) = c) :
    smoothedPiece a₁ a₂ p₁ p₂ δ h t - smoothedPiece a₁ a₂ p₁ p₂ δ h u = c * (t - u) := by
  rw [smoothedPiece_sub_eq_integral hδ ha₁ hδa hp₁ hp₂,
    integral_congr fun s hs ↦ hcongr s (uIcc_of_le hut ▸ hs), integral_const, smul_eq_mul, mul_comm]

private lemma err_step_right {f g : ℝ → ℝ} {a₁ u t E B : ℝ}
    (hf : |f t - f u| ≤ a₁ * (t - u)) (hg : |g t - g u| ≤ a₁ * (t - u))
    (hu : |f u - g u| ≤ E) (hB : 2 * a₁ * (t - u) ≤ B) : |f t - g t| ≤ E + B := by
  have h1 : |f t - g t| ≤ |(f t - f u) + (f u - g u)| + |g t - g u| :=
    (show f t - g t = (f t - f u) + (f u - g u) - (g t - g u) by ring) ▸ abs_sub _ _
  have h2 := abs_add_le (f t - f u) (f u - g u); linarith

private lemma err_step_left {f g : ℝ → ℝ} {a₁ t u E B : ℝ}
    (hf : |f u - f t| ≤ a₁ * (u - t)) (hg : |g u - g t| ≤ a₁ * (u - t))
    (hu : |f u - g u| ≤ E) (hB : 2 * a₁ * (u - t) ≤ B) : |f t - g t| ≤ E + B := by
  have h1 : |f t - g t| ≤ |-(f u - f t) + (f u - g u)| + |g u - g t| :=
    (show f t - g t = -(f u - f t) + (f u - g u) + (g u - g t) by ring) ▸ abs_add_le _ _
  have h2 := abs_add_le (-(f u - f t)) (f u - g u); rw [abs_neg] at h2; linarith

private lemma smoothedPiece_sub_explicitPiece_le {a₁ a₂ p₁ p₂ δ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂)
    (hadm : SmoothedShapeAdmissible a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ))
    {t : ℝ} (ht : t ∈ Icc 0 (p₁ + p₂)) :
    |smoothedPiece a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ) t -
        explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂) t| ≤ (6 * a₁ + 4) * δ := by
  set hδv := smoothedFixedHeight a₁ a₂ p₁ p₂ δ
  obtain ⟨hδ, ha₂, ha₂₁, h2δa, hp₁, hp₂, ht1_lo, ht2_p1, hp1_t3, ht3_T, _⟩ :=
    (smoothedShapeAdmissible_iff _ _ _ _ _ _).mp hadm
  have ha₁ : 0 < a₁ := ha₂.trans ha₂₁
  have hδa : δ < a₁ := by linarith
  have hdiv : 0 < δ / a₁ := div_pos hδ ha₁
  set hStar := fixedHeight a₁ a₂ p₁ p₂
  set t₁ := firstZero a₁ hStar
  have ht1_eq : smoothedFirstZero a₁ a₂ δ hδv = t₁ := by
    dsimp [hδv, t₁]; rw [smoothedFirstZero_apply, smoothedFixedHeight_apply, firstZero_apply]; ring
  rw [ht1_eq] at ht1_lo ht2_p1 hp1_t3 ht3_T
  have hat1 : a₁ * t₁ = hStar := by dsimp [t₁]; rw [firstZero_apply]; field_simp
  let f := smoothedPiece a₁ a₂ p₁ p₂ δ hδv; let g := explicitPiece a₁ a₂ p₁ hStar
  have hLipF : ∀ {u v : ℝ}, u ≤ v → |f v - f u| ≤ a₁ * (v - u) := fun huv ↦
    smoothedPiece_time_lipschitz hδ ha₂ ha₂₁.le hδa hp₁ hp₂ huv
  have hLipG : ∀ {u v : ℝ}, u ≤ v → |g v - g u| ≤ a₁ * (v - u) := fun huv ↦
    explicitPiece_time_lipschitz ha₁ ha₂ ha₂₁.le (by linarith [hAdm.t1_add_two_lt_p1])
      hAdm.p1_lt_t1_add_three huv
  have heq_left : ∀ s ∈ Icc δ (t₁ + 1 - δ / a₁), f s = g s := fun s hs ↦ by
    have hsm := smoothedPiece_eq_left hadm (show s ∈ Icc δ (smoothedFirstZero a₁ a₂ δ hδv +
      1 - δ / a₁) from ht1_eq.symm ▸ hs)
    have hex := explicitPiece_of_le_t1_add_one (a₂ := a₂) (p₁ := p₁) (h := hStar)
      (by change s ≤ t₁ + 1; linarith [hs.2, hdiv])
    dsimp only [f, g]; rw [hsm, hex, ht1_eq, mul_sub, hat1]
  have heq_right : ∀ s ∈ Icc (t₁ + 1 + δ / a₁) (p₁ - δ), f s = g s := fun s hs ↦ by
    have hsm := smoothedPiece_eq_right hadm (show s ∈ Icc (smoothedFirstZero a₁ a₂ δ hδv +
      1 + δ / a₁) (p₁ - δ) from ht1_eq.symm ▸ hs)
    have hex := explicitPiece_of_mem_Icc_two (a₂ := a₂) (p₁ := p₁) (h := hStar) ha₁.ne'
      ⟨by change t₁ + 1 ≤ s; linarith [hs.1, hdiv], by linarith [hs.2, hδ]⟩
    dsimp only [f, g]; rw [hsm, hex, ht1_eq]; linarith [hat1]
  have h_mid1 : ∀ s ∈ Icc (t₁ + 1 - δ / a₁) (t₁ + 1 + δ / a₁), |f s - g s| ≤ 4 * δ := fun s hs ↦ by
    have h0 : |f (t₁ + 1 - δ / a₁) - g (t₁ + 1 - δ / a₁)| ≤ 0 := by
      rw [heq_left _ ⟨by linarith [ht1_lo], le_rfl⟩, sub_self, abs_zero]
    exact (err_step_right (hLipF hs.1) (hLipG hs.1) h0 ((mul_le_mul_of_nonneg_left
      (show s - (t₁ + 1 - δ / a₁) ≤ 2 * (δ / a₁) by linarith [hs.2]) (by positivity)).trans_eq
      (by field_simp; norm_num))).trans_eq (zero_add _)
  have h_mid2 : ∀ s ∈ Icc (p₁ - δ) (p₁ + δ), |f s - g s| ≤ 4 * a₁ * δ := fun s hs ↦ by
    have h0 : |f (p₁ - δ) - g (p₁ - δ)| ≤ 0 := by
      rw [heq_right _ ⟨by linarith [ht2_p1], le_rfl⟩, sub_self, abs_zero]
    exact (err_step_right (hLipF hs.1) (hLipG hs.1) h0 ((mul_le_mul_of_nonneg_left
      (show s - (p₁ - δ) ≤ 2 * δ by linarith [hs.2]) (by positivity)).trans_eq
      (by ring))).trans_eq (zero_add _)
  have h_reg5 : ∀ s ∈ Icc (p₁ + δ) (t₁ + 3 - δ / a₁), |f s - g s| ≤ 4 * a₁ * δ := fun s hs ↦ by
    have hconst := smoothedPiece_sub_eq_const_mul hδ ha₁ hδa hp₁ hp₂ hs.1 (h := hδv) (c := a₂)
      fun r hr ↦ by
        rw [ht1_eq, aDelta_of_mem_Icc_right hδ hp₁ hp₂ ⟨hr.1, by linarith [hr.2, hs.2, ht3_T,
          hdiv]⟩, baseDrive_of_mem_Icc_top hδ ha₁ hδa ⟨by linarith [hr.1, ht2_p1, hδ],
            by linarith [hr.2, hs.2]⟩, mul_one]
    have hg_s : g s - g (p₁ + δ) = a₂ * (s - (p₁ + δ)) := by
      dsimp only [g]
      rw [explicitPiece_of_mem_Icc_three (p₁ := p₁) (by linarith [hAdm.t1_add_two_lt_p1])
          ⟨by linarith [hs.1], by change s ≤ t₁ + 3; linarith [hs.2, hdiv]⟩,
        explicitPiece_of_mem_Icc_three (p₁ := p₁) (by linarith [hAdm.t1_add_two_lt_p1])
          ⟨by linarith, by change p₁ + δ ≤ t₁ + 3; linarith [hp1_t3, hdiv]⟩]; ring
    change f s - f (p₁ + δ) = a₂ * (s - (p₁ + δ)) at hconst
    rw [show f s - g s = f (p₁ + δ) - g (p₁ + δ) by linarith]
    exact h_mid2 (p₁ + δ) ⟨by linarith, le_rfl⟩
  have h_mid3 : ∀ s ∈ Icc (t₁ + 3 - δ / a₁) (t₁ + 3 + δ / a₁),
      |f s - g s| ≤ (4 * a₁ + 4) * δ := fun s hs ↦
    (err_step_right (hLipF hs.1) (hLipG hs.1) (h_reg5 _ ⟨by linarith [hp1_t3], le_rfl⟩)
      ((mul_le_mul_of_nonneg_left (show s - (t₁ + 3 - δ / a₁) ≤ 2 * (δ / a₁) by
        linarith [hs.2]) (by positivity)).trans_eq (show 2 * a₁ * (2 * (δ / a₁)) = 4 * δ by
        field_simp; ring))).trans_eq (by ring)
  have h_reg7 : ∀ s ∈ Icc (t₁ + 3 + δ / a₁) (p₁ + p₂ - δ),
      |f s - g s| ≤ (4 * a₁ + 4) * δ := fun s hs ↦ by
    have hconst := smoothedPiece_sub_eq_const_mul hδ ha₁ hδa hp₁ hp₂ hs.1 (h := hδv) (c := -a₂)
      fun r hr ↦ by
        rw [ht1_eq, aDelta_of_mem_Icc_right hδ hp₁ hp₂ ⟨by linarith [hr.1, hp1_t3, hdiv],
          hr.2.trans hs.2⟩, baseDrive_of_ge hδ ha₁ hδa (by linarith [hr.1])]; ring
    have hg_s : g s - g (t₁ + 3 + δ / a₁) = -a₂ * (s - (t₁ + 3 + δ / a₁)) := by
      dsimp only [g]
      rw [explicitPiece_of_ge_t1_add_three (a₂ := a₂) (p₁ := p₁) ha₁.ne' hAdm.p1_lt_t1_add_three
          (by change t₁ + 3 ≤ s; linarith [hs.1, hdiv]),
        explicitPiece_of_ge_t1_add_three (a₂ := a₂) (p₁ := p₁) ha₁.ne' hAdm.p1_lt_t1_add_three
          (by change t₁ + 3 ≤ t₁ + 3 + δ / a₁; linarith [hdiv])]; ring
    change f s - f (t₁ + 3 + δ / a₁) = -a₂ * (s - (t₁ + 3 + δ / a₁)) at hconst
    rw [show f s - g s = f (t₁ + 3 + δ / a₁) - g (t₁ + 3 + δ / a₁) by linarith]
    exact h_mid3 (t₁ + 3 + δ / a₁) ⟨by linarith [hdiv], le_rfl⟩
  change |f t - g t| ≤ (6 * a₁ + 4) * δ
  rcases le_or_gt t δ with h0 | h0
  · have hδ_eq : |f δ - g δ| ≤ 0 := by
      rw [heq_left δ ⟨le_rfl, by linarith [ht1_lo]⟩, sub_self, abs_zero]
    exact (err_step_left (hLipF h0) (hLipG h0) hδ_eq (mul_le_mul_of_nonneg_left
      (show δ - t ≤ δ by linarith [ht.1]) (by positivity))).trans (by nlinarith)
  rcases le_or_gt t (t₁ + 1 - δ / a₁) with h1 | h1
  · rw [heq_left t ⟨h0.le, h1⟩, sub_self, abs_zero]; positivity
  rcases le_or_gt t (t₁ + 1 + δ / a₁) with h2 | h2
  · exact (h_mid1 t ⟨h1.le, h2⟩).trans (by nlinarith)
  rcases le_or_gt t (p₁ - δ) with h3 | h3
  · rw [heq_right t ⟨h2.le, h3⟩, sub_self, abs_zero]; positivity
  rcases le_or_gt t (p₁ + δ) with h4 | h4
  · exact (h_mid2 t ⟨h3.le, h4⟩).trans (by nlinarith)
  rcases le_or_gt t (t₁ + 3 - δ / a₁) with h5 | h5
  · exact (h_reg5 t ⟨h4.le, h5⟩).trans (by nlinarith)
  rcases le_or_gt t (t₁ + 3 + δ / a₁) with h6 | h6
  · exact (h_mid3 t ⟨h5.le, h6⟩).trans (by nlinarith)
  rcases le_or_gt t (p₁ + p₂ - δ) with h7 | h7
  · exact (h_reg7 t ⟨h6.le, h7⟩).trans (by nlinarith)
  · exact (err_step_right (hLipF h7.le) (hLipG h7.le) (h_reg7 _ ⟨by linarith [ht3_T], le_rfl⟩)
      (mul_le_mul_of_nonneg_left (show t - (p₁ + p₂ - δ) ≤ δ by linarith [ht.2])
      (by positivity))).trans_eq (by ring)

/-- Explicit `O(δ)` uniform error estimate on `ℝ` between `smoothedFixedPeriodicSol` and
`fixedPeriodicSol` under `FixedShapeAdmissible`. -/
theorem smoothedFixedPeriodicSol_sub_fixedPeriodicSol_le {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ t : ℝ,
      |smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ t - fixedPeriodicSol a₁ a₂ p₁ p₂ t| ≤
        (6 * a₁ + 4) * δ := by
  obtain ⟨δ₁, hδ₁, η₁, hη₁, hadm_ball⟩ := smoothedShapeAdmissible_of_fixedShapeAdmissible hAdm
  have ha₁ := hAdm.a1_pos
  have hT : 0 < p₁ + p₂ := by linarith [hAdm.p1_pos, hAdm.p2_pos]
  have hfix_ep : explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂) (p₁ + p₂) =
      explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂) 0 := by
    rw [explicitPiece_at_period ha₁.ne' hAdm.p1_lt_t1_add_three hAdm.t1_add_three_lt_period.le,
      returnMap_fixedHeight ha₁.ne' hAdm.a2_lt_a1.ne',
      explicitPiece_zero ha₁ hAdm.fixedHeight_pos.le]
  refine ⟨δ₁, hδ₁, fun δ hδ t ↦ ?_⟩
  let k : ℤ := ⌊t / (p₁ + p₂)⌋; let u : ℝ := t - (k : ℝ) * (p₁ + p₂)
  have hu : u ∈ Icc 0 (p₁ + p₂) :=
    ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / (p₁ + p₂)))],
     by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / (p₁ + p₂)))]⟩
  have hadm := hadm_ball δ hδ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ)
    (by rw [sub_self, abs_zero]; exact hη₁)
  have hfix := smoothedReturnMap_fixedHeight (p₁ := p₁) (p₂ := p₂) ha₁.ne' hAdm.a2_lt_a1.ne' δ
  have hper_sm : smoothedFixedPeriodicSol a₁ a₂ p₁ p₂ δ t =
      smoothedPiece a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ) u := by
    have hp := (periodic_periodicExtend hT.ne'
      (smoothedPiece a₁ a₂ p₁ p₂ δ (smoothedFixedHeight a₁ a₂ p₁ p₂ δ))).int_mul k u
    rw [show u + (k : ℝ) * (p₁ + p₂) = t by dsimp [u]; ring] at hp
    rw [smoothedFixedPeriodicSol_apply, smoothedPeriodic_apply, hp, ← smoothedPeriodic_apply,
      smoothedPeriodic_eq_smoothedPiece_of_mem_Icc hadm hfix hu]
  have hper_fx : fixedPeriodicSol a₁ a₂ p₁ p₂ t =
      explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂) u := by
    have hp := (periodic_periodicExtend hT.ne'
      (explicitPiece a₁ a₂ p₁ (fixedHeight a₁ a₂ p₁ p₂))).int_mul k u
    rw [show u + (k : ℝ) * (p₁ + p₂) = t by dsimp [u]; ring] at hp
    rw [fixedPeriodicSol_apply, explicitPeriodic_apply, hp,
      periodicExtend_eq_of_mem_Icc hT hfix_ep hu]
  rw [hper_sm, hper_fx]; exact smoothedPiece_sub_explicitPiece_le hAdm hadm hu

/-! ### 3. Uniform Supremum Convergence and Repaired Persistence -/

private lemma smoothedFamily_sub_le {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    ∃ δ₀ > 0, ∀ δ ∈ Icc 0 δ₀, ∀ t : ℝ,
      |smoothedFamily a₁ a₂ p₁ p₂ δ t - fixedPeriodicSol a₁ a₂ p₁ p₂ t| ≤
        (6 * a₁ + 4) * δ := by
  obtain ⟨δ₁, hδ₁, hbd⟩ := smoothedFixedPeriodicSol_sub_fixedPeriodicSol_le hAdm
  refine ⟨δ₁ / 2, by positivity, fun δ hδ t ↦ ?_⟩
  rcases eq_or_lt_of_le hδ.1 with rfl | hpos
  · rw [smoothedFamily_zero, sub_self, abs_zero, mul_zero]
  · rw [smoothedFamily_of_ne_zero hpos.ne']; exact hbd δ ⟨hpos, by linarith [hδ.2]⟩ t

/-- For `δ ∈ [0, δ₀]` (with `δ₀ > 0`), the pointwise absolute difference between
`smoothedFamily` and `fixedPeriodicSol` is bounded above on `ℝ`. -/
theorem bddAbove_abs_smoothedFamily_sub {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    ∃ δ₀ > 0, ∀ δ ∈ Icc 0 δ₀, BddAbove (range fun t : ℝ ↦
      |smoothedFamily a₁ a₂ p₁ p₂ δ t - fixedPeriodicSol a₁ a₂ p₁ p₂ t|) := by
  obtain ⟨δ₀, hδ₀, hbd⟩ := smoothedFamily_sub_le hAdm
  exact ⟨δ₀, hδ₀, fun δ hδ ↦ ⟨(6 * a₁ + 4) * δ, forall_mem_range.mpr (hbd δ hδ)⟩⟩

/-- For `δ ∈ [0, δ₀]` (with `δ₀ > 0`), the uniform supremum distance between `smoothedFamily`
and `fixedPeriodicSol` is bounded above by `(6 * a₁ + 4) * δ`. -/
theorem sSup_abs_smoothedFamily_sub_le {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    ∃ δ₀ > 0, ∀ δ ∈ Icc 0 δ₀,
      sSup (range fun t : ℝ ↦
        |smoothedFamily a₁ a₂ p₁ p₂ δ t - fixedPeriodicSol a₁ a₂ p₁ p₂ t|) ≤
        (6 * a₁ + 4) * δ := by
  obtain ⟨δ₀, hδ₀, hbd⟩ := smoothedFamily_sub_le hAdm
  exact ⟨δ₀, hδ₀, fun δ hδ ↦ csSup_le (range_nonempty _) (forall_mem_range.mpr (hbd δ hδ))⟩

/-- Under `FixedShapeAdmissible`, the uniform distance `sup_{t ∈ ℝ} |x_δ(t) - x_*(t)|` tends
to `0` as `δ → 0⁺`. -/
theorem tendsto_sSup_smoothedFamily_sub {a₁ a₂ p₁ p₂ : ℝ}
    (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    Tendsto (fun δ : ℝ ↦ sSup (range fun t : ℝ ↦
        |smoothedFamily a₁ a₂ p₁ p₂ δ t - fixedPeriodicSol a₁ a₂ p₁ p₂ t|))
      (𝓝[Ici 0] 0) (𝓝 0) := by
  obtain ⟨δ₀, hδ₀, hsup⟩ := sSup_abs_smoothedFamily_sub_le hAdm
  have hmem : Icc (0 : ℝ) δ₀ ∈ 𝓝[Ici 0] 0 :=
    mem_nhdsWithin.mpr ⟨Iio δ₀, isOpen_Iio, hδ₀, fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1.le⟩⟩
  have hlin : Tendsto (fun δ : ℝ ↦ (6 * a₁ + 4) * δ) (𝓝[Ici 0] 0) (𝓝 0) := by
    simpa only [mul_zero] using ((continuous_const_mul (6 * a₁ + 4)).continuousAt
      (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin
    (Eventually.of_forall fun _ ↦ Real.sSup_nonneg (forall_mem_range.mpr fun _ ↦ abs_nonneg _))
    (eventually_of_mem hmem hsup)

/-- Repaired smoothed persistence and uniform convergence theorem under `FixedShapeAdmissible`:
for all `δ ∈ [0, δ₀]`, `smoothedFamily` gives a `(p₁ + p₂)`-periodic, slowly oscillating,
asymptotically stable solution (`C¹` for `δ > 0`) converging uniformly on `ℝ` to
`fixedPeriodicSol` as `δ → 0⁺`. -/
theorem theorem2_repaired {a₁ a₂ p₁ p₂ : ℝ} (hAdm : FixedShapeAdmissible a₁ a₂ p₁ p₂) :
    ∃ δ₀ > 0,
      (∀ δ ∈ Icc 0 δ₀,
        IsPeriodicDDESol (aParam a₁ a₂ p₁ p₂ δ) (fParam δ) (p₁ + p₂)
          (smoothedFamily a₁ a₂ p₁ p₂ δ) ∧
        (0 < δ → IsC1PeriodicDDESol (aDelta a₁ a₂ p₁ p₂ δ) (fDelta δ) (p₁ + p₂)
          (smoothedFamily a₁ a₂ p₁ p₂ δ)) ∧
        IsSlowlyOscillating (smoothedFamily a₁ a₂ p₁ p₂ δ) ∧
        IsAsymptoticallyStablePeriodicSol (aParam a₁ a₂ p₁ p₂ δ) (fParam δ)
          (smoothedFamily a₁ a₂ p₁ p₂ δ)) ∧
      Tendsto (fun δ : ℝ ↦ sSup (range fun t : ℝ ↦
          |smoothedFamily a₁ a₂ p₁ p₂ δ t - fixedPeriodicSol a₁ a₂ p₁ p₂ t|))
        (𝓝[Ici 0] 0) (𝓝 0) := by
  obtain ⟨δ₂, hδ₂, hsm⟩ := exists_smoothedFixedPeriodicSol hAdm
  refine ⟨δ₂ / 2, by positivity, fun δ hδ ↦ ?_, tendsto_sSup_smoothedFamily_sub hAdm⟩
  rcases eq_or_lt_of_le hδ.1 with rfl | hpos
  · rw [smoothedFamily_zero, funext (aParam_zero a₁ a₂ p₁ p₂), funext fParam_zero]
    obtain ⟨hp, hso, has, _⟩ := theorem1_repaired hAdm
    exact ⟨hp, fun h ↦ absurd h (lt_irrefl 0), hso, has⟩
  · obtain ⟨hc1, hso, has⟩ := hsm δ ⟨hpos, by linarith [hδ.2]⟩
    rw [smoothedFamily_of_ne_zero hpos.ne', funext (aParam_of_ne_zero hpos.ne' a₁ a₂ p₁ p₂),
      funext (fParam_of_ne_zero hpos.ne')]
    exact ⟨hc1.isPeriodicDDESol, fun _ ↦ hc1, hso, has⟩

/-! ### 4. Literal Parameter Counterexample -/

private lemma cx_fixedHeight : fixedHeight 4 1 (5 / 2) (1 / 2) = 5 / 3 := by
  rw [fixedHeight_apply, shiftB_apply]; norm_num

private lemma cx_smoothedFixedHeight (δ : ℝ) :
    smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ = 5 / 3 - 3 / 4 * δ := by
  rw [smoothedFixedHeight_apply, cx_fixedHeight]; ring

private lemma cx_smoothedFirstZero (δ : ℝ) :
    smoothedFirstZero 4 1 δ (smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ) = 5 / 12 := by
  rw [smoothedFirstZero_apply, cx_smoothedFixedHeight]; ring

private lemma integral_linear (c d a b : ℝ) :
    ∫ x in a..b, c * (x - d) = (c / 2) * ((b - d) ^ 2 - (a - d) ^ 2) := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ (c / 2) * (s - d) ^ 2) (c * (x - d)) x :=
    fun x _ ↦ ((((hasDerivAt_id' x).sub_const d).pow 2).const_mul (c / 2)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_sub_right d)).intervalIntegrable a b)]; ring

private lemma cx_smoothedPiece_at_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    smoothedPiece 4 1 (5 / 2) (1 / 2) δ (smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ) δ =
      4 * (5 / 12 - δ) := by
  let hδv := smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ
  have hint := smoothedPiece_sub_eq_integral (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2)
    (h := hδv) (u := 0) (v := δ) hδ0 (by norm_num) (by linarith) (by linarith) (by linarith)
  have hcongr : ∫ s in (0 : ℝ)..δ, aDelta 4 1 (5 / 2) (1 / 2) δ s *
      baseDrive δ 4 (s - smoothedFirstZero 4 1 δ hδv) =
      ∫ s in (0 : ℝ)..δ, (-1 - 3 / (2 * δ) * (s - (-δ))) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hδ0.le] at hs
      rw [cx_smoothedFirstZero, aDelta_of_mem_Icc_zero hδ0 (by linarith) ⟨by linarith [hs.1],
        hs.2⟩, baseDrive_of_le (by linarith [hs.2])]; field_simp; ring
  have hint2 : ∫ s in (0 : ℝ)..δ, (-1 - 3 / (2 * δ) * (s - (-δ))) = -(13 / 4 * δ) := by
    rw [intervalIntegral.integral_sub (f := fun _ ↦ (-1 : ℝ))
        (g := fun s ↦ 3 / (2 * δ) * (s - (-δ))) (continuous_const.intervalIntegrable 0 δ)
        ((continuous_const.mul (continuous_sub_right _)).intervalIntegrable 0 δ),
      integral_const, smul_eq_mul, integral_linear]; field_simp; ring
  have h0 : smoothedPiece 4 1 (5 / 2) (1 / 2) δ hδv 0 = 5 / 3 - 3 / 4 * δ := by
    rw [smoothedPiece_apply, intervalIntegral.integral_same, add_zero]
    exact cx_smoothedFixedHeight δ
  rw [hcongr, hint2] at hint; linarith [hint, h0]

private lemma cx_smoothedPiece_eval {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    let sp := smoothedPiece 4 1 (5 / 2) (1 / 2) δ (smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ)
    (∀ t ∈ Icc (0 : ℝ) (5 / 12 - δ / 4), δ ≤ sp t) ∧
    (∀ t ∈ Icc (5 / 12 - δ / 4) (5 / 12 + δ / 4), sp t = 4 * (5 / 12 - t)) ∧
    (∀ t ∈ Icc (5 / 12 + δ / 4) 2, sp t ≤ -δ) ∧
    sp (5 / 2 - δ) = 1 / 3 - 4 * δ := by
  let hδv := smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ
  let sp := smoothedPiece 4 1 (5 / 2) (1 / 2) δ hδv
  have hspδ := cx_smoothedPiece_at_delta hδ0 hδ1
  have hseg2 : ∀ t ∈ Icc δ (17 / 12 - δ / 4), sp t = 4 * (5 / 12 - t) := fun t ht ↦ by
    have hc := smoothedPiece_sub_eq_const_mul (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2)
      (h := hδv) hδ0 (by norm_num) (by linarith) (by linarith) (by linarith) ht.1 (c := -4)
      fun s hs ↦ by
        rw [cx_smoothedFirstZero, aDelta_of_mem_Icc_left hδ0 (by linarith) (by norm_num)
          ⟨hs.1, by linarith [hs.2, ht.2]⟩, baseDrive_of_le (by linarith [hs.2, ht.2])]; ring
    change sp t - sp δ = -4 * (t - δ) at hc; linarith [hspδ]
  have hlo : sp (17 / 12 - δ / 4) = δ - 4 := by rw [hseg2 _ ⟨by linarith, le_rfl⟩]; ring
  have hdip_hi : sp (17 / 12 + δ / 4) = δ - 4 := by
    have hint := smoothedPiece_sub_eq_integral (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2)
      (h := hδv) (u := 17 / 12 - δ / 4) (v := 17 / 12 + δ / 4)
      hδ0 (by norm_num) (by linarith) (by linarith) (by linarith)
    have hcongr : ∫ s in (17 / 12 - δ / 4)..(17 / 12 + δ / 4), aDelta 4 1 (5 / 2) (1 / 2) δ s *
        baseDrive δ 4 (s - smoothedFirstZero 4 1 δ hδv) =
        ∫ s in (17 / 12 - δ / 4)..(17 / 12 + δ / 4), (16 / δ) * (s - 17 / 12) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by linarith : 17 / 12 - δ / 4 ≤ 17 / 12 + δ / 4)] at hs
        rw [cx_smoothedFirstZero, aDelta_of_mem_Icc_left hδ0 (by linarith) (by norm_num)
          ⟨by linarith [hs.1], by linarith [hs.2]⟩, baseDrive_of_mem_Icc_rise hδ0 (by norm_num)
          (by linarith) ⟨by linarith [hs.1], by linarith [hs.2]⟩]; ring
    rw [hcongr, integral_linear, show 16 / δ / 2 * ((17 / 12 + δ / 4 - 17 / 12) ^ 2 -
      (17 / 12 - δ / 4 - 17 / 12) ^ 2) = 0 by ring] at hint
    change sp (17 / 12 + δ / 4) - sp (17 / 12 - δ / 4) = 0 at hint; linarith
  have hseg4 : ∀ t ∈ Icc (17 / 12 + δ / 4) (5 / 2 - δ), sp t = 4 * (t - 29 / 12) := fun t ht ↦ by
    have hc := smoothedPiece_sub_eq_const_mul (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2)
      (h := hδv) hδ0 (by norm_num) (by linarith) (by linarith) (by linarith) ht.1 (c := 4)
      fun s hs ↦ by
        rw [cx_smoothedFirstZero, aDelta_of_mem_Icc_left hδ0 (by linarith) (by norm_num)
          ⟨by linarith [hs.1], hs.2.trans ht.2⟩, baseDrive_of_mem_Icc_top hδ0 (by norm_num)
          (by linarith) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩, mul_one]
    change sp t - sp (17 / 12 + δ / 4) = 4 * (t - (17 / 12 + δ / 4)) at hc; linarith [hdip_hi]
  dsimp only; refine ⟨fun t ht ↦ ?_, fun t ht ↦ hseg2 t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    fun t ht ↦ ?_, by change sp (5 / 2 - δ) = _; rw [hseg4 _ ⟨by linarith, le_rfl⟩]; ring⟩
  · rcases le_or_gt t δ with hle | hgt
    · have hint := smoothedPiece_sub_eq_integral (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2)
        (h := hδv) (u := t) (v := δ) hδ0 (by norm_num) (by linarith) (by linarith) (by linarith)
      have hc : Continuous (fun s ↦ aDelta 4 1 (5 / 2) (1 / 2) δ s *
          baseDrive δ 4 (s - smoothedFirstZero 4 1 δ hδv)) :=
        (continuous_aDelta (a₁ := 4) (a₂ := 1) hδ0 (by linarith) (by linarith)).mul
          ((continuous_baseDrive hδ0 (by norm_num) (by linarith)).comp (continuous_sub_right _))
      have hnonpos : ∫ s in t..δ, aDelta 4 1 (5 / 2) (1 / 2) δ s *
          baseDrive δ 4 (s - smoothedFirstZero 4 1 δ hδv) ≤ 0 := by
        refine (integral_mono_on hle (hc.intervalIntegrable t δ)
          (continuous_const.intervalIntegrable t δ) fun s hs ↦ ?_).trans_eq
          (integral_zero (μ := volume))
        have ha := (aDelta_mem_Icc (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2)
          (by norm_num) hδ0 (by linarith) (by linarith) s).1
        rw [cx_smoothedFirstZero, baseDrive_of_le (by linarith [hs.2])]; linarith
      change sp δ - sp t = _ at hint; linarith [hspδ, hint, hnonpos]
    · change δ ≤ sp t; rw [hseg2 t ⟨hgt.le, by linarith [ht.2]⟩]; linarith [ht.2]
  · rcases le_or_gt t (17 / 12 - δ / 4) with h1 | h1
    · change sp t ≤ -δ; rw [hseg2 t ⟨by linarith [ht.1], h1⟩]; linarith [ht.1]
    rcases le_or_gt t (17 / 12 + δ / 4) with h2 | h2
    · have hle : sp t - sp (17 / 12 - δ / 4) ≤ 4 * (t - (17 / 12 - δ / 4)) := (le_abs_self _).trans
        (smoothedPiece_time_lipschitz (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2) (h := hδv)
          hδ0 (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith) h1.le)
      change sp t ≤ -δ; linarith [hlo, hle]
    · change sp t ≤ -δ; rw [hseg4 t ⟨h2.le, by linarith [ht.2]⟩]; linarith [ht.2]

private lemma cx_stepSol_eq_and_lt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    stepSol (aDelta 4 1 (5 / 2) (1 / 2) δ) (fDelta δ)
      (fun _ ↦ smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ) 3 <
      smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ := by
  let hδv := smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ
  let sp := smoothedPiece 4 1 (5 / 2) (1 / 2) δ hδv
  let ext : ℝ → ℝ := fun s ↦ if s ≤ 0 then hδv else sp s
  obtain ⟨e1, e2, e3, e7⟩ := cx_smoothedPiece_eval hδ0 hδ1
  have hdrive : ∀ s ∈ Icc (0 : ℝ) 3,
      fDelta δ (ext (s - 1)) = baseDrive δ 4 (s - smoothedFirstZero 4 1 δ hδv) := fun s hs ↦ by
    rw [cx_smoothedFirstZero]
    rcases le_or_gt s 1 with hs1 | hs1
    · rw [show ext (s - 1) = hδv from ite_eq_left_iff.mpr fun _ ↦ by linarith, fDelta_of_ge hδ0
        (by dsimp [hδv]; rw [cx_smoothedFixedHeight]; linarith), baseDrive_of_le (by linarith)]
    rw [show ext (s - 1) = sp (s - 1) from ite_eq_right_iff.mpr fun _ ↦ by linarith]
    rcases le_or_gt s (17 / 12 - δ / 4) with hs2 | hs2
    · rw [fDelta_of_ge hδ0 (e1 (s - 1) ⟨by linarith, by linarith⟩), baseDrive_of_le (by linarith)]
    rcases le_or_gt s (17 / 12 + δ / 4) with hs3 | hs3
    · have hsp := e2 (s - 1) ⟨by linarith, by linarith⟩
      dsimp only [sp]; rw [hsp, fDelta_of_mem_Icc hδ0 ⟨by linarith, by linarith⟩,
        baseDrive_of_mem_Icc_rise hδ0 (by norm_num) (by linarith) ⟨by linarith, by linarith⟩]
      field_simp; ring
    · rw [fDelta_of_le_neg (e3 (s - 1) ⟨by linarith, by linarith [hs.2]⟩),
        baseDrive_of_mem_Icc_top hδ0 (by norm_num) (by linarith) ⟨by linarith, by linarith [hs.2]⟩]
  have heq : ∀ t ∈ Icc (-1 : ℝ) 3,
      stepSol (aDelta 4 1 (5 / 2) (1 / 2) δ) (fDelta δ) (fun _ ↦ hδv) t = ext t :=
    eqOn_Icc_of_integral (fun s hs ↦ by
        rw [stepSol_of_le_zero _ _ _ hs.2]; dsimp only [ext]
        exact (ite_eq_left_iff.mpr (absurd hs.2)).symm)
      (fun t ht ↦ by rw [stepSol_eq_integral (measurable_aDelta hδ0 (by linarith) (by linarith))
        (measurable_fDelta hδ0) (abs_aDelta_le (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2)
        (by norm_num) hδ0 (by linarith) (by linarith)) (abs_fDelta_le_one hδ0)
        continuousOn_const ht.1, stepSol_of_le_zero _ _ _ le_rfl])
      fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simp [ext]
        · rw [show ext t = sp t from ite_eq_right_iff.mpr fun h ↦ absurd h ht0.not_ge,
            show ext 0 = hδv by simp [ext], show sp t = hδv + ∫ s in (0 : ℝ)..t, aDelta 4 1 (5 / 2)
              (1 / 2) δ s * baseDrive δ 4 (s - smoothedFirstZero 4 1 δ hδv) from
              smoothedPiece_apply _ _ _ _ _ _ _]
          exact congrArg (hδv + ·) (integral_congr fun s hs ↦ congrArg
            (aDelta 4 1 (5 / 2) (1 / 2) δ s * ·) (hdrive s ⟨(uIcc_of_le ht.1 ▸ hs).1,
              (uIcc_of_le ht.1 ▸ hs).2.trans ht.2⟩).symm)
  have hca := continuous_aDelta (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2) hδ0
    (by linarith) (by linarith)
  have hbnd : ∀ u v : ℝ, u ≤ v → ∫ s in u..v, aDelta 4 1 (5 / 2) (1 / 2) δ s ≤ 4 * (v - u) :=
    fun u v huv ↦ (integral_mono_on huv (hca.intervalIntegrable u v)
      (continuous_const.intervalIntegrable u v) fun s _ ↦ (aDelta_mem_Icc (by norm_num) hδ0
      (by linarith) (by linarith) s).2).trans_eq (by rw [integral_const, smul_eq_mul]; ring)
  have hmid : ∫ s in (5 / 2 + δ)..(3 - δ), aDelta 4 1 (5 / 2) (1 / 2) δ s = 1 / 2 - 2 * δ := by
    rw [show ∫ s in (5 / 2 + δ)..(3 - δ), aDelta 4 1 (5 / 2) (1 / 2) δ s =
        ∫ _ in (5 / 2 + δ)..(3 - δ), (1 : ℝ) from integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by linarith : 5 / 2 + δ ≤ 3 - δ)] at hs
      exact aDelta_of_mem_Icc_right hδ0 (by linarith) (by linarith) ⟨hs.1, by linarith [hs.2]⟩,
      integral_const, smul_eq_mul]; ring
  have hint3 : sp 3 - sp (5 / 2 - δ) = ∫ s in (5 / 2 - δ)..3, aDelta 4 1 (5 / 2) (1 / 2) δ s :=
    (smoothedPiece_sub_eq_integral (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2) hδ0
      (by norm_num) (by linarith) (by linarith) (by linarith)).trans (integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by linarith : 5 / 2 - δ ≤ 3)] at hs
      rw [cx_smoothedFirstZero, baseDrive_of_mem_Icc_top hδ0 (by norm_num) (by linarith)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩, mul_one])
  have hsplit : ∫ s in (5 / 2 - δ)..3, aDelta 4 1 (5 / 2) (1 / 2) δ s =
      (∫ s in (5 / 2 - δ)..(5 / 2 + δ), aDelta 4 1 (5 / 2) (1 / 2) δ s) +
      (∫ s in (5 / 2 + δ)..(3 - δ), aDelta 4 1 (5 / 2) (1 / 2) δ s) +
      ∫ s in (3 - δ)..3, aDelta 4 1 (5 / 2) (1 / 2) δ s := by
    rw [integral_add_adjacent_intervals (hca.intervalIntegrable (5 / 2 - δ) (5 / 2 + δ))
      (hca.intervalIntegrable (5 / 2 + δ) (3 - δ)), integral_add_adjacent_intervals
      (hca.intervalIntegrable (5 / 2 - δ) (3 - δ)) (hca.intervalIntegrable (3 - δ) 3)]
  have h1 := hbnd (5 / 2 - δ) (5 / 2 + δ) (by linarith)
  have h2 := hbnd (3 - δ) 3 (by linarith)
  have hsp3_le : sp 3 ≤ 5 / 6 + 6 * δ := by linarith [hint3, hsplit, hmid, h1, h2, e7]
  change stepSol (aDelta 4 1 (5 / 2) (1 / 2) δ) (fDelta δ) (fun _ ↦ hδv) 3 < hδv
  rw [heq 3 ⟨by norm_num, le_rfl⟩, show ext 3 = sp 3 from ite_eq_right_iff.mpr fun h ↦ absurd h
    (by norm_num)]; dsimp only [hδv]; rw [cx_smoothedFixedHeight]; linarith

private lemma cx_sh0 :
    smoothedFixedHeight 4 1 (5 / 2) (1 / 2) 0 = fixedHeight 4 1 (5 / 2) (1 / 2) := by
  rw [smoothedFixedHeight_apply]; ring

private lemma cx_stepSol_isC1 {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10) :
    IsC1ForwardDDESol (aDelta 4 1 (5 / 2) (1 / 2) δ) (fDelta δ)
      (fun _ ↦ smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ)
      (stepSol (aDelta 4 1 (5 / 2) (1 / 2) δ) (fDelta δ)
        (fun _ ↦ smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ)) :=
  isC1ForwardDDESol_stepSol (continuous_aDelta (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2)
    hδ0 (by linarith) (by linarith)) (continuous_fDelta hδ0) (abs_aDelta_le (a₁ := 4) (a₂ := 1)
    (p₁ := 5 / 2) (p₂ := 1 / 2) (by norm_num) hδ0 (by linarith) (by linarith))
    (abs_fDelta_le_one hδ0) continuousOn_const

/-- Existence witness showing the forward Cauchy problem at `(4, 1, 5 / 2, 1 / 2)` with constant
history `φ ≡ smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ` admits a forward DDE solution for all
`δ ∈ [0, 1 / 10)`. -/
theorem literal_theorem2_counterexample_exists :
    ∀ δ ∈ Ico (0 : ℝ) (1 / 10), ∃ x : ℝ → ℝ, IsForwardDDESol
      (aParam 4 1 (5 / 2) (1 / 2) δ) (fParam δ)
      (fun _ ↦ smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ) x := by
  intro δ hδ; rcases eq_or_lt_of_le hδ.1 with rfl | hpos
  · obtain ⟨x, hx⟩ := literal_theorem1_counterexample_exists
    rw [funext (aParam_zero 4 1 (5 / 2) (1 / 2)), funext fParam_zero, cx_sh0]; exact ⟨x, hx⟩
  · rw [funext (aParam_of_ne_zero hpos.ne' 4 1 (5 / 2) (1 / 2)),
      funext (fParam_of_ne_zero hpos.ne')]
    exact ⟨_, (cx_stepSol_isC1 hpos hδ.2).isForwardDDESol⟩

/-- Counterexample to the literal parameter hypotheses without shape-ordering conditions: at
`(a₁, a₂, p₁, p₂) = (4, 1, 5 / 2, 1 / 2)`, `IsPositiveParams`, `0 < shiftB`, and `1 < 4` hold,
yet at `δ = 0` every forward solution from `φ ≡ fixedHeight 4 1 (5 / 2) (1 / 2)` satisfies
`x (5 / 2 + 1 / 2) = 5 / 6 ≠ x 0` and fails periodicity, and for every `δ ∈ [0, 1 / 10)`
every forward solution from `φ ≡ smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ` satisfies
`x (5 / 2 + 1 / 2) < x 0` and fails periodicity. -/
theorem literal_theorem2_counterexample :
    IsPositiveParams 4 1 (5 / 2) (1 / 2) ∧ 0 < shiftB 4 1 (5 / 2) (1 / 2) ∧ (1 : ℝ) < 4 ∧
    (∀ x : ℝ → ℝ,
      IsForwardDDESol (aParam 4 1 (5 / 2) (1 / 2) 0) (fParam 0)
        (fun _ ↦ fixedHeight 4 1 (5 / 2) (1 / 2)) x →
      x (5 / 2 + 1 / 2) = 5 / 6 ∧ x (5 / 2 + 1 / 2) ≠ x 0 ∧
      ¬ Function.Periodic x (5 / 2 + 1 / 2) ∧
      ¬ ∃ y : ℝ → ℝ, IsPeriodicDDESol (aParam 4 1 (5 / 2) (1 / 2) 0) (fParam 0)
        (5 / 2 + 1 / 2) y ∧ ∀ t ≥ 0, y t = x t) ∧
    (∀ δ ∈ Ico (0 : ℝ) (1 / 10), ∀ x : ℝ → ℝ,
      IsForwardDDESol (aParam 4 1 (5 / 2) (1 / 2) δ) (fParam δ)
        (fun _ ↦ smoothedFixedHeight 4 1 (5 / 2) (1 / 2) δ) x →
      x (5 / 2 + 1 / 2) < x 0 ∧ ¬ Function.Periodic x (5 / 2 + 1 / 2) ∧
      ¬ ∃ y : ℝ → ℝ, IsPeriodicDDESol (aParam 4 1 (5 / 2) (1 / 2) δ) (fParam δ)
        (5 / 2 + 1 / 2) y ∧ ∀ t ≥ 0, y t = x t) := by
  obtain ⟨hp, hb, ha, hlit1⟩ := literal_theorem1_counterexample
  refine ⟨hp, hb, ha, ?_, fun δ hδ x hx ↦ ?_⟩
  · rw [funext (aParam_zero 4 1 (5 / 2) (1 / 2)), funext fParam_zero]; exact hlit1
  rcases eq_or_lt_of_le hδ.1 with rfl | hpos
  · rw [cx_sh0] at hx
    rw [funext (aParam_zero 4 1 (5 / 2) (1 / 2)), funext fParam_zero] at hx ⊢
    obtain ⟨hx3, _, hnp, hno⟩ := hlit1 x hx
    have hx0 : x 0 = 5 / 3 := by
      rw [((isForwardDDESol_iff _ _ _ _).mp hx).1 0 ⟨by norm_num, le_rfl⟩, cx_fixedHeight]
    exact ⟨by linarith, hnp, hno⟩
  · rw [funext (aParam_of_ne_zero hpos.ne' 4 1 (5 / 2) (1 / 2)),
      funext (fParam_of_ne_zero hpos.ne')] at hx ⊢
    have heq := eqOn_of_isForwardDDESol (measurable_aDelta (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2)
      (p₂ := 1 / 2) hpos (by linarith [hδ.2]) (by linarith [hδ.2])) (measurable_fDelta hpos)
      (abs_aDelta_le (a₁ := 4) (a₂ := 1) (p₁ := 5 / 2) (p₂ := 1 / 2) (by norm_num) hpos
        (by linarith [hδ.2]) (by linarith [hδ.2])) (abs_fDelta_le_one hpos) hx
      (cx_stepSol_isC1 hpos hδ.2).isForwardDDESol
    have hlt : x (5 / 2 + 1 / 2) < x 0 := by
      rw [show (5 / 2 + 1 / 2 : ℝ) = 3 by norm_num, heq 3 (by norm_num),
        ((isForwardDDESol_iff _ _ _ _).mp hx).1 0 ⟨by norm_num, le_rfl⟩]
      exact cx_stepSol_eq_and_lt hpos hδ.2
    refine ⟨hlt, fun hper ↦ hlt.ne (by have h := hper 0; rw [zero_add] at h; exact h),
      fun ⟨y, hy, hyx⟩ ↦ hlt.ne ?_⟩
    have hyp := (isPeriodicDDESol_iff _ _ _ _).mp hy |>.2.1 0
    rw [zero_add] at hyp; rw [← hyx (5 / 2 + 1 / 2) (by norm_num), hyp, hyx 0 le_rfl]

end Papers.arxiv_2402_08197
