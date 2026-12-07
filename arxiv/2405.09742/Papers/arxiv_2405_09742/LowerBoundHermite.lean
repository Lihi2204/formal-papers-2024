module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v2),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2405_09742.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quintic Hermite Transition Functions and Zero-Chain Base (`LowerBoundHermite`)

Constructs the $C^2$ quintic Hermite step and chain transition functions (`stepQuintic`,
`psiChain`, `phiChain`) together with the unscaled $T$-step zero-chain objective
`zeroChainBase` on `EuclideanSpace ℝ (Fin d)` used in `Section \ref{sec:lower}`
(`Corollary \ref{cor:lower-bound}`).

## Main declarations

- `stepQuintic`, `psiChain`, `phiChain`: $C^2$ quintic Hermite transition functions with explicit
  first and second derivative bounds and strict monotonicity on their active intervals.
- `zeroChainBase`, `zeroChainBaseGradCoord`, `zeroChainBaseGrad`: unscaled $T$-step zero-chain
  objective, explicit coordinatewise gradient formula, $C^2$ smoothness, and value bounds.
- `gradient_eq_of_hasFDerivAt`: Fréchet-to-Riesz gradient extraction lemma on Hilbert spaces.

## Source correspondence

- `lower.tex`: `Corollary \ref{cor:lower-bound}` (Arjevani–Carmon–Duchi–Foster–Srebro 2019 and
  Cutkosky–Mehta–Orabona 2023 construction).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### 1. One-Dimensional $C^2$ Quintic Hermite Transition Functions -/

section QuinticStep

/-- Quintic Hermite step function `0` for `t ≤ 0`, `6 t^5 - 15 t^4 + 10 t^3` on `(0, 1)`, and `1`
for `1 ≤ t`. -/
def stepQuintic (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3 else 1

theorem stepQuintic_def (t : ℝ) :
    stepQuintic t =
      if t ≤ 0 then 0 else if t < 1 then 6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3 else 1 := by
  unfold stepQuintic; rfl

@[simp]
theorem stepQuintic_of_nonpos {t : ℝ} (ht : t ≤ 0) : stepQuintic t = 0 := by
  unfold stepQuintic; split_ifs; rfl

theorem stepQuintic_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    stepQuintic t = 6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3 := by
  unfold stepQuintic; split_ifs <;> linarith

@[simp]
theorem stepQuintic_of_one_le {t : ℝ} (ht : 1 ≤ t) : stepQuintic t = 1 := by
  unfold stepQuintic; split_ifs <;> linarith

theorem stepQuintic_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    stepQuintic t = 6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3 := by
  rcases ht0.eq_or_lt with rfl | ht0'
  · simp
  · rcases ht1.eq_or_lt with rfl | ht1'
    · rw [stepQuintic_of_one_le le_rfl]; norm_num
    · exact stepQuintic_of_mem_Ioo ht0' ht1'

theorem stepQuintic_nonneg (t : ℝ) : 0 ≤ stepQuintic t := by
  by_cases h0 : t ≤ 0
  · simp [h0]
  · by_cases h1 : t < 1
    · push Not at h0
      rw [stepQuintic_of_mem_Ioo h0 h1,
        show 6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3 =
          t ^ 3 * (6 * (t - 1) ^ 2 + 3 * (1 - t) + 1) by ring]
      exact mul_nonneg (pow_nonneg h0.le 3) (by nlinarith [sq_nonneg (t - 1)])
    · push Not at h1; simp [h1]

theorem stepQuintic_le_one (t : ℝ) : stepQuintic t ≤ 1 := by
  by_cases h0 : t ≤ 0
  · simp [h0]
  · by_cases h1 : t < 1
    · push Not at h0; rw [stepQuintic_of_mem_Ioo h0 h1]
      have hfac : 1 - (6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3) =
          (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) := by ring
      have hnn : 0 ≤ (1 - t) ^ 3 * (6 * t ^ 2 + 3 * t + 1) :=
        mul_nonneg (pow_nonneg (by linarith) 3) (by nlinarith [sq_nonneg t])
      linarith
    · push Not at h1; simp [h1]

theorem stepQuintic_one_sub (t : ℝ) : stepQuintic (1 - t) = 1 - stepQuintic t := by
  by_cases h0 : t ≤ 0
  · rw [stepQuintic_of_nonpos h0, stepQuintic_of_one_le (by linarith), sub_zero]
  · by_cases h1 : t < 1
    · push Not at h0
      rw [stepQuintic_of_mem_Ioo h0 h1, stepQuintic_of_mem_Ioo (by linarith) (by linarith)]; ring
    · push Not at h1; rw [stepQuintic_of_one_le h1, stepQuintic_of_nonpos (by linarith), sub_self]

private def stepQuinticDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 30 * t ^ 2 * (t - 1) ^ 2 else 0

private def stepQuinticDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 60 * t * (t - 1) * (2 * t - 1) else 0

private lemma hasDerivAt_poly (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 6 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 3)
      (30 * t ^ 2 * (t - 1) ^ 2) t :=
  ((((hasDerivAt_pow 5 t).const_mul 6).sub ((hasDerivAt_pow 4 t).const_mul 15)).add
    ((hasDerivAt_pow 3 t).const_mul 10)).congr_deriv (by norm_num; ring)

private lemma hasDerivAt_polyDeriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 30 * s ^ 2 * (s - 1) ^ 2)
      (60 * t * (t - 1) * (2 * t - 1)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 30 * s ^ 2) (30 * ((2 : ℕ) * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul 30
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) ((2 : ℕ) * (t - 1) ^ (2 - 1) * 1) t :=
    ((hasDerivAt_pow 2 (t - 1)).comp t ((hasDerivAt_id t).sub_const 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp)
  exact (h1.mul h2).congr_deriv (by norm_num; ring)

private lemma hasDerivAt_zero_of_split {f p : ℝ → ℝ} (hf0 : ∀ t ≤ 0, f t = 0)
    (hfp : ∀ t, 0 ≤ t → t < 1 → f t = p t) (hp0 : HasDerivAt p 0 0) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hleft : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0); simp [hf0 t ht.le, hf0 0 le_rfl]
  have hright : Tendsto (fun t : ℝ ↦ t⁻¹ • (f (0 + t) - f 0)) (𝓝[>] 0) (𝓝 0) := by
    refine ((hasDerivAt_iff_tendsto_slope_zero.mp hp0).mono_left
      (nhdsWithin_mono 0 fun (_ : ℝ) (ht : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt ht)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simp [hfp t ht.1.le ht.2, hfp 0 le_rfl zero_lt_one]
  rw [← nhdsLT_sup_nhdsGT (0 : ℝ)]; exact tendsto_sup.mpr ⟨hleft, hright⟩

private lemma hasDerivAt_one_of_split {f p : ℝ → ℝ} (c : ℝ) (hf1 : ∀ t, 1 ≤ t → f t = c)
    (hfp : ∀ t, 0 < t → t ≤ 1 → f t = p t) (hp1 : HasDerivAt p 0 1) : HasDerivAt f 0 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hleft : Tendsto (fun t : ℝ ↦ (t - 1)⁻¹ • (f t - f 1)) (𝓝[<] 1) (𝓝 0) := by
    refine ((hasDerivAt_iff_tendsto_slope.mp hp1).mono_left
      (nhdsWithin_mono 1 fun (_ : ℝ) (ht : _ ∈ Iio (1 : ℝ)) ↦ ne_of_lt ht)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    simp [slope_def_field, div_eq_inv_mul, hfp t ht.1 ht.2.le, hfp 1 zero_lt_one le_rfl]
  have hright : Tendsto (fun t : ℝ ↦ (t - 1)⁻¹ • (f t - f 1)) (𝓝[>] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t); simp [hf1 t ht.le, hf1 1 le_rfl]
  rw [← nhdsLT_sup_nhdsGT (1 : ℝ)]; exact tendsto_sup.mpr ⟨hleft, hright⟩

private lemma hasDerivAt_stepQuintic_aux (t : ℝ) :
    HasDerivAt stepQuintic (stepQuinticDeriv t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [show stepQuinticDeriv t = 0 by simp [stepQuinticDeriv, ht0.le]]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with s hs; exact stepQuintic_of_nonpos hs.le
  · rw [show stepQuinticDeriv 0 = 0 by simp [stepQuinticDeriv]]
    exact hasDerivAt_zero_of_split (fun s hs ↦ stepQuintic_of_nonpos hs)
      (fun s hs0 hs1 ↦ stepQuintic_of_mem_Icc hs0 hs1.le) (by simpa using hasDerivAt_poly 0)
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [show stepQuinticDeriv t = 30 * t ^ 2 * (t - 1) ^ 2 by
        simp [stepQuinticDeriv, not_le.mpr ht0, ht1]]
      refine (hasDerivAt_poly t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs; exact stepQuintic_of_mem_Ioo hs.1 hs.2
    · rw [show stepQuinticDeriv 1 = 0 by simp [stepQuinticDeriv]]
      exact hasDerivAt_one_of_split 1 (fun s hs ↦ stepQuintic_of_one_le hs)
        (fun s hs0 hs1 ↦ stepQuintic_of_mem_Icc hs0.le hs1) (by simpa using hasDerivAt_poly 1)
    · rw [show stepQuinticDeriv t = 0 by
        simp [stepQuinticDeriv, not_le.mpr ht0, not_lt.mpr ht1.le]]
      refine (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with s hs; exact stepQuintic_of_one_le hs.le

private lemma hasDerivAt_stepQuinticDeriv_aux (t : ℝ) :
    HasDerivAt stepQuinticDeriv (stepQuinticDeriv2 t) t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · rw [show stepQuinticDeriv2 t = 0 by simp [stepQuinticDeriv2, ht0.le]]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht0] with s hs; simp [stepQuinticDeriv, hs.le]
  · rw [show stepQuinticDeriv2 0 = 0 by simp [stepQuinticDeriv2]]
    refine hasDerivAt_zero_of_split (fun s hs ↦ by simp [stepQuinticDeriv, hs])
      (fun s hs0 hs1 ↦ ?_) (by simpa using hasDerivAt_polyDeriv 0)
    rcases hs0.eq_or_lt with rfl | hs0'
    · simp [stepQuinticDeriv]
    · simp [stepQuinticDeriv, not_le.mpr hs0', hs1]
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · rw [show stepQuinticDeriv2 t = 60 * t * (t - 1) * (2 * t - 1) by
        simp [stepQuinticDeriv2, not_le.mpr ht0, ht1]]
      refine (hasDerivAt_polyDeriv t).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
      simp [stepQuinticDeriv, not_le.mpr hs.1, hs.2]
    · rw [show stepQuinticDeriv2 1 = 0 by simp [stepQuinticDeriv2]]
      refine hasDerivAt_one_of_split 0
        (fun s hs ↦ by simp [stepQuinticDeriv, show ¬ s ≤ 0 by linarith, not_lt.mpr hs])
        (fun s hs0 hs1 ↦ ?_) (by simpa using hasDerivAt_polyDeriv 1)
      rcases hs1.eq_or_lt with rfl | hs1'
      · simp [stepQuinticDeriv]
      · simp [stepQuinticDeriv, not_le.mpr hs0, hs1']
    · rw [show stepQuinticDeriv2 t = 0 by
        simp [stepQuinticDeriv2, not_le.mpr ht0, not_lt.mpr ht1.le]]
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with s hs; simp [stepQuinticDeriv, not_lt.mpr hs.le]

theorem hasDerivAt_stepQuintic (t : ℝ) :
    HasDerivAt stepQuintic (deriv stepQuintic t) t := by
  have h := hasDerivAt_stepQuintic_aux t
  rwa [← h.deriv] at h

theorem hasDerivAt_deriv_stepQuintic (t : ℝ) :
    HasDerivAt (deriv stepQuintic) (deriv (deriv stepQuintic) t) t := by
  have hd1 : deriv stepQuintic = stepQuinticDeriv :=
    funext fun s ↦ (hasDerivAt_stepQuintic_aux s).deriv
  have hd2 : deriv stepQuinticDeriv = stepQuinticDeriv2 :=
    funext fun s ↦ (hasDerivAt_stepQuinticDeriv_aux s).deriv
  rw [hd1, hd2]
  exact hasDerivAt_stepQuinticDeriv_aux t

private lemma continuous_stepQuinticDeriv2 : Continuous stepQuinticDeriv2 := by
  unfold stepQuinticDeriv2
  refine Continuous.if (fun t ht ↦ ?_) continuous_const
    (Continuous.if (fun t ht ↦ ?_) (by fun_prop) continuous_const)
  · change t ∈ frontier (Iic (0 : ℝ)) at ht
    simp only [frontier_Iic, mem_singleton_iff] at ht; rw [ht]; simp
  · change t ∈ frontier (Iio (1 : ℝ)) at ht
    simp only [frontier_Iio, mem_singleton_iff] at ht; rw [ht]; simp

theorem contDiff_stepQuintic : ContDiff ℝ 2 stepQuintic := by
  have hd1 : deriv stepQuintic = stepQuinticDeriv :=
    funext fun t ↦ (hasDerivAt_stepQuintic_aux t).deriv
  have hd2 : deriv stepQuinticDeriv = stepQuinticDeriv2 :=
    funext fun t ↦ (hasDerivAt_stepQuinticDeriv_aux t).deriv
  have h1 : ContDiff ℝ ((0 : ℕ) + 1) stepQuinticDeriv := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_stepQuinticDeriv_aux t).differentiableAt, by simp, ?_⟩
    rw [hd2]; exact contDiff_zero.mpr continuous_stepQuinticDeriv2
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) stepQuintic := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_stepQuintic_aux t).differentiableAt, by simp, ?_⟩
    rw [hd1]; exact h1
  exact h2

theorem deriv_stepQuintic_nonneg (t : ℝ) : 0 ≤ deriv stepQuintic t := by
  rw [(hasDerivAt_stepQuintic_aux t).deriv]; unfold stepQuinticDeriv; split_ifs <;> positivity

theorem deriv_stepQuintic_pos_of_mem_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < deriv stepQuintic t := by
  rw [(hasDerivAt_stepQuintic_aux t).deriv,
    show stepQuinticDeriv t = 30 * t ^ 2 * (t - 1) ^ 2 by
      simp [stepQuinticDeriv, not_le.mpr ht0, ht1]]
  have hne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1.ne; positivity

theorem deriv_stepQuintic_le (t : ℝ) : deriv stepQuintic t ≤ 15 / 8 := by
  rw [(hasDerivAt_stepQuintic_aux t).deriv]; unfold stepQuinticDeriv
  split_ifs with h0 h1
  · norm_num
  · have hq : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hnn : 0 ≤ t * (1 - t) := by push Not at h0; nlinarith
    rw [show 30 * t ^ 2 * (t - 1) ^ 2 = 30 * (t * (1 - t)) ^ 2 by ring]; nlinarith
  · norm_num

theorem abs_deriv_deriv_stepQuintic_le (t : ℝ) : |deriv (deriv stepQuintic) t| ≤ 6 := by
  have hd1 : deriv stepQuintic = stepQuinticDeriv :=
    funext fun s ↦ (hasDerivAt_stepQuintic_aux s).deriv
  rw [hd1, (hasDerivAt_stepQuinticDeriv_aux t).deriv]; unfold stepQuinticDeriv2
  split_ifs with h0 h1
  · norm_num
  · push Not at h0
    set u : ℝ := (2 * t - 1) ^ 2
    have hu0 : 0 ≤ u := sq_nonneg _
    have hu1 : u ≤ 1 := by dsimp [u]; nlinarith
    have hcub : 27 * (1 - u) ^ 2 * u ≤ 4 := by
      have hid : 4 - 27 * (1 - u) ^ 2 * u = (1 - 3 * u) ^ 2 * (4 - 3 * u) := by ring
      have hpos : 0 ≤ (1 - 3 * u) ^ 2 * (4 - 3 * u) := by nlinarith [sq_nonneg (1 - 3 * u)]
      linarith
    have hsq_eq : (60 * t * (t - 1) * (2 * t - 1)) ^ 2 = 225 * (1 - u) ^ 2 * u := by
      dsimp [u]; ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' (by linarith) (by norm_num))
  · norm_num

@[simp]
theorem deriv_stepQuintic_of_nonpos {t : ℝ} (ht : t ≤ 0) : deriv stepQuintic t = 0 := by
  rw [(hasDerivAt_stepQuintic_aux t).deriv]; simp [stepQuinticDeriv, ht]

@[simp]
theorem deriv_stepQuintic_of_one_le {t : ℝ} (ht : 1 ≤ t) : deriv stepQuintic t = 0 := by
  rw [(hasDerivAt_stepQuintic_aux t).deriv]
  simp [stepQuinticDeriv, show ¬ t ≤ 0 by linarith, show ¬ t < 1 by linarith]

@[simp]
theorem deriv_deriv_stepQuintic_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv (deriv stepQuintic) t = 0 := by
  have h1 : deriv stepQuintic = stepQuinticDeriv :=
    funext fun s ↦ (hasDerivAt_stepQuintic_aux s).deriv
  rw [h1, (hasDerivAt_stepQuinticDeriv_aux t).deriv]; simp [stepQuinticDeriv2, ht]

private lemma hasDerivAt_stepQuintic_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ stepQuintic (g s)) (deriv stepQuintic (g x) * g') x :=
  (hasDerivAt_stepQuintic (g x)).comp x hg

private lemma hasDerivAt_deriv_stepQuintic_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ deriv stepQuintic (g s)) (deriv (deriv stepQuintic) (g x) * g') x :=
  (hasDerivAt_deriv_stepQuintic (g x)).comp x hg

/-- Active-coordinate indicator `ψ(u) = stepQuintic (2 u - 1)` vanishing for `u ≤ 1 / 2` and
equal to `1` for `1 ≤ u`. -/
def psiChain (u : ℝ) : ℝ := stepQuintic (2 * u - 1)

theorem psiChain_def (u : ℝ) : psiChain u = stepQuintic (2 * u - 1) := by
  unfold psiChain; rfl

theorem contDiff_psiChain : ContDiff ℝ 2 psiChain :=
  contDiff_stepQuintic.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

@[simp] theorem psiChain_of_le_half {u : ℝ} (hu : u ≤ 2⁻¹) : psiChain u = 0 :=
  stepQuintic_of_nonpos (by linarith)

@[simp] theorem psiChain_of_one_le {u : ℝ} (hu : 1 ≤ u) : psiChain u = 1 :=
  stepQuintic_of_one_le (by linarith)

theorem psiChain_nonneg (u : ℝ) : 0 ≤ psiChain u := stepQuintic_nonneg _
theorem psiChain_le_one (u : ℝ) : psiChain u ≤ 1 := stepQuintic_le_one _

theorem psiChain_ge_half_of_three_quarters_le {u : ℝ} (hu : 3 / 4 ≤ u) : 1 / 2 ≤ psiChain u := by
  by_cases h1 : 1 ≤ u
  · rw [psiChain_of_one_le h1]; norm_num
  · push Not at h1; unfold psiChain
    rw [stepQuintic_of_mem_Icc (by linarith) (by linarith)]
    set t : ℝ := 2 * u - 1
    have ht0 : 1 / 2 ≤ t := by dsimp [t]; linarith
    have ht1 : t < 1 := by dsimp [t]; linarith
    have hmono : (6 * t ^ 5 - 15 * t ^ 4 + 10 * t ^ 3) - 1 / 2 =
        (t - 1 / 2) * (6 * t ^ 2 * (t - 1) ^ 2 + 2 * t * (1 - t) + 1) := by ring
    have hpos : 0 ≤ 6 * t ^ 2 * (t - 1) ^ 2 + 2 * t * (1 - t) + 1 := by
      nlinarith [sq_nonneg (t * (t - 1))]
    linarith [mul_nonneg (sub_nonneg.mpr ht0) hpos]

theorem hasDerivAt_psiChain (u : ℝ) :
    HasDerivAt psiChain (2 * deriv stepQuintic (2 * u - 1)) u :=
  (hasDerivAt_stepQuintic_comp (((hasDerivAt_id u).const_mul 2).sub_const 1)).congr_deriv
    (by simp; ring)

theorem deriv_psiChain_eq (u : ℝ) : deriv psiChain u = 2 * deriv stepQuintic (2 * u - 1) :=
  (hasDerivAt_psiChain u).deriv

theorem deriv_psiChain_nonneg (u : ℝ) : 0 ≤ deriv psiChain u := by
  rw [deriv_psiChain_eq]; exact mul_nonneg (by norm_num) (deriv_stepQuintic_nonneg _)

theorem deriv_psiChain_le (u : ℝ) : deriv psiChain u ≤ 15 / 4 := by
  rw [deriv_psiChain_eq]; linarith [deriv_stepQuintic_le (2 * u - 1)]

theorem deriv_psiChain_pos_of_mem_Ioo {u : ℝ} (hu0 : 1 / 2 < u) (hu1 : u < 1) :
    0 < deriv psiChain u := by
  rw [deriv_psiChain_eq]
  exact mul_pos (by norm_num) (deriv_stepQuintic_pos_of_mem_Ioo (by linarith) (by linarith))

@[simp] theorem deriv_psiChain_of_le_half {u : ℝ} (hu : u ≤ 2⁻¹) : deriv psiChain u = 0 := by
  rw [deriv_psiChain_eq, (hasDerivAt_stepQuintic_aux _).deriv]
  simp [stepQuinticDeriv, show 2 * u - 1 ≤ 0 by linarith]

@[simp] theorem deriv_psiChain_of_one_le {u : ℝ} (hu : 1 ≤ u) : deriv psiChain u = 0 := by
  rw [deriv_psiChain_eq, (hasDerivAt_stepQuintic_aux _).deriv]
  simp [stepQuinticDeriv, show ¬ 2 * u - 1 ≤ 0 by linarith, show ¬ 2 * u - 1 < 1 by linarith]

theorem hasDerivAt_deriv_psiChain (u : ℝ) :
    HasDerivAt (deriv psiChain) (4 * deriv (deriv stepQuintic) (2 * u - 1)) u := by
  rw [show deriv psiChain = fun s : ℝ ↦ 2 * deriv stepQuintic (2 * s - 1) from
    funext deriv_psiChain_eq]
  exact ((hasDerivAt_deriv_stepQuintic_comp
    (((hasDerivAt_id u).const_mul 2).sub_const 1)).const_mul 2).congr_deriv (by simp; ring)

theorem abs_deriv_deriv_psiChain_le (u : ℝ) : |deriv (deriv psiChain) u| ≤ 24 := by
  rw [(hasDerivAt_deriv_psiChain u).deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [abs_deriv_deriv_stepQuintic_le (2 * u - 1)]

/-- Odd-symmetric coupling function `φ(v) = stepQuintic ((v + 1) / 2)` transitioning smoothly
from `0` at `v ≤ -1` to `1` at `1 ≤ v`. -/
def phiChain (v : ℝ) : ℝ := stepQuintic ((v + 1) / 2)

theorem phiChain_def (v : ℝ) : phiChain v = stepQuintic ((v + 1) / 2) := by
  unfold phiChain; rfl

theorem contDiff_phiChain : ContDiff ℝ 2 phiChain :=
  contDiff_stepQuintic.comp (((contDiff_id.add contDiff_const).div_const 2))

@[simp] theorem phiChain_of_le_neg_one {v : ℝ} (hv : v ≤ -1) : phiChain v = 0 :=
  stepQuintic_of_nonpos (by linarith)

@[simp] theorem phiChain_of_one_le {v : ℝ} (hv : 1 ≤ v) : phiChain v = 1 :=
  stepQuintic_of_one_le (by linarith)

theorem phiChain_nonneg (v : ℝ) : 0 ≤ phiChain v := stepQuintic_nonneg _
theorem phiChain_le_one (v : ℝ) : phiChain v ≤ 1 := stepQuintic_le_one _

theorem phiChain_neg (v : ℝ) : phiChain (-v) = 1 - phiChain v := by
  unfold phiChain; rw [show (-v + 1) / 2 = 1 - (v + 1) / 2 by ring, stepQuintic_one_sub]

theorem hasDerivAt_phiChain (v : ℝ) :
    HasDerivAt phiChain ((1 / 2) * deriv stepQuintic ((v + 1) / 2)) v :=
  (hasDerivAt_stepQuintic_comp (((hasDerivAt_id v).add_const 1).div_const 2)).congr_deriv
    (by simp; ring)

theorem deriv_phiChain_eq (v : ℝ) :
    deriv phiChain v = (1 / 2) * deriv stepQuintic ((v + 1) / 2) := (hasDerivAt_phiChain v).deriv

theorem deriv_phiChain_nonneg (v : ℝ) : 0 ≤ deriv phiChain v := by
  rw [deriv_phiChain_eq]; exact mul_nonneg (by norm_num) (deriv_stepQuintic_nonneg _)

theorem deriv_phiChain_le (v : ℝ) : deriv phiChain v ≤ 15 / 16 := by
  rw [deriv_phiChain_eq]; linarith [deriv_stepQuintic_le ((v + 1) / 2)]

theorem deriv_phiChain_pos_of_mem_Ioo {v : ℝ} (hv0 : -1 < v) (hv1 : v < 1) :
    0 < deriv phiChain v := by
  rw [deriv_phiChain_eq]
  exact mul_pos (by norm_num) (deriv_stepQuintic_pos_of_mem_Ioo (by linarith) (by linarith))

private lemma deriv_phiChain_ge_of_sym_Icc {v a c : ℝ} (hlo : a ≤ (v + 1) / 2)
    (hhi : (v + 1) / 2 ≤ 1 - a) (ha0 : 0 < a) (ha1 : a < 1)
    (hc : c ≤ (1 / 2) * (30 * (a * (1 - a)) ^ 2)) : c ≤ deriv phiChain v := by
  rw [deriv_phiChain_eq, (hasDerivAt_stepQuintic_aux _).deriv]
  set t : ℝ := (v + 1) / 2
  rw [show stepQuinticDeriv t = 30 * (t * (1 - t)) ^ 2 by
    simp [stepQuinticDeriv, show ¬ t ≤ 0 by linarith, show t < 1 by linarith]; ring]
  have h1 : a * (1 - a) ≤ t * (1 - t) := by nlinarith
  have h2 : (a * (1 - a)) ^ 2 ≤ (t * (1 - t)) ^ 2 := by nlinarith [mul_pos ha0 (sub_pos.mpr ha1)]
  linarith

theorem deriv_phiChain_ge_half_of_abs_le_half {v : ℝ} (hv : |v| ≤ 1 / 2) :
    1 / 2 ≤ deriv phiChain v := by
  rw [abs_le] at hv
  exact deriv_phiChain_ge_of_sym_Icc (a := 1 / 4) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)

theorem deriv_phiChain_ge_twelfth_of_abs_le_three_quarters {v : ℝ} (hv : |v| ≤ 3 / 4) :
    1 / 12 ≤ deriv phiChain v := by
  rw [abs_le] at hv
  exact deriv_phiChain_ge_of_sym_Icc (a := 1 / 8) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num)

@[simp] theorem deriv_phiChain_of_le_neg_one {v : ℝ} (hv : v ≤ -1) : deriv phiChain v = 0 := by
  rw [deriv_phiChain_eq, (hasDerivAt_stepQuintic_aux _).deriv]
  simp [stepQuinticDeriv, show (v + 1) / 2 ≤ 0 by linarith]

@[simp] theorem deriv_phiChain_of_one_le {v : ℝ} (hv : 1 ≤ v) : deriv phiChain v = 0 := by
  rw [deriv_phiChain_eq, (hasDerivAt_stepQuintic_aux _).deriv]
  simp [stepQuinticDeriv, show ¬ (v + 1) / 2 ≤ 0 by linarith, show ¬ (v + 1) / 2 < 1 by linarith]

theorem hasDerivAt_deriv_phiChain (v : ℝ) :
    HasDerivAt (deriv phiChain) ((1 / 4) * deriv (deriv stepQuintic) ((v + 1) / 2)) v := by
  rw [show deriv phiChain = fun s : ℝ ↦ (1 / 2) * deriv stepQuintic ((s + 1) / 2) from
    funext deriv_phiChain_eq]
  exact ((hasDerivAt_deriv_stepQuintic_comp
    (((hasDerivAt_id v).add_const 1).div_const 2)).const_mul (1 / 2)).congr_deriv (by simp; ring)

theorem abs_deriv_deriv_phiChain_le (v : ℝ) : |deriv (deriv phiChain) v| ≤ 3 / 2 := by
  rw [(hasDerivAt_deriv_phiChain v).deriv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith [abs_deriv_deriv_stepQuintic_le ((v + 1) / 2)]

end QuinticStep

/-! ### 2. Unscaled $T$-Step Zero-Chain Objective (`zeroChainBase`) -/

section ZeroChainBase

private lemma innerSL_eq_toDual_euc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (v : E) : innerSL ℝ v = InnerProductSpace.toDual ℝ E v := by
  ext y; simp [InnerProductSpace.toDual_apply_apply]

theorem gradient_eq_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g : E} {x : E}
    (hfd : HasFDerivAt f (innerSL ℝ g) x) : gradient f x = g := by
  rw [gradient, hfd.fderiv, innerSL_eq_toDual_euc, LinearIsometryEquiv.symm_apply_apply]

theorem hasFDerivAt_coord {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp k)
      (innerSL ℝ (EuclideanSpace.single k 1)) x := by
  have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp k) =
      innerSL ℝ (EuclideanSpace.single k 1) := by
    ext y; simp [EuclideanSpace.inner_single_left]
  rw [hlin]; exact (innerSL ℝ (EuclideanSpace.single k 1)).hasFDerivAt

theorem hasFDerivAt_comp_coord {d : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (hg : HasDerivAt g g' (x.ofLp k)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ g (y.ofLp k))
      (innerSL ℝ (g' • EuclideanSpace.single k 1)) x := by
  have h := hg.comp_hasFDerivAt x (hasFDerivAt_coord k x)
  have heq : g' • innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) =
      innerSL ℝ (g' • EuclideanSpace.single k (1 : ℝ)) := by
    ext y; simp
  rwa [heq] at h

theorem hasFDerivAt_comp_neg_coord {d : ℕ} {g : ℝ → ℝ} {g' : ℝ} (k : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) (hg : HasDerivAt g g' (-x.ofLp k)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ g (-y.ofLp k))
      (innerSL ℝ ((-g') • EuclideanSpace.single k 1)) x := by
  have h := hg.comp_hasFDerivAt x (hasFDerivAt_coord k x).neg
  have heq : g' • -(innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) =
      innerSL ℝ ((-g') • EuclideanSpace.single k (1 : ℝ)) := by
    ext y; simp
  rwa [heq] at h

private lemma hasDerivAt_psiChain_self (u : ℝ) : HasDerivAt psiChain (deriv psiChain u) u := by
  rw [deriv_psiChain_eq]; exact hasDerivAt_psiChain u

private lemma hasDerivAt_phiChain_self (v : ℝ) : HasDerivAt phiChain (deriv phiChain v) v := by
  rw [deriv_phiChain_eq]; exact hasDerivAt_phiChain v

private lemma hasFDerivAt_pair_term {d : ℕ} (k₁ k₂ : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        psiChain (-y.ofLp k₁) * phiChain (-y.ofLp k₂) -
          psiChain (y.ofLp k₁) * phiChain (y.ofLp k₂))
      (innerSL ℝ
        ((-(deriv psiChain (-x.ofLp k₁) * phiChain (-x.ofLp k₂) +
            deriv psiChain (x.ofLp k₁) * phiChain (x.ofLp k₂))) •
          EuclideanSpace.single k₁ 1 +
         (-(psiChain (-x.ofLp k₁) * deriv phiChain (-x.ofLp k₂) +
            psiChain (x.ofLp k₁) * deriv phiChain (x.ofLp k₂))) •
          EuclideanSpace.single k₂ 1)) x := by
  have h1 := hasFDerivAt_comp_neg_coord k₁ x (hasDerivAt_psiChain_self _)
  have h2 := hasFDerivAt_comp_neg_coord k₂ x (hasDerivAt_phiChain_self _)
  have h3 := hasFDerivAt_comp_coord k₁ x (hasDerivAt_psiChain_self _)
  have h4 := hasFDerivAt_comp_coord k₂ x (hasDerivAt_phiChain_self _)
  convert (h1.mul h2).sub (h3.mul h4) using 1
  ext y; simp; ring

/-- Unscaled `T`-step zero-chain objective (`0` when `T = 0` or `d < T`). -/
def zeroChainBase {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : 0 < T ∧ T ≤ d then
    -phiChain (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) +
      ∑ i ∈ Finset.range (T - 1),
        if hi : i < T - 1 then
          psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, by omega⟩) -
            psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, by omega⟩)
        else 0
  else 0

theorem zeroChainBase_def {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainBase T x =
      if h : 0 < T ∧ T ≤ d then
        -phiChain (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) +
          ∑ i ∈ Finset.range (T - 1),
            if hi : i < T - 1 then
              psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, by omega⟩) -
                psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, by omega⟩)
            else 0
      else 0 := by
  unfold zeroChainBase; rfl

@[simp]
theorem zeroChainBase_zero_steps {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainBase 0 x = 0 := by
  unfold zeroChainBase; simp

theorem zeroChainBase_zero_at_origin {d : ℕ} (T : ℕ) :
    zeroChainBase (d := d) T 0 = if 0 < T ∧ T ≤ d then -(1 / 2) else 0 := by
  unfold zeroChainBase
  split_ifs with h1
  · have hphi0 : phiChain (0 : ℝ) = 1 / 2 := by
      have hsym := phiChain_neg (0 : ℝ); simp only [neg_zero] at hsym; linarith
    simp [hphi0]
  · rfl

theorem abs_zeroChainBase_le {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    |zeroChainBase T x| ≤ (T : ℝ) := by
  unfold zeroChainBase
  split_ifs with h
  · have h0 : |-phiChain (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩)| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (phiChain_nonneg _)]; exact phiChain_le_one _
    have hsum :
        |∑ i ∈ Finset.range (T - 1),
          if hi : i < T - 1 then
            psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, by omega⟩) -
              psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, by omega⟩)
          else 0| ≤
          ((T - 1 : ℕ) : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ Finset.range (T - 1),
              |if hi : i < T - 1 then
                psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, by omega⟩) -
                  psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, by omega⟩)
              else 0|
          ≤ ∑ _i ∈ Finset.range (T - 1), (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hi
            · have ha0 := mul_nonneg (psiChain_nonneg (-x.ofLp ⟨i, by omega⟩))
                (phiChain_nonneg (-x.ofLp ⟨i + 1, by omega⟩))
              have ha1 :
                  psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, by omega⟩) ≤ 1 := by
                nlinarith [psiChain_nonneg (-x.ofLp ⟨i, by omega⟩),
                  psiChain_le_one (-x.ofLp ⟨i, by omega⟩),
                  phiChain_nonneg (-x.ofLp ⟨i + 1, by omega⟩),
                  phiChain_le_one (-x.ofLp ⟨i + 1, by omega⟩)]
              have hb0 := mul_nonneg (psiChain_nonneg (x.ofLp ⟨i, by omega⟩))
                (phiChain_nonneg (x.ofLp ⟨i + 1, by omega⟩))
              have hb1 :
                  psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, by omega⟩) ≤ 1 := by
                nlinarith [psiChain_nonneg (x.ofLp ⟨i, by omega⟩),
                  psiChain_le_one (x.ofLp ⟨i, by omega⟩),
                  phiChain_nonneg (x.ofLp ⟨i + 1, by omega⟩),
                  phiChain_le_one (x.ofLp ⟨i + 1, by omega⟩)]
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            · norm_num
        _ = ((T - 1 : ℕ) : ℝ) := by simp
    have hT : (1 : ℝ) + ((T - 1 : ℕ) : ℝ) = (T : ℝ) := by
      have : 1 + (T - 1) = T := Nat.add_sub_of_le h.1; exact_mod_cast this
    exact (abs_add_le _ _).trans (by linarith)
  · simp

/-- `k`-th coordinate of the gradient of `zeroChainBase T` at `x`. -/
def zeroChainBaseGradCoord {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) : ℝ :=
  if h : 0 < T ∧ T ≤ d then
    -((if k.val = 0 then deriv phiChain (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) else 0) +
      (if h1 : 1 ≤ k.val ∧ k.val < T then
        psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
          psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)
      else 0) +
      (if h2 : k.val < T - 1 then
        deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
          deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
      else 0))
  else 0

theorem zeroChainBaseGradCoord_def {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    zeroChainBaseGradCoord T x k =
      if h : 0 < T ∧ T ≤ d then
        -((if k.val = 0 then deriv phiChain (x.ofLp ⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩) else 0) +
          (if h1 : 1 ≤ k.val ∧ k.val < T then
            psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
              psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)
          else 0) +
          (if h2 : k.val < T - 1 then
            deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
              deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
          else 0))
      else 0 := by
  unfold zeroChainBaseGradCoord; rfl

@[simp]
theorem zeroChainBaseGradCoord_zero_steps {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    zeroChainBaseGradCoord 0 x k = 0 := by
  unfold zeroChainBaseGradCoord; simp

/-- Explicit gradient vector of `zeroChainBase T` at `x`. -/
def zeroChainBaseGrad {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (zeroChainBaseGradCoord T x)

theorem zeroChainBaseGrad_def {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    zeroChainBaseGrad T x = WithLp.toLp 2 (zeroChainBaseGradCoord T x) := by
  unfold zeroChainBaseGrad; rfl

@[simp]
theorem zeroChainBaseGrad_apply {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (zeroChainBaseGrad T x).ofLp k = zeroChainBaseGradCoord T x k := by
  rw [zeroChainBaseGrad_def, WithLp.ofLp_toLp]

private lemma sum_fin_lt_eq_range {d m : ℕ} (hd : 0 < d) (hmd : m ≤ d) (f : (i : ℕ) → i < d → ℝ) :
    (∑ k : Fin d, if hk : k.val < m then f k.val (Nat.lt_of_lt_of_le hk hmd) else 0) =
      ∑ i ∈ Finset.range m, if hi : i < d then f i hi else 0 := by
  have hfilt :
      (∑ k : Fin d, if hk : k.val < m then f k.val (Nat.lt_of_lt_of_le hk hmd) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.val < m),
          if hk : k.val < m then f k.val (Nat.lt_of_lt_of_le hk hmd) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_nbij' (fun k : Fin d ↦ k.val)
    (fun i : ℕ ↦ if hi : i < d then ⟨i, hi⟩ else ⟨0, hd⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_range]; exact hk
  · intro i hi; simp only [Finset.mem_range] at hi
    have hid : i < d := by omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hid, ↓reduceDIte]
    exact hi
  · intro k _; simp [k.isLt]
  · intro i hi; simp only [Finset.mem_range] at hi; simp [show i < d by omega]
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp [hk, k.isLt]

private lemma sum_fin_Ico_eq_range {d T : ℕ} (hd : 0 < d) (hTd : T ≤ d)
    (f : (i : ℕ) → i + 1 < d → ℝ) :
    (∑ k : Fin d, if h1 : 1 ≤ k.val ∧ k.val < T then f (k.val - 1) (by omega) else 0) =
      ∑ i ∈ Finset.range (T - 1), if hi : i + 1 < d then f i hi else 0 := by
  have hfilt :
      (∑ k : Fin d, if h1 : 1 ≤ k.val ∧ k.val < T then f (k.val - 1) (by omega) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ 1 ≤ k.val ∧ k.val < T),
          if h1 : 1 ≤ k.val ∧ k.val < T then f (k.val - 1) (by omega) else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> rfl
  rw [hfilt]
  refine Finset.sum_nbij' (fun k : Fin d ↦ k.val - 1)
    (fun i : ℕ ↦ if hi : i + 1 < d then ⟨i + 1, hi⟩ else ⟨0, hd⟩) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_range]; omega
  · intro i hi; simp only [Finset.mem_range] at hi
    have hid : i + 1 < d := by omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hid, ↓reduceDIte]
    omega
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [show k.val - 1 + 1 < d by omega, ↓reduceDIte]; ext; simp; omega
  · intro i hi; simp only [Finset.mem_range] at hi; simp [show i + 1 < d by omega]
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hkeq : (⟨k.val - 1 + 1, by omega⟩ : Fin d) = k := by ext; simp; omega
    simp [hk]

private def zeroChainBasePairTerm {d : ℕ} (T i : ℕ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hi : i + 1 < d ∧ i < T - 1 then
    psiChain (-y.ofLp ⟨i, by omega⟩) * phiChain (-y.ofLp ⟨i + 1, hi.1⟩) -
      psiChain (y.ofLp ⟨i, by omega⟩) * phiChain (y.ofLp ⟨i + 1, hi.1⟩)
  else 0

private def zeroChainBasePairGrad {d : ℕ} (T i : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  if hi : i + 1 < d ∧ i < T - 1 then
    innerSL ℝ
      ((-(deriv psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, hi.1⟩) +
          deriv psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, hi.1⟩))) •
        EuclideanSpace.single ⟨i, by omega⟩ (1 : ℝ) +
       (-(psiChain (-x.ofLp ⟨i, by omega⟩) * deriv phiChain (-x.ofLp ⟨i + 1, hi.1⟩) +
          psiChain (x.ofLp ⟨i, by omega⟩) * deriv phiChain (x.ofLp ⟨i + 1, hi.1⟩))) •
        EuclideanSpace.single ⟨i + 1, hi.1⟩ (1 : ℝ))
  else 0

private lemma hasFDerivAt_zeroChainBasePairTerm {d : ℕ} (T i : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (zeroChainBasePairTerm T i) (zeroChainBasePairGrad T i x) x := by
  by_cases hi : i + 1 < d ∧ i < T - 1
  · have hterm := hasFDerivAt_pair_term (d := d) ⟨i, by omega⟩ ⟨i + 1, hi.1⟩ x
    have hg : zeroChainBasePairGrad T i x =
        innerSL ℝ
          ((-(deriv psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, hi.1⟩) +
              deriv psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, hi.1⟩))) •
            EuclideanSpace.single ⟨i, by omega⟩ (1 : ℝ) +
           (-(psiChain (-x.ofLp ⟨i, by omega⟩) * deriv phiChain (-x.ofLp ⟨i + 1, hi.1⟩) +
              psiChain (x.ofLp ⟨i, by omega⟩) * deriv phiChain (x.ofLp ⟨i + 1, hi.1⟩))) •
            EuclideanSpace.single ⟨i + 1, hi.1⟩ (1 : ℝ)) := by
      simp [zeroChainBasePairGrad, hi]
    rw [hg]
    exact hterm.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
      simp [zeroChainBasePairTerm, hi])
  · have h0 : zeroChainBasePairTerm (d := d) T i = fun _ ↦ (0 : ℝ) := by
      ext v; simp [zeroChainBasePairTerm, hi]
    have hg0 : zeroChainBasePairGrad T i x = 0 := by
      simp [zeroChainBasePairGrad, hi]
    rw [h0, hg0]; exact hasFDerivAt_const (0 : ℝ) x

private lemma inner_zeroChainBaseGrad_eq {d T : ℕ} (h : 0 < T ∧ T ≤ d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    (innerSL ℝ (zeroChainBaseGrad T x)) y =
      (-(innerSL ℝ (deriv phiChain (x.ofLp (⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩ : Fin d)) •
          EuclideanSpace.single (⟨0, Nat.lt_of_lt_of_le h.1 h.2⟩ : Fin d) (1 : ℝ))) +
        ∑ i ∈ Finset.range (T - 1), zeroChainBasePairGrad T i x) y := by
  have hd : 0 < d := Nat.lt_of_lt_of_le h.1 h.2
  have hg_coord : ∀ k : Fin d,
      (zeroChainBaseGrad T x).ofLp k =
        -((if k.val = 0 then deriv phiChain (x.ofLp ⟨0, hd⟩) else 0) +
          (if h1 : 1 ≤ k.val ∧ k.val < T then
            psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
              psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)
          else 0) +
          (if h2 : k.val < T - 1 then
            deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
              deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
          else 0)) := by
    intro k; rw [zeroChainBaseGrad_apply, zeroChainBaseGradCoord_def]; split_ifs <;> rfl
  have hs0 : ∑ k : Fin d,
      (if k.val = 0 then deriv phiChain (x.ofLp ⟨0, hd⟩) else 0) * y.ofLp k =
      deriv phiChain (x.ofLp ⟨0, hd⟩) * y.ofLp ⟨0, hd⟩ := by
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro k _ hk; have : k.val ≠ 0 := fun h0' ↦ hk (Fin.ext h0'); simp [this]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hs1 : ∑ k : Fin d,
      (if h1 : 1 ≤ k.val ∧ k.val < T then
        (psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
          psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)) * y.ofLp k
      else 0) =
      ∑ i ∈ Finset.range (T - 1),
        if hi : i + 1 < d ∧ i < T - 1 then
          (psiChain (-x.ofLp ⟨i, by omega⟩) * deriv phiChain (-x.ofLp ⟨i + 1, hi.1⟩) +
            psiChain (x.ofLp ⟨i, by omega⟩) * deriv phiChain (x.ofLp ⟨i + 1, hi.1⟩)) *
            y.ofLp ⟨i + 1, hi.1⟩
        else 0 := by
    have h1 := sum_fin_Ico_eq_range hd h.2 (fun i hi ↦
      (psiChain (-x.ofLp ⟨i, by omega⟩) * deriv phiChain (-x.ofLp ⟨i + 1, hi⟩) +
        psiChain (x.ofLp ⟨i, by omega⟩) * deriv phiChain (x.ofLp ⟨i + 1, hi⟩)) *
        y.ofLp ⟨i + 1, hi⟩)
    have hlhs :
        (∑ k : Fin d,
          if h1 : 1 ≤ k.val ∧ k.val < T then
            (psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
              psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)) * y.ofLp k
          else 0) =
        ∑ k : Fin d,
          if h1 : 1 ≤ k.val ∧ k.val < T then
            (psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) *
                deriv phiChain (-x.ofLp ⟨k.val - 1 + 1, by omega⟩) +
              psiChain (x.ofLp ⟨k.val - 1, by omega⟩) *
                deriv phiChain (x.ofLp ⟨k.val - 1 + 1, by omega⟩)) *
              y.ofLp ⟨k.val - 1 + 1, by omega⟩
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h1'
      · have hkeq : (⟨k.val - 1 + 1, by omega⟩ : Fin d) = k := Fin.ext (by simp; omega)
        simp only [hkeq]
      · rfl
    rw [hlhs, h1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < T - 1 := Finset.mem_range.mp hi
    have hid : i + 1 < d := by omega
    simp [hi', hid]
  have hs2 : ∑ k : Fin d,
      (if h2 : k.val < T - 1 then
        (deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
          deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)) * y.ofLp k
      else 0) =
      ∑ i ∈ Finset.range (T - 1),
        if hi : i + 1 < d ∧ i < T - 1 then
          (deriv psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, hi.1⟩) +
            deriv psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, hi.1⟩)) *
            y.ofLp ⟨i, by omega⟩
        else 0 := by
    have h2 := sum_fin_lt_eq_range hd (by omega : T - 1 ≤ d) (fun i hi ↦
      if hi2 : i < T - 1 then
        (deriv psiChain (-x.ofLp ⟨i, hi⟩) * phiChain (-x.ofLp ⟨i + 1, by omega⟩) +
          deriv psiChain (x.ofLp ⟨i, hi⟩) * phiChain (x.ofLp ⟨i + 1, by omega⟩)) *
          y.ofLp ⟨i, hi⟩
      else 0)
    have hlhs2 :
        (∑ k : Fin d,
          if h2 : k.val < T - 1 then
            (deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
              deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)) * y.ofLp k
          else 0) =
        ∑ k : Fin d,
          if hk : k.val < T - 1 then
            if hi2 : k.val < T - 1 then
              (deriv psiChain (-x.ofLp ⟨k.val, Nat.lt_of_lt_of_le hk (by omega)⟩) *
                  phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
                deriv psiChain (x.ofLp ⟨k.val, Nat.lt_of_lt_of_le hk (by omega)⟩) *
                  phiChain (x.ofLp ⟨k.val + 1, by omega⟩)) *
                y.ofLp ⟨k.val, Nat.lt_of_lt_of_le hk (by omega)⟩
            else 0
          else 0 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> rfl
    rw [hlhs2, h2]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < T - 1 := Finset.mem_range.mp hi
    have hid : i < d := by omega
    have hid1 : i + 1 < d := by omega
    simp [hi', hid, hid1]
  have hsplit : ∑ k : Fin d,
      -((if k.val = 0 then deriv phiChain (x.ofLp ⟨0, hd⟩) else 0) +
        (if h1 : 1 ≤ k.val ∧ k.val < T then
          psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
            psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)
        else 0) +
        (if h2 : k.val < T - 1 then
          deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
            deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)
        else 0)) * y.ofLp k =
      -(∑ k : Fin d,
          (if k.val = 0 then deriv phiChain (x.ofLp ⟨0, hd⟩) else 0) * y.ofLp k +
        ∑ k : Fin d,
          (if h1 : 1 ≤ k.val ∧ k.val < T then
            (psiChain (-x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (-x.ofLp k) +
              psiChain (x.ofLp ⟨k.val - 1, by omega⟩) * deriv phiChain (x.ofLp k)) * y.ofLp k
          else 0) +
        ∑ k : Fin d,
          (if h2 : k.val < T - 1 then
            (deriv psiChain (-x.ofLp k) * phiChain (-x.ofLp ⟨k.val + 1, by omega⟩) +
              deriv psiChain (x.ofLp k) * phiChain (x.ofLp ⟨k.val + 1, by omega⟩)) * y.ofLp k
          else 0)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring
  have hrhs_sum : (∑ i ∈ Finset.range (T - 1), zeroChainBasePairGrad T i x) y =
      ∑ i ∈ Finset.range (T - 1),
        if hi : i + 1 < d ∧ i < T - 1 then
          ((-(deriv psiChain (-x.ofLp ⟨i, by omega⟩) *
                phiChain (-x.ofLp ⟨i + 1, hi.1⟩) +
              deriv psiChain (x.ofLp ⟨i, by omega⟩) *
                phiChain (x.ofLp ⟨i + 1, hi.1⟩))) * y.ofLp ⟨i, by omega⟩ +
           (-(psiChain (-x.ofLp ⟨i, by omega⟩) *
                deriv phiChain (-x.ofLp ⟨i + 1, hi.1⟩) +
              psiChain (x.ofLp ⟨i, by omega⟩) *
                deriv phiChain (x.ofLp ⟨i + 1, hi.1⟩))) * y.ofLp ⟨i + 1, hi.1⟩)
        else 0 := by
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i < T - 1 := Finset.mem_range.mp hi
    have hid1 : i + 1 < d := by omega
    simp only [zeroChainBasePairGrad, hi', hid1, and_self, ↓reduceDIte, innerSL_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.inner_single_left, one_mul]
  simp only [add_apply, neg_apply, innerSL_apply_apply, hrhs_sum]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm (y.ofLp _), hg_coord,
    inner_smul_left, EuclideanSpace.inner_single_left, one_mul]
  rw [hsplit, hs0, hs1, hs2, neg_add, neg_add, add_assoc,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' : i < T - 1 := Finset.mem_range.mp hi
  have hid1 : i + 1 < d := by omega
  simp only [hi', hid1, and_self, ↓reduceDIte]
  ring

theorem hasFDerivAt_zeroChainBase {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (zeroChainBase T) (innerSL ℝ (zeroChainBaseGrad T x)) x := by
  by_cases h : 0 < T ∧ T ≤ d
  · have hd : 0 < d := Nat.lt_of_lt_of_le h.1 h.2
    have hfun : zeroChainBase T = fun y : EuclideanSpace ℝ (Fin d) ↦
        -phiChain (y.ofLp ⟨0, hd⟩) +
          ∑ i ∈ Finset.range (T - 1), zeroChainBasePairTerm T i y := by
      ext y; simp only [zeroChainBase_def, h]
      refine congrArg (-phiChain (y.ofLp ⟨0, hd⟩) + ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
      have hi' : i < T - 1 := Finset.mem_range.mp hi
      have hid1 : i + 1 < d := by omega
      simp [zeroChainBasePairTerm, hi', hid1]
    rw [hfun]
    have h0 := (hasFDerivAt_comp_coord ⟨0, hd⟩ x (hasDerivAt_phiChain_self _)).neg
    have hsum : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin d) ↦
          ∑ i ∈ Finset.range (T - 1), zeroChainBasePairTerm T i y)
        (∑ i ∈ Finset.range (T - 1), zeroChainBasePairGrad T i x) x :=
      HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_zeroChainBasePairTerm T i x
    convert h0.add hsum using 1
    ext y
    exact inner_zeroChainBaseGrad_eq h x y
  · have hfun : zeroChainBase T = fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) := by
      ext y; simp [zeroChainBase, h]
    have hg0 : zeroChainBaseGrad T x = 0 := by
      ext k; simp [zeroChainBaseGrad, zeroChainBaseGradCoord, h]
    rw [hfun, hg0, map_zero]; exact hasFDerivAt_const (0 : ℝ) x

theorem gradient_zeroChainBase_eq {d : ℕ} (T : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (zeroChainBase T) x = zeroChainBaseGrad T x :=
  gradient_eq_of_hasFDerivAt (hasFDerivAt_zeroChainBase T x)

theorem differentiable_zeroChainBase {d : ℕ} (T : ℕ) :
    Differentiable ℝ (zeroChainBase (d := d) T) :=
  fun x ↦ (hasFDerivAt_zeroChainBase T x).differentiableAt

theorem contDiff_zeroChainBase {d : ℕ} (T : ℕ) :
    ContDiff ℝ 2 (zeroChainBase (d := d) T) := by
  by_cases h : 0 < T ∧ T ≤ d
  · have hd : 0 < d := Nat.lt_of_lt_of_le h.1 h.2
    have hfun : zeroChainBase T = fun y : EuclideanSpace ℝ (Fin d) ↦
        -phiChain (y.ofLp ⟨0, hd⟩) +
          ∑ i ∈ Finset.range (T - 1),
            if hi : i < T - 1 then
              psiChain (-y.ofLp ⟨i, by omega⟩) * phiChain (-y.ofLp ⟨i + 1, by omega⟩) -
                psiChain (y.ofLp ⟨i, by omega⟩) * phiChain (y.ofLp ⟨i + 1, by omega⟩)
            else 0 := by
      ext y; rw [zeroChainBase_def]; split_ifs; rfl
    rw [hfun]
    have hcoord : ∀ k : Fin d, ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp k) := by
      intro k
      have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ y.ofLp k) =
          innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) := by
        ext y; simp [EuclideanSpace.inner_single_left]
      rw [heq]
      exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff
    refine (contDiff_phiChain.comp (hcoord _)).neg.add (ContDiff.sum fun i hi ↦ ?_)
    have hi' : i < T - 1 := Finset.mem_range.mp hi
    have hcongr :
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          if hi : i < T - 1 then
            psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, by omega⟩) -
              psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, by omega⟩)
          else 0) =
        fun x : EuclideanSpace ℝ (Fin d) ↦
          psiChain (-x.ofLp ⟨i, by omega⟩) * phiChain (-x.ofLp ⟨i + 1, by omega⟩) -
            psiChain (x.ofLp ⟨i, by omega⟩) * phiChain (x.ofLp ⟨i + 1, by omega⟩) :=
      funext fun x ↦ by split_ifs; rfl
    rw [hcongr]
    exact ((contDiff_psiChain.comp (hcoord ⟨i, by omega⟩).neg).mul
      (contDiff_phiChain.comp (hcoord ⟨i + 1, by omega⟩).neg)).sub
      ((contDiff_psiChain.comp (hcoord ⟨i, by omega⟩)).mul
        (contDiff_phiChain.comp (hcoord ⟨i + 1, by omega⟩)))
  · have hfun : zeroChainBase T = fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ) := by
      ext y; simp [zeroChainBase, h]
    rw [hfun]; exact contDiff_const

end ZeroChainBase

end Papers.arxiv_2405_09742

end

end
