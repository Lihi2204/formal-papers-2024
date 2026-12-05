module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Malaguti, Elisa Sovrano, "Wavefronts
   for a degenerate reaction-diffusion system with application to bacterial growth models",
   arXiv:2407.10218 (v1), https://arxiv.org/abs/2407.10218, DOI:
   https://doi.org/10.1016/j.jde.2025.113593. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10218.Defs
public import Papers.arxiv_2407_10218.NutrientHalfLine

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Bacteria Shooting Problem on `(-∞, 0]`

Formalizes under standard Lean axioms the qualitative analysis and shooting argument for the
first-order bacteria initial value problem `(3.11)` on `(-∞, 0]`, including the uniform exponential
tail estimate needed for Schauder compactness.

## Main declarations

* `Papers.«arxiv-2407.10218».IsBacteriaIVPSol`: first-order bacteria initial value problem on a
  subinterval `I ⊆ (-∞, 0]` containing `0`.
* `Papers.«arxiv-2407.10218».bacteriaIVP_strictMono_of_deriv_nonneg`: monotonicity propagation to
  the left once `y'(ξ₀) ≥ 0`.
* `Papers.«arxiv-2407.10218».bacteriaIVP_gt_one_of_eq_one` and
  `Papers.«arxiv-2407.10218».exists_bacteriaIVP_at_one`: global continuation above `1` once a
  solution hits `1`.
* `Papers.«arxiv-2407.10218».bacteriaIVP_hits_one_near_one`: initial data close to `1` hit `1`
  in finite negative time.
* `Papers.«arxiv-2407.10218».exists_unique_bacteriaIVP_shooting`: existence, uniqueness, strict
  monotonicity, and uniform exponential tail bound for the shooting solution connecting `1` at `-∞`.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 3.1):
  `eq-iv`, `prop-4`, `prop-6`, `prop-corbis`, and `prop-y`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter Metric Set Topology
open scoped NNReal

section BacteriaShooting

/-- Right-hand side of the first-order bacteria ODE `(3.11)` on `(-∞, 0]`. -/
private noncomputable def bacteriaRHS (D c : ℝ) (η : ℝ → ℝ) (ξ y : ℝ) : ℝ :=
  (c * (1 - y) - derivWithin η (Iic 0) ξ - c * η ξ) / (D * η ξ * y)

/-- Solution of the first-order bacteria initial value problem `(3.11)` on an interval
`I ⊆ (-∞, 0]` containing `0`: `y` is continuous and strictly positive on `I`, `y(0) = y₀`, and
`y'(ξ) = (c (1 - y(ξ)) - η'(ξ) - c η(ξ)) / (D η(ξ) y(ξ))` within `I`. -/
def IsBacteriaIVPSol (D c : ℝ) (η : ℝ → ℝ) (y₀ : ℝ) (I : Set ℝ) (y : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ I ⊆ Iic 0 ∧ ContinuousOn y I ∧ y 0 = y₀ ∧ (∀ ξ ∈ I, 0 < y ξ) ∧
    ∀ ξ ∈ I, HasDerivWithinAt y
      ((c * (1 - y ξ) - derivWithin η (Iic 0) ξ - c * η ξ) / (D * η ξ * y ξ)) I ξ

theorem isBacteriaIVPSol_def (D c : ℝ) (η : ℝ → ℝ) (y₀ : ℝ) (I : Set ℝ) (y : ℝ → ℝ) :
    IsBacteriaIVPSol D c η y₀ I y = (0 ∈ I ∧ I ⊆ Iic 0 ∧ ContinuousOn y I ∧ y 0 = y₀ ∧
      (∀ ξ ∈ I, 0 < y ξ) ∧ ∀ ξ ∈ I, HasDerivWithinAt y
        ((c * (1 - y ξ) - derivWithin η (Iic 0) ξ - c * η ξ) / (D * η ξ * y ξ)) I ξ) := by
  rfl

@[simp, grind =]
theorem isBacteriaIVPSol_iff {D c : ℝ} {η : ℝ → ℝ} {y₀ : ℝ} {I : Set ℝ} {y : ℝ → ℝ} :
    IsBacteriaIVPSol D c η y₀ I y ↔ 0 ∈ I ∧ I ⊆ Iic 0 ∧ ContinuousOn y I ∧ y 0 = y₀ ∧
      (∀ ξ ∈ I, 0 < y ξ) ∧ ∀ ξ ∈ I, HasDerivWithinAt y
        ((c * (1 - y ξ) - derivWithin η (Iic 0) ξ - c * η ξ) / (D * η ξ * y ξ)) I ξ := by
  rfl

/-- Uniform bound and Lipschitz constant for the clamped bacteria ODE RHS
`fun ξ y ↦ bacteriaRHS D c η ξ (max r y)` on `Icc a 0 × ℝ` (`r > 0`). -/
private theorem bacteriaRHS_clamped_bound_lip {D c a r : ℝ} (hD : 0 < D) (hc : 0 < c)
    (ha : a ≤ 0) (hr : 0 < r) {η : ℝ → ℝ} (hη_C2 : ContDiffOn ℝ 2 η (Iic 0))
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) :
    let F : ℝ → ℝ → ℝ := fun ξ y ↦ bacteriaRHS D c η ξ (max r y)
    ∃ L K : ℝ≥0,
      (∀ ξ ∈ Icc a 0, ∀ y : ℝ, ‖F ξ y‖ ≤ (L : ℝ)) ∧
      (∀ ξ ∈ Icc a 0, LipschitzWith K (F ξ)) ∧
      (∀ y : ℝ, ContinuousOn (fun ξ ↦ F ξ y) (Icc a 0)) := by
  intro F
  have hη'_C1 : ContDiffOn ℝ 1 (derivWithin η (Iic 0)) (Iic 0) :=
    hη_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)
  have hsub : Icc a 0 ⊆ Iic 0 := fun _ ht ↦ ht.2
  obtain ⟨ξm, hξm_mem, hξm_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr ha) (hη_C2.continuousOn.mono hsub)
  set mη : ℝ := η ξm
  have hmη_pos : 0 < mη := hη_pos ξm hξm_mem.2
  let num : ℝ → ℝ := fun ξ ↦ c - derivWithin η (Iic 0) ξ - c * η ξ
  have hnum_cont : ContinuousOn (fun ξ ↦ |num ξ|) (Icc a 0) :=
    ((continuousOn_const.sub (hη'_C1.continuousOn.mono hsub)).sub
      ((hη_C2.continuousOn.mono hsub).const_mul c)).abs
  obtain ⟨ξM, _, hξM_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha) hnum_cont
  set Mnum : ℝ := |num ξM|
  set L : ℝ≥0 := Real.toNNReal (Mnum / (D * mη * r) + c / (D * mη))
  set K : ℝ≥0 := Real.toNNReal (Mnum / (D * mη * r ^ 2))
  have hL_val : (L : ℝ) = Mnum / (D * mη * r) + c / (D * mη) := Real.coe_toNNReal _ (by positivity)
  have hK_val : (K : ℝ) = Mnum / (D * mη * r ^ 2) := Real.coe_toNNReal _ (by positivity)
  have hsplit : ∀ ξ ∈ Icc a 0, ∀ z : ℝ, z ≠ 0 →
      bacteriaRHS D c η ξ z = num ξ / (D * η ξ) * z⁻¹ - c / (D * η ξ) := fun ξ hξ z hz ↦ by
    dsimp [bacteriaRHS, num]; field_simp [(mul_pos hD (hη_pos ξ hξ.2)).ne', hz]; ring
  refine ⟨L, K, fun ξ hξ y ↦ ?_, fun ξ hξ ↦ ?_, fun y ↦ ?_⟩
  · set z := max r y
    have hηξ : 0 < η ξ := hη_pos ξ hξ.2
    have hMnum : 0 ≤ Mnum := abs_nonneg _
    have hz_pos : 0 < z := hr.trans_le (le_max_left _ _)
    have hη_ge : mη ≤ η ξ := hξm_min hξ
    have hnum_le : |num ξ| ≤ Mnum := hξM_max hξ
    change |bacteriaRHS D c η ξ z| ≤ (L : ℝ)
    rw [hsplit ξ hξ z hz_pos.ne', hL_val]
    calc |num ξ / (D * η ξ) * z⁻¹ - c / (D * η ξ)|
        ≤ |num ξ / (D * η ξ) * z⁻¹| + |c / (D * η ξ)| := abs_sub _ _
      _ = |num ξ| / (D * η ξ * z) + c / (D * η ξ) := by
        rw [abs_mul, abs_div, abs_div, abs_inv, abs_of_pos (mul_pos hD hηξ),
          abs_of_pos hz_pos, abs_of_pos hc]
        field_simp [(mul_pos hD hηξ).ne', hz_pos.ne']
      _ ≤ Mnum / (D * mη * r) + c / (D * mη) := by
        have hden : D * mη * r ≤ D * η ξ * z :=
          mul_le_mul (by nlinarith) (le_max_left _ _) hr.le (by positivity)
        exact add_le_add ((div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left hMnum (by positivity) hden))
          (div_le_div_of_nonneg_left hc.le (mul_pos hD hmη_pos) (by nlinarith))
  · refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    set z₁ := max r y₁; set z₂ := max r y₂
    have hηξ : 0 < η ξ := hη_pos ξ hξ.2
    have hMnum : 0 ≤ Mnum := abs_nonneg _
    have hz₁ : 0 < z₁ := hr.trans_le (le_max_left _ _)
    have hz₂ : 0 < z₂ := hr.trans_le (le_max_left _ _)
    have hη_ge : mη ≤ η ξ := hξm_min hξ
    have hnum_le : |num ξ| ≤ Mnum := hξM_max hξ
    change |bacteriaRHS D c η ξ z₁ - bacteriaRHS D c η ξ z₂| ≤ (K : ℝ) * |y₁ - y₂|
    rw [hsplit ξ hξ z₁ hz₁.ne', hsplit ξ hξ z₂ hz₂.ne', hK_val]
    have hdiff : num ξ / (D * η ξ) * z₁⁻¹ - c / (D * η ξ) -
        (num ξ / (D * η ξ) * z₂⁻¹ - c / (D * η ξ)) =
        num ξ / (D * η ξ * (z₁ * z₂)) * (z₂ - z₁) := by
      field_simp [(mul_pos hD hηξ).ne', hz₁.ne', hz₂.ne']; ring
    rw [hdiff, abs_mul, abs_div, abs_of_pos (mul_pos (mul_pos hD hηξ) (mul_pos hz₁ hz₂)),
      abs_sub_comm z₂ z₁]
    have hrz : r ^ 2 ≤ z₁ * z₂ := by
      rw [sq]; exact mul_le_mul (le_max_left _ _) (le_max_left _ _) hr.le hz₁.le
    have hden : D * mη * r ^ 2 ≤ D * η ξ * (z₁ * z₂) :=
      mul_le_mul (by nlinarith) hrz (by positivity) (by positivity)
    have hfrac : |num ξ| / (D * η ξ * (z₁ * z₂)) ≤ Mnum / (D * mη * r ^ 2) :=
      (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
        (div_le_div_of_nonneg_left hMnum (by positivity) hden)
    have hz_lip : |z₁ - z₂| ≤ |y₁ - y₂| := by
      dsimp [z₁, z₂]
      rcases max_choice r y₁ with h1 | h1 <;> rcases max_choice r y₂ with h2 | h2 <;>
        rw [abs_le] <;> constructor <;>
        linarith [le_max_left r y₁, le_max_right r y₁, le_max_left r y₂, le_max_right r y₂,
          le_abs_self (y₁ - y₂), neg_le_abs (y₁ - y₂)]
    calc |num ξ| / (D * η ξ * (z₁ * z₂)) * |z₁ - z₂|
        ≤ Mnum / (D * mη * r ^ 2) * |z₁ - z₂| := by gcongr
      _ ≤ Mnum / (D * mη * r ^ 2) * |y₁ - y₂| := by gcongr
  · refine ContinuousOn.div
      ((continuousOn_const.sub (hη'_C1.continuousOn.mono hsub)).sub
        ((hη_C2.continuousOn.mono hsub).const_mul c))
      ((continuousOn_const.mul (hη_C2.continuousOn.mono hsub)).mul continuousOn_const)
      (fun ξ hξ ↦ (mul_pos (mul_pos hD (hη_pos ξ hξ.2)) (hr.trans_le (le_max_left _ _))).ne')

/-- One-shot existence on `[a, b] ⊆ Iic 0` for the clamped bacteria ODE with terminal value at
`b`. -/
private theorem exists_clamped_bacteria_Icc {D c a b r : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hab : a ≤ b) (hb0 : b ≤ 0) (hr : 0 < r) {η : ℝ → ℝ} (hη_C2 : ContDiffOn ℝ 2 η (Iic 0))
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (x₀ : ℝ) :
    ∃ y : ℝ → ℝ, y b = x₀ ∧
      ∀ ξ ∈ Icc a b, HasDerivWithinAt y (bacteriaRHS D c η ξ (max r (y ξ))) (Icc a b) ξ := by
  obtain ⟨L, K, hL, hK, hcont⟩ :=
    bacteriaRHS_clamped_bound_lip hD hc (hab.trans hb0) hr hη_C2 hη_pos
  set a_rad : ℝ≥0 := Real.toNNReal ((L : ℝ) * (b - a) + 1)
  have ha_val : (a_rad : ℝ) = (L : ℝ) * (b - a) + 1 :=
    Real.coe_toNNReal _ (add_nonneg (mul_nonneg L.2 (sub_nonneg.mpr hab)) zero_le_one)
  exact IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    (f := fun ξ y ↦ bacteriaRHS D c η ξ (max r y))
    (t₀ := (⟨b, hab, le_rfl⟩ : Icc a b)) (x₀ := x₀) (a := a_rad) (L := L) (K := K)
    { lipschitzOnWith := fun ξ hξ ↦ (hK ξ ⟨hξ.1, hξ.2.trans hb0⟩).lipschitzOnWith
      continuousOn := fun y _ ↦ (hcont y).mono fun _ hξ ↦ ⟨hξ.1, hξ.2.trans hb0⟩
      norm_le := fun ξ hξ y _ ↦ hL ξ ⟨hξ.1, hξ.2.trans hb0⟩ y
      mul_max_le := by
        rw [sub_self, max_eq_right (sub_nonneg.mpr hab), ha_val, NNReal.coe_zero, sub_zero]
        linarith }

/-- Local backward existence of a positive solution to `(3.11)` from `(a, x₀)` (`a ≤ 0, x₀ > 0`). -/
private theorem bacteriaIVP_local_extend_left {D c a x₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    (ha : a ≤ 0) (hx₀ : 0 < x₀) {η : ℝ → ℝ} (hη_C2 : ContDiffOn ℝ 2 η (Iic 0))
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) :
    ∃ a' < a, ∃ Y : ℝ → ℝ, Y a = x₀ ∧ (∀ ξ ∈ Icc a' a, x₀ / 2 ≤ Y ξ) ∧
      ∀ ξ ∈ Icc a' a, HasDerivWithinAt Y (bacteriaRHS D c η ξ (Y ξ)) (Icc a' a) ξ := by
  obtain ⟨L, _, hL, _, _⟩ :=
    bacteriaRHS_clamped_bound_lip hD hc (by linarith : a - 1 ≤ 0) (half_pos hx₀) hη_C2 hη_pos
  set a' : ℝ := a - min 1 ((x₀ / 2) / ((L : ℝ) + 1))
  have ha'_lt : a' < a := by
    linarith [lt_min zero_lt_one (by positivity : 0 < (x₀ / 2) / ((L : ℝ) + 1))]
  have ha'_ge : a - 1 ≤ a' := by linarith [min_le_left (1 : ℝ) ((x₀ / 2) / ((L : ℝ) + 1))]
  obtain ⟨Y, hYa, hYD⟩ :=
    exists_clamped_bacteria_Icc hD hc ha'_lt.le ha (half_pos hx₀) hη_C2 hη_pos x₀
  have hY_ge : ∀ ξ ∈ Icc a' a, x₀ / 2 ≤ Y ξ := fun ξ hξ ↦ by
    rcases eq_or_lt_of_le hξ.2 with rfl | hlt
    · linarith
    · obtain ⟨s, hs, hMVT⟩ := exists_hasDerivAt_eq_slope Y
        (fun t ↦ bacteriaRHS D c η t (max (x₀ / 2) (Y t))) hlt
        (fun t ht ↦ (hYD t ⟨hξ.1.trans ht.1, ht.2⟩).continuousWithinAt.mono
          fun _ hu ↦ ⟨hξ.1.trans hu.1, hu.2⟩)
        (fun t ht ↦ (hYD t ⟨hξ.1.trans ht.1.le, ht.2.le⟩).hasDerivAt
          (Icc_mem_nhds (hξ.1.trans_lt ht.1) ht.2))
      have hbd : |bacteriaRHS D c η s (max (x₀ / 2) (Y s))| ≤ (L : ℝ) :=
        hL s ⟨ha'_ge.trans (hξ.1.trans hs.1.le), hs.2.le.trans ha⟩ (Y s)
      have hdiff : |Y a - Y ξ| ≤ (L : ℝ) * (a - ξ) := by
        have h1 : |Y a - Y ξ| = |bacteriaRHS D c η s (max (x₀ / 2) (Y s))| * (a - ξ) := by
          rw [hMVT, abs_div, abs_of_pos (sub_pos.mpr hlt), div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
        rw [h1]; gcongr
      have hlen : a - ξ ≤ (x₀ / 2) / ((L : ℝ) + 1) := by
        have : a - a' ≤ (x₀ / 2) / ((L : ℝ) + 1) := by
          dsimp [a']; linarith [min_le_right (1 : ℝ) ((x₀ / 2) / ((L : ℝ) + 1))]
        linarith [hξ.1]
      have hprod : (L : ℝ) * (a - ξ) ≤ x₀ / 2 :=
        (mul_le_mul_of_nonneg_left hlen L.2).trans
          ((mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ≤ (L : ℝ) + 1)
            (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity)))
      linarith [(abs_le.mp (hdiff.trans hprod)).2, hYa]
  refine ⟨a', ha'_lt, Y, hYa, hY_ge, fun ξ hξ ↦ ?_⟩
  simpa [max_eq_right (hY_ge ξ hξ)] using hYD ξ hξ

/-- Uniqueness of positive solutions to `(3.11)` on any compact interval `[a, b] ⊆ Iic 0`. -/
private theorem bacteriaIVP_unique_Icc {D c a b : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hab : a ≤ b) (hb0 : b ≤ 0) {η y₁ y₂ : ℝ → ℝ} (hη_C2 : ContDiffOn ℝ 2 η (Iic 0))
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (hb_eq : y₁ b = y₂ b)
    (hy₁_pos : ∀ ξ ∈ Icc a b, 0 < y₁ ξ) (hy₂_pos : ∀ ξ ∈ Icc a b, 0 < y₂ ξ)
    (hy₁ : ∀ ξ ∈ Icc a b, HasDerivWithinAt y₁ (bacteriaRHS D c η ξ (y₁ ξ)) (Icc a b) ξ)
    (hy₂ : ∀ ξ ∈ Icc a b, HasDerivWithinAt y₂ (bacteriaRHS D c η ξ (y₂ ξ)) (Icc a b) ξ) :
    EqOn y₁ y₂ (Icc a b) := by
  have hc₁ : ContinuousOn y₁ (Icc a b) := fun ξ hξ ↦ (hy₁ ξ hξ).continuousWithinAt
  have hc₂ : ContinuousOn y₂ (Icc a b) := fun ξ hξ ↦ (hy₂ ξ hξ).continuousWithinAt
  obtain ⟨ξ₁, hξ₁, hm₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc₁
  obtain ⟨ξ₂, hξ₂, hm₂⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc₂
  set r : ℝ := min (y₁ ξ₁) (y₂ ξ₂)
  obtain ⟨_, K, _, hK, _⟩ := bacteriaRHS_clamped_bound_lip hD hc (hab.trans hb0)
    (lt_min (hy₁_pos ξ₁ hξ₁) (hy₂_pos ξ₂ hξ₂)) hη_C2 hη_pos
  refine ODE_solution_unique_of_mem_Icc_left (K := K)
    (v := fun ξ y ↦ bacteriaRHS D c η ξ (max r y)) (s := fun _ ↦ univ)
    (fun t ht ↦ (hK t ⟨ht.1.le, ht.2.trans hb0⟩).lipschitzOnWith) hc₁
    (fun t ht ↦ by
      rw [max_eq_right ((min_le_left _ _).trans (hm₁ ⟨ht.1.le, ht.2⟩))]
      exact (hy₁ t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds ht.1))
          fun s hs ↦ ⟨hs.2.le, hs.1.trans ht.2⟩))
    (fun _ _ ↦ mem_univ _) hc₂
    (fun t ht ↦ by
      rw [max_eq_right ((min_le_right _ _).trans (hm₂ ⟨ht.1.le, ht.2⟩))]
      exact (hy₂ t ⟨ht.1.le, ht.2⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds ht.1))
          fun s hs ↦ ⟨hs.2.le, hs.1.trans ht.2⟩))
    (fun _ _ ↦ mem_univ _) hb_eq

/-- Continuous dependence on initial data at `0` for the bacteria IVP `(3.11)` on `[a, 0]`. -/
private theorem bacteriaIVP_continuous_dependence {D c a y₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    (ha : a ≤ 0) {η y_ref : ℝ → ℝ} (hη_C2 : ContDiffOn ℝ 2 η (Iic 0))
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (href : IsBacteriaIVPSol D c η y₀ (Icc a 0) y_ref)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ρ : ℝ, |ρ - y₀| < δ →
      ∃ y : ℝ → ℝ, IsBacteriaIVPSol D c η ρ (Icc a 0) y ∧
        ∀ ξ ∈ Icc a 0, |y ξ - y_ref ξ| < ε := by
  rw [isBacteriaIVPSol_iff] at href
  obtain ⟨ξm, hξm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ha) href.2.2.1
  set m_ref : ℝ := y_ref ξm
  have hm_pos : 0 < m_ref := href.2.2.2.2.1 ξm hξm
  set r : ℝ := m_ref / 2
  have hr : 0 < r := half_pos hm_pos
  set ε' : ℝ := min ε r
  have hε' : 0 < ε' := lt_min hε hr
  obtain ⟨_, K, _, hK, _⟩ := bacteriaRHS_clamped_bound_lip hD hc ha hr hη_C2 hη_pos
  set δ : ℝ := (ε' / 2) * Real.exp (-(K : ℝ) * (-a))
  refine ⟨δ, by positivity, fun ρ hρ ↦ ?_⟩
  obtain ⟨y, hy0, hyD⟩ := exists_clamped_bacteria_Icc hD hc ha le_rfl hr hη_C2 hη_pos ρ
  have hy_cont : ContinuousOn y (Icc a 0) := fun ξ hξ ↦ (hyD ξ hξ).continuousWithinAt
  let v : ℝ → ℝ → ℝ := fun s z ↦ -bacteriaRHS D c η (-s) (max r z)
  have hv_lip : ∀ s ∈ Ico 0 (-a), LipschitzOnWith K (v s) univ := fun s hs ↦
    ((hK (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).neg).lipschitzOnWith
  have hgron : ∀ s ∈ Icc 0 (-a),
      dist (y (-s)) (y_ref (-s)) ≤ dist (y (-0)) (y_ref (-0)) * Real.exp ((K : ℝ) * (s - 0)) := by
    refine dist_le_of_trajectories_ODE_of_mem hv_lip
      (hy_cont.comp continuousOn_neg fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (fun s hs ↦ by
        have hsub_s : MapsTo (fun t : ℝ ↦ -t) (Ici s ∩ Iio (-a)) (Icc a 0) := fun t ht ↦ by
          dsimp only; exact ⟨by linarith [mem_Iio.mp ht.2], by linarith [mem_Ici.mp ht.1, hs.1]⟩
        have hcomp := ((hyD (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
          ((hasDerivAt_neg s).hasDerivWithinAt
            (s := Ici s ∩ Iio (-a))) hsub_s).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
        simpa [v, Function.comp_def] using hcomp)
      (fun _ _ ↦ mem_univ _)
      (href.2.2.1.comp continuousOn_neg fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
      (fun s hs ↦ by
        have hsub_s : MapsTo (fun t : ℝ ↦ -t) (Ici s ∩ Iio (-a)) (Icc a 0) := fun t ht ↦ by
          dsimp only; exact ⟨by linarith [mem_Iio.mp ht.2], by linarith [mem_Ici.mp ht.1, hs.1]⟩
        have hm_s : m_ref ≤ y_ref (-s) := hmin ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hmax : max r (y_ref (-s)) = y_ref (-s) := max_eq_right (by dsimp [r]; linarith)
        have hcomp := ((href.2.2.2.2.2 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s
          ((hasDerivAt_neg s).hasDerivWithinAt
            (s := Ici s ∩ Iio (-a))) hsub_s).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin (Ici s) (Iio_mem_nhds hs.2))
        simpa [v, bacteriaRHS, hmax, Function.comp_def] using hcomp)
      (fun _ _ ↦ mem_univ _) le_rfl
  have hdist : ∀ ξ ∈ Icc a 0, |y ξ - y_ref ξ| < ε' := fun ξ hξ ↦ by
    have hg := hgron (-ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    rw [neg_neg, neg_zero, sub_zero, hy0, href.2.2.2.1, Real.dist_eq, Real.dist_eq] at hg
    have hexp_le : Real.exp ((K : ℝ) * (-ξ)) ≤ Real.exp ((K : ℝ) * (-a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hξ.1]) K.2)
    have hmul : |ρ - y₀| * Real.exp ((K : ℝ) * (-a)) < ε' / 2 := by
      have h1 : |ρ - y₀| * Real.exp ((K : ℝ) * (-a)) < δ * Real.exp ((K : ℝ) * (-a)) := by gcongr
      have h2 : δ * Real.exp ((K : ℝ) * (-a)) = ε' / 2 := by
        dsimp [δ]; rw [mul_assoc, ← Real.exp_add]; simp
      linarith
    have h3 : |ρ - y₀| * Real.exp ((K : ℝ) * (-ξ)) ≤ |ρ - y₀| * Real.exp ((K : ℝ) * (-a)) :=
      mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    linarith
  have hy_ge : ∀ ξ ∈ Icc a 0, r ≤ y ξ := fun ξ hξ ↦ by
    have h1 := (abs_lt.mp (hdist ξ hξ)).1
    have h2 : m_ref ≤ y_ref ξ := hmin hξ
    have h3 : ε' ≤ r := min_le_right _ _
    dsimp [r] at h3 ⊢; linarith
  refine ⟨y, ?_, fun ξ hξ ↦ (hdist ξ hξ).trans_le (min_le_left _ _)⟩
  rw [isBacteriaIVPSol_iff]
  refine ⟨⟨ha, le_rfl⟩, fun _ hξ ↦ hξ.2, hy_cont, hy0, fun ξ hξ ↦ hr.trans_le (hy_ge ξ hξ),
    fun ξ hξ ↦ ?_⟩
  have hmax : max r (y ξ) = y ξ := max_eq_right (hy_ge ξ hξ)
  have hd := hyD ξ hξ
  rw [hmax] at hd
  exact hd

/-- Monotonicity propagation to the left (`prop-4`): if `y` solves `(3.11)` on a convex
`I ⊆ Iic 0` and `y'(ξ₀) ≥ 0` at `ξ₀ ∈ I`, then `y'(ξ) > 0` for all `ξ ∈ I` with `ξ < ξ₀` and
`y` is strictly increasing on `I ∩ Iic ξ₀`. -/
theorem bacteriaIVP_strictMono_of_deriv_nonneg {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hη_ode : IsNutrientODE c (Iic 0) η β)
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (hβ_pos : ∀ ξ ≤ 0, 0 < β ξ)
    {y₀ : ℝ} {I : Set ℝ} (hI : Convex ℝ I) {y : ℝ → ℝ}
    (hy : IsBacteriaIVPSol D c η y₀ I y)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) (hderiv : 0 ≤ derivWithin y I ξ₀) :
    (∀ ξ ∈ I, ξ < ξ₀ → 0 < derivWithin y I ξ) ∧ StrictMonoOn y (I ∩ Iic ξ₀) := by
  rw [isBacteriaIVPSol_iff] at hy
  have hη_C2 : ContDiffOn ℝ 2 η (Iic 0) := (isNutrientODE_iff.mp hη_ode).1
  have hη'_C1 : ContDiffOn ℝ 1 (derivWithin η (Iic 0)) (Iic 0) :=
    hη_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)
  let Γ : ℝ → ℝ := fun ξ ↦ c * (y ξ - 1) + derivWithin η (Iic 0) ξ + c * η ξ
  have hderiv_pos : ∀ ξ ∈ I, ξ < ξ₀ → 0 < derivWithin y I ξ := by
    intro ξ hξ hlt
    have hsub : Icc ξ ξ₀ ⊆ I := hI.ordConnected.out hξ hξ₀
    have hy_dw : ∀ s ∈ Icc ξ ξ₀, derivWithin y I s = -Γ s / (D * η s * y s) := fun s hs ↦ by
      rw [(hy.2.2.2.2.2 s (hsub hs)).derivWithin ((uniqueDiffOn_Icc hlt s hs).mono hsub)]
      dsimp [Γ]; ring
    have hΓ_deriv : ∀ s ∈ Icc ξ ξ₀,
        HasDerivWithinAt Γ (c * (-Γ s / (D * η s * y s)) + η s * β s) (Icc ξ ξ₀) s := fun s hs ↦ by
      have hs0 : s ≤ 0 := hy.2.1 (hsub hs)
      have hdy := ((hy.2.2.2.2.2 s (hsub hs)).mono hsub).sub_const 1 |>.const_mul c
      have hdη' := ((hη'_C1.differentiableOn one_ne_zero s hs0).hasDerivWithinAt).mono
        (hsub.trans hy.2.1)
      have hdη := (((hη_C2.differentiableOn (by norm_num) s hs0).hasDerivWithinAt).mono
        (hsub.trans hy.2.1)).const_mul c
      refine ((hdy.add hdη').add hdη).congr_deriv ?_
      have hode := (isNutrientODE_iff.mp hη_ode).2 s hs0
      have h1 : c * (1 - y s) - derivWithin η (Iic 0) s - c * η s = -Γ s := by dsimp [Γ]; ring
      rw [h1]; linarith
    have hden0 : 0 < D * η ξ₀ * y ξ₀ :=
      mul_pos (mul_pos hD (hη_pos ξ₀ (hy.2.1 hξ₀))) (hy.2.2.2.2.1 ξ₀ hξ₀)
    have hΓ0_le : Γ ξ₀ ≤ 0 := by
      rw [hy_dw ξ₀ ⟨hlt.le, le_rfl⟩] at hderiv
      have h1 : 0 ≤ -Γ ξ₀ := by rwa [le_div_iff₀ hden0, zero_mul] at hderiv
      linarith
    have hΓ'0_pos : 0 < c * (-Γ ξ₀ / (D * η ξ₀ * y ξ₀)) + η ξ₀ * β ξ₀ :=
      add_pos_of_nonneg_of_pos (mul_nonneg hc.le (div_nonneg (by linarith) hden0.le))
        (mul_pos (hη_pos ξ₀ (hy.2.1 hξ₀)) (hβ_pos ξ₀ (hy.2.1 hξ₀)))
    have hΓ_neg := ode_barrier_lt_zero_left hlt hΓ_deriv hΓ0_le hΓ'0_pos (fun s hs h0 ↦ by
      rw [h0, neg_zero, zero_div, mul_zero, zero_add]
      exact mul_pos (hη_pos s (hy.2.1 (hsub ⟨hs.1, hs.2.le⟩)))
        (hβ_pos s (hy.2.1 (hsub ⟨hs.1, hs.2.le⟩)))) ξ ⟨le_rfl, hlt⟩
    rw [hy_dw ξ ⟨le_rfl, hlt.le⟩]
    exact div_pos (by linarith) (mul_pos (mul_pos hD (hη_pos ξ (hy.2.1 hξ))) (hy.2.2.2.2.1 ξ hξ))
  refine ⟨hderiv_pos, fun x₁ hx₁ x₂ hx₂ hlt ↦ ?_⟩
  have hsub : Icc x₁ x₂ ⊆ I := hI.ordConnected.out hx₁.1 hx₂.1
  refine strictMonoOn_of_deriv_pos (convex_Icc x₁ x₂) (hy.2.2.1.mono hsub) ?_
    (left_mem_Icc.mpr hlt.le) (right_mem_Icc.mpr hlt.le) hlt
  rw [interior_Icc]; intro s hs
  rw [← derivWithin_of_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hs.1 hs.2)
    fun t ht ↦ hsub ⟨ht.1.le, ht.2.le⟩)]
  exact hderiv_pos s (hsub ⟨hs.1.le, hs.2.le⟩) (hs.2.trans_le hx₂.2)

/-- Global backward continuation above `1` from any point `ξ₀ ≤ 0` with `y ξ₀ = 1`. -/
private theorem exists_bacteria_above_one_Iic {D c ξ₀ : ℝ} (hD : 0 < D) (hc : 0 < c)
    (hξ₀ : ξ₀ ≤ 0) {η : ℝ → ℝ} (hη_C2 : ContDiffOn ℝ 2 η (Iic 0))
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (hη'_pos : ∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ) :
    ∃ z : ℝ → ℝ, z ξ₀ = 1 ∧ (∀ ξ < ξ₀, 1 < z ξ) ∧
      ∀ ξ ≤ ξ₀, HasDerivWithinAt z (bacteriaRHS D c η ξ (z ξ)) (Iic ξ₀) ξ := by
  have hrhs1 : ∀ s ≤ 0, bacteriaRHS D c η s (max (1 / 2) 1) < 0 := fun s hs ↦ by
    rw [show max (1 / 2 : ℝ) 1 = 1 by norm_num]; dsimp [bacteriaRHS]
    exact div_neg_of_neg_of_pos (by linarith [hη'_pos s hs, mul_pos hc (hη_pos s hs)])
      (by positivity [hD, hη_pos s hs])
  have hex : ∀ n : ℕ, ∃ z : ℝ → ℝ, z ξ₀ = 1 ∧ (∀ ξ ∈ Ico (ξ₀ - (n : ℝ) * 1) ξ₀, 1 < z ξ) ∧
      ∀ ξ ∈ Icc (ξ₀ - (n : ℝ) * 1) ξ₀,
        HasDerivWithinAt z (bacteriaRHS D c η ξ (z ξ)) (Icc (ξ₀ - (n : ℝ) * 1) ξ₀) ξ := by
    intro n
    have ha : ξ₀ - (n : ℝ) * 1 ≤ ξ₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨z, hz0, hzD⟩ := exists_clamped_bacteria_Icc hD hc ha hξ₀ (by norm_num : (0 : ℝ) < 1 / 2)
      hη_C2 hη_pos 1
    have hgt : ∀ ξ ∈ Ico (ξ₀ - (n : ℝ) * 1) ξ₀, 1 < z ξ := by
      rcases eq_or_lt_of_le ha with heq | hlt
      · intro ξ hξ; linarith [hξ.1, hξ.2]
      · have hbar := ode_barrier_lt_zero_left hlt (g := fun s ↦ 1 - z s)
          (g' := fun s ↦ -bacteriaRHS D c η s (max (1 / 2) (z s)))
          (fun s hs ↦ (hasDerivWithinAt_const s _ (1 : ℝ)).sub (hzD s hs) |>.congr_deriv (by ring))
          (by linarith) (by rw [hz0]; linarith [hrhs1 ξ₀ hξ₀])
          (fun s hs h0 ↦ by
            rw [show z s = 1 by linarith]
            linarith [hrhs1 s (hs.2.le.trans hξ₀)])
        exact fun ξ hξ ↦ by linarith [hbar ξ hξ]
    refine ⟨z, hz0, hgt, fun ξ hξ ↦ ?_⟩
    have hge1 : 1 ≤ z ξ := (eq_or_lt_of_le hξ.2).elim (fun h ↦ h ▸ hz0.ge)
      (fun h ↦ (hgt ξ ⟨hξ.1, h⟩).le)
    have hmax : max (1 / 2 : ℝ) (z ξ) = z ξ := max_eq_right (by linarith)
    have hd := hzD ξ hξ; rw [hmax] at hd; exact hd
  choose Z hZ0 hZgt hZD using hex
  have hpos_m : ∀ m : ℕ, ∀ s ∈ Icc (ξ₀ - (m : ℝ) * 1) ξ₀, 0 < Z m s := fun m s hs ↦
    (eq_or_lt_of_le hs.2).elim (fun h ↦ by rw [h, hZ0]; exact zero_lt_one)
      (fun h ↦ zero_lt_one.trans (hZgt m s ⟨hs.1, h⟩))
  have hcompat : ∀ n m : ℕ, n ≤ m → EqOn (Z n) (Z m) (Icc (ξ₀ - (n : ℝ) * 1) ξ₀) := by
    intro n m hnm
    have hle : ξ₀ - (m : ℝ) * 1 ≤ ξ₀ - (n : ℝ) * 1 := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith
    exact bacteriaIVP_unique_Icc hD hc (by linarith [Nat.cast_nonneg (α := ℝ) n]) hξ₀ hη_C2 hη_pos
      (by rw [hZ0, hZ0]) (hpos_m n) (fun s hs ↦ hpos_m m s ⟨hle.trans hs.1, hs.2⟩) (hZD n)
      (fun s hs ↦ (hZD m s ⟨hle.trans hs.1, hs.2⟩).mono fun _ ht ↦ ⟨hle.trans ht.1, ht.2⟩)
  have hglued := glue_Icc_seq_to_Iic zero_lt_one Z hZD hcompat
  let z : ℝ → ℝ := fun ξ ↦ Z (Nat.ceil ((ξ₀ - ξ) / 1) + 1) ξ
  refine ⟨z, hZ0 _, fun ξ hξ ↦ ?_, hglued.2⟩
  set n : ℕ := Nat.ceil ((ξ₀ - ξ) / 1) + 1
  have hξn : ξ₀ - (n : ℝ) * 1 ≤ ξ := by
    have : (n : ℝ) = (Nat.ceil ((ξ₀ - ξ) / 1) : ℝ) + 1 := by push_cast [n]; ring
    linarith [Nat.le_ceil ((ξ₀ - ξ) / 1)]
  exact hZgt n ξ ⟨hξn, hξ⟩

/-- Global continuation above `1` once a solution of `(3.11)` hits `1` (`prop-6`). -/
theorem bacteriaIVP_gt_one_of_eq_one {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hη_ode : IsNutrientODE c (Iic 0) η β)
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (hη'_pos : ∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ)
    {y₀ : ℝ} {I : Set ℝ} (hI : Convex ℝ I) {y : ℝ → ℝ}
    (hy : IsBacteriaIVPSol D c η y₀ I y)
    {ξ₀ : ℝ} (hξ₀ : ξ₀ ∈ I) (hy1 : y ξ₀ = 1) :
    (∀ ξ ∈ I, ξ < ξ₀ → 1 < y ξ) ∧
      ∃ y_ext : ℝ → ℝ, IsBacteriaIVPSol D c η y₀ (Iic 0) y_ext ∧
        EqOn y_ext y I ∧ ∀ ξ < ξ₀, 1 < y_ext ξ := by
  rw [isBacteriaIVPSol_iff] at hy
  have hη_C2 : ContDiffOn ℝ 2 η (Iic 0) := (isNutrientODE_iff.mp hη_ode).1
  have hξ₀0 : ξ₀ ≤ 0 := hy.2.1 hξ₀
  obtain ⟨z, hz0, hzgt, hzD⟩ := exists_bacteria_above_one_Iic hD hc hξ₀0 hη_C2 hη_pos hη'_pos
  let y_ext : ℝ → ℝ := fun ξ ↦ if ξ ≤ ξ₀ then z ξ else y ξ
  have hsubR : Icc ξ₀ 0 ⊆ I := hI.ordConnected.out hξ₀ hy.1
  have hy_ext_D : ∀ ξ ≤ 0, HasDerivWithinAt y_ext (bacteriaRHS D c η ξ (y_ext ξ)) (Iic 0) ξ := by
    intro ξ hξ
    rcases lt_trichotomy ξ ξ₀ with hlt | hEq | hgt
    · have hmem : Iic ξ₀ ∈ 𝓝[Iic 0] ξ :=
        Filter.mem_of_superset (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) Iio_subset_Iic_self
      have hEq : y_ext =ᶠ[𝓝[Iic 0] ξ] z := Filter.mem_of_superset hmem fun s hs ↦ by
        simp [y_ext, mem_Iic.mp hs]
      have hval : y_ext ξ = z ξ := by simp [y_ext, hlt.le]
      rw [hval]
      exact ((hzD ξ hlt.le).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq hEq hval
    · subst hEq
      have hunion : Iic (0 : ℝ) = Iic ξ ∪ Icc ξ 0 := by
        ext s; simp only [mem_Iic, mem_union, mem_Icc]; constructor
        · intro hs; exact (le_or_gt s ξ).imp id fun h2 ↦ ⟨h2.le, hs⟩
        · rintro (h1 | ⟨_, h2⟩)
          · exact h1.trans hξ₀0
          · exact h2
      rw [hunion]
      have hval : y_ext ξ = z ξ := by simp [y_ext]
      have hdL : HasDerivWithinAt y_ext (bacteriaRHS D c η ξ (y_ext ξ)) (Iic ξ) ξ := by
        rw [hval]; exact (hzD ξ le_rfl).congr (fun s hs ↦ by simp [y_ext, mem_Iic.mp hs]) hval
      have hdR : HasDerivWithinAt y_ext (bacteriaRHS D c η ξ (y_ext ξ)) (Icc ξ 0) ξ := by
        have hvy : y_ext ξ = y ξ := by simp [y_ext, hz0, hy1]
        rw [hvy]
        exact ((hy.2.2.2.2.2 ξ hξ₀).mono hsubR).congr (fun s hs ↦ by
          dsimp [y_ext]; split_ifs with hle
          · rw [le_antisymm hle hs.1, hz0, hy1]
          · rfl) hvy
      exact hdL.union hdR
    · have hmem : Icc ξ₀ 0 ∈ 𝓝[Iic 0] ξ :=
        Filter.mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt))
          fun s hs ↦ ⟨hs.2.le, hs.1⟩
      have hEq : y_ext =ᶠ[𝓝[Iic 0] ξ] y := Filter.mem_of_superset
        (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun s hs ↦ by
          simp [y_ext, not_le.mpr (mem_Ioi.mp hs)]
      have hval : y_ext ξ = y ξ := by simp [y_ext, not_le.mpr hgt]
      rw [hval]
      exact (((hy.2.2.2.2.2 ξ (hsubR ⟨hgt.le, hξ⟩)).mono hsubR).mono_of_mem_nhdsWithin
        hmem).congr_of_eventuallyEq hEq hval
  have hy_ext_pos : ∀ ξ ≤ 0, 0 < y_ext ξ := fun ξ hξ ↦ by
    dsimp [y_ext]; split_ifs with hle
    · exact (eq_or_lt_of_le hle).elim (fun h ↦ by rw [h, hz0]; exact zero_lt_one)
        (fun h ↦ zero_lt_one.trans (hzgt ξ h))
    · exact hy.2.2.2.2.1 ξ (hsubR ⟨(not_le.mp hle).le, hξ⟩)
  have hy_ext_0 : y_ext 0 = y₀ := by
    dsimp [y_ext]; split_ifs with hle
    · have h0 : ξ₀ = 0 := le_antisymm hξ₀0 hle
      rw [← h0, hz0, ← hy1, h0, hy.2.2.2.1]
    · exact hy.2.2.2.1
  have hy_ext_eq : EqOn y_ext y I := fun ξ hξ ↦ by
    rcases le_or_gt ξ₀ ξ with hge | hlt
    · dsimp [y_ext]; split_ifs with hle
      · rw [le_antisymm hle hge, hz0, hy1]
      · rfl
    · have hsubL : Icc ξ ξ₀ ⊆ I := hI.ordConnected.out hξ hξ₀
      exact bacteriaIVP_unique_Icc hD hc hlt.le hξ₀0 hη_C2 hη_pos (by simp [y_ext, hz0, hy1])
        (fun s hs ↦ hy_ext_pos s (hs.2.trans hξ₀0)) (fun s hs ↦ hy.2.2.2.2.1 s (hsubL hs))
        (fun s hs ↦ (hy_ext_D s (hs.2.trans hξ₀0)).mono fun _ ht ↦ ht.2.trans hξ₀0)
        (fun s hs ↦ (hy.2.2.2.2.2 s (hsubL hs)).mono hsubL) ⟨le_rfl, hlt.le⟩
  have hy_ext_gt : ∀ ξ < ξ₀, 1 < y_ext ξ := fun ξ hξ ↦ by simp [y_ext, hξ.le, hzgt ξ hξ]
  refine ⟨fun ξ hξ hlt ↦ hy_ext_eq hξ ▸ hy_ext_gt ξ hlt, y_ext, ?_, hy_ext_eq, hy_ext_gt⟩
  rw [isBacteriaIVPSol_iff]
  exact ⟨le_rfl, Subset.rfl, fun ξ hξ ↦ (hy_ext_D ξ hξ).continuousWithinAt, hy_ext_0,
    hy_ext_pos, hy_ext_D⟩

/-- Global existence of the solution to `(3.11)` with `y(0) = 1`, satisfying `y(ξ) > 1` for all
`ξ < 0`. -/
theorem exists_bacteriaIVP_at_one {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hη_ode : IsNutrientODE c (Iic 0) η β)
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (hη'_pos : ∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ) :
    ∃ y : ℝ → ℝ, IsBacteriaIVPSol D c η 1 (Iic 0) y ∧ ∀ ξ < 0, 1 < y ξ := by
  obtain ⟨z, hz0, hzgt, hzD⟩ :=
    exists_bacteria_above_one_Iic hD hc le_rfl (isNutrientODE_iff.mp hη_ode).1 hη_pos hη'_pos
  refine ⟨z, ?_, hzgt⟩
  rw [isBacteriaIVPSol_iff]
  exact ⟨le_rfl, Subset.rfl, fun ξ hξ ↦ (hzD ξ hξ).continuousWithinAt, hz0, fun ξ hξ ↦
    (eq_or_lt_of_le hξ).elim (fun h ↦ by rw [h, hz0]; exact zero_lt_one)
      (fun h ↦ zero_lt_one.trans (hzgt ξ h)), hzD⟩

/-- Solutions of `(3.11)` with initial data sufficiently close to `1` hit `1` in finite negative
time (`prop-corbis`). -/
theorem bacteriaIVP_hits_one_near_one {D c : ℝ} (hD : 0 < D) (hc : 0 < c)
    {η β : ℝ → ℝ} (hη_ode : IsNutrientODE c (Iic 0) η β)
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (hη'_pos : ∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ) :
    ∃ δ > 0, ∀ y₀ ∈ Ioo (1 - δ) 1,
      ∃ ξ₁ < 0, ∃ y : ℝ → ℝ, IsBacteriaIVPSol D c η y₀ (Icc ξ₁ 0) y ∧ y ξ₁ = 1 := by
  obtain ⟨y_ref, href, hgt⟩ := exists_bacteriaIVP_at_one hD hc hη_ode hη_pos hη'_pos
  rw [isBacteriaIVPSol_iff] at href
  have href_Icc : IsBacteriaIVPSol D c η 1 (Icc (-1) 0) y_ref := by
    rw [isBacteriaIVPSol_iff]
    exact ⟨⟨by norm_num, le_rfl⟩, fun _ hs ↦ hs.2, href.2.2.1.mono fun _ hs ↦ hs.2, href.2.2.2.1,
      fun ξ hξ ↦ href.2.2.2.2.1 ξ hξ.2, fun ξ hξ ↦ (href.2.2.2.2.2 ξ hξ.2).mono fun _ hs ↦ hs.2⟩
  obtain ⟨δ, hδ, hdep⟩ := bacteriaIVP_continuous_dependence hD hc (by norm_num : (-1 : ℝ) ≤ 0)
    (isNutrientODE_iff.mp hη_ode).1 hη_pos href_Icc (sub_pos.mpr (hgt (-1) (by norm_num)))
  refine ⟨δ, hδ, fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨y, hy_sol, hclose⟩ := hdep y₀ (by rw [abs_of_neg (by linarith [hy₀.2])]; linarith [hy₀.1])
  have hy_neg1 : 1 < y (-1) := by
    linarith [(abs_lt.mp (hclose (-1) ⟨le_rfl, by norm_num⟩)).1]
  have hy0_eq := (isBacteriaIVPSol_iff.mp hy_sol).2.2.2.1
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := intermediate_value_Icc' (by norm_num : (-1 : ℝ) ≤ 0)
    (isBacteriaIVPSol_iff.mp hy_sol).2.2.1 ⟨hy0_eq.symm ▸ hy₀.2.le, hy_neg1.le⟩
  have hξ₁_lt : ξ₁ < 0 := lt_of_le_of_ne hξ₁_mem.2 fun heq ↦ by
    linarith [heq ▸ hξ₁_eq, hy0_eq, hy₀.2]
  have hsub : Icc ξ₁ 0 ⊆ Icc (-1) 0 := fun _ hs ↦ ⟨hξ₁_mem.1.trans hs.1, hs.2⟩
  refine ⟨ξ₁, hξ₁_lt, y, ?_, hξ₁_eq⟩
  rw [isBacteriaIVPSol_iff] at hy_sol ⊢
  exact ⟨⟨hξ₁_lt.le, le_rfl⟩, fun _ hs ↦ hs.2, hy_sol.2.2.1.mono hsub, hy_sol.2.2.2.1,
    fun ξ hξ ↦ hy_sol.2.2.2.2.1 ξ (hsub hξ), fun ξ hξ ↦ (hy_sol.2.2.2.2.2 ξ (hsub hξ)).mono hsub⟩

/-- A solution `yρ` on `[a, 0]` that stays `< 1` on `[a, 0]` and satisfies `yρ a < yρ ξ₁` for some
`ξ₁ ∈ (a, 0]` cannot extend to a solution hitting `1` at any `ξ_ρ ≤ 0`. -/
private theorem bacteriaIVP_not_hit_one_of_inc {D c a ξ₁ ρ : ℝ} (hD : 0 < D) (hc : 0 < c)
    (ha : a < ξ₁) (hξ₁ : ξ₁ ≤ 0) {η β yρ : ℝ → ℝ} (hη_ode : IsNutrientODE c (Iic 0) η β)
    (hη_pos : ∀ ξ ≤ 0, 0 < η ξ) (hβ_pos : ∀ ξ ≤ 0, 0 < β ξ)
    (hyρ : IsBacteriaIVPSol D c η ρ (Icc a 0) yρ)
    (hlt1 : ∀ s ∈ Icc a 0, yρ s < 1) (hinc : yρ a < yρ ξ₁) :
    ¬∃ ξ_ρ ≤ 0, ∃ z : ℝ → ℝ, IsBacteriaIVPSol D c η ρ (Icc ξ_ρ 0) z ∧ z ξ_ρ = 1 := by
  rintro ⟨ξ_ρ, hξ_ρ0, z, hz_sol, hz1⟩
  have hη_C2 : ContDiffOn ℝ 2 η (Iic 0) := (isNutrientODE_iff.mp hη_ode).1
  obtain ⟨ξ₃, hξ₃, hMVT⟩ := exists_hasDerivAt_eq_slope yρ (deriv yρ) ha
    ((isBacteriaIVPSol_iff.mp hyρ).2.2.1.mono fun s hs ↦ ⟨hs.1, hs.2.trans hξ₁⟩)
    (fun t ht ↦ ((isBacteriaIVPSol_iff.mp hyρ).2.2.2.2.2 t
      ⟨ht.1.le, ht.2.le.trans hξ₁⟩).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hξ₁)) |>.differentiableAt.hasDerivAt)
  have hξ₃_pos : 0 < deriv yρ ξ₃ := by rw [hMVT]; exact div_pos (by linarith) (by linarith)
  have hξ_ρ_lt : ξ_ρ < a := by
    by_contra! hge
    have heq := bacteriaIVP_unique_Icc hD hc hξ_ρ0 le_rfl hη_C2 hη_pos
      (by rw [(isBacteriaIVPSol_iff.mp hz_sol).2.2.2.1, (isBacteriaIVPSol_iff.mp hyρ).2.2.2.1])
      (isBacteriaIVPSol_iff.mp hz_sol).2.2.2.2.1
      (fun s hs ↦ (isBacteriaIVPSol_iff.mp hyρ).2.2.2.2.1 s ⟨hge.trans hs.1, hs.2⟩)
      (isBacteriaIVPSol_iff.mp hz_sol).2.2.2.2.2
      (fun s hs ↦ ((isBacteriaIVPSol_iff.mp hyρ).2.2.2.2.2 s ⟨hge.trans hs.1, hs.2⟩).mono
        fun _ ht ↦ ⟨hge.trans ht.1, ht.2⟩)
    have : yρ ξ_ρ = 1 := (heq ⟨le_rfl, hξ_ρ0⟩).symm.trans hz1
    linarith [hlt1 ξ_ρ ⟨hge, hξ_ρ0⟩]
  have heq_a := bacteriaIVP_unique_Icc hD hc (ha.le.trans hξ₁) le_rfl hη_C2 hη_pos
    (by rw [(isBacteriaIVPSol_iff.mp hz_sol).2.2.2.1, (isBacteriaIVPSol_iff.mp hyρ).2.2.2.1])
    (fun s hs ↦ (isBacteriaIVPSol_iff.mp hz_sol).2.2.2.2.1 s ⟨hξ_ρ_lt.le.trans hs.1, hs.2⟩)
    (isBacteriaIVPSol_iff.mp hyρ).2.2.2.2.1
    (fun s hs ↦ ((isBacteriaIVPSol_iff.mp hz_sol).2.2.2.2.2 s
      ⟨hξ_ρ_lt.le.trans hs.1, hs.2⟩).mono fun _ ht ↦ ⟨hξ_ρ_lt.le.trans ht.1, ht.2⟩)
    (isBacteriaIVPSol_iff.mp hyρ).2.2.2.2.2
  have hzd_pos : 0 ≤ derivWithin z (Icc ξ_ρ 0) ξ₃ := by
    have hmem : Icc ξ_ρ 0 ∈ 𝓝 ξ₃ := Icc_mem_nhds (hξ_ρ_lt.trans hξ₃.1) (hξ₃.2.trans_le hξ₁)
    have hEq_nhds : z =ᶠ[𝓝 ξ₃] yρ :=
      Filter.mem_of_superset (Ioo_mem_nhds hξ₃.1 (hξ₃.2.trans_le hξ₁))
        fun s hs ↦ heq_a ⟨hs.1.le, hs.2.le⟩
    rw [derivWithin_of_mem_nhds hmem, hEq_nhds.deriv_eq]; exact hξ₃_pos.le
  have hz_mono := (bacteriaIVP_strictMono_of_deriv_nonneg hD hc hη_ode hη_pos hβ_pos
    (convex_Icc ξ_ρ 0) hz_sol ⟨hξ_ρ_lt.le.trans hξ₃.1.le, hξ₃.2.le.trans hξ₁⟩ hzd_pos).2
  have h1 : z ξ_ρ < z ξ₃ := hz_mono ⟨⟨le_rfl, hξ_ρ0⟩, hξ_ρ_lt.le.trans hξ₃.1.le⟩
    ⟨⟨hξ_ρ_lt.le.trans hξ₃.1.le, hξ₃.2.le.trans hξ₁⟩, le_rfl⟩ (hξ_ρ_lt.trans hξ₃.1)
  have h2 : z ξ₃ = yρ ξ₃ := heq_a ⟨hξ₃.1.le, hξ₃.2.le.trans hξ₁⟩
  linarith [hz1, hlt1 ξ₃ ⟨hξ₃.1.le, hξ₃.2.le.trans hξ₁⟩]

/-- Existence, uniqueness, strict monotonicity, and uniform exponential tail estimate for the
shooting solution to `(3.11)` on `(-∞, 0]` connecting `1` at `-∞` (`prop-y`). -/
theorem exists_unique_bacteriaIVP_shooting {D c η₀ : ℝ}
    (hD : 0 < D) (hc : 0 < c) (hη₀ : η₀ ∈ Ioo 0 (c / (c + sigmaTwo c)))
    {β η : ℝ → ℝ} (hβ_bd : ∀ ξ ≤ 0, kappaThreshold c η₀ ≤ β ξ ∧ β ξ ≤ 1)
    (hη_ode : IsNutrientODE c (Iic 0) η β) (hη0 : η 0 = η₀)
    (hη_bot : Tendsto η atBot (𝓝 0)) :
    ∃ y₀ ∈ Ioo (kappaThreshold c η₀) 1,
      ∃ y : ℝ → ℝ,
        IsBacteriaIVPSol D c η y₀ (Iic 0) y ∧
        Tendsto y atBot (𝓝 1) ∧
        (∀ ξ ≤ 0, kappaThreshold c η₀ < y ξ ∧ y ξ < 1) ∧
        (∀ ξ < 0, deriv y ξ < 0) ∧
        (∀ ξ ≤ 0, derivWithin y (Iic 0) ξ < 0) ∧
        (∀ ξ ≤ 0, 1 - y ξ ≤
          (η₀ / (c * sigmaRate c (kappaThreshold c η₀))) *
            Real.exp (sigmaRate c (kappaThreshold c η₀) * ξ)) ∧
        (∀ y₀' : ℝ, ∀ y' : ℝ → ℝ,
          IsBacteriaIVPSol D c η y₀' (Iic 0) y' →
          Tendsto y' atBot (𝓝 1) →
          y₀' = y₀ ∧ EqOn y' y (Iic 0)) := by
  set κ : ℝ := kappaThreshold c η₀
  have hσ₂_pos : 0 < sigmaTwo c := sigmaTwo_pos hc
  have hη₀_mul : η₀ * (c + sigmaTwo c) < c := (lt_div_iff₀ (by positivity)).mp hη₀.2
  have hκ_pos : 0 < κ := by
    dsimp [κ]; rw [kappaThreshold_def, sub_pos, div_lt_one hc]; exact hη₀_mul
  have hκ_lt1 : κ < 1 := by
    dsimp [κ]; rw [kappaThreshold_def]
    linarith [div_pos (mul_pos hη₀.1 (by positivity : 0 < c + sigmaTwo c)) hc]
  have hη_bds := nutrient_negHalfLine_bounds hc hκ_pos hκ_lt1.le hη₀.1 hβ_bd hη_ode hη0 hη_bot
  have hη_pos : ∀ ξ ≤ 0, 0 < η ξ := hη_bds.1
  have hη'_pos : ∀ ξ ≤ 0, 0 < derivWithin η (Iic 0) ξ := hη_bds.2.2.2.2.2.1
  have hη_C2 : ContDiffOn ℝ 2 η (Iic 0) := (isNutrientODE_iff.mp hη_ode).1
  have hβ_pos : ∀ ξ ≤ 0, 0 < β ξ := fun ξ hξ ↦ hκ_pos.trans_le (hβ_bd ξ hξ).1
  have hd0_le : derivWithin η (Iic 0) 0 ≤ η₀ * sigmaTwo c := by
    simpa [sigmaTwo_eq_sigmaRate_one] using hη_bds.2.2.2.1
  -- Shooting set A ⊆ [κ, 1].
  let A : Set ℝ := {ρ ∈ Icc κ 1 | ∃ ξ₀ ≤ 0, ∃ y : ℝ → ℝ,
    IsBacteriaIVPSol D c η ρ (Icc ξ₀ 0) y ∧ y ξ₀ = 1}
  obtain ⟨δ₁, hδ₁, hnear⟩ := bacteriaIVP_hits_one_near_one hD hc hη_ode hη_pos hη'_pos
  have hA_ne : A.Nonempty := by
    set ρ₀ := max ((κ + 1) / 2) (1 - δ₁ / 2)
    have hρ₀_mem : ρ₀ ∈ Ioo (1 - δ₁) 1 := ⟨(le_max_right _ _).trans_lt' (by linarith),
      max_lt (by linarith) (by linarith)⟩
    obtain ⟨ξ₁, hξ₁, y, hy, hy1⟩ := hnear ρ₀ hρ₀_mem
    exact ⟨ρ₀, ⟨⟨(le_max_left _ _).trans' (by linarith), hρ₀_mem.2.le⟩, ξ₁, hξ₁.le, y, hy, hy1⟩⟩
  have hA_bdd : BddBelow A := ⟨κ, fun _ h ↦ h.1.1⟩
  let α : ℝ := sInf A
  have hα_lt1 : α < 1 := by
    set ρ₀ := max ((κ + 1) / 2) (1 - δ₁ / 2)
    have hρ₀_mem : ρ₀ ∈ Ioo (1 - δ₁) 1 := ⟨(le_max_right _ _).trans_lt' (by linarith),
      max_lt (by linarith) (by linarith)⟩
    obtain ⟨ξ₁, hξ₁, y, hy, hy1⟩ := hnear ρ₀ hρ₀_mem
    exact (csInf_le hA_bdd ⟨⟨(le_max_left _ _).trans' (by linarith), hρ₀_mem.2.le⟩,
      ξ₁, hξ₁.le, y, hy, hy1⟩).trans_lt hρ₀_mem.2
  -- Step 1: α > κ via local solution at κ and continuous dependence.
  have hα_gtκ : κ < α := by
    obtain ⟨aκ, haκ_neg, yκ, hyκ0, hyκ_ge, hyκD⟩ :=
      bacteriaIVP_local_extend_left hD hc le_rfl hκ_pos hη_C2 hη_pos
    have hyκ_sol : IsBacteriaIVPSol D c η κ (Icc aκ 0) yκ :=
      isBacteriaIVPSol_iff.mpr ⟨⟨haκ_neg.le, le_rfl⟩, fun _ hs ↦ hs.2,
        fun s hs ↦ (hyκD s hs).continuousWithinAt, hyκ0,
        fun s hs ↦ (half_pos hκ_pos).trans_le (hyκ_ge s hs), hyκD⟩
    have hyκ_d0 : 0 ≤ derivWithin yκ (Icc aκ 0) 0 := by
      rw [(hyκD 0 ⟨haκ_neg.le, le_rfl⟩).derivWithin
          (uniqueDiffOn_Icc haκ_neg 0 ⟨haκ_neg.le, le_rfl⟩),
        hyκ0]
      refine div_nonneg ?_ (by positivity [hD, hη_pos 0 le_rfl, hκ_pos])
      have hκ_eq : c * (1 - κ) = η₀ * (c + sigmaTwo c) := by
        dsimp [κ]; rw [kappaThreshold_def]; field_simp [hc.ne']; ring
      rw [hη0]; linarith [hκ_eq, hd0_le]
    have hyκ_mono := (bacteriaIVP_strictMono_of_deriv_nonneg hD hc hη_ode hη_pos hβ_pos
      (convex_Icc aκ 0) hyκ_sol ⟨haκ_neg.le, le_rfl⟩ hyκ_d0).2
    have hyκ_lt : yκ aκ < κ := by
      simpa [hyκ0] using hyκ_mono ⟨⟨le_rfl, haκ_neg.le⟩, haκ_neg.le⟩
        ⟨⟨haκ_neg.le, le_rfl⟩, le_rfl⟩ haκ_neg
    obtain ⟨δκ, hδκ, hdepκ⟩ := bacteriaIVP_continuous_dependence hD hc haκ_neg.le hη_C2 hη_pos
      hyκ_sol (lt_min (show 0 < (κ - yκ aκ) / 2 by linarith) (show 0 < (1 - κ) / 2 by linarith))
    have hlow : κ + min (δκ / 2) ((1 - κ) / 2) ≤ α := by
      refine le_csInf hA_ne fun ρ hρ ↦ ?_
      by_contra! hlt_ρ
      obtain ⟨yρ, hyρ_sol, hyρ_close⟩ := hdepκ ρ (by
        rw [abs_of_nonneg (by linarith [hρ.1.1])]; linarith [min_le_left (δκ / 2) ((1 - κ) / 2)])
      have hyρ_lt1 : ∀ s ∈ Icc aκ 0, yρ s < 1 := fun s hs ↦ by
        have h1 : yκ s ≤ κ := (eq_or_lt_of_le hs.2).elim (fun h ↦ h ▸ hyκ0.le)
          (fun h ↦ (hyκ_mono ⟨hs, hs.2⟩ ⟨⟨haκ_neg.le, le_rfl⟩, le_rfl⟩ h).le.trans hyκ0.le)
        linarith [(abs_lt.mp (hyρ_close s hs)).2, min_le_right ((κ - yκ aκ) / 2) ((1 - κ) / 2)]
      have hyρ_inc : yρ aκ < yρ 0 := by
        have h2 : yρ 0 = ρ := (isBacteriaIVPSol_iff.mp hyρ_sol).2.2.2.1
        linarith [(abs_lt.mp (hyρ_close aκ ⟨le_rfl, haκ_neg.le⟩)).2, hρ.1.1,
          min_le_left ((κ - yκ aκ) / 2) ((1 - κ) / 2)]
      exact bacteriaIVP_not_hit_one_of_inc hD hc haκ_neg le_rfl hη_ode hη_pos hβ_pos hyρ_sol
        hyρ_lt1 hyρ_inc hρ.2
    linarith [lt_min (half_pos hδκ) (half_pos (sub_pos.mpr hκ_lt1))]
  -- Step 2: A is upward-closed in [κ, 1].
  have hA_up : ∀ ρ ∈ A, ∀ ρ₁ ∈ Ioc ρ 1, ρ₁ ∈ A := by
    intro ρ hρ ρ₁ hρ₁
    rcases eq_or_lt_of_le hρ₁.2 with rfl | hρ₁_lt
    · obtain ⟨z, hz, _⟩ := exists_bacteriaIVP_at_one hD hc hη_ode hη_pos hη'_pos
      refine ⟨⟨hκ_lt1.le, le_rfl⟩, 0, le_rfl, z, ?_, (isBacteriaIVPSol_iff.mp hz).2.2.2.1⟩
      rw [isBacteriaIVPSol_iff] at hz ⊢
      exact ⟨⟨le_rfl, le_rfl⟩, fun _ hs ↦ hs.2, hz.2.2.1.mono fun _ hs ↦ hs.2, hz.2.2.2.1,
        fun ξ hξ ↦ hz.2.2.2.2.1 ξ hξ.2, fun ξ hξ ↦ (hz.2.2.2.2.2 ξ hξ.2).mono fun _ hs ↦ hs.2⟩
    · obtain ⟨ξ_ρ, hξ_ρ0, yρ, hyρ, hyρ1⟩ := hρ.2
      rw [isBacteriaIVPSol_iff] at hyρ
      obtain ⟨ξm, hξm, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hξ_ρ0) hyρ.2.2.1
      set r := yρ ξm / 2
      have hr : 0 < r := half_pos (hyρ.2.2.2.2.1 ξm hξm)
      obtain ⟨y₁, hy₁0, hy₁D⟩ := exists_clamped_bacteria_Icc hD hc hξ_ρ0 le_rfl hr hη_C2 hη_pos ρ₁
      have hy₁_cont : ContinuousOn y₁ (Icc ξ_ρ 0) := fun s hs ↦ (hy₁D s hs).continuousWithinAt
      have hy₁_gt : ∀ ξ ∈ Icc ξ_ρ 0, yρ ξ < y₁ ξ := by
        by_contra! h
        obtain ⟨ξ', hξ', hle'⟩ := h
        obtain ⟨ξc, hξc, hzero⟩ := intermediate_value_Icc hξ'.2
          ((hy₁_cont.sub hyρ.2.2.1).mono fun s hs ↦ ⟨hξ'.1.trans hs.1, hs.2⟩)
          ⟨show (y₁ - yρ) ξ' ≤ 0 by simp only [Pi.sub_apply]; linarith,
           show 0 ≤ (y₁ - yρ) 0 by simp only [Pi.sub_apply]; linarith [hy₁0, hyρ.2.2.2.1, hρ₁.1]⟩
        have hξc_Icc : ξc ∈ Icc ξ_ρ 0 := ⟨hξ'.1.trans hξc.1, hξc.2⟩
        obtain ⟨_, K, _, hK, _⟩ := bacteriaRHS_clamped_bound_lip hD hc hξ_ρ0 hr hη_C2 hη_pos
        have heq_right : EqOn y₁ yρ (Icc ξc 0) :=
          ODE_solution_unique_of_mem_Icc_right (K := K)
            (v := fun s z ↦ bacteriaRHS D c η s (max r z)) (s := fun _ ↦ univ)
            (fun t ht ↦ (hK t ⟨hξc_Icc.1.trans ht.1, ht.2.le⟩).lipschitzOnWith)
            (hy₁_cont.mono fun s hs ↦ ⟨hξc_Icc.1.trans hs.1, hs.2⟩)
            (fun t ht ↦ (hy₁D t ⟨hξc_Icc.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
                fun s hs ↦ ⟨hξc_Icc.1.trans (ht.1.trans hs.1), hs.2.le⟩))
            (fun _ _ ↦ mem_univ _)
            (hyρ.2.2.1.mono fun s hs ↦ ⟨hξc_Icc.1.trans hs.1, hs.2⟩)
            (fun t ht ↦ by
              have hmt : yρ ξm ≤ yρ t := hm ⟨hξc_Icc.1.trans ht.1, ht.2.le⟩
              rw [max_eq_right (by dsimp [r]; linarith [hyρ.2.2.2.2.1 ξm hξm])]
              exact (hyρ.2.2.2.2.2 t ⟨hξc_Icc.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin
                (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds ht.2))
                  fun s hs ↦ ⟨hξc_Icc.1.trans (ht.1.trans hs.1), hs.2.le⟩))
            (fun _ _ ↦ mem_univ _) (by simp only [Pi.sub_apply] at hzero; linarith)
        have h0_eq : y₁ 0 = yρ 0 := heq_right ⟨hξc.2, le_rfl⟩
        linarith [hy₁0, hyρ.2.2.2.1, hρ₁.1]
      have hy₁_ge : ∀ ξ ∈ Icc ξ_ρ 0, r ≤ y₁ ξ := fun ξ hξ ↦ by
        have h1 : yρ ξm ≤ yρ ξ := hm hξ; have h2 := hy₁_gt ξ hξ
        dsimp [r]; linarith [hyρ.2.2.2.2.1 ξm hξm]
      have hy₁_gt1 : 1 < y₁ ξ_ρ := hyρ1 ▸ hy₁_gt ξ_ρ ⟨le_rfl, hξ_ρ0⟩
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := intermediate_value_Icc' hξ_ρ0 hy₁_cont
        ⟨hy₁0.symm ▸ hρ₁_lt.le, hy₁_gt1.le⟩
      have hsub : Icc ξ₁ 0 ⊆ Icc ξ_ρ 0 := fun s hs ↦ ⟨hξ₁_mem.1.trans hs.1, hs.2⟩
      refine ⟨⟨hρ.1.1.trans hρ₁.1.le, hρ₁.2⟩, ξ₁, hξ₁_mem.2, y₁, ?_, hξ₁_eq⟩
      rw [isBacteriaIVPSol_iff]
      refine ⟨⟨hξ₁_mem.2, le_rfl⟩, fun _ hs ↦ hs.2, hy₁_cont.mono hsub, hy₁0,
        fun s hs ↦ hr.trans_le (hy₁_ge s (hsub hs)), fun s hs ↦ ?_⟩
      have hd := (hy₁D s (hsub hs)).mono hsub
      rw [max_eq_right (hy₁_ge s (hsub hs))] at hd; exact hd
  -- Step 3: Claims A.1 & A.2 for any solution y of (3.11) on [a, 0] with y 0 = α.
  have hα_lt_one : ∀ a ≤ 0, ∀ y : ℝ → ℝ, IsBacteriaIVPSol D c η α (Icc a 0) y →
      ∀ ξ ∈ Icc a 0, y ξ < 1 := by
    intro a ha y hy
    by_contra! h
    obtain ⟨ξ', hξ', hge1⟩ := h
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_eq⟩ := intermediate_value_Icc' hξ'.2
      ((isBacteriaIVPSol_iff.mp hy).2.2.1.mono fun s hs ↦ ⟨hξ'.1.trans hs.1, hs.2⟩)
      ⟨(isBacteriaIVPSol_iff.mp hy).2.2.2.1.symm ▸ hα_lt1.le, hge1⟩
    obtain ⟨_, y_ext, hy_ext, _, hy_ext_gt⟩ := bacteriaIVP_gt_one_of_eq_one hD hc hη_ode hη_pos
      hη'_pos (convex_Icc a 0) hy ⟨hξ'.1.trans hξ₀_mem.1, hξ₀_mem.2⟩ hξ₀_eq
    have hy_ext_Icc : IsBacteriaIVPSol D c η α (Icc (ξ₀ - 1) 0) y_ext := by
      rw [isBacteriaIVPSol_iff] at hy_ext ⊢
      exact ⟨⟨by linarith [hξ₀_mem.2], le_rfl⟩, fun _ hs ↦ hs.2,
        hy_ext.2.2.1.mono fun _ hs ↦ hs.2, hy_ext.2.2.2.1, fun s hs ↦ hy_ext.2.2.2.2.1 s hs.2,
        fun s hs ↦ (hy_ext.2.2.2.2.2 s hs.2).mono fun _ ht ↦ ht.2⟩
    obtain ⟨δ, hδ, hdep⟩ := bacteriaIVP_continuous_dependence hD hc (by linarith [hξ₀_mem.2])
      hη_C2 hη_pos hy_ext_Icc (sub_pos.mpr (hy_ext_gt (ξ₀ - 1) (by linarith)))
    set ρ := max κ (α - δ / 2)
    have hρ_lt : ρ < α := max_lt hα_gtκ (by linarith)
    obtain ⟨yρ, hyρ, hclose⟩ := hdep ρ (by
      rw [abs_of_neg (by linarith)]; linarith [le_max_right κ (α - δ / 2)])
    have hyρ_gt1 : 1 < yρ (ξ₀ - 1) := by
      linarith [(abs_lt.mp (hclose (ξ₀ - 1) ⟨le_rfl, by linarith [hξ₀_mem.2]⟩)).1]
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := intermediate_value_Icc' (by linarith [hξ₀_mem.2])
      (isBacteriaIVPSol_iff.mp hyρ).2.2.1
      ⟨(isBacteriaIVPSol_iff.mp hyρ).2.2.2.1.symm ▸ (hρ_lt.trans hα_lt1).le, hyρ_gt1.le⟩
    have hsub : Icc ξ₁ 0 ⊆ Icc (ξ₀ - 1) 0 := fun s hs ↦ ⟨hξ₁_mem.1.trans hs.1, hs.2⟩
    have hρ_A : ρ ∈ A := by
      refine ⟨⟨le_max_left _ _, (hρ_lt.trans hα_lt1).le⟩, ξ₁, hξ₁_mem.2, yρ, ?_, hξ₁_eq⟩
      rw [isBacteriaIVPSol_iff] at hyρ ⊢
      exact ⟨⟨hξ₁_mem.2, le_rfl⟩, fun _ hs ↦ hs.2, hyρ.2.2.1.mono hsub, hyρ.2.2.2.1,
        fun s hs ↦ hyρ.2.2.2.2.1 s (hsub hs), fun s hs ↦ (hyρ.2.2.2.2.2 s (hsub hs)).mono hsub⟩
    exact hρ_lt.not_ge (csInf_le hA_bdd hρ_A)
  have hα_rhs_neg : ∀ a ≤ 0, ∀ y : ℝ → ℝ, IsBacteriaIVPSol D c η α (Icc a 0) y →
      ∀ ξ ∈ Icc a 0, bacteriaRHS D c η ξ (y ξ) < 0 := by
    intro a ha y hy
    by_contra! h
    obtain ⟨ξ₁, hξ₁_mem, hge0⟩ := h
    have hya_pos : 0 < y a := (isBacteriaIVPSol_iff.mp hy).2.2.2.2.1 a ⟨le_rfl, ha⟩
    obtain ⟨a', ha'_lt, Y, hYa, hY_ge, hYD⟩ :=
      bacteriaIVP_local_extend_left hD hc ha hya_pos hη_C2 hη_pos
    have hgl := ode_glue_Icc ha'_lt.le ha hYa hYD (isBacteriaIVPSol_iff.mp hy).2.2.2.2.2
    let y_ext : ℝ → ℝ := fun ξ ↦ if ξ ≤ a then Y ξ else y ξ
    have hy_ext_sol : IsBacteriaIVPSol D c η α (Icc a' 0) y_ext := by
      rw [isBacteriaIVPSol_iff]
      refine ⟨⟨ha'_lt.le.trans ha, le_rfl⟩, fun _ hs ↦ hs.2,
        fun s hs ↦ (hgl.2.2 s hs).continuousWithinAt,
        (hgl.2.1 0 ⟨ha, le_rfl⟩).trans (isBacteriaIVPSol_iff.mp hy).2.2.2.1, fun s hs ↦ ?_, hgl.2.2⟩
      rcases le_or_gt s a with hle | hgt
      · rw [show y_ext s = Y s from hgl.1 s ⟨hs.1, hle⟩]
        exact (half_pos hya_pos).trans_le (hY_ge s ⟨hs.1, hle⟩)
      · rw [show y_ext s = y s from hgl.2.1 s ⟨hgt.le, hs.2⟩]
        exact (isBacteriaIVPSol_iff.mp hy).2.2.2.2.1 s ⟨hgt.le, hs.2⟩
    have hy_ext_lt1 := hα_lt_one a' (ha'_lt.le.trans ha) y_ext hy_ext_sol
    have hξ₁_ext : ξ₁ ∈ Icc a' 0 := ⟨ha'_lt.le.trans hξ₁_mem.1, hξ₁_mem.2⟩
    have hy_ext_dξ₁ : 0 ≤ derivWithin y_ext (Icc a' 0) ξ₁ := by
      rw [(hgl.2.2 ξ₁ hξ₁_ext).derivWithin (uniqueDiffOn_Icc (ha'_lt.trans_le ha) ξ₁ hξ₁_ext)]
      change 0 ≤ bacteriaRHS D c η ξ₁ (y_ext ξ₁)
      rw [show y_ext ξ₁ = y ξ₁ from hgl.2.1 ξ₁ hξ₁_mem]; exact hge0
    have hy_ext_mono := (bacteriaIVP_strictMono_of_deriv_nonneg hD hc hη_ode hη_pos hβ_pos
      (convex_Icc a' 0) hy_ext_sol hξ₁_ext hy_ext_dξ₁).2
    have hy_ext_inc : y_ext a' < y_ext ξ₁ := hy_ext_mono
      ⟨⟨le_rfl, ha'_lt.le.trans ha⟩, ha'_lt.le.trans hξ₁_mem.1⟩ ⟨hξ₁_ext, le_rfl⟩
      (ha'_lt.trans_le hξ₁_mem.1)
    obtain ⟨ξM, hξM, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (ha'_lt.le.trans ha)) (isBacteriaIVPSol_iff.mp hy_ext_sol).2.2.1
    obtain ⟨δ, hδ, hdep⟩ := bacteriaIVP_continuous_dependence hD hc (ha'_lt.le.trans ha) hη_C2
      hη_pos hy_ext_sol (lt_min (show 0 < (y_ext ξ₁ - y_ext a') / 3 by linarith)
        (show 0 < (1 - y_ext ξM) / 2 by linarith [hy_ext_lt1 ξM hξM]))
    set ρ := min ((α + 1) / 2) (α + δ / 2)
    have hρ_gt : α < ρ := lt_min (by linarith) (by linarith)
    have hρ_lt1 : ρ < 1 := (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨yρ, hyρ_sol, hyρ_close⟩ := hdep ρ (by
      rw [abs_of_pos (by linarith)]; linarith [min_le_right ((α + 1) / 2) (α + δ / 2)])
    have hρ_A : ρ ∈ A := by
      obtain ⟨ρ₀, hρ₀_A, hρ₀_lt⟩ := exists_lt_of_csInf_lt hA_ne hρ_gt
      exact hA_up ρ₀ hρ₀_A ρ ⟨hρ₀_lt, hρ_lt1.le⟩
    have hyρ_lt1 : ∀ s ∈ Icc a' 0, yρ s < 1 := fun s hs ↦ by
      have h2 : y_ext s ≤ y_ext ξM := hmax hs
      linarith [(abs_lt.mp (hyρ_close s hs)).2, hy_ext_lt1 ξM hξM,
        min_le_right ((y_ext ξ₁ - y_ext a') / 3) ((1 - y_ext ξM) / 2)]
    have hyρ_inc : yρ a' < yρ ξ₁ := by
      linarith [(abs_lt.mp (hyρ_close a' ⟨le_rfl, ha'_lt.le.trans ha⟩)).2,
        (abs_lt.mp (hyρ_close ξ₁ hξ₁_ext)).1,
        min_le_left ((y_ext ξ₁ - y_ext a') / 3) ((1 - y_ext ξM) / 2)]
    exact bacteriaIVP_not_hit_one_of_inc hD hc (ha'_lt.trans_le hξ₁_mem.1) hξ₁_mem.2
      hη_ode hη_pos hβ_pos hyρ_sol hyρ_lt1 hyρ_inc hρ_A.2
  -- Construct global y_α on Iic 0 via clamped solver (clamp α/2) on [-n, 0].
  have hα_pos : 0 < α := hκ_pos.trans hα_gtκ
  have hex_n : ∀ n : ℕ, ∃ y : ℝ → ℝ, IsBacteriaIVPSol D c η α (Icc (0 - (n : ℝ) * 1) 0) y := by
    intro n
    have ha : 0 - (n : ℝ) * 1 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨y, hy0, hyD⟩ :=
      exists_clamped_bacteria_Icc hD hc ha le_rfl (half_pos hα_pos) hη_C2 hη_pos α
    have hy_cont : ContinuousOn y (Icc (0 - (n : ℝ) * 1) 0) :=
      fun s hs ↦ (hyD s hs).continuousWithinAt
    have hy_gt : ∀ ξ ∈ Icc (0 - (n : ℝ) * 1) 0, α / 2 < y ξ := by
      by_contra! h
      obtain ⟨ξ₀, hξ₀_mem, hξ₀_le⟩ := h
      let S : Set ℝ := Icc (0 - (n : ℝ) * 1) 0 ∩ y ⁻¹' Iic (α / 2)
      have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_bdd : BddAbove S := ⟨0, fun _ hs ↦ hs.1.2⟩
      let t₀ : ℝ := sSup S
      have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem ⟨ξ₀, hξ₀_mem, hξ₀_le⟩ hS_bdd
      have ht₀_lt : t₀ < 0 := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
        have : y 0 ≤ α / 2 := heq ▸ ht₀_mem.2; linarith
      have hy_ge_right : ∀ s ∈ Icc t₀ 0, α / 2 ≤ y s := fun s hs ↦ by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · have hc : Tendsto y (𝓝[>] t₀) (𝓝 (y t₀)) := (hy_cont t₀ ht₀_mem.1).tendsto.mono_left
            (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀_lt)
              fun u hu ↦ ⟨ht₀_mem.1.1.trans hu.1.le, hu.2.le⟩))
          exact ge_of_tendsto hc (Filter.Eventually.mono (Ioo_mem_nhdsGT ht₀_lt) fun u hu ↦ by
            by_contra! hlt
            exact hu.1.not_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hu.1.le, hu.2.le⟩, hlt.le⟩))
        · by_contra! hlt
          exact hgt.not_ge (le_csSup hS_bdd ⟨⟨ht₀_mem.1.1.trans hgt.le, hs.2⟩, hlt.le⟩)
      have hy_sol_t₀ : IsBacteriaIVPSol D c η α (Icc t₀ 0) y := by
        rw [isBacteriaIVPSol_iff]
        have hsub : Icc t₀ 0 ⊆ Icc (0 - (n : ℝ) * 1) 0 := fun s hs ↦ ⟨ht₀_mem.1.1.trans hs.1, hs.2⟩
        refine ⟨⟨ht₀_lt.le, le_rfl⟩, fun _ hs ↦ hs.2, hy_cont.mono hsub, hy0,
          fun s hs ↦ (half_pos hα_pos).trans_le (hy_ge_right s hs), fun s hs ↦ ?_⟩
        have hd := (hyD s (hsub hs)).mono hsub
        rw [max_eq_right (hy_ge_right s hs)] at hd; exact hd
      have hy_anti : AntitoneOn y (Icc t₀ 0) := antitoneOn_of_deriv_nonpos (convex_Icc t₀ 0)
        (isBacteriaIVPSol_iff.mp hy_sol_t₀).2.2.1
        (by rw [interior_Icc]; intro s hs
            exact ((isBacteriaIVPSol_iff.mp hy_sol_t₀).2.2.2.2.2 s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
              (Icc_mem_nhds hs.1 hs.2) |>.differentiableAt.differentiableWithinAt)
        (by rw [interior_Icc]; intro s hs
            rw [((isBacteriaIVPSol_iff.mp hy_sol_t₀).2.2.2.2.2 s ⟨hs.1.le, hs.2.le⟩).hasDerivAt
              (Icc_mem_nhds hs.1 hs.2) |>.deriv]
            exact (hα_rhs_neg t₀ ht₀_lt.le y hy_sol_t₀ s ⟨hs.1.le, hs.2.le⟩).le)
      have hgeα : α ≤ y t₀ := hy0 ▸ hy_anti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
      have ht₀_le : y t₀ ≤ α / 2 := ht₀_mem.2
      linarith
    refine ⟨y, isBacteriaIVPSol_iff.mpr ⟨⟨ha, le_rfl⟩, fun _ hs ↦ hs.2, hy_cont, hy0,
      fun s hs ↦ (half_pos hα_pos).trans (hy_gt s hs), fun s hs ↦ ?_⟩⟩
    have hd := hyD s hs; rw [max_eq_right (hy_gt s hs).le] at hd; exact hd
  choose Yseq hYseq using hex_n
  have hcompat : ∀ n m : ℕ, n ≤ m → EqOn (Yseq n) (Yseq m) (Icc (0 - (n : ℝ) * 1) 0) := by
    intro n m hnm
    have hle : 0 - (m : ℝ) * 1 ≤ 0 - (n : ℝ) * 1 := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      linarith
    exact bacteriaIVP_unique_Icc hD hc
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) le_rfl hη_C2 hη_pos
      (by rw [(isBacteriaIVPSol_iff.mp (hYseq n)).2.2.2.1,
        (isBacteriaIVPSol_iff.mp (hYseq m)).2.2.2.1])
      (isBacteriaIVPSol_iff.mp (hYseq n)).2.2.2.2.1
      (fun s hs ↦ (isBacteriaIVPSol_iff.mp (hYseq m)).2.2.2.2.1 s ⟨hle.trans hs.1, hs.2⟩)
      (isBacteriaIVPSol_iff.mp (hYseq n)).2.2.2.2.2
      (fun s hs ↦ ((isBacteriaIVPSol_iff.mp (hYseq m)).2.2.2.2.2 s ⟨hle.trans hs.1, hs.2⟩).mono
        fun _ ht ↦ ⟨hle.trans ht.1, ht.2⟩)
  have hglued := glue_Icc_seq_to_Iic (F := bacteriaRHS D c η) zero_lt_one Yseq
    (fun n ↦ (isBacteriaIVPSol_iff.mp (hYseq n)).2.2.2.2.2) hcompat
  let yα : ℝ → ℝ := fun ξ ↦ Yseq (Nat.ceil ((0 - ξ) / 1) + 1) ξ
  have hyα_0 : yα 0 = α := (isBacteriaIVPSol_iff.mp (hYseq _)).2.2.2.1
  have hyα_at : ∀ ξ ≤ 0, ∃ n : ℕ, ξ ∈ Icc (0 - (n : ℝ) * 1) 0 ∧ yα ξ = Yseq n ξ := fun ξ hξ ↦ by
    set n : ℕ := Nat.ceil ((0 - ξ) / 1) + 1
    have hξn : 0 - (n : ℝ) * 1 ≤ ξ := by
      have : (n : ℝ) = (Nat.ceil ((0 - ξ) / 1) : ℝ) + 1 := by push_cast [n]; ring
      linarith [Nat.le_ceil ((0 - ξ) / 1)]
    exact ⟨n, ⟨hξn, hξ⟩, hglued.1 n ⟨hξn, hξ⟩⟩
  have hyα_sol : IsBacteriaIVPSol D c η α (Iic 0) yα :=
    isBacteriaIVPSol_iff.mpr ⟨le_rfl, Subset.rfl, fun ξ hξ ↦ (hglued.2 ξ hξ).continuousWithinAt,
      hyα_0, fun ξ hξ ↦ by
        obtain ⟨n, hmem, heq⟩ := hyα_at ξ hξ
        rw [heq]; exact (isBacteriaIVPSol_iff.mp (hYseq n)).2.2.2.2.1 ξ hmem, hglued.2⟩
  have hyα_dw_neg : ∀ ξ ≤ 0, derivWithin yα (Iic 0) ξ < 0 := fun ξ hξ ↦ by
    rw [(hglued.2 ξ hξ).derivWithin (uniqueDiffOn_Iic 0 ξ hξ)]
    obtain ⟨n, hmem, heq⟩ := hyα_at ξ hξ
    change bacteriaRHS D c η ξ (yα ξ) < 0
    rw [heq]; exact hα_rhs_neg (0 - (n : ℝ) * 1) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (Yseq n) (hYseq n) ξ hmem
  have hyα_d_neg : ∀ ξ < 0, deriv yα ξ < 0 := fun ξ hξ ↦ by
    rw [← derivWithin_of_mem_nhds (Filter.mem_of_superset (Iio_mem_nhds hξ) Iio_subset_Iic_self)]
    exact hyα_dw_neg ξ hξ.le
  have hyα_anti : StrictAntiOn yα (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0) (isBacteriaIVPSol_iff.mp hyα_sol).2.2.1
      (by rw [interior_Iic]; exact hyα_d_neg)
  have hyα_bounds : ∀ ξ ≤ 0, κ < yα ξ ∧ yα ξ < 1 := fun ξ hξ ↦ by
    have hgeα : α ≤ yα ξ := hyα_0 ▸ hyα_anti.antitoneOn hξ le_rfl hξ
    obtain ⟨n, hmem, heq⟩ := hyα_at ξ hξ
    exact ⟨hα_gtκ.trans_le hgeα, heq ▸ hα_lt_one (0 - (n : ℝ) * 1)
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) (Yseq n) (hYseq n) ξ hmem⟩
  -- Limit at -∞ equals 1 and exponential tail bound.
  let L := sSup (yα '' Iic 0)
  have hyα_bot_L : Tendsto yα atBot (𝓝 L) :=
    tendsto_atBot_sSup_of_antitoneOn hyα_anti.antitoneOn
      ⟨1, by rintro _ ⟨ξ, hξ, rfl⟩; exact (hyα_bounds ξ hξ).2.le⟩
  have hnum_neg_at : ∀ ξ ≤ 0, c * (1 - yα ξ) < derivWithin η (Iic 0) ξ + c * η ξ := fun ξ hξ ↦ by
    have hneg := hyα_dw_neg ξ hξ
    rw [(hglued.2 ξ hξ).derivWithin (uniqueDiffOn_Iic 0 ξ hξ)] at hneg
    have hden : 0 < D * η ξ * yα ξ :=
      mul_pos (mul_pos hD (hη_pos ξ hξ)) (hκ_pos.trans (hyα_bounds ξ hξ).1)
    have h1 := (div_lt_iff₀ hden).mp hneg
    rw [zero_mul] at h1; linarith
  have hL_eq1 : L = 1 := by
    refine le_antisymm (csSup_le ⟨yα 0, 0, le_rfl, rfl⟩
      (by rintro _ ⟨ξ, hξ, rfl⟩; exact (hyα_bounds ξ hξ).2.le)) ?_
    by_contra! hL_lt1
    have hF_bot : Tendsto (fun ξ ↦ deriv η ξ + c * η ξ) atBot (𝓝 0) := by
      simpa using hη_bds.2.2.2.2.1.add (hη_bot.const_mul c)
    obtain ⟨R, hR⟩ := eventually_atBot.mp
      (hF_bot (Iio_mem_nhds (mul_pos hc (sub_pos.mpr hL_lt1))))
    set ξ := min R (-1)
    have hξ_lt : ξ < 0 := (min_le_right _ _).trans_lt (by norm_num)
    have hF_small : derivWithin η (Iic 0) ξ + c * η ξ < c * (1 - L) := by
      rw [(nutrientODE_interior hη_ode hξ_lt).1]; exact hR ξ (min_le_left _ _)
    have hyξ_le : yα ξ ≤ L := le_csSup
      ⟨1, by rintro _ ⟨s, hs, rfl⟩; exact (hyα_bounds s hs).2.le⟩ ⟨ξ, hξ_lt.le, rfl⟩
    nlinarith [hnum_neg_at ξ hξ_lt.le]
  rw [hL_eq1] at hyα_bot_L
  have htail : ∀ ξ ≤ 0, 1 - yα ξ ≤
      (η₀ / (c * sigmaRate c κ)) * Real.exp (sigmaRate c κ * ξ) := fun ξ hξ ↦ by
    have hF_bd := hη_bds.2.2.2.2.2.2.2 ξ hξ; rw [one_mul] at hF_bd
    have h1 : c * (1 - yα ξ) ≤ (η₀ / sigmaRate c κ) * Real.exp (sigmaRate c κ * ξ) := by
      linarith [hnum_neg_at ξ hξ]
    have h2 := (le_div_iff₀' hc).mpr h1
    have h3 : (η₀ / sigmaRate c κ * Real.exp (sigmaRate c κ * ξ)) / c =
        η₀ / (c * sigmaRate c κ) * Real.exp (sigmaRate c κ * ξ) := by ring
    linarith
  -- Step 4: Uniqueness of shooting solution with y(-∞) = 1.
  have hF_lt_c : ∀ ξ ≤ 0, derivWithin η (Iic 0) ξ + c * η ξ < c := by
    let F : ℝ → ℝ := fun ξ ↦ derivWithin η (Iic 0) ξ + c * η ξ
    have hη'_C1 : ContDiffOn ℝ 1 (derivWithin η (Iic 0)) (Iic 0) :=
      hη_C2.derivWithin (uniqueDiffOn_Iic 0) (by norm_num)
    have hF_mono : MonotoneOn F (Iic 0) := (strictMonoOn_of_deriv_pos (convex_Iic 0)
      (hη'_C1.continuousOn.add (hη_C2.continuousOn.const_mul c)) (by
        rw [interior_Iic]; intro ξ hξ
        have hd1 := (hη'_C1.differentiableOn one_ne_zero ξ hξ.le).hasDerivWithinAt.hasDerivAt
          (Filter.mem_of_superset (Iio_mem_nhds hξ) Iio_subset_Iic_self)
        have hd2 := ((hη_C2.differentiableOn (by norm_num) ξ hξ.le).hasDerivWithinAt.hasDerivAt
          (Filter.mem_of_superset (Iio_mem_nhds hξ) Iio_subset_Iic_self)).const_mul c
        have hadd : HasDerivAt F (η ξ * β ξ) ξ :=
          (hd1.add hd2).congr_deriv (by linarith [(isNutrientODE_iff.mp hη_ode).2 ξ hξ.le])
        change 0 < deriv F ξ
        rw [hadd.deriv]; exact mul_pos (hη_pos ξ hξ.le) (hβ_pos ξ hξ.le))).monotoneOn
    intro ξ hξ
    have h1 : F ξ ≤ F 0 := hF_mono hξ le_rfl hξ
    have h2 : F 0 < c := by dsimp [F]; rw [hη0]; linarith [hd0_le, hη₀_mul]
    exact h1.trans_lt h2
  have huniq_shoot : ∀ y₀' : ℝ, ∀ y' : ℝ → ℝ,
      IsBacteriaIVPSol D c η y₀' (Iic 0) y' → Tendsto y' atBot (𝓝 1) →
      y₀' = α ∧ EqOn y' yα (Iic 0) := by
    have hsep : ∀ {a₁ a₂ : ℝ} {u₁ u₂ : ℝ → ℝ}, a₂ < a₁ →
        IsBacteriaIVPSol D c η a₁ (Iic 0) u₁ → IsBacteriaIVPSol D c η a₂ (Iic 0) u₂ →
        Tendsto u₁ atBot (𝓝 1) → Tendsto u₂ atBot (𝓝 1) → False := by
      intro a₁ a₂ u₁ u₂ hlt hu₁ hu₂ hbot₁ hbot₂
      rw [isBacteriaIVPSol_iff] at hu₁ hu₂
      have hdiff_neg : ∀ s ≤ 0, u₂ s < u₁ s →
          bacteriaRHS D c η s (u₁ s) - bacteriaRHS D c η s (u₂ s) < 0 := fun s hs hgt ↦ by
        have hcalc : bacteriaRHS D c η s (u₁ s) - bacteriaRHS D c η s (u₂ s) =
            (c - derivWithin η (Iic 0) s - c * η s) * (u₂ s - u₁ s) /
              (D * η s * u₁ s * u₂ s) := by
          dsimp [bacteriaRHS]
          field_simp [(mul_pos hD (hη_pos s hs)).ne', (hu₁.2.2.2.2.1 s hs).ne',
            (hu₂.2.2.2.2.1 s hs).ne']; ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by linarith [hF_lt_c s hs]) (by linarith))
          (by positivity [hD, hη_pos s hs, hu₁.2.2.2.2.1 s hs, hu₂.2.2.2.2.1 s hs])
      have hd_sub : ∀ s < 0, HasDerivAt (fun t ↦ u₁ t - u₂ t)
          (bacteriaRHS D c η s (u₁ s) - bacteriaRHS D c η s (u₂ s)) s := fun s hs ↦
        ((hu₁.2.2.2.2.2 s hs.le).sub (hu₂.2.2.2.2.2 s hs.le)).hasDerivAt
          (Filter.mem_of_superset (Iio_mem_nhds hs) Iio_subset_Iic_self)
      have hgt_all : ∀ ξ ≤ 0, u₂ ξ < u₁ ξ := by
        by_contra! h
        obtain ⟨ξ₀, hξ₀, hle⟩ := h
        let S : Set ℝ := Icc ξ₀ 0 ∩ (fun s ↦ u₁ s - u₂ s) ⁻¹' Iic 0
        have hS_closed : IsClosed S :=
          ((hu₁.2.2.1.sub hu₂.2.2.1).mono fun (_ : ℝ) (hs : _ ∈ Icc ξ₀ 0) ↦
            hs.2).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hS_bdd : BddAbove S := ⟨0, fun _ hs ↦ hs.1.2⟩
        let s₀ : ℝ := sSup S
        have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨ξ₀, ⟨le_rfl, hξ₀⟩,
          show u₁ ξ₀ - u₂ ξ₀ ≤ 0 by linarith⟩ hS_bdd
        have hs₀_lt : s₀ < 0 := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
          have : u₁ 0 - u₂ 0 ≤ 0 := heq ▸ hs₀_mem.2
          linarith [hu₁.2.2.2.1, hu₂.2.2.2.1]
        have hanti : AntitoneOn (fun s ↦ u₁ s - u₂ s) (Icc s₀ 0) :=
          antitoneOn_of_deriv_nonpos (convex_Icc s₀ 0)
            ((hu₁.2.2.1.sub hu₂.2.2.1).mono fun _ hs ↦ hs.2)
            (by rw [interior_Icc]; exact fun s hs ↦
              (hd_sub s hs.2).differentiableAt.differentiableWithinAt)
            (by rw [interior_Icc]; intro s hs; rw [(hd_sub s hs.2).deriv]
                have hpos : u₂ s < u₁ s := by
                  by_contra! hle'
                  exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩,
                    show u₁ s - u₂ s ≤ 0 by linarith⟩)
                exact (hdiff_neg s hs.2.le hpos).le)
        have hge : u₁ 0 - u₂ 0 ≤ u₁ s₀ - u₂ s₀ :=
          hanti ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
        have hs₀_le : u₁ s₀ - u₂ s₀ ≤ 0 := hs₀_mem.2
        linarith [hu₁.2.2.2.1, hu₂.2.2.2.1]
      have hanti_all : AntitoneOn (fun s ↦ u₁ s - u₂ s) (Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0) (hu₁.2.2.1.sub hu₂.2.2.1)
          (by rw [interior_Iic]; exact fun s hs ↦
            (hd_sub s hs).differentiableAt.differentiableWithinAt)
          (by rw [interior_Iic]; intro s hs; rw [(hd_sub s hs).deriv]
              exact (hdiff_neg s hs.le (hgt_all s hs.le)).le)
      have hlim : Tendsto (fun s ↦ u₁ s - u₂ s) atBot (𝓝 0) := by simpa using hbot₁.sub hbot₂
      have hge0 : a₁ - a₂ ≤ 0 := ge_of_tendsto hlim
        (Filter.Eventually.mono (Iic_mem_atBot (0 : ℝ)) fun s hs ↦ by
          have := hanti_all hs le_rfl hs; linarith [hu₁.2.2.2.1, hu₂.2.2.2.1])
      linarith
    intro y₀' y' hy' hbot'
    have hy0_eq : y₀' = α := by
      rcases lt_trichotomy y₀' α with hlt | heq | hgt
      · exact False.elim (hsep hlt hyα_sol hy' hyα_bot_L hbot')
      · exact heq
      · exact False.elim (hsep hgt hy' hyα_sol hbot' hyα_bot_L)
    refine ⟨hy0_eq, fun ξ hξ ↦ ?_⟩
    rw [isBacteriaIVPSol_iff] at hy' hyα_sol
    exact bacteriaIVP_unique_Icc hD hc hξ le_rfl hη_C2 hη_pos
      (by rw [hy'.2.2.2.1, hyα_sol.2.2.2.1, hy0_eq])
      (fun s hs ↦ hy'.2.2.2.2.1 s hs.2) (fun s hs ↦ hyα_sol.2.2.2.2.1 s hs.2)
      (fun s hs ↦ (hy'.2.2.2.2.2 s hs.2).mono fun _ ht ↦ ht.2)
      (fun s hs ↦ (hyα_sol.2.2.2.2.2 s hs.2).mono fun _ ht ↦ ht.2) ⟨le_rfl, hξ⟩
  exact ⟨α, ⟨hα_gtκ, hα_lt1⟩, yα, hyα_sol, hyα_bot_L, hyα_bounds, hyα_d_neg, hyα_dw_neg, htail,
    huniq_shoot⟩

end BacteriaShooting

end Papers.arxiv_2407_10218
