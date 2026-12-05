module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thalia D. Jeffres, Leonardo Solanilla,
   "Gauss Curvature Flow on Surfaces of Revolution -- The Noncompact Case", arXiv:2401.02768v1,
   https://arxiv.org/abs/2401.02768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02768.AsymptoticDecay
public import Papers.arxiv_2401_02768.GeometryDerivation
public import Papers.arxiv_2401_02768.SecondOrderBounds

import PaperLib.Analysis.NonlinearParabolicRegularity.HigherOrderSchauder
import PaperLib.Analysis.NonlinearParabolicRegularity.QuasilinearInterior
import PaperLib.Analysis.ParabolicCauchyRegularity.GlobalSchauder
import PaperLib.Analysis.SpecialFunctions.IntervalClamp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Parabolic Schauder Estimates: Interpolation and Diffusivity Bounds

Formalizes the 1D `C^{2;1}` → parabolic `H_α` interpolation and clamped Gauss curvature flow
diffusivity bounds supporting Sections 3, 5, 6 of Jeffres & Solanilla (`arXiv:2401.02768`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `holderBound_val_grad_of_c21_box` and `holderBound_val_grad_of_c21`: uniform parabolic `H_α`
   interpolation for `u` and `u_x` from 1D `C^{2;1}` bounds, plus `c21_hyps_of_contDiff3`.
2. `gcfDiffusivity` and `gcfDiffusivity_diff_le`: Gauss curvature flow diffusivity
   `1 / (u (1 + u_x^2)^{3/2})` and its local Lipschitz bound on `u ≥ m > 0`.
3. `clampedGcfDiffusivity_holder_exists`: global `HolderSpace α (slab 0 T) ℝ` diffusivity
   extension via `Real.clampIcc` (`PaperLib.Analysis.SpecialFunctions.IntervalClamp`) with
   `R₀`- and `T`-independent norm and uniform parabolicity bounds.

## Source correspondence

* Sections 3, 5, 6 (`main.tex` L169–190, L329–336, L465–474): uniform parabolic `H_α`
  diffusivity bounds supporting finite-horizon Schauder estimates (Theorem One) and `T`-independent
  Schauder estimates (Theorem Two).
-/

public section

namespace Papers.arxiv_2401_02768

noncomputable section

open Filter Function Metric Set Topology
open TauCeti (HolderSpace ParabolicC2HolderSpace ParabolicSpaceTime)
open scoped ContDiff NNReal

/-! ### 1. 1D `C^{2;1}` → Parabolic `H_α` Interpolation and Clamped Diffusivity -/

private lemma rpow_one_le_of_le_one {d α : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) : d ≤ d ^ α := by
  rcases eq_or_lt_of_le hd0 with rfl | hd_pos
  · exact Real.rpow_nonneg le_rfl α
  · calc d = d ^ (1 : ℝ) := (Real.rpow_one d).symm
      _ ≤ d ^ α := Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 hα1

private lemma one_le_rpow_of_one_le {d α : ℝ} (hd1 : 1 ≤ d) (hα0 : 0 ≤ α) :
    1 ≤ d ^ α :=
  Real.one_le_rpow hd1 hα0

private lemma mvt_abs_le_between {g : ℝ → ℝ} {a b x y M : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (_hM : 0 ≤ M)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_diff : ∀ z ∈ Set.Ioo a b, DifferentiableAt ℝ g z)
    (hg_bd : ∀ z ∈ Set.Ioo a b, |deriv g z| ≤ M) :
    |g x - g y| ≤ M * |x - y| := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hxy
      (hg_cont.mono (Set.Icc_subset_Icc hx.1 hy.2))
      fun z hz ↦ (hg_diff z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩).hasDerivAt
    have hξ_mem : ξ ∈ Set.Ioo a b := ⟨hx.1.trans_lt hξ.1, hξ.2.trans_le hy.2⟩
    have heq : g y - g x = deriv g ξ * (y - x) := by
      rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
    rw [abs_sub_comm (g x) (g y), abs_sub_comm x y, heq, abs_mul, abs_of_pos (sub_pos.mpr hxy)]
    exact mul_le_mul_of_nonneg_right (hg_bd ξ hξ_mem) (sub_nonneg.mpr hxy.le)
  · simp
  · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hyx
      (hg_cont.mono (Set.Icc_subset_Icc hy.1 hx.2))
      fun z hz ↦ (hg_diff z ⟨hy.1.trans_lt hz.1, hz.2.trans_le hx.2⟩).hasDerivAt
    have hξ_mem : ξ ∈ Set.Ioo a b := ⟨hy.1.trans_lt hξ.1, hξ.2.trans_le hx.2⟩
    have heq : g x - g y = deriv g ξ * (x - y) := by
      rw [hξ_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
    rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hyx)]
    exact mul_le_mul_of_nonneg_right (hg_bd ξ hξ_mem) (sub_nonneg.mpr hyx.le)

private lemma mvt_ux_same_space_time_le {R₀ a b M_t M₂ : ℝ} (_hab : a < b)
    (hR₀ : min 1 (Real.sqrt (b - a)) ≤ R₀) (hMt : 0 ≤ M_t) (hM₂ : 0 ≤ M₂)
    {u : ℝ → ℝ → ℝ}
    (hu_cont_x : ∀ t ∈ Set.Icc a b, ContinuousOn (fun y ↦ u y t) (Set.Icc (-R₀) R₀))
    (hu_diff_x : ∀ y ∈ Set.Ioo (-R₀) R₀, ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hux_cont_x : ∀ t ∈ Set.Icc a b,
      ContinuousOn (fun y ↦ deriv (fun z ↦ u z t) y) (Set.Icc (-R₀) R₀))
    (hux_diff_x : ∀ y ∈ Set.Ioo (-R₀) R₀, ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (deriv (fun z ↦ u z t)) y)
    (hu_cont_t : ∀ y ∈ Set.Icc (-R₀) R₀, ContinuousOn (u y) (Set.Icc a b))
    (hu_diff_t : ∀ y ∈ Set.Icc (-R₀) R₀, ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ (u y) s)
    (hut_bd : ∀ y ∈ Set.Icc (-R₀) R₀, ∀ s ∈ Set.Ioo a b, |deriv (u y) s| ≤ M_t)
    (huxx_bd : ∀ y ∈ Set.Ioo (-R₀) R₀, ∀ s ∈ Set.Icc a b,
      |deriv (deriv (fun z ↦ u z s)) y| ≤ M₂)
    {x₂ t₁ t₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (-R₀) R₀) (ht₁ : t₁ ∈ Set.Icc a b)
    (ht₂ : t₂ ∈ Set.Icc a b) (h_lt : Real.sqrt |t₁ - t₂| < 1) :
    |deriv (fun y ↦ u y t₁) x₂ - deriv (fun y ↦ u y t₂) x₂| ≤
      (2 * M_t + 2 * M₂) * Real.sqrt |t₁ - t₂| := by
  by_cases ht_eq : t₁ = t₂
  · subst ht_eq; simp
  set h : ℝ := Real.sqrt |t₁ - t₂|
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr ht_eq))
  have hba_le : |t₁ - t₂| ≤ b - a := abs_sub_le_iff.mpr
    ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₂.2, ht₁.1]⟩
  have hh_le_R₀ : h ≤ R₀ :=
    (le_min h_lt.le (Real.sqrt_le_sqrt hba_le)).trans hR₀
  let y : ℝ := if x₂ ≤ 0 then x₂ + h else x₂ - h
  have hy_mem : y ∈ Set.Icc (-R₀) R₀ := by
    dsimp only [y]
    split_ifs with hx20
    · exact ⟨by linarith [hx₂.1], by linarith⟩
    · exact ⟨by linarith, by linarith [hx₂.2]⟩
  have hy_sub_abs : |y - x₂| = h := by
    dsimp only [y]
    split_ifs <;> simp [abs_of_pos hh_pos]
  have hy_ne : y ≠ x₂ := by
    intro heq
    rw [heq, sub_self, abs_zero] at hy_sub_abs
    linarith
  have mvt_slope : ∀ t ∈ Set.Icc a b,
      ∃ ξ ∈ Set.Ioo (-R₀) R₀,
        |ξ - x₂| ≤ h ∧ (u y t - u x₂ t) / (y - x₂) = deriv (fun z ↦ u z t) ξ := by
    intro t ht
    rcases lt_or_gt_of_ne hy_ne with hyx | hxy
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun z ↦ u z t)
        (deriv (fun z ↦ u z t)) hyx ((hu_cont_x t ht).mono (Set.Icc_subset_Icc hy_mem.1 hx₂.2))
        fun z hz ↦ (hu_diff_x z ⟨hy_mem.1.trans_lt hz.1, hz.2.trans_le hx₂.2⟩ t ht).hasDerivAt
      have hξ_mem : ξ ∈ Set.Ioo (-R₀) R₀ := ⟨hy_mem.1.trans_lt hξ.1, hξ.2.trans_le hx₂.2⟩
      have hξ_abs : |ξ - x₂| ≤ h := by
        rw [abs_of_neg (sub_neg.mpr hξ.2), ← hy_sub_abs, abs_of_neg (sub_neg.mpr hyx)]
        linarith [hξ.1]
      refine ⟨ξ, hξ_mem, hξ_abs, ?_⟩
      rw [hξ_eq]
      have hne1 : x₂ - y ≠ 0 := sub_ne_zero.mpr hyx.ne'
      have hne2 : y - x₂ ≠ 0 := sub_ne_zero.mpr hyx.ne
      field_simp [hne1, hne2]
      ring
    · obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun z ↦ u z t)
        (deriv (fun z ↦ u z t)) hxy ((hu_cont_x t ht).mono (Set.Icc_subset_Icc hx₂.1 hy_mem.2))
        fun z hz ↦ (hu_diff_x z ⟨hx₂.1.trans_lt hz.1, hz.2.trans_le hy_mem.2⟩ t ht).hasDerivAt
      have hξ_mem : ξ ∈ Set.Ioo (-R₀) R₀ := ⟨hx₂.1.trans_lt hξ.1, hξ.2.trans_le hy_mem.2⟩
      have hξ_abs : |ξ - x₂| ≤ h := by
        rw [abs_of_pos (sub_pos.mpr hξ.1), ← hy_sub_abs, abs_of_pos (sub_pos.mpr hxy)]
        linarith [hξ.2]
      exact ⟨ξ, hξ_mem, hξ_abs, hξ_eq.symm⟩
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_abs, hξ₁_eq⟩ := mvt_slope t₁ ht₁
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_abs, hξ₂_eq⟩ := mvt_slope t₂ ht₂
  have hdiff1 : |deriv (fun z ↦ u z t₁) x₂ - deriv (fun z ↦ u z t₁) ξ₁| ≤ M₂ * h := by
    have h1 := mvt_abs_le_between hx₂ (Set.Ioo_subset_Icc_self hξ₁_mem) hM₂ (hux_cont_x t₁ ht₁)
      (fun z hz ↦ hux_diff_x z hz t₁ ht₁) (fun z hz ↦ huxx_bd z hz t₁ ht₁)
    exact h1.trans (by rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hξ₁_abs hM₂)
  have hdiff2 : |deriv (fun z ↦ u z t₂) ξ₂ - deriv (fun z ↦ u z t₂) x₂| ≤ M₂ * h := by
    have h2 := mvt_abs_le_between (Set.Ioo_subset_Icc_self hξ₂_mem) hx₂ hM₂ (hux_cont_x t₂ ht₂)
      (fun z hz ↦ hux_diff_x z hz t₂ ht₂) (fun z hz ↦ huxx_bd z hz t₂ ht₂)
    exact h2.trans (mul_le_mul_of_nonneg_left hξ₂_abs hM₂)
  have ht_y : |u y t₁ - u y t₂| ≤ M_t * h ^ 2 := by
    have h1 := mvt_abs_le_between ht₁ ht₂ hMt (hu_cont_t y hy_mem) (hu_diff_t y hy_mem)
      (hut_bd y hy_mem)
    simpa [h, Real.sq_sqrt (abs_nonneg (t₁ - t₂))] using h1
  have ht_x₂ : |u x₂ t₁ - u x₂ t₂| ≤ M_t * h ^ 2 := by
    have h1 := mvt_abs_le_between ht₁ ht₂ hMt (hu_cont_t x₂ hx₂) (hu_diff_t x₂ hx₂)
      (hut_bd x₂ hx₂)
    simpa [h, Real.sq_sqrt (abs_nonneg (t₁ - t₂))] using h1
  have hident : deriv (fun z ↦ u z t₁) x₂ - deriv (fun z ↦ u z t₂) x₂ =
      (deriv (fun z ↦ u z t₁) x₂ - deriv (fun z ↦ u z t₁) ξ₁) +
        (deriv (fun z ↦ u z t₂) ξ₂ - deriv (fun z ↦ u z t₂) x₂) +
        ((u y t₁ - u y t₂) - (u x₂ t₁ - u x₂ t₂)) / (y - x₂) := by
    rw [← hξ₁_eq, ← hξ₂_eq]
    field_simp [sub_ne_zero.mpr hy_ne]
    ring
  have hquot : |((u y t₁ - u y t₂) - (u x₂ t₁ - u x₂ t₂)) / (y - x₂)| ≤ 2 * M_t * h := by
    rw [abs_div, hy_sub_abs, div_le_iff₀ hh_pos]
    calc |(u y t₁ - u y t₂) - (u x₂ t₁ - u x₂ t₂)|
        ≤ |u y t₁ - u y t₂| + |u x₂ t₁ - u x₂ t₂| := abs_sub _ _
      _ ≤ M_t * h ^ 2 + M_t * h ^ 2 := add_le_add ht_y ht_x₂
      _ = 2 * M_t * h * h := by ring
  rw [hident]
  calc |(deriv (fun z ↦ u z t₁) x₂ - deriv (fun z ↦ u z t₁) ξ₁) +
        (deriv (fun z ↦ u z t₂) ξ₂ - deriv (fun z ↦ u z t₂) x₂) +
        ((u y t₁ - u y t₂) - (u x₂ t₁ - u x₂ t₂)) / (y - x₂)|
      ≤ |deriv (fun z ↦ u z t₁) x₂ - deriv (fun z ↦ u z t₁) ξ₁| +
          |deriv (fun z ↦ u z t₂) ξ₂ - deriv (fun z ↦ u z t₂) x₂| +
          |((u y t₁ - u y t₂) - (u x₂ t₁ - u x₂ t₂)) / (y - x₂)| := by
        linarith [abs_add_le
          ((deriv (fun z ↦ u z t₁) x₂ - deriv (fun z ↦ u z t₁) ξ₁) +
            (deriv (fun z ↦ u z t₂) ξ₂ - deriv (fun z ↦ u z t₂) x₂))
          (((u y t₁ - u y t₂) - (u x₂ t₁ - u x₂ t₂)) / (y - x₂)),
          abs_add_le (deriv (fun z ↦ u z t₁) x₂ - deriv (fun z ↦ u z t₁) ξ₁)
            (deriv (fun z ↦ u z t₂) ξ₂ - deriv (fun z ↦ u z t₂) x₂)]
    _ ≤ M₂ * h + M₂ * h + 2 * M_t * h := by gcongr
    _ = (2 * M_t + 2 * M₂) * h := by ring

/-- Box version of 1D `C^{2;1}` → parabolic `H_α` interpolation on `[-R₀, R₀] × [a, b]` needing
only `min 1 (√(b - a)) ≤ R₀`. Constants are independent of `(R₀, a, b, α)`. -/
theorem holderBound_val_grad_of_c21_box {R₀ a b α M M₁ M_t M₂ : ℝ} (hab : a < b)
    (hR₀ : min 1 (Real.sqrt (b - a)) ≤ R₀) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {u : ℝ → ℝ → ℝ}
    (hu_cont_x : ∀ t ∈ Set.Icc a b, ContinuousOn (fun y ↦ u y t) (Set.Icc (-R₀) R₀))
    (hu_diff_x : ∀ y ∈ Set.Ioo (-R₀) R₀, ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hux_cont_x : ∀ t ∈ Set.Icc a b,
      ContinuousOn (fun y ↦ deriv (fun z ↦ u z t) y) (Set.Icc (-R₀) R₀))
    (hux_diff_x : ∀ y ∈ Set.Ioo (-R₀) R₀, ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (deriv (fun z ↦ u z t)) y)
    (hu_cont_t : ∀ y ∈ Set.Icc (-R₀) R₀, ContinuousOn (u y) (Set.Icc a b))
    (hu_diff_t : ∀ y ∈ Set.Icc (-R₀) R₀, ∀ s ∈ Set.Ioo a b, DifferentiableAt ℝ (u y) s)
    (hu_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc a b, |u x t| ≤ M)
    (hux_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc a b, |deriv (fun y ↦ u y t) x| ≤ M₁)
    (hut_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Ioo a b, |deriv (u x) t| ≤ M_t)
    (huxx_bd : ∀ x ∈ Set.Ioo (-R₀) R₀, ∀ t ∈ Set.Icc a b,
      |deriv (deriv (fun y ↦ u y t)) x| ≤ M₂) :
    ∀ x₁ ∈ Set.Icc (-R₀) R₀, ∀ t₁ ∈ Set.Icc a b,
      ∀ x₂ ∈ Set.Icc (-R₀) R₀, ∀ t₂ ∈ Set.Icc a b,
        |u x₁ t₁ - u x₂ t₂| ≤ (2 * M + M₁ + M_t) *
          dist (ParabolicSpaceTime.ofCoords x₁ t₁) (ParabolicSpaceTime.ofCoords x₂ t₂) ^ α ∧
        |deriv (fun y ↦ u y t₁) x₁ - deriv (fun y ↦ u y t₂) x₂| ≤
          (2 * M₁ + 2 * M_t + 3 * M₂) *
            dist (ParabolicSpaceTime.ofCoords x₁ t₁) (ParabolicSpaceTime.ofCoords x₂ t₂) ^ α := by
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (lt_min one_pos (Real.sqrt_pos.mpr (sub_pos.mpr hab))) hR₀
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R₀) R₀ := ⟨by linarith, by linarith⟩
  have hm_mem : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hu_bd 0 h0_mem a (left_mem_Icc.mpr hab.le))
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hux_bd 0 h0_mem a (left_mem_Icc.mpr hab.le))
  have hMt_nn : 0 ≤ M_t := (abs_nonneg _).trans (hut_bd 0 h0_mem ((a + b) / 2) hm_mem)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans
    (huxx_bd 0 ⟨by linarith, by linarith⟩ a (left_mem_Icc.mpr hab.le))
  intro x₁ hx₁ t₁ ht₁ x₂ hx₂ t₂ ht₂
  set d : ℝ := dist (ParabolicSpaceTime.ofCoords x₁ t₁) (ParabolicSpaceTime.ofCoords x₂ t₂)
  have hd_eq : d = |x₁ - x₂| + Real.sqrt |t₁ - t₂| := by
    dsimp only [d]; rw [ParabolicSpaceTime.dist_ofCoords, Real.dist_eq]
  have hd_nn : 0 ≤ d := dist_nonneg
  have hx_le_d : |x₁ - x₂| ≤ d := by rw [hd_eq]; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have ht_le_d : Real.sqrt |t₁ - t₂| ≤ d := by
    rw [hd_eq]; exact le_add_of_nonneg_left (abs_nonneg _)
  rcases le_or_gt 1 d with hd_ge | hd_lt
  · have h1_le : 1 ≤ d ^ α := one_le_rpow_of_one_le hd_ge hα₀
    have h1 : |u x₁ t₁ - u x₂ t₂| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hu_bd x₁ hx₁ t₁ ht₁, hu_bd x₂ hx₂ t₂ ht₂])
    have h2 : |deriv (fun y ↦ u y t₁) x₁ - deriv (fun y ↦ u y t₂) x₂| ≤ 2 * M₁ :=
      (abs_sub _ _).trans (by linarith [hux_bd x₁ hx₁ t₁ ht₁, hux_bd x₂ hx₂ t₂ ht₂])
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · calc 2 * M ≤ 2 * M + M₁ + M_t := by linarith
        _ = (2 * M + M₁ + M_t) * 1 := (mul_one _).symm
        _ ≤ (2 * M + M₁ + M_t) * d ^ α := mul_le_mul_of_nonneg_left h1_le (by positivity)
    · calc 2 * M₁ ≤ 2 * M₁ + 2 * M_t + 3 * M₂ := by linarith
        _ = (2 * M₁ + 2 * M_t + 3 * M₂) * 1 := (mul_one _).symm
        _ ≤ (2 * M₁ + 2 * M_t + 3 * M₂) * d ^ α := mul_le_mul_of_nonneg_left h1_le (by positivity)
  · have hd_le_pow : d ≤ d ^ α := rpow_one_le_of_le_one hd_nn hd_lt.le hα₀ hα₁
    have hdt_le : |t₁ - t₂| ≤ d := by
      have hsq : Real.sqrt |t₁ - t₂| ^ 2 = |t₁ - t₂| := Real.sq_sqrt (abs_nonneg _)
      have h1 : Real.sqrt |t₁ - t₂| < 1 := ht_le_d.trans_lt hd_lt
      nlinarith [Real.sqrt_nonneg |t₁ - t₂|]
    have hu_x_diff : |u x₁ t₁ - u x₂ t₁| ≤ M₁ * d :=
      (mvt_abs_le_between hx₁ hx₂ hM₁_nn (hu_cont_x t₁ ht₁)
        (fun z hz ↦ hu_diff_x z hz t₁ ht₁)
        (fun z hz ↦ hux_bd z (Set.Ioo_subset_Icc_self hz) t₁ ht₁)).trans
        (mul_le_mul_of_nonneg_left hx_le_d hM₁_nn)
    have hu_t_diff : |u x₂ t₁ - u x₂ t₂| ≤ M_t * d :=
      (mvt_abs_le_between ht₁ ht₂ hMt_nn (hu_cont_t x₂ hx₂) (hu_diff_t x₂ hx₂)
        (hut_bd x₂ hx₂)).trans (mul_le_mul_of_nonneg_left hdt_le hMt_nn)
    have hu_tot : |u x₁ t₁ - u x₂ t₂| ≤ (2 * M + M₁ + M_t) * d ^ α := by
      calc |u x₁ t₁ - u x₂ t₂|
          = |(u x₁ t₁ - u x₂ t₁) + (u x₂ t₁ - u x₂ t₂)| := by ring_nf
        _ ≤ |u x₁ t₁ - u x₂ t₁| + |u x₂ t₁ - u x₂ t₂| := abs_add_le _ _
        _ ≤ M₁ * d + M_t * d := add_le_add hu_x_diff hu_t_diff
        _ = (M₁ + M_t) * d := by ring
        _ ≤ (2 * M + M₁ + M_t) * d := mul_le_mul_of_nonneg_right (by linarith) hd_nn
        _ ≤ (2 * M + M₁ + M_t) * d ^ α := mul_le_mul_of_nonneg_left hd_le_pow (by positivity)
    have hux_x_diff : |deriv (fun y ↦ u y t₁) x₁ - deriv (fun y ↦ u y t₁) x₂| ≤ M₂ * d :=
      (mvt_abs_le_between hx₁ hx₂ hM₂_nn (hux_cont_x t₁ ht₁)
        (fun z hz ↦ hux_diff_x z hz t₁ ht₁) (fun z hz ↦ huxx_bd z hz t₁ ht₁)).trans
        (mul_le_mul_of_nonneg_left hx_le_d hM₂_nn)
    have hux_t_diff : |deriv (fun y ↦ u y t₁) x₂ - deriv (fun y ↦ u y t₂) x₂| ≤
        (2 * M_t + 2 * M₂) * d := by
      have h1 := mvt_ux_same_space_time_le hab hR₀ hMt_nn hM₂_nn hu_cont_x hu_diff_x
        hux_cont_x hux_diff_x hu_cont_t hu_diff_t hut_bd huxx_bd hx₂ ht₁ ht₂
        (ht_le_d.trans_lt hd_lt)
      exact h1.trans (mul_le_mul_of_nonneg_left ht_le_d (by positivity))
    have hux_tot : |deriv (fun y ↦ u y t₁) x₁ - deriv (fun y ↦ u y t₂) x₂| ≤
        (2 * M₁ + 2 * M_t + 3 * M₂) * d ^ α := by
      calc |deriv (fun y ↦ u y t₁) x₁ - deriv (fun y ↦ u y t₂) x₂|
          = |(deriv (fun y ↦ u y t₁) x₁ - deriv (fun y ↦ u y t₁) x₂) +
              (deriv (fun y ↦ u y t₁) x₂ - deriv (fun y ↦ u y t₂) x₂)| := by ring_nf
        _ ≤ |deriv (fun y ↦ u y t₁) x₁ - deriv (fun y ↦ u y t₁) x₂| +
              |deriv (fun y ↦ u y t₁) x₂ - deriv (fun y ↦ u y t₂) x₂| := abs_add_le _ _
        _ ≤ M₂ * d + (2 * M_t + 2 * M₂) * d := add_le_add hux_x_diff hux_t_diff
        _ = (2 * M_t + 3 * M₂) * d := by ring
        _ ≤ (2 * M₁ + 2 * M_t + 3 * M₂) * d := mul_le_mul_of_nonneg_right (by linarith) hd_nn
        _ ≤ (2 * M₁ + 2 * M_t + 3 * M₂) * d ^ α :=
            mul_le_mul_of_nonneg_left hd_le_pow (by positivity)
    exact ⟨hu_tot, hux_tot⟩

/-- **1D `C^{2;1}` → Parabolic `H_α` Interpolation**: on `[-R₀, R₀] × [0, T]` with `1 ≤ R₀`,
`0 < T`, `0 ≤ α ≤ 1`, any `C^{2;1}` function with `|u| ≤ M`, `|u_x| ≤ M₁`, `|u_t| ≤ M_t`, and
`|u_{xx}| ≤ M₂` satisfies `R₀`- and `T`-independent parabolic `α`-Hölder estimates for `u` and
`u_x`. -/
theorem holderBound_val_grad_of_c21 {R₀ T α M M₁ M_t M₂ : ℝ}
    (hR₀ : 1 ≤ R₀) (hT : 0 < T) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {u : ℝ → ℝ → ℝ}
    (hu_cont_x : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun y ↦ u y t) (Set.Icc (-R₀) R₀))
    (hu_diff_x : ∀ y ∈ Set.Ioo (-R₀) R₀, ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (fun z ↦ u z t) y)
    (hux_cont_x : ∀ t ∈ Set.Icc 0 T,
      ContinuousOn (fun y ↦ deriv (fun z ↦ u z t) y) (Set.Icc (-R₀) R₀))
    (hux_diff_x : ∀ y ∈ Set.Ioo (-R₀) R₀, ∀ t ∈ Set.Icc 0 T,
      DifferentiableAt ℝ (deriv (fun z ↦ u z t)) y)
    (hu_cont_t : ∀ y ∈ Set.Icc (-R₀) R₀, ContinuousOn (u y) (Set.Icc 0 T))
    (hu_diff_t : ∀ y ∈ Set.Icc (-R₀) R₀, ∀ s ∈ Set.Ioo 0 T, DifferentiableAt ℝ (u y) s)
    (hu_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |u x t| ≤ M)
    (hux_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ M₁)
    (hut_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (u x) t| ≤ M_t)
    (huxx_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T,
      |deriv (deriv (fun y ↦ u y t)) x| ≤ M₂) :
    ∀ x₁ ∈ Set.Icc (-R₀) R₀, ∀ t₁ ∈ Set.Icc 0 T,
      ∀ x₂ ∈ Set.Icc (-R₀) R₀, ∀ t₂ ∈ Set.Icc 0 T,
        |u x₁ t₁ - u x₂ t₂| ≤ (2 * M + M₁ + M_t) *
          dist (ParabolicSpaceTime.ofCoords x₁ t₁) (ParabolicSpaceTime.ofCoords x₂ t₂) ^ α ∧
        |deriv (fun y ↦ u y t₁) x₁ - deriv (fun y ↦ u y t₂) x₂| ≤
          (2 * M₁ + 2 * M_t + 3 * M₂) *
            dist (ParabolicSpaceTime.ofCoords x₁ t₁) (ParabolicSpaceTime.ofCoords x₂ t₂) ^ α :=
  holderBound_val_grad_of_c21_box hT ((min_le_left 1 _).trans hR₀) hα₀ hα₁ hu_cont_x hu_diff_x
    hux_cont_x hux_diff_x hu_cont_t hu_diff_t hu_bd hux_bd
    (fun x hx t ht ↦ hut_bd x hx t (Set.Ioo_subset_Icc_self ht))
    (fun x hx t ht ↦ huxx_bd x (Set.Ioo_subset_Icc_self hx) t ht)

/-- Extract directional continuity and differentiability hypotheses on `[a₁, b₁] × [a₂, b₂]` from
joint `ContDiffAt ℝ 3 (Function.uncurry u)`. -/
theorem c21_hyps_of_contDiff3 {a₁ b₁ a₂ b₂ : ℝ} {u : ℝ → ℝ → ℝ}
    (hcd : ∀ z ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂, ContDiffAt ℝ 3 (Function.uncurry u) z) :
    (∀ t ∈ Set.Icc a₂ b₂, ContinuousOn (fun y ↦ u y t) (Set.Icc a₁ b₁)) ∧
    (∀ y ∈ Set.Ioo a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, DifferentiableAt ℝ (fun z ↦ u z t) y) ∧
    (∀ t ∈ Set.Icc a₂ b₂, ContinuousOn (fun y ↦ deriv (fun z ↦ u z t) y) (Set.Icc a₁ b₁)) ∧
    (∀ y ∈ Set.Ioo a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂, DifferentiableAt ℝ (deriv (fun z ↦ u z t)) y) ∧
    (∀ y ∈ Set.Icc a₁ b₁, ContinuousOn (u y) (Set.Icc a₂ b₂)) ∧
    (∀ y ∈ Set.Icc a₁ b₁, ∀ s ∈ Set.Ioo a₂ b₂, DifferentiableAt ℝ (u y) s) := by
  have hu_x_cd : ∀ y ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂,
      ContDiffAt ℝ 3 (fun z ↦ u z t) y := fun y hy t ht ↦
    (hcd (y, t) ⟨hy, ht⟩).comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hu_t_cd : ∀ y ∈ Set.Icc a₁ b₁, ∀ s ∈ Set.Icc a₂ b₂,
      ContDiffAt ℝ 3 (u y) s := fun y hy s hs ↦
    (hcd (y, s) ⟨hy, hs⟩).comp s (contDiffAt_const.prodMk contDiffAt_id)
  have hux_cd : ∀ y ∈ Set.Icc a₁ b₁, ∀ t ∈ Set.Icc a₂ b₂,
      ContDiffAt ℝ 2 (fun z ↦ deriv (fun r ↦ u r t) z) y := fun y hy t ht ↦ by
    have hslice := hu_x_cd y hy t ht
    have hfd := (hslice.fderiv_right (m := (2 : ℕ∞)) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))
    refine hfd.congr_of_eventuallyEq ?_
    filter_upwards [hslice.eventually (by norm_num)] with z hz
    simp [fderiv_eq_smul_deriv]
  refine ⟨fun t ht y hy ↦ (hu_x_cd y hy t ht).continuousAt.continuousWithinAt,
    fun y hy t ht ↦ (hu_x_cd y (Set.Ioo_subset_Icc_self hy) t ht).differentiableAt (by norm_num),
    fun t ht y hy ↦ (hux_cd y hy t ht).continuousAt.continuousWithinAt,
    fun y hy t ht ↦ (hux_cd y (Set.Ioo_subset_Icc_self hy) t ht).differentiableAt (by norm_num),
    fun y hy s hs ↦ (hu_t_cd y hy s hs).continuousAt.continuousWithinAt,
    fun y hy s hs ↦ (hu_t_cd y hy s (Set.Ioo_subset_Icc_self hs)).differentiableAt (by norm_num)⟩

/-- Gauss curvature flow diffusivity `1 / (u * (1 + u_x ^ 2) ^ (3 / 2))`. -/
def gcfDiffusivity (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  1 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ))

theorem gcfDiffusivity_def (u : ℝ → ℝ → ℝ) :
    gcfDiffusivity u = fun x t ↦
      1 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) := by rfl

@[simp]
theorem gcfDiffusivity_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    gcfDiffusivity u x t =
      1 / (u x t * (1 + deriv (fun y ↦ u y t) x ^ 2) ^ (3 / 2 : ℝ)) := by rfl

/-- Quantitative difference estimate for `1 / (z * (1 + p^2)^(3/2))` when `z₁, z₂ ≥ m > 0`. -/
theorem gcfDiffusivity_diff_le {m z₁ p₁ z₂ p₂ : ℝ} (hm : 0 < m)
    (hz₁ : m ≤ z₁) (hz₂ : m ≤ z₂) :
    |1 / (z₁ * (1 + p₁ ^ 2) ^ (3 / 2 : ℝ)) - 1 / (z₂ * (1 + p₂ ^ 2) ^ (3 / 2 : ℝ))| ≤
      (1 / m ^ 2) * |z₁ - z₂| + (3 / m) * |p₁ - p₂| := by
  have hz₁_pos : 0 < z₁ := hm.trans_le hz₁
  have hz₂_pos : 0 < z₂ := hm.trans_le hz₂
  let q : ℝ → ℝ := fun p ↦ (1 + p ^ 2) ^ (-(3 / 2 : ℝ))
  have hq_cd : ∀ p : ℝ, HasDerivAt q (-3 * p * (1 + p ^ 2) ^ (-(5 / 2 : ℝ))) p := fun p ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * p) p := by
      simpa using (hasDerivAt_pow 2 p).const_add (1 : ℝ)
    convert h1.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl (by positivity)) using 1
    have hexp : -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) := by norm_num
    rw [hexp]; ring
  have hq_deriv_le : ∀ p : ℝ, ‖-3 * p * (1 + p ^ 2) ^ (-(5 / 2 : ℝ))‖ ≤ 3 := fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have h1 : |p| ≤ (1 + p ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have h52 : (1 + p ^ 2) ^ (1 / 2 : ℝ) ≤ (1 + p ^ 2) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg p]) (by norm_num)
    have hinv : |p| * (1 + p ^ 2) ^ (-(5 / 2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
      exact h1.trans h52
    linarith
  have hq_lip : |q p₁ - q p₂| ≤ 3 * |p₁ - p₂| := by
    have hL : LipschitzWith 3 q := lipschitzWith_of_nnNorm_deriv_le
      (fun p ↦ (hq_cd p).differentiableAt) fun p ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, (hq_cd p).deriv]
        exact hq_deriv_le p
    simpa [Real.dist_eq] using hL.dist_le_mul p₁ p₂
  have hq_eq : ∀ p : ℝ, q p = 1 / (1 + p ^ 2) ^ (3 / 2 : ℝ) := fun p ↦ by
    dsimp only [q]; rw [Real.rpow_neg (by positivity), one_div]
  have hq_bd : |q p₁| ≤ 1 := by
    rw [hq_eq, abs_of_pos (one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) _)),
      one_div_le (Real.rpow_pos_of_pos (by positivity) _) zero_lt_one, div_one]
    exact Real.one_le_rpow (by linarith [sq_nonneg p₁]) (by norm_num)
  have hinv_z : |1 / z₁ - 1 / z₂| ≤ (1 / m ^ 2) * |z₁ - z₂| := by
    have heq : 1 / z₁ - 1 / z₂ = (z₂ - z₁) / (z₁ * z₂) := by
      field_simp [hz₁_pos.ne', hz₂_pos.ne']
    rw [heq, abs_div, abs_of_pos (mul_pos hz₁_pos hz₂_pos), abs_sub_comm]
    have hm2 : m ^ 2 ≤ z₁ * z₂ := by nlinarith
    calc |z₁ - z₂| / (z₁ * z₂) ≤ |z₁ - z₂| / m ^ 2 :=
          div_le_div₀ (abs_nonneg _) le_rfl (sq_pos_of_pos hm) hm2
      _ = (1 / m ^ 2) * |z₁ - z₂| := by ring
  have hinv2 : |1 / z₂| ≤ 1 / m := by
    rw [abs_of_pos (one_div_pos.mpr hz₂_pos)]
    exact one_div_le_one_div_of_le hm hz₂
  have hsplit : 1 / (z₁ * (1 + p₁ ^ 2) ^ (3 / 2 : ℝ)) -
      1 / (z₂ * (1 + p₂ ^ 2) ^ (3 / 2 : ℝ)) =
      (1 / z₁ - 1 / z₂) * q p₁ + (1 / z₂) * (q p₁ - q p₂) := by
    rw [hq_eq, hq_eq]; ring
  rw [hsplit]
  calc |(1 / z₁ - 1 / z₂) * q p₁ + (1 / z₂) * (q p₁ - q p₂)|
      ≤ |(1 / z₁ - 1 / z₂) * q p₁| + |(1 / z₂) * (q p₁ - q p₂)| := abs_add_le _ _
    _ = |1 / z₁ - 1 / z₂| * |q p₁| + |1 / z₂| * |q p₁ - q p₂| := by rw [abs_mul, abs_mul]
    _ ≤ ((1 / m ^ 2) * |z₁ - z₂|) * 1 + (1 / m) * (3 * |p₁ - p₂|) := by gcongr
    _ = (1 / m ^ 2) * |z₁ - z₂| + (3 / m) * |p₁ - p₂| := by ring

/-- Clamped diffusivity `HolderSpace α (slab 0 T) ℝ` element on `[-R₀, R₀] × [0, T]` with
`R₀`- and `T`-independent norm and uniform parabolicity bounds. -/
theorem clampedGcfDiffusivity_holder_exists {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {R₀ T m M M₁ M_t M₂ : ℝ} (hR₀ : 1 ≤ R₀) (hT : 0 < T) (hm : 0 < m)
    {u : ℝ → ℝ → ℝ}
    (hu_cd : ∀ z ∈ Set.Icc (-R₀) R₀ ×ˢ Set.Icc 0 T, ContDiffAt ℝ 3 (Function.uncurry u) z)
    (hu_low : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, m ≤ u x t)
    (hu_up : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, u x t ≤ M)
    (hux_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (fun y ↦ u y t) x| ≤ M₁)
    (hut_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T, |deriv (u x) t| ≤ M_t)
    (huxx_bd : ∀ x ∈ Set.Icc (-R₀) R₀, ∀ t ∈ Set.Icc 0 T,
      |deriv (deriv (fun y ↦ u y t)) x| ≤ M₂) :
    ∃ a : HolderSpace α (ParabolicSpaceTime.slab (E := EuclideanSpace ℝ (Fin 1)) 0 T) ℝ,
      (∀ p, 1 / (M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ)) ≤ a p ∧ a p ≤ 1 / m) ∧
      (∀ x ∈ Set.Icc (-R₀) R₀, ∀ t : Set.Icc 0 T,
        a (ParabolicSpaceTime.slabMk (realToEuclFin1 x) t) = gcfDiffusivity u x t) ∧
      ‖a‖ ≤ 1 / m + (1 / m ^ 2) * (2 * M + M₁ + M_t) +
        (3 / m) * (2 * M₁ + 2 * M_t + 3 * M₂) := by
  have hR₀_pos : 0 < R₀ := by linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R₀) R₀ := ⟨by linarith, by linarith⟩
  have hM_nn : 0 ≤ M := hm.le.trans ((hu_low 0 h0_mem 0 (left_mem_Icc.mpr hT.le)).trans
    (hu_up 0 h0_mem 0 (left_mem_Icc.mpr hT.le)))
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hux_bd 0 h0_mem 0 (left_mem_Icc.mpr hT.le))
  have hMt_nn : 0 ≤ M_t := (abs_nonneg _).trans (hut_bd 0 h0_mem 0 (left_mem_Icc.mpr hT.le))
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (huxx_bd 0 h0_mem 0 (left_mem_Icc.mpr hT.le))
  have hhyps := c21_hyps_of_contDiff3 hu_cd
  have hinterp := holderBound_val_grad_of_c21 hR₀ hT (by exact_mod_cast hα₀.le)
    (by exact_mod_cast hα₁) hhyps.1 hhyps.2.1 hhyps.2.2.1 hhyps.2.2.2.1 hhyps.2.2.2.2.1
    hhyps.2.2.2.2.2
    (fun x hx t ht ↦ abs_le.mpr ⟨by linarith [hu_low x hx t ht], hu_up x hx t ht⟩)
    hux_bd hut_bd huxx_bd
  let fn1 : ParabolicSpaceTime.slab (E := ℝ) 0 T → ℝ := fun p ↦
    gcfDiffusivity u (Real.clampIcc (-R₀) R₀ (p : ParabolicSpaceTime ℝ).space)
      (p : ParabolicSpaceTime ℝ).time
  let K_val : ℝ := (1 / m ^ 2) * (2 * M + M₁ + M_t) + (3 / m) * (2 * M₁ + 2 * M_t + 3 * M₂)
  have hK_nn : 0 ≤ K_val := by dsimp only [K_val]; positivity
  let K_nn : ℝ≥0 := ⟨K_val, hK_nn⟩
  have hbounds1 : ∀ p, 1 / (M * (1 + M₁ ^ 2) ^ (3 / 2 : ℝ)) ≤ fn1 p ∧ fn1 p ≤ 1 / m := by
    intro p
    set cx := Real.clampIcc (-R₀) R₀ (p : ParabolicSpaceTime ℝ).space
    have hcx : cx ∈ Set.Icc (-R₀) R₀ := Real.clampIcc_mem_Icc (by linarith) _
    have ht : (p : ParabolicSpaceTime ℝ).time ∈ Set.Icc 0 T := ParabolicSpaceTime.mem_slab.mp p.2
    have hlow := hu_low cx hcx _ ht
    have hup := hu_up cx hcx _ ht
    have hux := hux_bd cx hcx _ ht
    have hpow_ge : (1 : ℝ) ≤ (1 + deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time) cx ^ 2) ^
        (3 / 2 : ℝ) := by
      refine Real.one_le_rpow ?_ (by norm_num)
      linarith [sq_nonneg (deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time) cx)]
    have hpow_le : (1 + deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time) cx ^ 2) ^
        (3 / 2 : ℝ) ≤ (1 + M₁ ^ 2) ^ (3 / 2 : ℝ) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      have hsq : deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time) cx ^ 2 ≤ M₁ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hux 2
      linarith
    have hden_pos : 0 < u cx (p : ParabolicSpaceTime ℝ).time *
        (1 + deriv (fun y ↦ u y (p : ParabolicSpaceTime ℝ).time) cx ^ 2) ^ (3 / 2 : ℝ) :=
      mul_pos (hm.trans_le hlow) (Real.rpow_pos_of_pos (by positivity) _)
    refine ⟨?_, ?_⟩
    · dsimp only [fn1]; rw [gcfDiffusivity_apply]
      exact one_div_le_one_div_of_le hden_pos
        (mul_le_mul hup hpow_le (by positivity) hM_nn)
    · dsimp only [fn1]; rw [gcfDiffusivity_apply]
      exact one_div_le_one_div_of_le hm (by nlinarith)
  have hholder1 : HolderWith K_nn α fn1 := by
    refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p₁ _ p₂ _ ↦ ?_)
    set cx₁ := Real.clampIcc (-R₀) R₀ (p₁ : ParabolicSpaceTime ℝ).space
    set cx₂ := Real.clampIcc (-R₀) R₀ (p₂ : ParabolicSpaceTime ℝ).space
    have hcx₁ : cx₁ ∈ Set.Icc (-R₀) R₀ := Real.clampIcc_mem_Icc (by linarith) _
    have hcx₂ : cx₂ ∈ Set.Icc (-R₀) R₀ := Real.clampIcc_mem_Icc (by linarith) _
    have ht₁ : (p₁ : ParabolicSpaceTime ℝ).time ∈ Set.Icc 0 T :=
      ParabolicSpaceTime.mem_slab.mp p₁.2
    have ht₂ : (p₂ : ParabolicSpaceTime ℝ).time ∈ Set.Icc 0 T :=
      ParabolicSpaceTime.mem_slab.mp p₂.2
    have hd_clamp : dist (ParabolicSpaceTime.ofCoords cx₁ (p₁ : ParabolicSpaceTime ℝ).time)
        (ParabolicSpaceTime.ofCoords cx₂ (p₂ : ParabolicSpaceTime ℝ).time) ≤ dist p₁ p₂ := by
      rw [Subtype.dist_eq, ParabolicSpaceTime.dist_ofCoords,
        ParabolicSpaceTime.dist_eq (p₁ : ParabolicSpaceTime ℝ) (p₂ : ParabolicSpaceTime ℝ)]
      have hlip : dist cx₁ cx₂ ≤
          dist (p₁ : ParabolicSpaceTime ℝ).space (p₂ : ParabolicSpaceTime ℝ).space := by
        simpa only [NNReal.coe_one, one_mul] using
          (Real.lipschitzWith_clampIcc (-R₀) R₀).dist_le_mul _ _
      exact add_le_add hlip le_rfl
    have hpow_le : dist (ParabolicSpaceTime.ofCoords cx₁ (p₁ : ParabolicSpaceTime ℝ).time)
        (ParabolicSpaceTime.ofCoords cx₂ (p₂ : ParabolicSpaceTime ℝ).time) ^ (α : ℝ) ≤
        dist p₁ p₂ ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg hd_clamp α.coe_nonneg
    obtain ⟨hdu, hdux⟩ := hinterp cx₁ hcx₁ _ ht₁ cx₂ hcx₂ _ ht₂
    have hdiff := gcfDiffusivity_diff_le hm
      (p₁ := deriv (fun y ↦ u y (p₁ : ParabolicSpaceTime ℝ).time) cx₁)
      (p₂ := deriv (fun y ↦ u y (p₂ : ParabolicSpaceTime ℝ).time) cx₂)
      (hu_low cx₁ hcx₁ _ ht₁) (hu_low cx₂ hcx₂ _ ht₂)
    set t₁ : ℝ := (p₁ : ParabolicSpaceTime ℝ).time
    set t₂ : ℝ := (p₂ : ParabolicSpaceTime ℝ).time
    rw [Real.dist_eq]
    calc |fn1 p₁ - fn1 p₂|
        ≤ (1 / m ^ 2) * |u cx₁ t₁ - u cx₂ t₂| +
            (3 / m) * |deriv (fun y ↦ u y t₁) cx₁ - deriv (fun y ↦ u y t₂) cx₂| := hdiff
      _ ≤ (1 / m ^ 2) * ((2 * M + M₁ + M_t) * dist (ParabolicSpaceTime.ofCoords cx₁ t₁)
              (ParabolicSpaceTime.ofCoords cx₂ t₂) ^ (α : ℝ)) +
            (3 / m) * ((2 * M₁ + 2 * M_t + 3 * M₂) * dist (ParabolicSpaceTime.ofCoords cx₁ t₁)
              (ParabolicSpaceTime.ofCoords cx₂ t₂) ^ (α : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hdu (by positivity))
            (mul_le_mul_of_nonneg_left hdux (by positivity))
      _ = K_val * dist (ParabolicSpaceTime.ofCoords cx₁ t₁)
            (ParabolicSpaceTime.ofCoords cx₂ t₂) ^ (α : ℝ) := by dsimp only [K_val]; ring
      _ ≤ ↑K_nn * dist p₁ p₂ ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_left hpow_le K_nn.coe_nonneg
  have hcont1 : Continuous fn1 := hholder1.continuous hα₀
  have hbd1 : ∀ p q, dist (fn1 p) (fn1 q) ≤ 1 / m := fun p q ↦ by
    rw [Real.dist_eq, abs_le]
    have hp_pos : 0 ≤ fn1 p := (div_pos one_pos
        (mul_pos (hm.trans_le (hu_low _ (Real.clampIcc_mem_Icc (by linarith) _) _
          (ParabolicSpaceTime.mem_slab.mp p.2)))
          (Real.rpow_pos_of_pos (by positivity) _))).le
    have hq_pos : 0 ≤ fn1 q := (div_pos one_pos
        (mul_pos (hm.trans_le (hu_low _ (Real.clampIcc_mem_Icc (by linarith) _) _
          (ParabolicSpaceTime.mem_slab.mp q.2)))
          (Real.rpow_pos_of_pos (by positivity) _))).le
    constructor <;> linarith [(hbounds1 p).2, (hbounds1 q).2]
  let bcf1 := BoundedContinuousFunction.mkOfBound ⟨fn1, hcont1⟩ (1 / m) hbd1
  let a1 : HolderSpace α (ParabolicSpaceTime.slab (E := ℝ) 0 T) ℝ :=
    HolderSpace.ofBoundedContinuousFunction bcf1 (by simpa [bcf1] using hholder1.memHolder)
  have ha1_norm : ‖a1‖ ≤ 1 / m + K_val := by
    change ‖a1‖ ≤ 1 / m + (K_nn : ℝ)
    refine HolderSpace.norm_le_of_norm_le_of_holderWith (M := 1 / m) (K := K_nn)
      (by positivity) (fun p ↦ ?_) ?_
    · have h1 := (hbounds1 p).2
      have hp_pos : 0 ≤ fn1 p := (div_pos one_pos
        (mul_pos (hm.trans_le (hu_low _ (Real.clampIcc_mem_Icc (by linarith) _) _
          (ParabolicSpaceTime.mem_slab.mp p.2)))
          (Real.rpow_pos_of_pos (by positivity) _))).le
      have hval : a1 p = fn1 p := HolderSpace.ofBoundedContinuousFunction_apply bcf1 _ p
      rw [Real.norm_eq_abs, hval, abs_of_nonneg hp_pos]
      exact h1
    · intro p q
      have hp : a1 p = fn1 p := HolderSpace.ofBoundedContinuousFunction_apply bcf1 _ p
      have hq : a1 q = fn1 q := HolderSpace.ofBoundedContinuousFunction_apply bcf1 _ q
      rw [hp, hq]
      exact hholder1 p q
  let toSlab1 := ParabolicSpaceTime.slabSpaceMap (a := 0) (b := T)
    (realToEuclFin1.symm : EuclideanSpace ℝ (Fin 1) → ℝ)
  have htoSlab_lip : LipschitzWith 1 toSlab1 := by
    simpa [toSlab1] using ParabolicSpaceTime.lipschitzWith_slabSpaceMap (a := 0) (b := T)
      realToEuclFin1.symm.isometry.lipschitzWith
  let a := HolderSpace.compLipschitzL toSlab1 htoSlab_lip a1
  refine ⟨a, fun p ↦ ?_, fun x hx t ↦ ?_, ?_⟩
  · simpa [a, a1, bcf1] using hbounds1 (toSlab1 p)
  · simp only [a, HolderSpace.compLipschitzL_apply, toSlab1,
      ParabolicSpaceTime.slabSpaceMap_slabMk, realToEuclFin1.symm_apply_apply]
    have hval : a1 (ParabolicSpaceTime.slabMk x t) = fn1 (ParabolicSpaceTime.slabMk x t) :=
      HolderSpace.ofBoundedContinuousFunction_apply bcf1 _ _
    rw [hval]
    simp only [fn1, ParabolicSpaceTime.space_slabMk, ParabolicSpaceTime.time_slabMk,
      Real.clampIcc_of_mem_Icc hx]
  · have hcomp : ‖a‖ ≤ 1 * ‖a1‖ := (HolderSpace.compLipschitzL (α := α) (Y := ℝ)
        toSlab1 htoSlab_lip).le_of_opNorm_le
      (HolderSpace.norm_compLipschitzL_le_one htoSlab_lip) a1
    rw [one_mul] at hcomp
    exact hcomp.trans (ha1_norm.trans_eq (by dsimp only [K_val]; ring))

end
end Papers.arxiv_2401_02768
