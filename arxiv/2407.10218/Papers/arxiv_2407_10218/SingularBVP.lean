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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Auxiliary Singular First-Order Boundary Value Problem on `[0, 2]`

Defines admissible weights and solutions for the auxiliary singular first-order boundary value
problem on `[0, 2]` studied by Malaguti and Sovrano (`arXiv:2407.10218v1`), and establishes under
standard Lean axioms its comparison principles, uniqueness, strict parameter monotonicity,
existence of perturbed backward solutions, a Rolle disproof of the misprinted derivative sign
condition, and a non-vacuity witness for admissible weights:

`ẇ(β) = -σ - g(β) / w(β)` on `(0, 2)`, `w(β) < 0` on `(0, 2)`, `w(0) = w(2) = 0`.

## Main declarations

* `Papers.«arxiv-2407.10218».IsSingularBVPWeight`: admissible continuous weight `g` on `[0, 2]`.
* `Papers.«arxiv-2407.10218».IsSingularBVP`: solution predicate for the singular BVP on `[0, 2]`.
* `Papers.«arxiv-2407.10218».lt_of_deriv_crossing_right`,
  `Papers.«arxiv-2407.10218».lt_of_deriv_crossing_left`: backward and forward strict differential
  comparison principles.
* `Papers.«arxiv-2407.10218».isSingularBVP_unique`: uniqueness of singular BVP solutions.
* `Papers.«arxiv-2407.10218».isSingularBVP_strict_mono_param`: strict parameter monotonicity.
* `Papers.«arxiv-2407.10218».exists_perturbed_singularBVP`: global perturbed backward IVP solution
  with uniform upper and lower barriers.
* `Papers.«arxiv-2407.10218».not_exists_singularBVP_strictAnti`: Rolle disproof of the misprinted
  condition `ẇ(β) < 0` on `(0, 2)` alongside `w(0) = w(2) = 0`.
* `Papers.«arxiv-2407.10218».standardWeight_isSingularBVPWeight`: piecewise quadratic-linear
  admissible weight witness.

## Source correspondence

* `MS_2024_final.tex` (`arXiv:2407.10218v1`, Section 4):
  auxiliary BVP `eq-w` (`eq-w1`, `eq-w2`, `eq-w3`) and foundations for Proposition `p:sistw`.

## Formalization notes

* Equation `(4.1b)` (`eq-w2`) in `MS_2024_final.tex` prints `\dot{w}(\beta) < 0` on `(0, 2)`
  alongside `w(0) = w(2) = 0`, which is impossible by Rolle's theorem
  (`not_exists_singularBVP_strictAnti`); the intended condition is `w(\beta) < 0` on `(0, 2)`.
-/

public section

namespace Papers.arxiv_2407_10218

open Filter Metric Set Topology
open scoped NNReal

section SingularBVP

/-- Admissible weight `g : ℝ → ℝ` on `[0, 2]` for the auxiliary singular BVP with parameter `D`:
`g` is continuous on `[0, 2]`, equals `D * exp D * s ^ 2` on `[0, 1]`, satisfies
`0 < g s / s < D * exp D` on `(1, 2)`, and vanishes at `2`. -/
def IsSingularBVPWeight (D : ℝ) (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Icc 0 2) ∧
    (∀ s ∈ Icc 0 1, g s = D * Real.exp D * s ^ 2) ∧
    (∀ s ∈ Ioo 1 2, 0 < g s / s ∧ g s / s < D * Real.exp D) ∧
    g 2 = 0

/-- Defining equation for `IsSingularBVPWeight`. -/
theorem isSingularBVPWeight_def (D : ℝ) (g : ℝ → ℝ) :
    IsSingularBVPWeight D g = (ContinuousOn g (Icc 0 2) ∧
      (∀ s ∈ Icc 0 1, g s = D * Real.exp D * s ^ 2) ∧
      (∀ s ∈ Ioo 1 2, 0 < g s / s ∧ g s / s < D * Real.exp D) ∧
      g 2 = 0) := by
  rfl

/-- Characterization of `IsSingularBVPWeight`. -/
@[simp, grind =]
theorem isSingularBVPWeight_iff {D : ℝ} {g : ℝ → ℝ} :
    IsSingularBVPWeight D g ↔ ContinuousOn g (Icc 0 2) ∧
      (∀ s ∈ Icc 0 1, g s = D * Real.exp D * s ^ 2) ∧
      (∀ s ∈ Ioo 1 2, 0 < g s / s ∧ g s / s < D * Real.exp D) ∧
      g 2 = 0 := by
  rfl

/-- Positivity of an admissible weight `g` on `(0, 2)`. -/
theorem IsSingularBVPWeight.pos_on_Ioo {D : ℝ} {g : ℝ → ℝ} (hD : 0 < D)
    (hg : IsSingularBVPWeight D g) {s : ℝ} (hs : s ∈ Ioo 0 2) : 0 < g s := by
  rcases le_or_gt s 1 with hs1 | hs1
  · rw [hg.2.1 s ⟨hs.1.le, hs1⟩]
    exact mul_pos (mul_pos hD (Real.exp_pos D)) (sq_pos_of_pos hs.1)
  · have hdiv := (hg.2.2.1 s ⟨hs1, hs.2⟩).1
    exact (div_pos_iff_of_pos_right (zero_lt_one.trans hs1)).mp hdiv

/-- Nonnegativity of an admissible weight `g` on `[0, 2]`. -/
theorem IsSingularBVPWeight.nonneg_on_Icc {D : ℝ} {g : ℝ → ℝ} (hD : 0 < D)
    (hg : IsSingularBVPWeight D g) {s : ℝ} (hs : s ∈ Icc 0 2) : 0 ≤ g s := by
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · rw [hg.2.1 0 ⟨le_rfl, zero_le_one⟩]; ring_nf; exact le_rfl
  · rcases eq_or_lt_of_le hs.2 with rfl | h2
    · rw [hg.2.2.2]
    · exact (hg.pos_on_Ioo hD ⟨h0, h2⟩).le

/-- Linear upper bound `g s ≤ D * exp D * s` for an admissible weight on `[0, 2]`. -/
theorem IsSingularBVPWeight.le_mul {D : ℝ} {g : ℝ → ℝ} (hD : 0 < D)
    (hg : IsSingularBVPWeight D g) {s : ℝ} (hs : s ∈ Icc 0 2) :
    g s ≤ D * Real.exp D * s := by
  rcases le_or_gt s 1 with hs1 | hs1
  · rw [hg.2.1 s ⟨hs.1, hs1⟩]
    have hsq : s ^ 2 ≤ s := by nlinarith [hs.1]
    have hpos : 0 ≤ D * Real.exp D := by positivity
    exact mul_le_mul_of_nonneg_left hsq hpos
  · rcases eq_or_lt_of_le hs.2 with rfl | h2
    · rw [hg.2.2.2]; positivity
    · have hlt := (hg.2.2.1 s ⟨hs1, h2⟩).2
      exact ((div_lt_iff₀ (zero_lt_one.trans hs1)).mp hlt).le

/-- Solution predicate for the auxiliary singular BVP on `[0, 2]`: `w` is continuous on `[0, 2]`,
vanishes at `0` and `2`, is strictly negative on `(0, 2)`, and satisfies
`HasDerivAt w (-σ - g β / w β) β` on `(0, 2)`. -/
def IsSingularBVP (g : ℝ → ℝ) (σ : ℝ) (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Icc 0 2) ∧
    w 0 = 0 ∧
    w 2 = 0 ∧
    (∀ β ∈ Ioo 0 2, w β < 0) ∧
    ∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - g β / w β) β

/-- Defining equation for `IsSingularBVP`. -/
theorem isSingularBVP_def (g : ℝ → ℝ) (σ : ℝ) (w : ℝ → ℝ) :
    IsSingularBVP g σ w = (ContinuousOn w (Icc 0 2) ∧
      w 0 = 0 ∧
      w 2 = 0 ∧
      (∀ β ∈ Ioo 0 2, w β < 0) ∧
      ∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - g β / w β) β) := by
  rfl

/-- Characterization of `IsSingularBVP`. -/
@[simp, grind =]
theorem isSingularBVP_iff {g : ℝ → ℝ} {σ : ℝ} {w : ℝ → ℝ} :
    IsSingularBVP g σ w ↔ ContinuousOn w (Icc 0 2) ∧
      w 0 = 0 ∧
      w 2 = 0 ∧
      (∀ β ∈ Ioo 0 2, w β < 0) ∧
      ∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - g β / w β) β := by
  rfl

/-- Strict backward comparison on `(a, b]`: if `w₂ b < w₁ b` and at every `β ∈ (a, b)` where
`w₁ β = w₂ β` we have `deriv w₁ β < deriv w₂ β`, then `w₂ β < w₁ β` for all `β ∈ (a, b]`. -/
theorem lt_of_deriv_crossing_right {a b : ℝ} {w₁ w₂ : ℝ → ℝ}
    (h₁_cont : ContinuousOn w₁ (Icc a b)) (h₂_cont : ContinuousOn w₂ (Icc a b))
    (h₁_diff : ∀ β ∈ Ioo a b, DifferentiableAt ℝ w₁ β)
    (h₂_diff : ∀ β ∈ Ioo a b, DifferentiableAt ℝ w₂ β)
    (h_top : w₂ b < w₁ b)
    (h_cross : ∀ β ∈ Ioo a b, w₁ β = w₂ β → deriv w₁ β < deriv w₂ β) :
    ∀ β ∈ Ioc a b, w₂ β < w₁ β := by
  intro β₀ hβ₀
  by_contra! hle
  rcases eq_or_lt_of_le hβ₀.2 with rfl | hβ₀_lt
  · linarith
  have hcont : ContinuousOn (fun s ↦ w₁ s - w₂ s) (Icc β₀ b) :=
    (h₁_cont.sub h₂_cont).mono fun _ hs ↦ ⟨hβ₀.1.le.trans hs.1, hs.2⟩
  let S : Set ℝ := Icc β₀ b ∩ (fun s ↦ w₁ s - w₂ s) ⁻¹' Iic 0
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨β₀, ⟨le_rfl, hβ₀_lt.le⟩, sub_nonpos.mpr hle⟩
  have hS_bdd : BddAbove S := ⟨b, fun _ hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < b := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
    have : w₁ b - w₂ b ≤ 0 := heq ▸ hs₀_mem.2
    linarith
  have hs₀_eq : w₁ s₀ = w₂ s₀ := by
    refine le_antisymm (sub_nonpos.mp hs₀_mem.2) ?_
    by_contra! hlt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont s₀ hs₀_mem.1
      ((w₂ s₀ - w₁ s₀) / 2) (half_pos (sub_pos.mpr hlt))
    set s₁ : ℝ := min b (s₀ + δ / 2)
    have hs₁_gt : s₀ < s₁ := lt_min hs₀_lt (by linarith)
    have hs₁_Icc : s₁ ∈ Icc β₀ b := ⟨hs₀_mem.1.1.trans hs₁_gt.le, min_le_left _ _⟩
    have hdist := hball s₁ hs₁_Icc (by
      rw [Real.dist_eq, abs_lt]
      have : s₁ ≤ s₀ + δ / 2 := min_le_right _ _
      constructor <;> linarith)
    rw [Real.dist_eq] at hdist
    have hs₁_nonpos : w₁ s₁ - w₂ s₁ ≤ 0 := by linarith [(abs_lt.mp hdist).2]
    exact hs₁_gt.not_ge (le_csSup hS_bdd ⟨hs₁_Icc, hs₁_nonpos⟩)
  have hs₀_Ioo : s₀ ∈ Ioo a b := ⟨hβ₀.1.trans_le hs₀_mem.1.1, hs₀_lt⟩
  have hdiff : HasDerivAt (fun s ↦ w₁ s - w₂ s) (deriv w₁ s₀ - deriv w₂ s₀) s₀ :=
    (h₁_diff s₀ hs₀_Ioo).hasDerivAt.sub (h₂_diff s₀ hs₀_Ioo).hasDerivAt
  have hderiv_neg : deriv w₁ s₀ - deriv w₂ s₀ < 0 := sub_neg.mpr (h_cross s₀ hs₀_Ioo hs₀_eq)
  have hlim_slope := (hasDerivAt_iff_tendsto_slope.mp hdiff).mono_left
    (nhdsWithin_mono _ fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs))
  have hslope_nonneg : ∀ᶠ s in 𝓝[>] s₀, 0 ≤ slope (fun s ↦ w₁ s - w₂ s) s₀ s := by
    filter_upwards [Ioo_mem_nhdsGT hs₀_lt] with s hs
    have hs_not : s ∉ S := fun hmem ↦ hs.1.not_ge (le_csSup hS_bdd hmem)
    have hs_Icc : s ∈ Icc β₀ b := ⟨hs₀_mem.1.1.trans hs.1.le, hs.2.le⟩
    have hpos : 0 < w₁ s - w₂ s := by
      by_contra! hle'
      exact hs_not ⟨hs_Icc, hle'⟩
    rw [slope_def_field, hs₀_eq, sub_self, sub_zero]
    exact div_nonneg hpos.le (sub_pos.mpr hs.1).le
  have hderiv_nonneg : 0 ≤ deriv w₁ s₀ - deriv w₂ s₀ :=
    ge_of_tendsto hlim_slope hslope_nonneg
  linarith

/-- Strict forward comparison on `[a, b)`: if `w₂ a < w₁ a` and at every `β ∈ (a, b)` where
`w₁ β = w₂ β` we have `deriv w₂ β < deriv w₁ β`, then `w₂ β < w₁ β` for all `β ∈ [a, b)`. -/
theorem lt_of_deriv_crossing_left {a b : ℝ} {w₁ w₂ : ℝ → ℝ}
    (h₁_cont : ContinuousOn w₁ (Icc a b)) (h₂_cont : ContinuousOn w₂ (Icc a b))
    (h₁_diff : ∀ β ∈ Ioo a b, DifferentiableAt ℝ w₁ β)
    (h₂_diff : ∀ β ∈ Ioo a b, DifferentiableAt ℝ w₂ β)
    (h_bot : w₂ a < w₁ a)
    (h_cross : ∀ β ∈ Ioo a b, w₁ β = w₂ β → deriv w₂ β < deriv w₁ β) :
    ∀ β ∈ Ico a b, w₂ β < w₁ β := by
  intro β₀ hβ₀
  have hneg := lt_of_deriv_crossing_right (a := -b) (b := -a)
    (w₁ := fun t ↦ w₁ (-t)) (w₂ := fun t ↦ w₂ (-t))
    (h₁_cont.comp continuousOn_neg fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (h₂_cont.comp continuousOn_neg fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (fun t ht ↦ (h₁_diff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
      (hasDerivAt_neg t).differentiableAt)
    (fun t ht ↦ (h₂_diff (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp t
      (hasDerivAt_neg t).differentiableAt)
    (by simpa using h_bot)
    (fun t ht heq ↦ by
      have ht' : -t ∈ Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hd1 : HasDerivAt (fun s ↦ w₁ (-s)) (-(deriv w₁ (-t))) t := by
        simpa [Function.comp_def] using
          ((h₁_diff (-t) ht').hasDerivAt.comp t (hasDerivAt_neg t))
      have hd2 : HasDerivAt (fun s ↦ w₂ (-s)) (-(deriv w₂ (-t))) t := by
        simpa [Function.comp_def] using
          ((h₂_diff (-t) ht').hasDerivAt.comp t (hasDerivAt_neg t))
      rw [hd1.deriv, hd2.deriv]
      exact neg_lt_neg (h_cross (-t) ht' heq))
    (-β₀) ⟨neg_lt_neg hβ₀.2, neg_le_neg hβ₀.1⟩
  simpa using hneg

/-- Uniqueness of solutions to the auxiliary singular BVP on `[0, 2]` for a fixed parameter `σ`
and admissible weight `g`. -/
theorem isSingularBVP_unique {D σ : ℝ} (hD : 0 < D) {g w₁ w₂ : ℝ → ℝ}
    (hg : IsSingularBVPWeight D g) (hw₁ : IsSingularBVP g σ w₁) (hw₂ : IsSingularBVP g σ w₂) :
    ∀ β ∈ Icc 0 2, w₁ β = w₂ β := by
  suffices hle : ∀ {u₁ u₂ : ℝ → ℝ}, IsSingularBVP g σ u₁ → IsSingularBVP g σ u₂ →
      ∀ β ∈ Icc 0 2, u₁ β ≤ u₂ β by
    intro β hβ
    exact le_antisymm (hle hw₁ hw₂ β hβ) (hle hw₂ hw₁ β hβ)
  intro u₁ u₂ hu₁ hu₂ β₀ hβ₀
  by_contra! hgt
  have hβ₀_Ioo : β₀ ∈ Ioo 0 2 := ⟨lt_of_le_of_ne hβ₀.1 fun h ↦ by
      rw [← h, hu₁.2.1, hu₂.2.1] at hgt; linarith,
    lt_of_le_of_ne hβ₀.2 fun h ↦ by
      rw [h, hu₁.2.2.1, hu₂.2.2.1] at hgt; linarith⟩
  have hcont : ContinuousOn (fun s ↦ u₁ s - u₂ s) (Icc β₀ 2) :=
    (hu₁.1.sub hu₂.1).mono fun _ hs ↦ ⟨hβ₀.1.trans hs.1, hs.2⟩
  let S : Set ℝ := Icc β₀ 2 ∩ (fun s ↦ u₁ s - u₂ s) ⁻¹' Iic 0
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨2, ⟨hβ₀.2, le_rfl⟩, by
    change u₁ 2 - u₂ 2 ≤ 0
    rw [hu₁.2.2.1, hu₂.2.2.1, sub_self]⟩
  have hS_bdd : BddBelow S := ⟨β₀, fun _ hs ↦ hs.1.1⟩
  let s₀ : ℝ := sInf S
  have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hs₀_gt : β₀ < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun heq ↦ by
    have : u₁ β₀ - u₂ β₀ ≤ 0 := heq ▸ hs₀_mem.2
    linarith
  have hs₀_le2 : s₀ ≤ 2 := hs₀_mem.1.2
  have hmono : MonotoneOn (fun s ↦ u₁ s - u₂ s) (Icc β₀ s₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc β₀ s₀)
      (hcont.mono fun _ hs ↦ ⟨hs.1, hs.2.trans hs₀_le2⟩) ?_ ?_
    · rw [interior_Icc]
      intro s hs
      have hs_Ioo : s ∈ Ioo 0 2 := ⟨hβ₀_Ioo.1.trans hs.1, hs.2.trans_le hs₀_le2⟩
      exact ((hu₁.2.2.2.2 s hs_Ioo).sub
        (hu₂.2.2.2.2 s hs_Ioo)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hs_Ioo : s ∈ Ioo 0 2 := ⟨hβ₀_Ioo.1.trans hs.1, hs.2.trans_le hs₀_le2⟩
      have hderiv_eq : deriv (fun t ↦ u₁ t - u₂ t) s =
          (-σ - g s / u₁ s) - (-σ - g s / u₂ s) :=
        ((hu₁.2.2.2.2 s hs_Ioo).sub (hu₂.2.2.2.2 s hs_Ioo)).deriv
      rw [hderiv_eq]
      have hs_not : s ∉ S := fun hmem ↦ hs.2.not_ge (csInf_le hS_bdd hmem)
      have hs_Icc : s ∈ Icc β₀ 2 := ⟨hs.1.le, hs.2.le.trans hs₀_le2⟩
      have hu_lt : u₂ s < u₁ s := by
        by_contra! hle
        exact hs_not ⟨hs_Icc, sub_nonpos.mpr hle⟩
      have hg_pos : 0 < g s := hg.pos_on_Ioo hD hs_Ioo
      have hdiv : g s / (-u₂ s) < g s / (-u₁ s) :=
        div_lt_div_of_pos_left hg_pos (neg_pos.mpr (hu₁.2.2.2.1 s hs_Ioo)) (neg_lt_neg hu_lt)
      have hdiv_lt : -g s / u₂ s < -g s / u₁ s := by simpa [neg_div, div_neg] using hdiv
      linarith
  have hle_end := hmono ⟨le_rfl, hs₀_gt.le⟩ ⟨hs₀_gt.le, le_rfl⟩ hs₀_gt.le
  have hle0 : u₁ s₀ - u₂ s₀ ≤ 0 := hs₀_mem.2
  linarith

/-- Strict parameter monotonicity for the auxiliary singular BVP: if `σ₁ < σ₂`, `w₁` solves with
parameter `σ₁`, and `w₂` solves with parameter `σ₂`, then `w₁ β < w₂ β` for all `β ∈ (0, 2)`. -/
theorem isSingularBVP_strict_mono_param {D σ₁ σ₂ : ℝ} (hD : 0 < D) (hσ : σ₁ < σ₂)
    {g w₁ w₂ : ℝ → ℝ} (hg : IsSingularBVPWeight D g)
    (hw₁ : IsSingularBVP g σ₁ w₁) (hw₂ : IsSingularBVP g σ₂ w₂) :
    ∀ β ∈ Ioo 0 2, w₁ β < w₂ β := by
  have hcont_all : ContinuousOn (fun s ↦ w₂ s - w₁ s) (Icc 0 2) := hw₂.1.sub hw₁.1
  have hanti_of_neg : ∀ {a b : ℝ}, 0 < a → a < b → b ≤ 2 →
      (∀ t ∈ Ioo a b, w₂ t < w₁ t) → AntitoneOn (fun t ↦ w₂ t - w₁ t) (Icc a b) := by
    intro a b ha hab hb hlt
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
      (hcont_all.mono fun _ ht ↦ ⟨ha.le.trans ht.1, ht.2.trans hb⟩) ?_ ?_
    · rw [interior_Icc]
      intro t ht
      have ht_Ioo : t ∈ Ioo 0 2 := ⟨ha.trans ht.1, ht.2.trans_le hb⟩
      exact ((hw₂.2.2.2.2 t ht_Ioo).sub
        (hw₁.2.2.2.2 t ht_Ioo)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have ht_Ioo : t ∈ Ioo 0 2 := ⟨ha.trans ht.1, ht.2.trans_le hb⟩
      have hderiv_eq : deriv (fun u ↦ w₂ u - w₁ u) t =
          (-σ₂ - g t / w₂ t) - (-σ₁ - g t / w₁ t) :=
        ((hw₂.2.2.2.2 t ht_Ioo).sub (hw₁.2.2.2.2 t ht_Ioo)).deriv
      rw [hderiv_eq]
      have hg_pos : 0 < g t := hg.pos_on_Ioo hD ht_Ioo
      have hdiv : g t / (-w₂ t) < g t / (-w₁ t) :=
        div_lt_div_of_pos_left hg_pos (neg_pos.mpr (hw₁.2.2.2.1 t ht_Ioo))
          (neg_lt_neg (hlt t ht))
      have hdiv_neg : -g t / w₂ t < -g t / w₁ t := by simpa [neg_div, div_neg] using hdiv
      linarith
  have hno_strict_neg : ∀ {s : ℝ}, s ∈ Ioo 0 2 → ¬(w₂ s - w₁ s < 0) := by
    intro s hs hneg
    have hcont : ContinuousOn (fun t ↦ w₂ t - w₁ t) (Icc s 2) :=
      hcont_all.mono fun _ ht ↦ ⟨hs.1.le.trans ht.1, ht.2⟩
    let T : Set ℝ := Icc s 2 ∩ (fun t ↦ w₂ t - w₁ t) ⁻¹' Ici 0
    have hT_closed : IsClosed T :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hT_ne : T.Nonempty := ⟨2, ⟨hs.2.le, le_rfl⟩, by
      change 0 ≤ w₂ 2 - w₁ 2
      rw [hw₂.2.2.1, hw₁.2.2.1, sub_self]⟩
    have hT_bdd : BddBelow T := ⟨s, fun _ ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf T
    have ht₀_mem : t₀ ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have ht₀_gt : s < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun heq ↦ by
      have : 0 ≤ w₂ s - w₁ s := heq ▸ ht₀_mem.2
      linarith
    have hanti := hanti_of_neg hs.1 ht₀_gt ht₀_mem.1.2 fun t ht ↦ by
      by_contra! hge
      exact ht.2.not_ge (csInf_le hT_bdd ⟨⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩, sub_nonneg.mpr hge⟩)
    have hle_end := hanti ⟨le_rfl, ht₀_gt.le⟩ ⟨ht₀_gt.le, le_rfl⟩ ht₀_gt.le
    have hge0 : 0 ≤ w₂ t₀ - w₁ t₀ := ht₀_mem.2
    linarith
  intro β₀ hβ₀
  by_contra! hle
  rcases eq_or_lt_of_le hle with hweq | hlt
  · have h_end : w₂ β₀ - w₁ β₀ = 0 := sub_eq_zero.mpr hweq
    have hdiff_β₀ : HasDerivAt (fun s ↦ w₂ s - w₁ s) ((-σ₂ - g β₀ / w₂ β₀) -
        (-σ₁ - g β₀ / w₁ β₀)) β₀ :=
      (hw₂.2.2.2.2 β₀ hβ₀).sub (hw₁.2.2.2.2 β₀ hβ₀)
    have hd_neg : (-σ₂ - g β₀ / w₂ β₀) - (-σ₁ - g β₀ / w₁ β₀) < 0 := by
      rw [hweq]; linarith
    have hlim_slope := (hasDerivAt_iff_tendsto_slope.mp hdiff_β₀).mono_left
      (nhdsWithin_mono _ fun _ hs ↦ ne_of_gt (mem_Ioi.mp hs))
    have hev_neg : ∀ᶠ s in 𝓝[>] β₀, slope (fun t ↦ w₂ t - w₁ t) β₀ s < 0 :=
      hlim_slope (Iio_mem_nhds hd_neg)
    obtain ⟨s, hsl, hs_mem⟩ := (hev_neg.and (Ioo_mem_nhdsGT hβ₀.2)).exists
    rw [slope_def_field, h_end, sub_zero] at hsl
    have hws_neg : w₂ s - w₁ s < 0 :=
      (div_neg_iff.mp hsl).elim
        (fun h ↦ absurd h.2 (not_lt_of_gt (sub_pos.mpr hs_mem.1)))
        (fun h ↦ h.1)
    exact hno_strict_neg ⟨hβ₀.1.trans hs_mem.1, hs_mem.2⟩ hws_neg
  · exact hno_strict_neg hβ₀ (sub_neg.mpr hlt)

/-- Perturbed backward initial-value solution on `[0, 2]` with `w 2 = -ε`, solving
`HasDerivAt w (-σ - (g β + 2 * σ * ε) / w β) β` on `(0, 2)` via `IsPicardLindelof`, together
with uniform upper barrier `-ε` and lower barrier `-(2 * (D * exp D + 2 * σ) / σ + 1)`. -/
theorem exists_perturbed_singularBVP {D σ ε : ℝ} (hD : 0 < D) (hσ : 0 < σ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {g : ℝ → ℝ} (hg : IsSingularBVPWeight D g) :
    ∃ w : ℝ → ℝ,
      ContinuousOn w (Icc 0 2) ∧
      w 2 = -ε ∧
      (∀ β ∈ Icc 0 2, w β ≤ -ε) ∧
      (∀ β ∈ Icc 0 2, -(2 * (D * Real.exp D + 2 * σ) / σ + 1) < w β) ∧
      (∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - (g β + 2 * σ * ε) / w β) β) := by
  set M_bd : ℝ := 2 * (D * Real.exp D + 2 * σ) / σ + 1
  have hM_gt : ε < M_bd := by
    have : 2 * (D * Real.exp D + 2 * σ) / σ > 0 := by positivity
    linarith
  let clampNeg : ℝ → ℝ := fun y ↦ max (ε / 2) (min (M_bd + 1) (-y))
  have hclamp_pos : ∀ y : ℝ, ε / 2 ≤ clampNeg y := fun y ↦ le_max_left _ _
  have hclamp_lip : LipschitzWith 1 clampNeg := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    simp only [clampNeg, Real.dist_eq, NNReal.coe_one, one_mul]
    have hmin : |min (M_bd + 1) (-y₁) - min (M_bd + 1) (-y₂)| ≤ |-y₁ - -y₂| := by
      rw [← Real.dist_eq, ← Real.dist_eq]
      simpa only [id_eq, NNReal.coe_one, one_mul] using
        (LipschitzWith.id.const_min (M_bd + 1)).dist_le_mul (-y₁) (-y₂)
    have hmax : |max (ε / 2) (min (M_bd + 1) (-y₁)) - max (ε / 2) (min (M_bd + 1) (-y₂))| ≤
        |min (M_bd + 1) (-y₁) - min (M_bd + 1) (-y₂)| := by
      rw [← Real.dist_eq, ← Real.dist_eq]
      simpa only [id_eq, NNReal.coe_one, one_mul] using
        (LipschitzWith.id.const_max (ε / 2)).dist_le_mul _ _
    have hneg : |-y₁ - -y₂| = |y₁ - y₂| := by
      rw [show -y₁ - -y₂ = -(y₁ - y₂) by ring, abs_neg]
    exact hmax.trans (hmin.trans_eq hneg)
  have hge_bd : ∀ t ∈ Icc (0 : ℝ) 2, 0 ≤ g (2 - t) + 2 * σ * ε ∧
      g (2 - t) + 2 * σ * ε ≤ 2 * D * Real.exp D + 2 * σ := by
    intro t ht
    have hmem : 2 - t ∈ Icc (0 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hgnn := hg.nonneg_on_Icc hD hmem
    have hgle1 : g (2 - t) ≤ D * Real.exp D * (2 - t) := hg.le_mul hD hmem
    have hgle2 : D * Real.exp D * (2 - t) ≤ 2 * D * Real.exp D := by
      have hpos : 0 ≤ D * Real.exp D := by positivity
      calc D * Real.exp D * (2 - t) ≤ D * Real.exp D * 2 :=
            mul_le_mul_of_nonneg_left hmem.2 hpos
        _ = 2 * D * Real.exp D := by ring
    have h2 : 2 * σ * ε ≤ 2 * σ := by nlinarith
    constructor <;> [positivity; linarith]
  set G_max : ℝ := 2 * D * Real.exp D + 2 * σ
  set L_val : ℝ := σ + G_max / (ε / 2)
  set K_val : ℝ := G_max / (ε / 2) ^ 2
  set a_val : ℝ := 2 * L_val + 1
  let vf : ℝ → ℝ → ℝ := fun t y ↦ σ - (g (2 - t) + 2 * σ * ε) / clampNeg y
  let tmin : ℝ := 0
  let tmax : ℝ := 2
  let t₀ : Icc tmin tmax := ⟨0, left_mem_Icc.mpr (by norm_num)⟩
  let a_nn : ℝ≥0 := ⟨a_val, by positivity⟩
  let L_nn : ℝ≥0 := ⟨L_val, by positivity⟩
  let K_nn : ℝ≥0 := ⟨K_val, by positivity⟩
  have hPL : IsPicardLindelof vf t₀ (-ε) a_nn 0 L_nn K_nn := by
    refine
      { lipschitzOnWith := fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun y₁ _ y₂ _ ↦ ?_
        continuousOn := fun y _ ↦ ?_
        norm_le := fun t ht y _ ↦ ?_
        mul_max_le := ?_ }
    · have hbd := hge_bd t ht
      have hpos1 : 0 < clampNeg y₁ := by linarith [hclamp_pos y₁]
      have hpos2 : 0 < clampNeg y₂ := by linarith [hclamp_pos y₂]
      have hdiff : vf t y₁ - vf t y₂ = (g (2 - t) + 2 * σ * ε) *
          (clampNeg y₁ - clampNeg y₂) / (clampNeg y₁ * clampNeg y₂) := by
        simp only [vf]
        field_simp [hpos1.ne', hpos2.ne']
        ring
      have hc_diff : |clampNeg y₁ - clampNeg y₂| ≤ |y₁ - y₂| := by
        simpa [Real.dist_eq] using hclamp_lip.dist_le_mul y₁ y₂
      rw [Real.dist_eq, hdiff, abs_div, abs_mul, abs_of_nonneg hbd.1,
        abs_of_pos (mul_pos hpos1 hpos2)]
      have hden : (ε / 2) ^ 2 ≤ clampNeg y₁ * clampNeg y₂ := by
        nlinarith [hclamp_pos y₁, hclamp_pos y₂]
      calc (g (2 - t) + 2 * σ * ε) * |clampNeg y₁ - clampNeg y₂| / (clampNeg y₁ * clampNeg y₂)
          ≤ G_max * |y₁ - y₂| / (ε / 2) ^ 2 := by
            exact div_le_div₀ (by positivity)
              (mul_le_mul hbd.2 hc_diff (abs_nonneg _) (by positivity))
              (sq_pos_of_pos (half_pos hε0)) hden
        _ = (K_nn : ℝ) * dist y₁ y₂ := by
            rw [Real.dist_eq]
            change G_max * |y₁ - y₂| / (ε / 2) ^ 2 = K_val * |y₁ - y₂|
            dsimp only [K_val]
            ring
    · have hg_rev : ContinuousOn (fun t ↦ g (2 - t)) (Icc 0 2) :=
        hg.1.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
          ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact continuousOn_const.sub ((hg_rev.add continuousOn_const).div_const _)
    · have hbd := hge_bd t ht
      have hpos : ε / 2 ≤ clampNeg y := hclamp_pos y
      rw [Real.norm_eq_abs]
      have hdiv_le : (g (2 - t) + 2 * σ * ε) / clampNeg y ≤ G_max / (ε / 2) :=
        div_le_div₀ (by positivity) hbd.2 (half_pos hε0) hpos
      have hdiv_nn : 0 ≤ (g (2 - t) + 2 * σ * ε) / clampNeg y :=
        div_nonneg hbd.1 (by positivity)
      change |vf t y| ≤ L_val
      rw [abs_le]
      dsimp only [vf, L_val]
      constructor <;> linarith
    · show (L_nn : ℝ) * max (tmax - (t₀ : ℝ)) ((t₀ : ℝ) - tmin) ≤ (a_nn : ℝ) - (0 : ℝ≥0)
      change L_val * max (2 - 0) (0 - 0) ≤ a_val - 0
      norm_num [a_val]
      linarith
  obtain ⟨y, hy0, hy_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy0' : y 0 = -ε := hy0
  let w : ℝ → ℝ := fun β ↦ y (2 - β)
  have hw_cont : ContinuousOn w (Icc 0 2) := by
    have hy_cont : ContinuousOn y (Icc 0 2) := fun t ht ↦ (hy_deriv t ht).continuousWithinAt
    exact hy_cont.comp (continuous_const.sub continuous_id).continuousOn fun β hβ ↦
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hw_derivWithin : ∀ β ∈ Icc 0 2, HasDerivWithinAt w
      (-σ + (g β + 2 * σ * ε) / clampNeg (w β)) (Icc 0 2) β := by
    intro β hβ
    have ht : 2 - β ∈ Icc 0 2 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
    have hmap : MapsTo (fun x : ℝ ↦ 2 - x) (Icc 0 2) (Icc 0 2) := fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy_at := hy_deriv (2 - β) ht
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ 2 - x) (-1) (Icc 0 2) β :=
      ((hasDerivAt_id β).const_sub (2 : ℝ)).hasDerivWithinAt
    refine (hy_at.comp β hlin hmap).congr_deriv ?_
    simp [vf, w]
    ring
  have hw_deriv_clamp : ∀ β ∈ Ioo 0 2, HasDerivAt w
      (-σ + (g β + 2 * σ * ε) / clampNeg (w β)) β := fun β hβ ↦
    (hw_derivWithin β (Ioo_subset_Icc_self hβ)).hasDerivAt (Icc_mem_nhds hβ.1 hβ.2)
  have hw_upper : ∀ β ∈ Icc 0 2, w β ≤ -ε := by
    intro β₀ hβ₀
    by_contra! hgt
    have hcont_sub : ContinuousOn (fun s ↦ w s + ε) (Icc β₀ 2) :=
      (hw_cont.add continuousOn_const).mono fun _ hs ↦ ⟨hβ₀.1.trans hs.1, hs.2⟩
    let S : Set ℝ := Icc β₀ 2 ∩ (fun s ↦ w s + ε) ⁻¹' Iic 0
    have hS_closed : IsClosed S :=
      hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨2, ⟨hβ₀.2, le_rfl⟩, by
      change w 2 + ε ≤ 0
      simp [w, hy0']⟩
    have hS_bdd : BddBelow S := ⟨β₀, fun _ hs ↦ hs.1.1⟩
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hs₀_gt : β₀ < s₀ := lt_of_le_of_ne hs₀_mem.1.1 fun heq ↦ by
      have : w β₀ + ε ≤ 0 := heq ▸ hs₀_mem.2
      linarith
    have hmono : MonotoneOn (fun s ↦ w s + ε) (Icc β₀ s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc β₀ s₀)
        (hcont_sub.mono fun _ hs ↦ ⟨hs.1, hs.2.trans hs₀_mem.1.2⟩) ?_ ?_
      · rw [interior_Icc]
        intro s hs
        have hs_Ioo : s ∈ Ioo 0 2 := ⟨hβ₀.1.trans_lt hs.1, hs.2.trans_le hs₀_mem.1.2⟩
        exact ((hw_deriv_clamp s hs_Ioo).add_const ε).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        have hs_Ioo : s ∈ Ioo 0 2 := ⟨hβ₀.1.trans_lt hs.1, hs.2.trans_le hs₀_mem.1.2⟩
        have hderiv_eq : deriv (fun t ↦ w t + ε) s =
            -σ + (g s + 2 * σ * ε) / clampNeg (w s) :=
          ((hw_deriv_clamp s hs_Ioo).add_const ε).deriv
        rw [hderiv_eq]
        have hs_not : s ∉ S := fun hmem ↦ hs.2.not_ge (csInf_le hS_bdd hmem)
        have hws_gt : -ε < w s := by
          by_contra! hle
          exact hs_not ⟨⟨hs.1.le, hs.2.le.trans hs₀_mem.1.2⟩, show w s + ε ≤ 0 by linarith⟩
        have hcl_le : clampNeg (w s) ≤ ε := by
          dsimp [clampNeg]
          exact max_le (by linarith) ((min_le_right _ _).trans (by linarith))
        have hg_nn : 0 ≤ g s := hg.nonneg_on_Icc hD (Ioo_subset_Icc_self hs_Ioo)
        have hcl_pos : 0 < clampNeg (w s) := by linarith [hclamp_pos (w s)]
        have hdiv : (g s + 2 * σ * ε) / clampNeg (w s) ≥ (2 * σ * ε) / ε := by
          have h1 : 2 * σ * ε ≤ g s + 2 * σ * ε := by linarith
          calc (2 * σ * ε) / ε ≤ (2 * σ * ε) / clampNeg (w s) :=
                div_le_div_of_nonneg_left (by positivity) hcl_pos hcl_le
            _ ≤ (g s + 2 * σ * ε) / clampNeg (w s) :=
                div_le_div_of_nonneg_right h1 hcl_pos.le
        have h2 : (2 * σ * ε) / ε = 2 * σ := by field_simp [hε0.ne']
        linarith
    have hle_end := hmono ⟨le_rfl, hs₀_gt.le⟩ ⟨hs₀_gt.le, le_rfl⟩ hs₀_gt.le
    have hs₀_nonpos : w s₀ + ε ≤ 0 := hs₀_mem.2
    linarith
  have hw_lower : ∀ β ∈ Icc 0 2, -M_bd < w β := by
    by_contra! hbad
    obtain ⟨β₀, hβ₀_mem, hβ₀_le⟩ := hbad
    have hcont_sub : ContinuousOn (fun s ↦ w s + M_bd) (Icc 0 2) :=
      hw_cont.add continuousOn_const
    let T : Set ℝ := Icc 0 2 ∩ (fun s ↦ w s + M_bd) ⁻¹' Iic 0
    have hT_closed : IsClosed T :=
      hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hT_ne : T.Nonempty := ⟨β₀, hβ₀_mem, show w β₀ + M_bd ≤ 0 by linarith⟩
    have hT_bdd : BddAbove T := ⟨2, fun _ hs ↦ hs.1.2⟩
    let t₁ : ℝ := sSup T
    have ht₁_mem : t₁ ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
    have ht₁_lt : t₁ < 2 := lt_of_le_of_ne ht₁_mem.1.2 fun heq ↦ by
      have : w 2 + M_bd ≤ 0 := heq ▸ ht₁_mem.2
      have hw2 : w 2 = -ε := by simp [w, hy0']
      linarith
    have ht₁_eq : w t₁ = -M_bd := by
      have ht₁_le : w t₁ + M_bd ≤ 0 := ht₁_mem.2
      refine le_antisymm (by linarith) ?_
      by_contra! hlt
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont_sub t₁ ht₁_mem.1
        (-(w t₁ + M_bd) / 2) (by linarith)
      set s₁ := min 2 (t₁ + δ / 2)
      have hs₁_gt : t₁ < s₁ := lt_min ht₁_lt (by linarith)
      have hs₁_Icc : s₁ ∈ Icc 0 2 := ⟨ht₁_mem.1.1.trans hs₁_gt.le, min_le_left _ _⟩
      have hdist := hball s₁ hs₁_Icc (by
        rw [Real.dist_eq, abs_lt]
        have : s₁ ≤ t₁ + δ / 2 := min_le_right _ _
        constructor <;> linarith)
      rw [Real.dist_eq] at hdist
      have hs₁_le : w s₁ + M_bd ≤ 0 := by linarith [(abs_lt.mp hdist).2]
      exact hs₁_gt.not_ge (le_csSup hT_bdd ⟨hs₁_Icc, hs₁_le⟩)
    have hcl_ge : M_bd ≤ clampNeg (w t₁) := by
      dsimp [clampNeg]
      rw [ht₁_eq, neg_neg, min_eq_right (by linarith)]
      exact le_max_right _ _
    have hge_t₁ := hge_bd (2 - t₁) ⟨by linarith [ht₁_mem.1.2], by linarith [ht₁_mem.1.1]⟩
    rw [sub_sub_cancel] at hge_t₁
    have hderiv_neg_t₁ : -σ + (g t₁ + 2 * σ * ε) / clampNeg (w t₁) < 0 := by
      have h1 : (g t₁ + 2 * σ * ε) / clampNeg (w t₁) ≤ G_max / M_bd :=
        div_le_div₀ (by positivity) hge_t₁.2 (by positivity) hcl_ge
      have h2 : G_max / M_bd < σ := by
        rw [div_lt_iff₀ (by positivity)]
        have hM_mul : σ * M_bd = 2 * (D * Real.exp D + 2 * σ) + σ := by
          dsimp [M_bd]
          rw [mul_add, mul_div_cancel₀ _ hσ.ne', mul_one]
        have hG_le : G_max < 2 * (D * Real.exp D + 2 * σ) + σ := by
          dsimp [G_max]; linarith
        linarith
      linarith
    have hd_within := (hw_derivWithin t₁ ht₁_mem.1).add_const M_bd
    have hlim_slope := hasDerivWithinAt_iff_tendsto_slope.mp hd_within
    have hnhds : 𝓝[Ioo t₁ 2] t₁ ≤ 𝓝[Icc 0 2 \ {t₁}] t₁ :=
      nhdsWithin_mono _ fun x hx ↦ ⟨⟨ht₁_mem.1.1.trans hx.1.le, hx.2.le⟩, hx.1.ne'⟩
    have hslope_lt : ∀ᶠ s in 𝓝[Ioo t₁ 2] t₁, slope (fun x ↦ w x + M_bd) t₁ s < 0 :=
      (hlim_slope.mono_left hnhds) (Iio_mem_nhds hderiv_neg_t₁)
    have hev_Ioo : ∀ᶠ s in 𝓝[Ioo t₁ 2] t₁, s ∈ Ioo t₁ 2 := self_mem_nhdsWithin
    have : (𝓝[Ioo t₁ 2] t₁).NeBot := by
      rw [nhdsWithin_Ioo_eq_nhdsGT ht₁_lt]
      infer_instance
    obtain ⟨s, hsl, hs_mem⟩ := (hslope_lt.and hev_Ioo).exists
    rw [slope_def_field, ht₁_eq] at hsl
    have hpos_den : 0 < s - t₁ := sub_pos.mpr hs_mem.1
    have hneg_num : w s + M_bd - (-M_bd + M_bd) < 0 := by
      have hmul := mul_neg_of_neg_of_pos hsl hpos_den
      rwa [div_mul_cancel₀ _ hpos_den.ne'] at hmul
    have hs_T : s ∈ T :=
      ⟨⟨ht₁_mem.1.1.trans hs_mem.1.le, hs_mem.2.le⟩, show w s + M_bd ≤ 0 by linarith⟩
    exact hs_mem.1.not_ge (le_csSup hT_bdd hs_T)
  refine ⟨w, hw_cont, by simp [w, hy0'], hw_upper, hw_lower, fun β hβ ↦ ?_⟩
  have h1 := hw_upper β (Ioo_subset_Icc_self hβ)
  have h2 := hw_lower β (Ioo_subset_Icc_self hβ)
  have hcl : clampNeg (w β) = -w β := by
    dsimp [clampNeg]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  refine (hw_deriv_clamp β hβ).congr_deriv ?_
  rw [hcl]
  ring

/-- Rolle's theorem disproof showing no continuous function on `[0, 2]` with `w 0 = w 2 = 0` can
have strictly negative derivative on `(0, 2)`. -/
theorem not_exists_singularBVP_strictAnti (g : ℝ → ℝ) (σ : ℝ) :
    ¬∃ w : ℝ → ℝ, ContinuousOn w (Icc 0 2) ∧ w 0 = 0 ∧ w 2 = 0 ∧
      ∀ β ∈ Ioo 0 2, HasDerivAt w (-σ - g β / w β) β ∧ -σ - g β / w β < 0 := by
  rintro ⟨w, hw_cont, hw0, hw2, hw_deriv⟩
  obtain ⟨ξ, hξ, hderiv0⟩ := exists_hasDerivAt_eq_slope w (fun β ↦ deriv w β)
    (by norm_num : (0 : ℝ) < 2) hw_cont (fun β hβ ↦ (hw_deriv β hβ).1.deriv ▸ (hw_deriv β hβ).1)
  rw [hw0, hw2, sub_zero, zero_div] at hderiv0
  have h1 := (hw_deriv ξ hξ).1.deriv
  have h2 := (hw_deriv ξ hξ).2
  linarith

/-- Non-vacuity witness: the piecewise quadratic-linear weight
`g s = D * exp D * s ^ 2` on `[0, 1]` and `g s = D * exp D * (2 - s)` on `(1, 2]` satisfies
`IsSingularBVPWeight D g` for every `D > 0`. -/
theorem standardWeight_isSingularBVPWeight {D : ℝ} (hD : 0 < D) :
    IsSingularBVPWeight D
      (fun s ↦ if s ≤ 1 then D * Real.exp D * s ^ 2 else D * Real.exp D * (2 - s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContinuousOn.if ?_ (by fun_prop) (by fun_prop)
    intro s hs
    have hfr : s ∈ frontier (Iic (1 : ℝ)) := hs.2
    have heq : s = 1 := by
      rw [frontier_Iic, mem_singleton_iff] at hfr
      exact hfr
    subst heq
    norm_num
  · intro s hs
    simp [hs.2]
  · intro s hs
    dsimp only
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hs.1)]
    have hdiv : D * Real.exp D * (2 - s) / s = D * Real.exp D * ((2 - s) / s) := by ring
    rw [hdiv]
    have hpos : 0 < (2 - s) / s := div_pos (by linarith [hs.2]) (by linarith [hs.1])
    have hlt1 : (2 - s) / s < 1 := by
      rw [div_lt_one (by linarith [hs.1])]
      linarith [hs.1]
    exact ⟨mul_pos (mul_pos hD (Real.exp_pos D)) hpos,
      mul_lt_of_lt_one_right (mul_pos hD (Real.exp_pos D)) hlt1⟩
  · norm_num

end SingularBVP

end Papers.arxiv_2407_10218
